import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s15716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112158239719464) (lf 57349) (lf 57349)) (node (lf 137451504287914) (lf 93467078803498) (lf 137451504287914) (lf 137451504287914)) (lf 110620845065368920025317422) (lf 100066497790006)) (node (node (lf 2885804043) (lf 138546787582064) (lf 2885804043) (lf 2885804043)) (lf 59928820162573) (lf 70926889492541) (lf 138546786926608)) (node (node (lf 10268876937) (lf 8560090967907697573900) (lf 10268876937) (lf 10268876937)) (lf 1728663) (lf 3424567) (lf 9371765728147973521432)) (node (node (lf 129753781928076) (lf 747687706687225892) (lf 129753781928076) (lf 129753781928076)) (lf 1990891) (lf 13087211536) (lf 116555749425180))) (node (node (node (lf 1335435) (lf 102262098051118) (lf 1335435) (lf 1335435)) (node (lf 69823216672815) (lf 127550328651836) (lf 69823216672815) (lf 69823216672815)) (lf 70926084153425) (lf 139651063988336)) (node (node (lf 43433863667727) (lf 122606552858660) (lf 43433863667727) (lf 43433863667727)) (lf 8781650092566125297862) (lf 140204511772894) (lf 954863182198259728)) (node (node (lf 122056462254222) (lf 747675607630135310) (lf 122056462254222) (lf 122056462254222)) (lf 14564368537) (lf 3375457) (lf 3087335452)) (node (node (lf 102816619602099) (lf 1098968476816998436) (lf 102816619602099) (lf 102816619602099)) (lf 15638241445) (lf 102265520603164) (lf 86869471985694))) (node (node (node (lf 11074084997) (lf 819754095744565300) (lf 11074084997) (lf 11074084997)) (node (lf 5302198343) (lf 1071986461069115452) (lf 5302198343) (lf 5302198343)) (lf 1103514964915290292) (lf 1143997876691730448)) (node (node (lf 5435957257) (lf 630578723212591112) (lf 5435957257) (lf 5435957257)) (lf 62127843418185) (lf 3350935) (lf 116555749425168)) (node (node (lf 1368227) (lf 8560027921910960783380) (lf 1368227) (lf 1368227)) (lf 2056347) (lf 3375473) (lf 116553870065692)) (node (node (lf 64325524299813) (lf 8560090982201348735014) (lf 64325524299813) (lf 64325524299813)) (lf 15503777959) (lf 927848736225869854) (lf 819742001653530654))) (node (node (node (lf 13355835527) (lf 7600959380553625829434) (lf 13355835527) (lf 13355835527)) (lf 119310502109321) (lf 13872528070710259417176) (lf 810734797835190288)) (node (node (lf 954862087049461892) (lf 6124985642184786214924) (lf 954862087049461892) (lf 954862087049461892)) (lf 1728659) (lf 3309861) (lf 954846689523630104)) (node (node (lf 57727112241189) (lf 801722106122747924) (lf 57727112241189) (lf 57727112241189)) (lf 1826975) (lf 3441023) (lf 954863182198259740)) (node (node (lf 11437512780695877238806) (lf 1044926381605847078) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449960491) (lf 113262784528430) (lf 100059182383144)))) (node (node (node (node (lf 155659) (lf 138546787516456) (lf 155659) (lf 155659)) (node (lf 68723570860085) (lf 1098976173398392882) (lf 68723570860085) (lf 68723570860085)) (lf 131407344877774) (lf 927848738104918074)) (node (node (lf 13624270987) (lf 1004379691844468744) (lf 13624270987) (lf 13624270987)) (lf 130306155323533) (lf 1139548161054703836) (lf 113254932529168)) (node (node (lf 3959660571) (lf 1044912086343712780) (lf 3959660571) (lf 3959660571)) (lf 2023623) (lf 3277117) (lf 1143997876692451352)) (node (node (lf 34637770743823) (lf 801730897652367396) (lf 34637770743823) (lf 34637770743823)) (lf 8929278100447367282850) (lf 139651063988240) (lf 8053981212))) (node (node (node (lf 7158066364012550996100) (lf 1135019264605519918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1614019) (lf 8590442556) (lf 1614019) (lf 1614019)) (lf 16846315699) (lf 711652306021711888)) (node (node (lf 113810124955783) (lf 14965784636) (lf 113810124955783) (lf 113810124955783)) (lf 1712209) (lf 70927023841401) (lf 954865381221548048)) (node (node (lf 2080612369) (lf 8560090969007209201678) (lf 2080612369) (lf 2080612369)) (lf 12765696388744587329562) (lf 3514795) (lf 109955994943516)) (node (node (lf 8929061901273753084066) (lf 1044925280483262500) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16443547813) (lf 116561319460892) (lf 837756396002197534))) (node (node (node (lf 13221601413) (lf 954862084565925940) (lf 13221601413) (lf 13221601413)) (node (lf 13893165191) (lf 1044942872669356094) (lf 13893165191) (lf 13893165191)) (lf 8121147447) (lf 98959536390160)) (node (node (lf 7748434236364146507923) (lf 747672308961034248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62127843418129) (lf 3326217) (lf 8053981200)) (node (node (lf 10773348921001831055364) (lf 6567788569145960087572) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 761933) (lf 3408249) (lf 139646432821276)) (node (node (lf 12148170917) (lf 91263626346534) (lf 12148170917) (lf 12148170917)) (lf 62129453998121) (lf 1144021518340046878) (lf 837756400163045406))) (node (node (node (lf 40134926082057) (lf 1135009369001164858) (lf 40134926082057) (lf 40134926082057)) (lf 128107132035209) (lf 8389615675) (lf 954849988058529808)) (node (node (lf 3691241495) (lf 666609719254876172) (lf 3691241495) (lf 3691241495)) (lf 9003002018649834406084) (lf 3227943) (lf 1143997876691763224)) (node (node (lf 10994736881380318601250) (lf 1098959680723976212) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 876647) (lf 107212584452112) (lf 1144014369366392860)) (node (node (lf 16577388711) (lf 7674647268860702900266) (lf 16577388711) (lf 16577388711)) (lf 16040943787) (lf 837768497676632116) (lf 819754091852234792)))) (node (node (node (node (lf 1204357) (lf 837768490630152238) (lf 1204357) (lf 1204357)) (node (lf 1423205656064114740) (lf 1062947375842574386) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 70926084202605) (lf 1135009371618508858)) (node (node (lf 9887797105876965343236) (lf 122604942245900) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8707854109071898132620) (lf 139104597410012) (lf 819754091852234768)) (node (node (lf 12550627475) (lf 936825693676224524) (lf 12550627475) (lf 12550627475)) (lf 729173) (lf 3293509) (lf 810734797835190300)) (node (node (lf 61027123585063) (lf 8707664933691781955620) (lf 61027123585063) (lf 61027123585063)) (lf 7047258181) (lf 107212585173016) (lf 139646433427484))) (node (node (node (lf 1409392645) (lf 116555749425198) (lf 1409392645) (lf 1409392645)) (node (lf 97926681079912863791333380) (lf 107760730013756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528305913909) (lf 819738698689216528)) (node (node (lf 113260302033030) (lf 130856849883196) (lf 113260302033030) (lf 113260302033030)) (lf 44535523155985) (lf 8658083953) (lf 918844280247222288)) (node (node (lf 237593) (lf 1044913185855340558) (lf 237593) (lf 237593)) (lf 2056413) (lf 3178861) (lf 8053391388)) (node (node (lf 1482805) (lf 6567806593440074252326) (lf 1482805) (lf 1482805)) (lf 7047274535) (lf 138546787147804) (lf 1134993975837835294))) (node (node (node (lf 1105927) (lf 1135006070466347060) (lf 1105927) (lf 1105927)) (lf 57729259970569) (lf 17114783927) (lf 113254932381712)) (node (node (lf 46732801187861) (lf 882780298319200264) (lf 46732801187861) (lf 46732801187861)) (lf 7583965201) (lf 3293453) (lf 139646433427472)) (node (node (lf 1368103) (lf 747678910594203668) (lf 1368103) (lf 1368103)) (lf 6241820701) (lf 3187075) (lf 954862082686615580)) (node (node (lf 16443154597) (lf 1062940778772791334) (lf 16443154597) (lf 16443154597)) (lf 15638249700) (lf 100066497314856) (lf 9298077834343338311710))) (node (node (node (lf 83572078723204) (lf 7600977402648716738632) (lf 83572078723204) (lf 83572078723204)) (lf 8560262138234951729288) (lf 17114833147) (lf 1144001175226662928)) (node (node (lf 12282175639) (lf 738667313292935180) (lf 12282175639) (lf 12282175639)) (lf 974937) (lf 3260715) (lf 711652312061558808)) (node (node (lf 15772115115) (lf 882786899415564308) (lf 15772115115) (lf 15772115115)) (lf 1925349) (lf 13086556176) (lf 102262634922012)) (node (node (lf 12215287960) (lf 801734200750653482) (lf 12215287960) (lf 12215287960)) (lf 13429788191944845590604) (lf 954870335466537012) (lf 98963563118632)))) (node (node (node (node (lf 1204359) (lf 1135006070465789998) (lf 1204359) (lf 1204359)) (node (lf 69823216705591) (lf 1044932978675613746) (lf 69823216705591) (lf 69823216705591)) (lf 70926084202577) (lf 1135020368882270286)) (node (node (lf 112159649513604) (lf 122605076463630) (lf 112159649513604) (lf 112159649513604)) (lf 12322920481182758551622) (lf 14093889002893577470014) (lf 98963563118608)) (node (node (lf 33537050976269) (lf 6567779558648170446862) (lf 33537050976269) (lf 33537050976269)) (lf 729113) (lf 3391829) (lf 86868935032860)) (node (node (lf 32439284441139) (lf 936838887815741476) (lf 32439284441139) (lf 32439284441139)) (lf 6778560549) (lf 98966985670684) (lf 819741997224230942))) (node (node (node (lf 4630683653) (lf 139646433361966) (lf 4630683653) (lf 4630683653)) (node (lf 125908377182341) (lf 114357799878716) (lf 125908377182341) (lf 125908377182341)) (lf 139104664461493) (lf 954846689523597328)) (node (node (lf 1140973577) (lf 130856849883198) (lf 1140973577) (lf 1140973577)) (lf 7583965263) (lf 8658034801) (lf 927853678659469328)) (node (node (lf 319523) (lf 1098956382994857998) (lf 319523) (lf 319523)) (lf 2056403) (lf 3162479) (lf 100059182383132)) (node (node (lf 29140480991253) (lf 8560054953404329705510) (lf 29140480991253) (lf 29140480991253)) (lf 15638257831) (lf 819744752982736926) (lf 810734802398773278))) (node (node (node (lf 9597689991) (lf 9298077847537477845046) (lf 9597689991) (lf 9597689991)) (lf 114912455614601) (lf 113643749955258445950943320) (lf 138546786828304)) (node (node (lf 810731505810817156) (lf 1071931485487333384) (lf 810731505810817156) (lf 810731505810817156)) (lf 14027423944) (lf 3490073) (lf 83565970948120)) (node (node (lf 126456052375714) (lf 801722101693562900) (lf 126456052375714) (lf 126456052375714)) (lf 16980353237) (lf 3441021) (lf 1144013269854748700)) (node (node (lf 34638307680295) (lf 1044926379994890278) (lf 34638307680295) (lf 34638307680295)) (lf 15638233288) (lf 10939662376) (lf 1134993975838441502))) (node (node (node (lf 109961364447364) (lf 112158240014412) (lf 109961364447364) (lf 109961364447364)) (lf 13893214411) (lf 17114816755) (lf 102258474024976)) (node (node (lf 12282159239) (lf 8707610877302113878028) (lf 12282159239) (lf 12282159239)) (lf 1777863) (lf 3227955) (lf 6862999526919656341528)) (node (node (lf 1941675) (lf 747687702123823140) (lf 1941675) (lf 1941675)) (lf 1925351) (lf 107214597963792) (lf 109958679560220)) (node (node (lf 33539064487979) (lf 1071950177185005610) (lf 33539064487979) (lf 33539064487979)) (lf 16980484301) (lf 837769597188259894) (lf 1144014369366392872))))) (node (node (node (node (node (lf 90117) (lf 1135019264605519912) (lf 90117) (lf 90117)) (node (lf 137451504287898) (lf 97860696113202) (lf 137451504287898) (lf 137451504287898)) (lf 140203773485263) (lf 107214598438966)) (node (node (lf 9597722763) (lf 139646433427568) (lf 9597722763) (lf 9597722763)) (lf 59928551661581) (lf 114852675792889672658288700) (lf 139646432772112)) (node (node (lf 14563877001) (lf 76969975185420) (lf 14563877001) (lf 14563877001)) (lf 1827015) (lf 3391803) (lf 837753101628162072)) (node (node (lf 34637770743847) (lf 6567806592340562624548) (lf 34637770743847) (lf 34637770743847)) (lf 1925315) (lf 138549404860432) (lf 116556286296092))) (node (node (node (lf 1597579) (lf 954875276826345518) (lf 1597579) (lf 1597579)) (node (lf 69823216672799) (lf 129749620342844) (lf 69823216672799) (lf 69823216672799)) (lf 13577380161132323209296) (lf 138551552344184)) (node (node (lf 81604190059559036492267526) (lf 122606687076390) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8191291231262545068174) (lf 140204511707358) (lf 100063074762768)) (node (node (lf 122056462221454) (lf 6567806580245934718990) (lf 122056462221454) (lf 122056462221454)) (lf 14564270233) (lf 3408225) (lf 98959536488476)) (node (node (lf 102816485367955) (lf 90168543903780) (lf 102816485367955) (lf 102816485367955)) (lf 16443613413) (lf 107214866432028) (lf 1134993975837786142))) (node (node (node (lf 13221568645) (lf 819754096281436212) (lf 13221568645) (lf 13221568645)) (node (lf 13893181639) (lf 129750962896956) (lf 13893181639) (lf 13893181639)) (lf 1135041811574325428) (lf 86863432089616)) (node (node (lf 1204243) (lf 639585917903945736) (lf 1204243) (lf 1204243)) (lf 44535388905489) (lf 3211529) (lf 116556286296080)) (node (node (lf 1400995) (lf 8707601874500905631764) (lf 1400995) (lf 1400995)) (lf 9224371956932425629850) (lf 3482023) (lf 7516569628)) (node (node (lf 64325524299797) (lf 8707664934791293583398) (lf 64325524299797) (lf 64325524299797)) (lf 66527500754985) (lf 107212987826206) (lf 9297978755151535980574))) (node (node (node (lf 11208417415) (lf 900822187572265018) (lf 11208417415) (lf 11208417415)) (lf 128106595131529) (lf 13872528070710125199448) (lf 819741997224149008)) (node (node (lf 954862087250813060) (lf 7231790286609372577804) (lf 954862087250813060) (lf 954862087250813060)) (lf 1744981) (lf 3326245) (lf 83570400133144)) (node (node (lf 57727112241161) (lf 936830091722719252) (lf 57727112241161) (lf 57727112241161)) (lf 1585337443753328720) (lf 3473791) (lf 100063074762780)) (node (node (lf 11437512784544503480342) (lf 1098969577134391334) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040960235) (lf 13087146030) (lf 102258474074152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433361960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 68723570860061) (lf 97865125298226) (lf 68723570860061) (lf 68723570860061)) (lf 139654017663182) (lf 102265521045562)) (node (node (lf 42333143965709) (lf 1004417075240370184) (lf 42333143965709) (lf 42333143965709)) (lf 130305886822541) (lf 139105000128748) (lf 7516569616)) (node (node (lf 10671579283) (lf 1062926485121630220) (lf 10671579283) (lf 10671579283)) (lf 1630359) (lf 3326269) (lf 1134990677303558168)) (node (node (lf 61027123585067) (lf 801730897786585124) (lf 61027123585067) (lf 61027123585067)) (lf 1876069) (lf 107212584583192) (lf 138546787516444))) (node (node (node (lf 872488965) (lf 1144026463994478638) (lf 872488965) (lf 872488965)) (node (lf 1630403) (lf 936856480001851452) (lf 1630403) (lf 1630403)) (lf 2007157) (lf 83565568262160)) (node (node (lf 86871016292486) (lf 129756532932668) (lf 86871016292486) (lf 86871016292486)) (lf 44535523156041) (lf 8658083965) (lf 102262098051088)) (node (node (lf 253981) (lf 8707664921597154050062) (lf 253981) (lf 253981)) (lf 1827037) (lf 3228003) (lf 112155286634524)) (node (node (lf 8929043885775664726162) (lf 90168543920164) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15369543845) (lf 13087146012) (lf 927828389891784734))) (node (node (node (lf 11074183301) (lf 98964100481076) (lf 11074183301) (lf 11074183301)) (node (lf 1646665) (lf 134149009473598) (lf 1646665) (lf 1646665)) (lf 8523800631) (lf 100059182235664)) (node (node (lf 1220629) (lf 765686707470549000) (lf 1220629) (lf 1220629)) (lf 7583965257) (lf 3178765) (lf 138546787516432)) (node (node (lf 10773348927598900822020) (lf 7231871355800711905300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1024093) (lf 3424633) (lf 819754091852234780)) (node (node (lf 12148170901) (lf 882796790993616934) (lf 12148170901) (lf 12148170901)) (lf 66527500509225) (lf 10939121704) (lf 9297996769550045495326))) (node (node (node (lf 79791760605864921497911300) (lf 1144016568390123578) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560262142083443769540) (lf 8523833459) (lf 86868935032848)) (node (node (lf 10268893331) (lf 6125057699778824273932) (lf 10268893331) (lf 10268893331)) (lf 8117540287063797563540) (lf 3162411) (lf 711652306692849688)) (node (node (lf 10994736874783047434250) (lf 81372450881556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 942187) (lf 4496523280) (lf 918836583665713180)) (node (node (lf 1499317) (lf 8560090984400371990570) (lf 1499317) (lf 1499317)) (lf 68727060930637) (lf 878304193998700596) (lf 837768490630152232)))) (node (node (node (node (lf 1335429) (lf 918833285130780718) (lf 1335429) (lf 1335429)) (node (lf 1423205656064114716) (lf 97865125314610) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 62129856946257) (lf 112163273179212)) (node (node (lf 9887797112474236461066) (lf 1071979316256817164) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 8707854107422429315212) (lf 2089087) (lf 837768490630152208)) (node (node (lf 1946329101) (lf 1044912086343729164) (lf 1946329101) (lf 1946329101)) (lf 8120901717) (lf 3342661) (lf 819741997224149020)) (node (node (lf 61026049777679) (lf 9002812838871671652388) (lf 61026049777679) (lf 61026049777679)) (lf 7047258149) (lf 107212585238552) (lf 1144052852273938460))) (node (node (node (lf 2483134469) (lf 116556286296110) (lf 2483134469) (lf 2483134469)) (node (lf 97926681115943859833552900) (lf 1044949469739221052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727329169461) (lf 837753097467133968)) (node (node (lf 9346855575561) (lf 14161018940) (lf 9346855575561) (lf 9346855575561)) (lf 5436465225) (lf 70926889590897) (lf 927851479636181008)) (node (node (lf 237585) (lf 1062927584633257998) (lf 237585) (lf 237585)) (lf 1810587) (lf 3244397) (lf 138546786926620)) (node (node (lf 33538661834789) (lf 765703200144965670) (lf 33538661834789) (lf 33538661834789)) (lf 7449927719) (lf 138551552344092) (lf 1144001175226794014))) (node (node (node (lf 1006706695) (lf 1144013269855305780) (lf 1006706695) (lf 1006706695)) (lf 57729796874249) (lf 16577781943) (lf 116553869918224)) (node (node (lf 117108257235091) (lf 936823494652952584) (lf 117108257235091) (lf 117108257235091)) (lf 114912858317001) (lf 3326221) (lf 1144052852273938448)) (node (node (lf 30239724216359) (lf 6567806583544469602324) (lf 30239724216359) (lf 30239724216359)) (lf 8389369933) (lf 3219847) (lf 98963563118620)) (node (node (lf 16443154581) (lf 1071947978161750054) (lf 16443154581) (lf 16443154581)) (lf 128108541542600) (lf 107214597963816) (lf 86869472575518))) (node (node (node (lf 109960357789828) (lf 918844282663174216) (lf 109960357789828) (lf 109960357789828)) (lf 8560262142083443769480) (lf 16980599027) (lf 3087335440)) (node (node (lf 10671546515) (lf 747674507984289804) (lf 10671546515) (lf 10671546515)) (lf 974919) (lf 3309867) (lf 9297870665461944008728)) (node (node (lf 1053944578863022218) (lf 936830094944108564) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1990885) (lf 98966985670672) (lf 1135009369000722460)) (node (node (lf 1531963) (lf 93462649602090) (lf 1531963) (lf 1531963)) (lf 16980484331) (lf 98966986162228) (lf 98964099989544)))) (node (node (node (node (lf 1335431) (lf 1144013269854748718) (lf 1335431) (lf 1335431)) (node (lf 69823216705583) (lf 1098976174204158002) (lf 69823216705583) (lf 69823216705583)) (lf 70926084186217) (lf 1144027568137027662)) (node (node (lf 1171471) (lf 1062972117136277518) (lf 1171471) (lf 1171471)) (lf 12322920481182758551566) (lf 14093889002893308969022) (lf 98964099989520)) (node (node (lf 1302559) (lf 738668408241160206) (lf 1302559) (lf 1302559)) (lf 8120901705) (lf 3424597) (lf 86869471903772)) (node (node (lf 92484965266054652776169490) (lf 1044925280483246116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15906709733) (lf 107214463729692) (lf 837756396002148382))) (node (node (node (lf 4630814725) (lf 138546787581998) (lf 4630814725) (lf 4630814725)) (node (lf 8412634141899923931268) (lf 1062977062656868412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104664330421) (lf 83570400100368)) (node (node (lf 1140957193) (lf 14161018942) (lf 1140957193) (lf 1140957193)) (lf 5436465169) (lf 3162371) (lf 112157702848528)) (node (node (lf 352291) (lf 6567779561946705330196) (lf 352291) (lf 352291)) (lf 1728667) (lf 3211631) (lf 102258474074140)) (node (node (lf 64324987412517) (lf 801731997163995174) (lf 64324987412517) (lf 64324987412517)) (lf 16577847527) (lf 878301993499017246) (lf 9297969747952281223198))) (node (node (node (lf 10134560903) (lf 954863184614424630) (lf 10134560903) (lf 10134560903)) (lf 128106595147913) (lf 13872528070710259515496) (lf 139646432673808)) (node (node (lf 954846693886673028) (lf 74775381114888) (lf 954846693886673028) (lf 954846693886673028)) (lf 696403) (lf 3178789) (lf 810731499300290584)) (node (node (lf 126455045701766) (lf 8560090972305744085012) (lf 126455045701766) (lf 126455045701766)) (lf 16980353229) (lf 3359103) (lf 837769590141796380)) (node (node (lf 11437260579116744491030) (lf 91268055547942) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1925227) (lf 10939727912) (lf 1144001175227400222))) (node (node (node (lf 1138699) (lf 1144026463994773580) (lf 1138699) (lf 1138699)) (lf 1679437) (lf 17114816747) (lf 109955994943504)) (node (node (lf 1253401) (lf 747674512547692556) (lf 1253401) (lf 1253401)) (lf 2023641) (lf 3506485) (lf 9297969744653746339864)) (node (node (lf 1351821) (lf 747687702258040868) (lf 1351821) (lf 1351821)) (lf 1990887) (lf 102265520603152) (lf 109959216431132)) (node (node (lf 34638576115755) (lf 1098971775351881770) (lf 34638576115755) (lf 34638576115755)) (lf 69826572574799) (lf 878304194132918326) (lf 954865381221548072))))) (node (node (node (node (node (lf 155653) (lf 116556286296104) (lf 155653) (lf 155653)) (node (lf 137451504222362) (lf 1044932977064640562) (lf 137451504222362) (lf 137451504222362)) (lf 140203773452495) (lf 100066497855542)) (node (node (lf 13624254603) (lf 1144052852273938544) (lf 13624254603) (lf 13624254603)) (lf 130306155323589) (lf 114852675792889672121417788) (lf 100059182383120)) (node (node (lf 972861642219094152) (lf 882782497342455820) (lf 972861642219094152) (lf 972861642219094152)) (lf 2023647) (lf 3178813) (lf 918817894384107544)) (node (node (lf 25841409253391) (lf 765702100633337892) (lf 25841409253391) (lf 25841409253391)) (lf 1990851) (lf 138551552344080) (lf 1135023662652096540))) (node (node (node (lf 1335443) (lf 112157702848558) (lf 1335443) (lf 1335443)) (node (lf 69823216607263) (lf 130849266188348) (lf 69823216607263) (lf 69823216607263)) (lf 16443662515) (lf 139651063988344)) (node (node (lf 81605370723237347941498886) (lf 122606955511850) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8781650092566125297806) (lf 140204243271902) (lf 100063611633680)) (node (node (lf 999886538786652302) (lf 765690006005432334) (lf 999886538786652302) (lf 999886538786652302)) (lf 761931) (lf 3440993) (lf 100059182333980)) (node (node (lf 133603213615283) (lf 882795691482005540) (lf 133603213615283) (lf 133603213615283)) (lf 15906676933) (lf 109964249595932) (lf 1144001175226744862))) (node (node (node (lf 10000375941) (lf 9297978767246163886132) (lf 10000375941) (lf 10000375941)) (node (lf 15503794375) (lf 130850474541116) (lf 15503794375) (lf 15503794375)) (lf 2023543) (lf 2684583952)) (node (node (lf 3422724115) (lf 738665109706276872) (lf 3422724115) (lf 3422724115)) (lf 7583965261) (lf 3227913) (lf 1135023662652096528)) (node (node (lf 1466531) (lf 9002749779680795328532) (lf 1466531) (lf 1466531)) (lf 1810525) (lf 3252619) (lf 8053440540)) (node (node (lf 64324987297813) (lf 9002812839971183280166) (lf 64324987297813) (lf 64324987297813)) (lf 66528037642313) (lf 107212987891742) (lf 9371765731446508404766))) (node (node (node (lf 13356032135) (lf 927843785336537146) (lf 13356032135) (lf 13356032135)) (lf 128107668971721) (lf 2056315) (lf 837756396002066448)) (node (node (lf 1237015) (lf 8559955859918876213260) (lf 1237015) (lf 1237015)) (lf 102762974726248130400632900) (lf 3162407) (lf 83570937004056)) (node (node (lf 57727112224777) (lf 1044916484390223892) (lf 57727112224777) (lf 57727112224777)) (lf 843877) (lf 3506559) (lf 100063611633692)) (node (node (lf 12282388647) (lf 801734196187250730) (lf 12282388647) (lf 12282388647)) (lf 16846282987) (lf 819754099167117364) (lf 7516569640)))) (node (node (node (node (lf 1106053) (lf 138546787581992) (lf 1106053) (lf 1106053)) (node (lf 68723570810909) (lf 936846584397152306) (lf 68723570810909) (lf 68723570810909)) (lf 139654017630414) (lf 102265521111098)) (node (node (lf 9887580933094851559428) (lf 1062972116733624328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 8707854109071898132676) (lf 139105000128732) (lf 8053440528)) (node (node (lf 10671579275) (lf 1071933684510588940) (lf 10671579275) (lf 10671579275)) (lf 2023575) (lf 3350935) (lf 86864103194652)) (node (node (lf 61026049810447) (lf 7674647265562168016932) (lf 61026049810447) (lf 61026049810447)) (lf 7315726437) (lf 878304192119652376) (lf 139646433361948))) (node (node (node (lf 2483101701) (lf 113257214492718) (lf 2483101701) (lf 2483101701)) (node (lf 1663171) (lf 1044942872669356092) (lf 1663171) (lf 1663171)) (lf 68727597867093) (lf 83565970915344)) (node (node (lf 113259295359110) (lf 129757338239036) (lf 113259295359110) (lf 113259295359110)) (lf 5436465229) (lf 70927023808625) (lf 102262634922000)) (node (node (lf 253977) (lf 801718807587864590) (lf 253977) (lf 253977)) (lf 1810643) (lf 3228009) (lf 116553870016540)) (node (node (lf 8929061900174174208146) (lf 8560226089090658467876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 9003074085041038983332) (lf 13087211548) (lf 86868935163934))) (node (node (node (lf 13221666949) (lf 1135006070466281524) (lf 13221666949) (lf 13221666949)) (node (lf 57729796874309) (lf 8560226106682844512324) (lf 57729796874309) (lf 57729796874309)) (lf 17114783987) (lf 102258473926672)) (node (node (lf 46732801122323) (lf 8560090965708674318344) (lf 46732801122323) (lf 46732801122323)) (lf 5436416017) (lf 3195149) (lf 139646433361936)) (node (node (lf 15369412773) (lf 8560036929110215540756) (lf 15369412773) (lf 15369412773)) (lf 761885) (lf 3449251) (lf 837768490630152220)) (node (node (lf 16443154611) (lf 936839987327369254) (lf 16443154611) (lf 16443154611)) (lf 108807456308923179341512744) (lf 98966985670696) (lf 900806794409476126))) (node (node (node (lf 110511187370119) (lf 1135009369001230394) (lf 110511187370119) (lf 110511187370119)) (lf 7969930299079227113608) (lf 8523833451) (lf 86869471903760)) (node (node (lf 10671562903) (lf 6567779557548658819084) (lf 10671562903) (lf 10671562903)) (lf 9003002018649834406036) (lf 3195179) (lf 6641539518842936737816)) (node (node (lf 10994736881380117200906) (lf 1044916484390240276) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 106994141370981130044981282) (lf 13086457872) (lf 954865381221548060)) (node (node (lf 1499289) (lf 8707664936990316838954) (lf 1499289) (lf 1499289)) (lf 13429788193594314408036) (lf 918833290969448500) (lf 918833285130780712)))) (node (node (node (node (lf 1597573) (lf 98963563118638) (lf 1597573) (lf 1597573)) (node (lf 1423205656064065564) (lf 8560226096787239862322) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 70926084202601) (lf 954876383787122766)) (node (node (lf 9887797112474035109892) (lf 1004396184921784334) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 8707854109071898083468) (lf 70927023726655) (lf 927840484519739408)) (node (node (lf 4093878293) (lf 1044912087954685964) (lf 4093878293) (lf 4093878293)) (lf 729161) (lf 3424585) (lf 837756396002066460)) (node (node (lf 61027123585039) (lf 801730902215770148) (lf 61027123585039) (lf 61027123585039)) (lf 7315693637) (lf 107212987154460) (lf 86864505929758))) (node (node (node (lf 4630618117) (lf 8053981230) (lf 4630618117) (lf 4630618117)) (node (lf 117111747322053) (lf 1062963868517138492) (lf 117111747322053) (lf 117111747322053)) (lf 139104664576213) (lf 918817891967762448)) (node (node (lf 1140973581) (lf 14966325308) (lf 1140973581) (lf 1140973581)) (lf 62127843434569) (lf 8658067577) (lf 109958679560208)) (node (node (lf 204817) (lf 78073915998222) (lf 204817) (lf 204817)) (lf 2056415) (lf 3309933) (lf 139646432772124)) (node (node (lf 33538661834773) (lf 765703200279183398) (lf 33538661834773) (lf 33538661834773)) (lf 16040927463) (lf 139651063988252) (lf 6715425577628246376478))) (node (node (node (lf 2617319431) (lf 837769593765707830) (lf 2617319431) (lf 2617319431)) (lf 99135754527527676485877828) (lf 1144050111280365750) (lf 7516422160)) (node (node (lf 117108257235077) (lf 1044909887320457224) (lf 117108257235077) (lf 117108257235077)) (lf 14027440332) (lf 3293455) (lf 711652306021744664)) (node (node (lf 88859811084653856798556166) (lf 765693304674533396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8389369885) (lf 3391869) (lf 98964099989532)) (node (node (lf 134702322458773) (lf 91268055531558) (lf 134702322458773) (lf 134702322458773)) (lf 128108541542600) (lf 102265520603176) (lf 1134993975838375966))) (node (node (node (lf 900803497552822404) (lf 927851481917931592) (lf 900803497552822404) (lf 900803497552822404)) (lf 8560262142083443753096) (lf 16980599019) (lf 98959536488464)) (node (node (lf 10671546503) (lf 7674593209172499939340) (lf 10671546503) (lf 10671546503)) (lf 974871) (lf 3326251) (lf 83570400231448)) (node (node (lf 1400997) (lf 6272640672762163413028) (lf 1400997) (lf 1400997)) (lf 1876163) (lf 107214463729680) (lf 1144016568389681180)) (node (node (lf 34638710399027) (lf 1044928579018129450) (lf 34638710399027) (lf 34638710399027)) (lf 139104127590605) (lf 107214464221236) (lf 1135006070465789992)))) (node (node (node (node (lf 1597575) (lf 927841584031383598) (lf 1597575) (lf 1597575)) (node (lf 69823216705567) (lf 107756703432764) (lf 69823216705567) (lf 69823216705567)) (lf 62129722695761) (lf 116561319690324)) (node (node (lf 25840603766799) (lf 1071979316391034894) (lf 25840603766799) (lf 25840603766799)) (lf 131405666967695) (lf 14093884496544902529086) (lf 1135006070465789968)) (node (node (lf 4228112399) (lf 738668408375377934) (lf 4228112399) (lf 4228112399)) (lf 8120901657) (lf 3359067) (lf 1134993975837704220)) (node (node (lf 92487031319406406334308386) (lf 1062939679261163556) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 16443580645) (lf 100066497314844) (lf 900806791724859422))) (node (node (node (lf 9463472261) (lf 139646433427502) (lf 9463472261) (lf 9463472261)) (node (lf 8412670170696942895236) (lf 1071984262045827132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135041812513980596) (lf 83570936971280)) (node (node (lf 44531361882121) (lf 14966325310) (lf 44531361882121) (lf 44531361882121)) (lf 62127843434513) (lf 3227907) (lf 113257214492688)) (node (node (lf 417827) (lf 738671706776043540) (lf 417827) (lf 417827)) (lf 2056395) (lf 3285391) (lf 112155286683676)) (node (node (lf 64324987412501) (lf 801731997298212902) (lf 64324987412501) (lf 64324987412501)) (lf 16040911015) (lf 878304192522305566) (lf 9371756724247253647390))) (node (node (node (lf 11208302727) (lf 100063612108854) (lf 11208302727) (lf 11208302727)) (lf 128107132035269) (lf 13872528070710259515480) (lf 86864103194640)) (node (node (lf 954862087250813074) (lf 639588116927201292) (lf 954862087250813074) (lf 954862087250813074)) (lf 1745107) (lf 3227941) (lf 819738698689249304)) (node (node (lf 1035927981061849222) (lf 8707664924895688933396) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1827023) (lf 3383707) (lf 900819985864507420)) (node (node (lf 11437512784544503578662) (lf 8560172046994641551398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7449976939) (lf 98966985670702) (lf 9372080983420424912926))) (node (node (node (lf 1006739467) (lf 116556286525524) (lf 1006739467) (lf 1006739467)) (lf 59928820162629) (lf 17114816699) (lf 7516520464)) (node (node (lf 10330573011789929414664) (lf 765688906493804556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1777815) (lf 3359031) (lf 6863008534118911098904)) (node (node (lf 1941669) (lf 7231871364596804927524) (lf 1941669) (lf 1941669)) (lf 1892547) (lf 107214866432016) (lf 927853678659469340)) (node (node (lf 94905178124558541550665754) (lf 93467078787114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69826572574767) (lf 918834390481076278) (lf 1135009369000722472))))) (node (node (node (node (node (lf 90119) (lf 8053981224) (lf 90119) (lf 90119)) (node (lf 33539064504349) (lf 1062947375842558002) (lf 33539064504349) (lf 33539064504349)) (lf 139654017663206) (lf 107214598504502)) (node (node (lf 11476787339) (lf 1144052852273938552) (lf 11476787339) (lf 11476787339)) (lf 114912724033677) (lf 139104664527069) (lf 102258474074128)) (node (node (lf 1269787) (lf 936825693676208140) (lf 1269787) (lf 1269787)) (lf 1826967) (lf 3244349) (lf 954846691940007960)) (node (node (lf 61026049810471) (lf 765702100767555620) (lf 61026049810471) (lf 61026049810471)) (lf 1597603) (lf 139648916504592) (lf 1144030862041055260))) (node (node (node (lf 1597587) (lf 112158239719470) (lf 1597587) (lf 1597587)) (node (lf 565315) (lf 134148203724860) (lf 565315) (lf 565315)) (lf 16577880243) (lf 83564762955792)) (node (node (lf 113810124955787) (lf 1071979318270083114) (lf 113810124955787) (lf 113810124955787)) (lf 8781650092016033906830) (lf 1148555360443678942) (lf 1135007169977434128)) (node (node (lf 2080612377) (lf 801718803158679566) (lf 2080612377) (lf 2080612377)) (lf 1007709) (lf 3490145) (lf 102258474024988)) (node (node (lf 6863008549520194945170) (lf 936838887815757860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16443547845) (lf 113262784528412) (lf 810734797835321374))) (node (node (node (lf 11074117765) (lf 918833288083767348) (lf 11074117765) (lf 11074117765)) (node (lf 15503843527) (lf 134149009473596) (lf 15503843527) (lf 15503843527)) (lf 8523817079) (lf 3087237136)) (node (node (lf 12013707411) (lf 6567788562548890320904) (lf 12013707411) (lf 12013707411)) (lf 5436448785) (lf 3293449) (lf 1144030862041055248)) (node (node (lf 10773348927599102173218) (lf 738671711339446292) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 761941) (lf 3375481) (lf 138546786975772)) (node (node (lf 11363716799950764785684) (lf 801732001727397926) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 66528037642281) (lf 1135014319085289502) (lf 7822257243650597011486))) (node (node (node (lf 1122313) (lf 102262635364410) (lf 1122313) (lf 1122313)) (lf 119311039013001) (lf 8523849851) (lf 900806791724777488)) (node (node (lf 3691192343) (lf 8707529812508821061644) (lf 3691192343) (lf 3691192343)) (lf 102762974726248130400632852) (lf 3211559) (lf 1134990677302804504)) (node (node (lf 10994520702000933650442) (lf 1062930883168141332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 876645) (lf 89620398407696) (lf 1135007169977434140)) (node (node (lf 12282290327) (lf 801734196321468458) (lf 12282290327) (lf 12282290327)) (lf 16040943819) (lf 878301994975412276) (lf 139646432821288)))) (node (node (node (node (lf 1138821) (lf 139646433427496) (lf 1138821) (lf 1138821)) (node (lf 1423171021246464028) (lf 1044932977064656946) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 62129856946281) (lf 107214866939962)) (node (node (lf 81000833945388945089052676) (lf 116007872479244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 8707800064226900869260) (lf 139105000063196) (lf 139646432821264)) (node (node (lf 12550660251) (lf 76974404370444) (lf 12550660251) (lf 12550660251)) (lf 9076798002143725928598) (lf 3227973) (lf 86864505847836)) (node (node (lf 34637770711055) (lf 8560090981101837107236) (lf 34637770711055) (lf 34637770711055)) (lf 7852597349) (lf 927848735823216664) (lf 138546787581980))) (node (node (node (lf 4630585349) (lf 1144027563506122798) (lf 4630585349) (lf 4630585349)) (node (lf 1613893) (lf 1062957271447273532) (lf 1613893) (lf 1613893)) (lf 68727597867061) (lf 810731499300257808)) (node (node (lf 113260302033034) (lf 130856044576828) (lf 113260302033034) (lf 113260302033034)) (lf 62127843434573) (lf 8658083961) (lf 1135009369000722448)) (node (node (lf 253969) (lf 78069486813198) (lf 253969) (lf 253969)) (lf 1810635) (lf 3342697) (lf 7516520476)) (node (node (lf 8929061901273685835922) (lf 1098968477622763556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7449944167) (lf 138546786885660) (lf 86869472034846))) (node (node (node (lf 13221798021) (lf 1144013269855240244) (lf 13221798021) (lf 13221798021)) (lf 44535120437257) (lf 17114783975) (lf 112155286536208)) (node (node (lf 46732801155093) (lf 74770951929864) (lf 46732801155093) (lf 46732801155093)) (lf 62127843385361) (lf 3244301) (lf 138546787581968)) (node (node (lf 1026919682161262724) (lf 8707610881700160389140) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8389369941) (lf 3506553) (lf 918833285130780700)) (node (node (lf 12148056213) (lf 1044926379994873894) (lf 12148056213) (lf 12148056213)) (lf 128108541542600) (lf 107214463729704) (lf 900806794946347038))) (node (node (node (lf 110511187370117) (lf 1144016568390189114) (lf 110511187370117) (lf 110511187370117)) (lf 8560226109437932765320) (lf 8523833403) (lf 1134993975837704208)) (node (node (lf 10268893319) (lf 738667308729532428) (lf 10268893319) (lf 10268893319)) (lf 9002984002601856041108) (lf 3244331) (lf 6862900447727854010392)) (node (node (lf 12550758539) (lf 81372450897940) (lf 12550758539) (lf 12550758539)) (lf 1892581) (lf 107212987154448) (lf 102262098051100)) (node (node (lf 1482905) (lf 9002812842170206535722) (lf 1482905) (lf 1482905)) (lf 13429734148749317144652) (lf 927848737702264884) (lf 954862082686615592)))) (node (node (node (node (lf 1138823) (lf 98964099989550) (lf 1138823) (lf 1138823)) (node (lf 34638576148527) (lf 8707908135768241799218) (lf 34638576148527) (lf 34638576148527)) (lf 62129856913489) (lf 113262784872526)) (node (node (lf 9887797112474236461060) (lf 122605076447246) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 61028331806735) (lf 14093889002893577470062) (lf 954862082686615568)) (node (node (lf 4093878285) (lf 6125057700878335901710) (lf 4093878285) (lf 4093878285)) (lf 991321) (lf 3457359) (lf 954849988058529820)) (node (node (lf 1466419) (lf 90164114718756) (lf 1466419) (lf 1466419)) (lf 7315693605) (lf 13086556188) (lf 810734797835272222))) (node (node (node (lf 2483200005) (lf 138546787516462) (lf 2483200005) (lf 2483200005)) (node (lf 125908377215173) (lf 1071971067906097212) (lf 125908377215173) (lf 125908377215173)) (lf 139104664461525) (lf 927825091356721168)) (node (node (lf 44531361898509) (lf 129757338239038) (lf 44531361898509) (lf 44531361898509)) (lf 44535523123217) (lf 8658067569) (lf 109959216431120)) (node (node (lf 303139) (lf 1071934784022233102) (lf 303139) (lf 303139)) (lf 1826971) (lf 3342701) (lf 98959536537628)) (node (node (lf 64325524299827) (lf 7231889380094826070054) (lf 64325524299827) (lf 64325524299827)) (lf 15638257863) (lf 107212987236382) (lf 6862999530218191224862))) (node (node (node (lf 2617368583) (lf 7822338321638029361206) (lf 2617368583) (lf 2617368583)) (lf 128107132035271) (lf 70926621122665) (lf 8053293072)) (node (node (lf 117110136316053) (lf 1062924286098374664) (lf 117110136316053) (lf 117110136316053)) (lf 14027440328) (lf 3326223) (lf 83565568294936)) (node (node (lf 100066766635142) (lf 801722101559345172) (lf 100066766635142) (lf 100066766635142)) (lf 14832804045) (lf 3416479) (lf 1135006070465789980)) (node (node (lf 1098977826827436180) (lf 936839987327385638) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15638249672) (lf 113262784528424) (lf 1144001175227334686))) (node (node (node (lf 109961364447366) (lf 927853680941187148) (lf 109961364447366) (lf 109961364447366)) (lf 5302231115) (lf 16980598971) (lf 100059182333968)) (node (node (lf 12282224791) (lf 8560036924712169029644) (lf 12282224791) (lf 12282224791)) (lf 1827033) (lf 3162419) (lf 1134990677302902808)) (node (node (lf 1400973) (lf 6567788577942053109796) (lf 1400973) (lf 1400973)) (lf 1876131) (lf 100066497314832) (lf 918844280247222300)) (node (node (lf 34638710399019) (lf 1062942977796046890) (lf 34638710399019) (lf 34638710399019)) (lf 16980484325) (lf 98966986227764) (lf 837769590141796392)))) (node (node (node (node (lf 1204363) (lf 927843783054671918) (lf 1204363) (lf 1204363)) (node (lf 34638307647519) (lf 114354578505788) (lf 34638307647519) (lf 34638307647519)) (lf 70926084186193) (lf 138551552344176)) (node (node (lf 43432789811215) (lf 122605077004302) (lf 43432789811215) (lf 43432789811215)) (lf 131405532717199) (lf 1148555360443678942) (lf 837769590141796368)) (node (node (lf 122056462254230) (lf 747675607495917582) (lf 122056462254230) (lf 122056462254230)) (lf 14564368585) (lf 3318163) (lf 1144001175226662940)) (node (node (lf 92487031319405306755432466) (lf 1071946878650122276) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 15638241477) (lf 107214597963804) (lf 86868935114782))) (node (node (node (lf 10000343173) (lf 1144052852273938478) (lf 10000343173) (lf 10000343173)) (node (lf 8412670172895966150788) (lf 127551939608636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1135041812513849524) (lf 1134990677302771728)) (node (node (lf 5435957261) (lf 630578718649188360) (lf 5435957261) (lf 5435957261)) (lf 5436448841) (lf 3252619) (lf 1135020364117164048)) (node (node (lf 1351843) (lf 7674584206371291693076) (lf 1351843) (lf 1351843)) (lf 1663131) (lf 3342703) (lf 113254932529180)) (node (node (lf 33538661720085) (lf 7674647266661679644710) (lf 33538661720085) (lf 33538661720085)) (lf 16577781927) (lf 918841536971112478) (lf 6863008537417445982238))) (node (node (node (lf 11208351879) (lf 9372080996614564446262) (lf 11208351879) (lf 11208351879)) (lf 114912455598217) (lf 13872496543863466164312) (lf 86864505847824)) (node (node (lf 7822230218758660702340) (lf 6051198665889813790732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1728707) (lf 3260709) (lf 837753097467166744)) (node (node (lf 22542605918217) (lf 9002812830075578630164) (lf 22542605918217) (lf 22542605918217)) (lf 2089183) (lf 3408255) (lf 918834384642424860)) (node (node (lf 11437512784544503578646) (lf 8707908129171172032550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7315742763) (lf 102265520603182) (lf 98959536537640))) (node (node (node (lf 2885787659) (lf 1135023662652325972) (lf 2885787659) (lf 2885787659)) (lf 44535388872717) (lf 2072701) (lf 8053391376)) (node (node (lf 10268893321) (lf 765688906628022284) (lf 10268893321) (lf 10268893321)) (lf 2023635) (lf 3408183) (lf 819738703118647320)) (node (node (lf 1941645) (lf 8560036937906308562980) (lf 1941645) (lf 1941645)) (lf 1892515) (lf 13087146000) (lf 112157702848540)) (node (node (lf 102816283967642) (lf 1044928579018145834) (lf 102816283967642) (lf 102816283967642)) (lf 69826438094895) (lf 927848737836482614) (lf 954875276826345512))))))
set_option maxRecDepth 524288 in
private def p15716 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b4e1fd84969503010c01e828e94f7043c0924a7388de111c257849894db090c151479d868e10c43ce4a6181e600a2221c44708ce126221fc44306e610fa3cec36314c20b9a2f3c451094115761aa84690416120a2a8c471093d15361fe82210935152e01f804305d515161a58ad2884712b4211420f8276083a17cc36105f110d621a85e68a83112c2a0453f828a2a020a4c399029114de0a185368a730e34536452f827229ea15ac1630f39067609b82b4827b04f40ce419f827a067a0cdc13d0335055609c815482d704ec0b541678276059a0b6c13b02d905a609d81688463089c1184233844e08ca0a3c137028d052e09b814a85cf0b6c17342e585b60b92005c545001513162a284c48a3f15342a543298aba0ca2286c50d0a7d1476286852e8a27143428944d58a3e1352263c51f098d12ee2a884ba897b154429c43298a3a0ca2005c4bd001529761ef813b09022974539853085d30c7c1ab82e8951b03b408f4a538892294a35ec3611519139e09d84e6881b050435e42e1828610320a7c13f029d08f6114823c81930b84064415d828205720adc14102b505660a0815882af05040ab42eb85ba0baa177c2dd05dd08ee114823a85470d741514173828605ca152c35d05490a861ae82a0854f0d74153449f86be127a251c35f094506b60a281ac835f05140d741ab828a06aa0d3c145034d06a60a281a894a30514528412386c2048a08fc361023d12861af84a0894b0d7c25244e582821392092c36102490916122830e95bb09e41484adb821e04861b0812095b32afc22e4ac3807a01c2438c37b07a1143e438850e876f0e841e9426f9586117a136c26f04da0e741db83d095a70c5c25a8ad295af112422e4ad5888e12a42338355041a10bc569c555090511ce23a8473071114562a6851495a311842a3855b8aba156c24c44f98a8a13e2549c46f0432112c24c45039526140a100c46f04320802567c44908c12a0e1b08a82959b0f8c55e4a8586be2a12211c4470845150611081e288470ff4211849b15421502174c2dd05d12a2e16e8a8a951f0d845474acb93a20a0447941e382a6078a176c2dd05d9155622e85498a9215522abcac308b915262ab8548959311a4217820909052b1e2288abb86be2aea562c3310666080a54ac36115292a96199832b15492b0e28c854889ff07f427f8ac18aae140a54ec467153913f62ae84fc94c7298c27e4abf9542151a55ec44d089e0e222a1c5630a2f150c28b4abb88e2128255cc31306aa0b6c2168483022a0b9a100c19904010bb606b82ec956f0c6c1e28460862b0c541658362956b0ee41e94a5586c22952559c305061a2952558c1c11329077e0ef85018a9a1402557c47709192ab61af84a10682047a23dc47b08f20e22253c35f08fa129a294c2dd05d90ba611a82e88a4f0b7417440798a52149a03bc077001a01e2555c3b507360f4a554c08b121d06860d08202954f0d84552c0f7023d2a8e2908aa18aba156a54fc10f06c2295410180f301ee06aa54ec44b0446126254dc21714252a661218272952f155c2aa451b8a36120c2a68558838f06640e34a9581ee2952549c5570abd2a4629385290a9d2a3e0768a54951b043408f414980760522545c357046a0baa544c3c1077e0c3a543c3e9080d2a1623e8a8388a21282540ca77084a009c1c44a6782820f0453344d98a52136253cc39d07a121d61de840689bb21d426e455387361f3a29ec3a7087913b61f1818089cf0f840c6808102d513961dc86bc86cb015c0c2813709ca05541b28369028e29e453d44e5826e139427385510aa6136c276814706ce29ea26fc4df0422142629e850894ff04cc36b4a7d8262191253dc081030a05aa53cc29509b529de0a281cd084a06aa288c51f0a2129d635c84da94e70a540b54a7187be0fc2536c40f14d929be03f809494db0f741f64a6b863e0c3a534c39b07a1299e032815c94cb04ac3a6452d8a8a14b2266c5530999298e2ae854694b313bc25f82ae87030e0420344bb8976002a43bc111040521d62a2850690e3151429944f78aa213da248c33d0521122e245833109211f3e1dc83d0847f08a411f47cd876a0f4a35ec05f02b514de0ab8159002e0de40b944c1898214da35cc55109c91ace09f804f0756053a274c3b507a112fe25f84e88a57139c275c55309d9083e08c807f041e059c14a850489a3132c14ac55109d50a3e14a832f051d122604a836d8a6a0b3e28f84d08593133c160c5450a1d0af629982b78a8a137215ac397006e052a158c4bf0a560db2157c13b00ae06140aa40b1874a1222057c0af002e02c2155c2af056e0ad416082ab0d790abe15882b50d6a0abc35942b1857a21cc1588874857b0b2415e887085871a6c36184330d9d0ade16782c3056e21da15ac6b90d760ad4358479d80aa0ec40aa43d987b21e743e783c70f990f661ec87a1078a1e7a1ecc3c907961f4a1ebc3d906de0f5a448c3e90811223e4478891061d0be652c812504eb0434014426f84ea0be41374a618a4614662ab851894bf0d74121827905a60a8a206c3e902e5102e206837908150806084820703f907fe100834103fd29761ef83ec94b70ebc1f0840094b303cc085812494af100c05643f387e60fdc1c44a55821e047a2f3c43b086e179c2f2838894a70c7422e4a51818e06aa527c1370291) (q (ReplayFast.packedGroup 6 0xd6417c819708e2128c55d802107c6121c1fb8b27165210d2010c19705f20084562835b06b20d141998abb089e1134222830d05f611c4251848b085610e4155800d001e0054593840307d2060401e8049159a295c16a826d024a049a155c2f9091610e40cb8021158a11c42518abb055606041f482e100462af2155cabb089e2b3417c848b08720d6c1ac823f0856065c5628345066611342228309061a0bec23884a302ee026401180830806049416a826b024f0aac0f786f10e0e00940938b110b460f2c1ec812b0ef1049e397879f024e1bd2012c4b9160500861ad83590042004c09f8143004a121c22bc0990301009609f8025002610d60eb81ef01b50be60cb8abb089a2b1c21a835906b62b1417c83770882122c0bf84570b3204cc2b94457827e065c4d785f70bfa066425c860c85f30be40cb8435158a2aec2278ac7159a17ac2d1845d0332115c1038b350ec60f1c39244578c0217ac17c8abb089e2b342d1845d0332065c21a8ac5089a2b1c514860508ae289c24385cf1445181642e860708360fcc51146018bd60be455d844f159a168c22e8199032e10d4562844d158e07ec0fa89fd0c022174303841b07e627da300c9fd032e10d45628ac708ae27ec24389f70b9f106c2fb45a38b4607ec0fa89f48b4728840fc89fe88bb065c21a8ac5158e168c2f6843506b60d641a28abb089e113422283c70fde1fb42e78313058a12e41f9836309161494215851f08b917ae0cb8435158a0d641a28abb088a18042f587eb165518060cb8435158a2b1c2ba8b348bd72aec2278acd032e10d45628359068a0ccc2268445061a2b1c08f85eb166221522f5c6010bd609bc0da8a650f6d17ae2158431091617ac1f946018eda04ac3e345f79656066421b457582661ab217cc197086a2b141ac8345065e11c42518abb089e1114184830d158e05e40ba82e111220564566848b002e003c00f8023010e10ac07082f905460aa42ba85a10b4617b41e3845f862e12e4580845e8bdb1a6409987528b47168c34d45a18cea04cc391457990861fa41e388408aeb065c5628359068a15d40cc84370af216841e386a50b4704cc59a45a196821c922bcc579036a06e44cd457992da07d44b2457596562cb43fd8855036a06cc4a044378d461d8a21ac471091e05e40cb81ff158e10d421b85750afa06642bc81330b3d15f62be81330b4515d62ba81330b3510d655d84710946123c1f182fb15f202c4593848d089e2b1c01085a1086a17dc21485990ae60fe42f980990bda022c53485cd0bba0f1c10b89128b4300840cb81ff157611c4251848f07c60bec57c80b1164e2b1c1fc80990bfa06642d081330af517f630285f90aee17f42ce8601040e2aa2588cb11026a04b433247eb8ff60f1c3f54b2b8ede04cc35547fb878e1c9c59587fa90ab28fc4e78a2103b22152566c4dd07a110de55d82fb08e2128c57c848f159a02c61ac84370162149a5a0c1330ced180e25c86028c0312e43004b3f82661a42351c1330d452cf65808460967726ac0ec8980967304ac59bc1330cc92cd63aa877103321d9242ec85d109606644334b3382561d9242ac4b910a92cc62278158965f03441374b2d8d5a04bc3e44b2b862e10c406884b915cd2ca6012802715792c9e009801515792bb61de8aec8e0304c42d146ff89261c0437f4705964e0b1c1688704964f18ec1628634964b04cc36d4b2386920d8a590c349058a0d8a58fc08301312c761b88408885305140a181ff0bd10136293804d0a51109e0d48429084e1282026c04d01b12c6e198833304092a2e18f8a8a91ff23fc08c89f2808b011402482ea963311cc247427581e6048c09080f504e92c5e04180ac962b0f3428e84e286170bf41858270962704b43884b118dde04bc3194b0f825e189a079c10b01e6047a57acaf504612c361ad83f9091d2c2e099863c8a0711f455984a0840308042818a9296130a7416a4b0781a225a2582c11103552be655d8471089a123457c848e94c303d453040e38892038a57fc47109192bee22484470ed12ac617d82fd15591216558848495cb0ccc1988ae509412ac625484ad0d95121636984b30d9909be189826f05cd0fae23483eb09092a8e25a834b0aa9286e15b84ce90bf1124223885e8aab10bc2aa49ef93de115c4f546ff88961bfa071c4ad01c51f5e55f84608937126c551836284af099412b830e8e0f0c4418b83190e0d1c26384812d0fad214e42788530962212a26ec39d15f508560a384dd042926be4d78a1b1562282a50dc1b70376268a4d7c9af1436291a06ec0dd06c5213e25c84af109d1bc63788afe95b310c434e4467885e119c56c849896071174580ca9106c51c0622384490e011bc609a812f0de12bfe31e812d0cd9286e0d98a1a838f08240e3455b957e2a4a2aac5551591077e22581df0ac1038e56c8a9281bb156c290401181c6004406e4afd87fa126a57dc39b09152b0e02e8ac295f30e8c220440588a2101423d4af788fa080a23dc47b09412bd628984e288071014201838895e70e9411d40a7821a029c0924af186f610f2194c243054109de13b832895df0cfc1484aed80be0572575c3ab047d2ba6117842b0a4d2b9e2ab82e681fb039c07e4543809208ea14cc2990a86125a572c30d023d2b8e19e829295a7111c5694ae18032036256fc47d0941) (ReplayFast.packedGroup 6 0x2c40b381f507e6123c2458409068a10ac21c83a70752060400281190406093413682ab05f20344135836704de20021b3c08b007219fa135c90114a22392126c7f10fda19d43f98723011612e448a41199382273c47b897f13be27745288283129a04640df874e84070d14101824d02a610da126c68b02661d0a101c203049a09ac0a9836582661a92135c1330d1909361358153049a208c597881284d712e41268915147e215c08c826e84070f64101875f049b0b1422f420382a600e439e4005891610ac238848f068a0ccc55d844d088a0c2418682fb09462b1c126820314a200141b3836b07920f1c135816106ca0f2c06883d98eca054c3a243cb90b6054c419426b84d604cc36180d1129e106c4a8426b8eca195c3bd874504d60a7408f83d90e350dae238848f06662aec184830d05f6128c563843706d619543a1878902a60f2c3bc826b053a047c38c83d9843e0274490436b86d60f640a983db02661aea1edc08b0d8203444a7828312950f66345808b10490dae1b5816102a6237c068883086d723ac47081bf11e50d9e2bc85ed078e1d54423869b102e022c0a988f9083623ea002c0050fe21fb401c87f2800b09b415582f901a20d940028a4f09c214441b3841d083625cc4b888e905b20a0c125823086cf259c08b88e686cb250c20d894685f31cc401c872a8557201401c87fe84db19f4099872e849b11c4247832f0006128c55d8309158e109c170800f003e021c07082a305b2092c136824d076216841558991131223b44ca893b0232106c39742ab800a293c271851d079a0aac0df8a070836282a155c95d08362582126c9771376252412681bf0fe109b65638211049a05844c8841b132909364e3841b138508462f68437042225dc4dd8215837e2522108c16102a6262447681170e8507d61ad83f5091d067610b815313b1066e0cd816502c2231a0cdc9c102be233203ac03f00e9059e2388abb05f6051c05884dd07160dc409e8003089e0c242518ac707ee123c245835b08720e9c1d4817708122c6c213816703360a7416c8271007a115c00f807b01c206740fa89e7124e283c4de895902c206140df87de83eb2b1c238848f1636109c00181f513d627044ad892903ee063c0df881083eb2b1c238848f1636109c00181f513da248c4f889b112a6106c0c781bf102907d65638427000607dc59582110836270c49581f512b908464e3892d12c207d60b081bf06c906764c189911232262c4ca898f0312106c52e419b88e2123c1ad8333065e2aec184830d0546020c22b800d023e02aa0b6c2a3081105a64f789f0828f04f40018abb089e113423884a308fe2af420183db07c60fa4247848b16360d641ad844107a2073422081d1028e059e5058a0313ca28144c48a071376060c20d81610fc9051e22081d105aa059c0a38a0f13d6286450b89c103ee060c20f8820828f06c40b4819b071a05b429982b7033e06740a381d31291067e4c581f71305051e0b08146833728440fb89ec82d30844282850b052a13040b68a11138627b40c1816882db0e3420e83ec82cf28344c689bf142a27a40c1816103ee1f8a09ecabb024f2b1c5984039862e0b1401240218036007455e400388e2008424781790005001601b803b0066238a001cac71576113422784710042123c17c836714d212340e883f707f210ec25183e3164e08fc0d8847f000600144dc89b5136625d409389b6800b065c0ff848f091a06c423f80050072261c4f9839302c208540e9895502fe23fa01cc1d907b207d44c281610ba2174c1f94005832e07fc4ff85a30869000e0cb81ff158e2aec226844f08e2008424782f906ce29a424681d107ee0fe421d84a307c62c9c11f81b106120bec23f800504d600e409e845d0006059c4d4400388ba11fc0b681f900060f6459d819b134905b61d8845d09be05b41c9816109c6147450e8a29049a10841e6413d827a067c0fc81fb1391067e0cf80031302066c4be40038726000a0cfc9d51396066e210824d10c504f64ee89cf027a25fa002c19703fe0d9c1f1847f033600142d183d902ce07644ee813d139d059e5108a49027b0e6400140058726000c0b684db052a13dc00281fb139205841b2892f00130a742044005800a0dac09e819f0012059c204829d04da07640b08365125d09b64e48189123d05b61c9814b028e00ec0b089ca800b05b40b4808108120a744978183123d000e0fc8211000a141c28282b7052a052c001816c83370d9c1f1847f09be07e410882ab0a0e141427c829502da05a400480810336102414e826d1239137e4cb897908bb07ec21ac1d907b317e42fd83f286cf05040ae801d07e50aae1b5836903f20844283850509f212fc14a819f027a00240b3840902b20a74136897b123a054c157426d83b2062448b403983a206c4136803906d60aac4cc81f90422141c27c819f018a074c49f42ab86d60d9c0028a2b143e00ec0fd814b09b613dc0ac813d03b22732002c36b06ce07e41088507056e13e40a58005033d09b65268a33135a00ec1cc814b0b46137a093c1f504220e4c01d8507056e052a01cc1d102fe05640d881d304da07ec09384ef09e20adc284821112c628ac4cc80390722052a136c9a71222287c4eb8393022e058410a412782da05a403f818311e9008617c802103a200840be848a8043))) (q (ReplayFast.packedGroup 6 0x2c0a179c2eb0a7a14a212ac3c50636147c12a82f3156d09162298244890b147c178c3c705e1118e5158283120d115622a848510990b9e26684c284ab147c28a846315d20952067c0cf05cd155e227849e808f011c24c454d86de2bc22a4c375070a10f222ac485086221fa1bfca8902b906760a085cd0bba17a40ce85e481d70df41c2845501d50dde1bb837f07a114fe1898ae68107020c02c80aa809f013c575451b839e012e025814e8a1709a41eb4509810602aa282c44708860f1c3eb41ab82ae05640318a88818f031c0e581aa89f305e458d44f780b201c2278c4510949137e1568b2289330ea40a74467888e119a124c249054d0eb61ae8243087108be11783ac892f086c06e448780ba01ca152c2a5054e090c16c4485885a10bc42442bf857e1ad2082c54b020912062a482f088bf0f141e3867a85bf003400780aa81d708ac16f830e819303ac064445b80b200f403941fd8abe2b040fe43eb8b3e167401442f188b60bc423140ef8b7216ec014406d81de01b40824299888e11bc1fd829886a70d4c1f5445d862e1e72225c44b0a990c461a3831088af0ed45344149826e0522221c447093110e616e8a6a85cb10b42ab82e485cf10cc28d82e6886b08a41c2837506420bac29380d7087906761e3819c88530d0424743f783d6110201cc449069200e21fac12b025e15b21f9c477091d0fc609585ac87130e2425c84b70c46000c258862486230c441b1431d863a156c56741e18a8e13f40f043ed8cd604cc38c4305860a12bc258883487d318a409986d487b704ac0968b0e87b3220415ac4ab110504e609c82b4866f017403843078772056217cc1310de50bd60968626847b09a4039423b82561f220fbc2f5029507761ef816a83430d7419b833506be0d8411e81a1015e102c45c889d03ba05dc453820503ee0be411d42f7877a05620d0c1ef03d606840d882f6860b20f4181c4b910710bde1ae835f06c202bc17b889f11321bc424a84b90e110bde19a8303060a0d7c183836106560bdc1ec8195031a064c45188bd114a055c378817502f205dc02e88a1091e223c1ed80b3090908f61ae835f06c202bc20588a9116a225c4588195092a08f21edc35d1112223401983dd072e052c27184c107e209ec14082d511150f661ae836107b109ae02f8156834306841ae835f06c2102c13580af112e227444f8481113605e444a818b11310f3e255883884d70d84135868b025e1eb2135c35d06be102c1b080af113a09ac3d983fb0f5509ae1ae835f08160d84057889d04d60fec097868e84d70d74097868883430d741b081a104d60f3c45c83d9847a0f641fd8689025e1eaa1ecc35d06c21a2c3d6809f10590f3e1ae835f081509ae0d0826b11510f2e1ee83ee84d70d741af840b11720634452817904d622da0d0c35d06be06840ca81890816229c0bb81dc83430cdc19a83cb040a06840bb835d047a0f3c111881d013e1a121e7c35d06be102c11e8361079d0f2e1ae835f06c20f2c11d823d081605dc10e83cf8f561eb41fd81dc87970d741af8361047608f4205821d0f561eb41fd88b103ee229a1d7c29714b5068619b833503410e2e02e815a86d701740ab43678772056a1a2c0b501190c2618487a5043e1fe2184c22504421e6217cc18b0312227217aca1b0119093602a824c857b0ef40ad42ab86ba0d84057426f831202040b5426d875e0f32135c481117909361d98154847b0d741af83610f6620bc04f868e84770d741b087a9103e027c343421582561e8a108c2110dd604d432e4211825a04bc315420f83de1b5a101c79b02561c9a0fac3bd08190776458889306c2047405a81170c85076e0ee82f503b5075e01a82310592023a0e9c02d149d06be032805f0545067e1cb816703370af41f74169875e0e4c58a816680130f8c1de800882cf00cc5274147888e12b424b413f884a06aa08cc03d163d036e25484428027098c1cf804304790016021839f04c608ea001cabb089a000c2458013000a0dd4238848f06b20d6c1c1844f09462b1c29f80b1158a005401182e108ad000e009800504522aec17d830908e2128c2278a6902320d6c1c1801d004608b406d830d0666047c20480ab05460b641388027158e11340bc8b1b035e05f40bf815d090e000c0f78101027e16b40998580827f05a40a3813f1432263c4e08a05141e256c480860302a607dc0df820e827f0f1c10840db82320d640098005004e005406d84871576113456381f102f205f458d81af03ad04660098005002a0e0c1ba801d00062aec2278471158e12340ae853f02fe05e40be8a69027e06c40f781d3023201c40cd89831312262c49d897711da060c0cf820e827f2aec2278013000a0dd4238848d158e0e0c29f81ff003a057417d822900062be40f882eb020215f409f81478ae204cc2cb413f8336067c4c441198ae204d42c540139576113c56680128037092c1e740138006050c0a281ff027e050400d8013130626244c589770306067c2ef401b828605140ff8ac70ba2175400d85db028a000c50984b90bb1006e10b85ca802704640a180130282051400d8161033626c44de89bb00e207dc0f78101042a10a208cc143028a07fc0a089c1140a283c4f581f70306177a058c3a903a21102002c13d00062aec227844d088a0bec23884a3158e051c1b8838b09ba) (q (ReplayFast.packedGroup 6 0x2a5c28c81ad0a1a0dd412b41ad829e0d3406f8375062e01e415c83630a462a5c28c81ad151a0ccc21a825783e604cc2c2860508d22ae20a7c00301be0dd403c834d062e0ae41b18521154204240998588821311bc5694079869a037c1ba83170212053c2b280790ade0d8a0a7c0030c42111c24e85e28213037c1ba861f02120df4309410988d2042418b822909be095c29182db152e18742c5855d026217d4215814f0b210df61be81310b210df630f820b08d207b42868437085a17621bac383070a0e1c1be8375071215e425780030c410bae18f83590452005401382eb0a92149a24bc447062e11bc257849684ef04cc13b457987060e141c3837d06ea15e2216c61d085a187a2bcc4b50712187a26ac4af09a915be15d82b90afd152621d80d88a1b0d5c21a435387ea15bc0998594835b04ac2df85c704160d4a06fc5a701be04ac09885c1151e163a06fc5a701be17bc09881ef0b1d053e190850c81bf182406f8615029e17fc2d3813103da163a0a7c1b1029e15240d6414f8c2e000c0a741ad8c2e11242cf861906b22bfc0a7c61b095e1a5a06fc027070a06c40d686090c2e0df400e82e3086215e406f85ff0332175c0ae89c502a6178206fc027070a06c40d682e30af200541ba81ed029e037c0dc46978402169a19ac339066a0c3a34ac3330851029623b80a489ab12e440540a5958a123a051c3dd0149000616784d50122000405144a9826a09da233c4a908cd1a2609a86d88d0f04cc3164303895e0c0a342c685095e12d441f4685907a12ac41d44bb828212ea33dc3c50ab5143606b82ee89ff29d40e944d7921a104448540e781ce15021c8c02f0721076e27f81da8243048c090830d0682128225dc15904d6055c1be800d04e9100612e83d2814b104c1d98297014a100428684d6827704ec04080530975016e02d80ff00e119a60218af28ca71924217865887e70d6c1fc83f28687005c04c413f86b20d0a088c1ff040a044409f449d84360ffc237849c8c730a74205404b8752012a312c67302661c822d1c625043619e409985a28c4b1a0c09987348b471c9c39a8721044a08843868a950e490e461c885a286d3043c23e8204800f0ecc1f08187000d0abe35c8295055e0da4297455782b20bdc2ab423586ae08d41464623948a27f40c389d48a7f10c429f42c9859202521e4c3c90d6d07de1cb81f685870b0c311827688ab1154440884b086621f2311c42d15b118360d589d48c0f0d7c228830f0672128201fc101007e13da301c39702cd09de3028603151e09da070c03f01c1181630281ef0c0518163028653026207b431c46058d2e1aa435086530212081c361854f0d8a000c363846f043212bc0fe46038c7204c432941fd833207f45494601917606ac4ed427784ee19a22b6c341154d0ab6032815a84ef04ac329426f843615b212bc2ad164609dc290424594b214ba0e2c3df04dd070e13e824f0461070612b83d683770bf40f381ba837b03c419182448377299c0ae8063061d003e00b800f00e506e60de81b9037607040d9895e837f19240978710837b06fc0e189a1037a26220e1c1b50386264a0dfc93b127a06dc4a241bb8372255c0dd8968837307140df81b9141117f600b800f00e117ee20983ca8bef09941eb400782aa001c0b54125868204922f9c059162d17c633f81330e6117ae2f585f1128e06d44ca45f1837e06cc4b045eb934625ac0dc8a0a8bd3236c1288a3080db003400c80e100d9177e2ef84b9096a20222f2c789096e1e3a2efc807096e20322eec4b5095e1e4a2edc7db09561f622eac12b0f31153e224859e833b12d40ce44c3862e2cf222cc4b5085e11242614377896a12e43c541d5810e05ca0cec42f0985041625b886681ab12e43ea40c981da0d8408f833b0baa07b4082845905f6032400187f5108a124c06a81ab03a903262ea81ed151e03242f98377033903262ed820b08d2116422285d501da047c19980030a8a10b406484350be103262ea84690bb6082c22c84450a8a10b40f68b3f06aa0414076811f06661af4099831701da1a6433a86970abe034c2a780c900f202a41b182b90d29176e2ea810503da000c3ab874b06961c8c3a983170abe153c03c836305a2192222cc0ed15590c5618b83c5062a2a4422c45d9889215122eac0ed023e000c42883410eaa082c40b84a315062bb442182170fe6174e0a989c88ba304cc34d452980820e840a741d582a6085c4ed4105896a12e442780031099035640d80031031034e19080d5020903261908a8f03da00a408580d3019214a421281a88097075402545cf80a600ac059806a8b9b0e341d88253083a0f32176c32105d9172e020814e8933074424c45bb837e06e44e781e5140909de1a482768b7311240f1454d81da048a1eac39d0a9a0f522d1c2510461167e18b8aa280db0c8c0364025862e009223dc45108f516760a18a9e84e30c7c13845998d9212dc36742b58b3212dc15a4599910212c4443424984f209222c5c34b159115e61ba8385088115c613c8636865309e41698328848f091c187456d88de156a2afc3c7159d156e2238ad0828b11245678a6303c5050e0a2814303fd078e074821f03c514f62178ad6856714f416582b310c914f643082b910c5033e1a780ce8a2b0e4c0a544cd80be02aa242c4850ab1130e1a5831b862e) (ReplayFast.packedGroup 6 0xc0f787850f0612e43a8843f085e292a153c7830f0212e418b8741054e158428f83638abe1cb2184c1ef0ea10a9e258844a802b0a9c00a4211895209dc37041b791b6268c0b28a3e8347068c43b413f85ba04fa0dac2d1098506ce1e884e9089e129a056c059015e02b40868a8d0bf904b626a85f082370dec1c0407980f204b431281b303e2046c1ce865d043e19da08dc625151e168c001811b0d0204cc39941b383da084454a8aa70b460d045414079836607b403c41b3841e03cc0968309151e08540d38a29142616840db81b50366292c4b7804b13550c2609681f0841f083c1ce865c842b085440384b10bbe000c407421589aa000c2ef420f825604bc322420386120d8c3f0412d83de01e208dc11b0e4e1cc4392854f03de1c8a08dc11b03de17c410187f7089204b2101c0ed024617c4064854f168104b609681330cf104b607681230b3e032208dc11b0e1a11fc09682030f4104b609881ef0dd5046e08d8389023611fc095812d041e080e1d18203074e153c10a8732874f175439243a38f2e04ac391439d825e04cc38643898e6204ac3d04385881e0f2a1b9c395006a08c21aac08701590c6e1c98165149d0c6602a815f00d50bc61f0818702d5093603f815f049908ee1ad8290838f0d5c56e41a987420f42065c48f06b6026201cc12b05e1009601281c70359009606581c7004a06a401c810904221bc41e3842f096608ea185c42f078e08ea065c1c70682032a0fdca2903f6282a0dcc1b903590bce0068ae083f707ec4fe42f182621bb20edc21702a6076a11dc4810ab9071e0d480250072071c0958341151a07b411d854f04af04cc336423b8266198a0e3c02502560d0454680250266198206cc3731191032e55381f0807306a401280d9038e08ec106835508fa0d04232842f096a032c2418a8d007108ee095847d06821c0c54687c881b3009423e8341038e036437c41c78262009206cca8d02561eda065c20d06aa11f41a08465085e04c418b848302561564377851f154e14f437e403983da156428f823b062e14f409587be804b06a423e80cb0e9a1dbc01c80250eb500e623e80cb007207b436f40258ee210bc1a58449004a0b4432640cf83da1d6a065c1a90196033c06c84370a9e1e2206cc34101b22a3406780cb0352071c2a782558e3604bc32b41c7896e1d94392842f028b121418d40fd825e192a06cc0cf0352032c01c86dd0a9e1b92067c03903da1b8c01c81ed019606a437284b7085e0c6c2ac851f05e21b5a065c7530e6e1d5439183c7035212d418b834100721b6c546871103da05143a5406994c616e2026c1991535011609a864c807300e4589856d01f607c201cc0cf01f606a423c847108fa0d0419e833100d204d409680cb01fa013408f80f3087a0e9c1ce83a305fa0bcc06c80450a960a4c185842f038e1d6c3b780390ed5071e25a854f063610dc3af875d0ab20b1412a40fd8e26153c38a40cb86822a9c321406980d20d0455380fb0de101a60d4847d0ee2033c18c80fb08f211c41a083310eca04b438d8257085610f41d3839d023e03cc17e82f3019603640e3854b09f60c2c26c877b01fa01a42f8425781f601361a08331023e03cc17e804c819f03ec0f88341019e04b45538710819f06a412b847d0682033c0968aa70e29033e25a83190682119410480cf025a2a9c38b4257868204b4553871a835306a4238838504ae1b9a1c2c1a908e20d0454683838e3a04bc32c41a986820e0c54681a886eb04cc33741a986ea11c423e812b0f96081c1c184790fb207b40d487c303320e143ea4387873e0e7429343858972282a1c1c13108e20df6099863e86eb11c41a0875706ea1eec54681310df50dd6238812b0ead0dce4e7816512f10d8e3f382230f290d3e05c806a816f0f8c20440a3816e028a1a3c36f06e2101a166c2cd05a221ca00fc019003e02aa193c407150e13b2126c3e1030e0934295816a832700ac05e806a8147015c0c9807d01450c960878af683770c340dd41f7806607da18ac4b906290b961a782e485b700ec16d41c3872a070a18dc4b50b150c4e1cb8a7084670e64119431180821262172c31305c90bae20284f0846700ec11942db87322bd40a442bd80ba0af214dc397149d0a6614c8a1b0c050a660198281016e024212bc13504ad0426084863b02661b8a084c1350211095e0988658848304c432741ad848206b43174241964a06b609a81310c91053e1cb81d2821304c432a407980f203be09a8a7e80f329f4315402386e621c200ac3f5002a01e40118a8f0af9008e03c80ef15b6008c00e80ac81df1c042c640df9566129a013c34708620c6a00ac0df0b860ae408484b900f216f40a780150b92111c0d640158b86053c00a80270046007454280ef089206b62ca834d0985053e1e385b6821301e430783f10b8a16b40988a8f0b25026e1ff8221126d01e603c858100f204cc2d6407980f2037c1ba85ab013616cc15c831706960d8c292851f002a009c011801d02120fac2af8596821301e406f83750b56026c2d982b9062e0d2c1b18523152e162c0f5859a81370ae418b81090a420d8c1888327064a0fd42d480030b2a16d41fd8ad30532158c12085170b4a0a6c175809b0a9904265508109000616d203cc079026204cc2b44079829e0d3406f8375062e01e415c83630a46)))) (q (q (ReplayFast.packedGroup 6 0xca4039850b150105561dc838a81ff268c1cb827b02ee27f407f893509ce13d426085fb0277142c51c40ff872e016422d823d0496098c51c8a310bf600ec2878230818b268c1cb80c5121e04ec07f89d4827700b4017827b02be074c27082cf087903fe4d184e5077224d4183807d01660e940fb40c5872e2914017817713fa02644ea862300aa057c1d984ff02a90266016839704f6139449a84e709de13d415b82c10982052c2fd8313036228e423f8287146208cc118843304960f54523408f84d2120a03ac10100e9023602e823c80a300ac03e85cf05ce023a017c02f02fa026451c80c50496268c017805102fe243c019849d116622d40bc808d13fa133c26582b7097a03fc51880050086098451f839302ce05844ea82bd148a0d7449a840d00b62a2207fc39904fe0b22062c02f00a205fc48784810eee0b2c3bf40999346014401782d904be28c415f8a3f04ce05fc4878033093a05e44fe82af148a112c49a84e709e60b3c1a24051805e05f446d802f1346014451c8099121e1274136824b063228c41cc81d6813305fc017405191b6268c016802f02fe243c16c831914620e64211402f805e290c487805114720a04238408580e6016423c405180a20afc51f802f121e290c16c824b08ca097c1ca8a3080a7040c07f805d151207b40ae405180a200bc48788db0056290c0298935016615ac327828314621acc0ba81cf039202844fe896b1416132c062813a80a7014446d8b09148a014c51f808502c627540ba805f02ae28a44fe81e5031607ec0ff873a810b290c0298a3f16122914207872e80a7236c017890f1486121412e840480a300bc48788db14861214017890f1486092c0b484a9146100be521817702f627f44d18007023200f404c8309010a00bc51c805100a628fc0b08401052d014e51c800504b628c4151827d0efa0aec32740518c8a0b1c395402f84b20b12003c17b1346236c017802d147208fc0a784e1098e001c49a805305b2092c1a7400782f6268c0a784e30a3a136c14a86b9072e05dc4fe8b09148a001c16c89d5049613940288a3e852f28e449a8a45082e0a5c0c68a5b0a7613ac2734259807a22cc45a82bf147e05844ea805b15860174081807306fe09640f4830e858b05dc4fe8397057e28fc16c824b04be28c41578149148a138c28e8050857f09a416c423d807a08f2136c2bf058e0b3211fc9a311b622cc45a81b702be275416a82d9077217dc0dd8243061e07a40d54051881e09b2017c9a311b600bc5188051036e057c1cf87cf13a90146154839711b600b40a784e109c6131c260851d058a08fc1b7839f147e094c1b9806b13aa01440ad423f8092236c2a1823f04960c7c035805100a6015449a89d509ca2a6458b42c5858e0b440bb82c507dd00be4d1839711b600b4127827d005e0b6c28881b702be13844ea814b07720c1c1d2c1e514f226ba046c08d058e025218cc9a3121e236c01583a504960c6405e8a39084609741c98a3e8633243c24e89a30056023426784cb056e131414a831b147e122449a84e506322752244c17913fa139c2748a4486db01fc1ef896b07de00c424441699346236c015824b06da28e412e8a3f036e0c6c27082cf014224d45848a45081e05a21b6c9a3072e236c01580bd05020db404b8a45099e0adc52781b7073e13a21cac1c30a2214d41ca82c9070a01f45228b091269112e45988b500b2112c0b089d5081a055c0f38a8888970f840a484db02d70a54225816a855f2c2415e893513aa058415784db02910b2601a82c9046112ce05f8a38887b02ec04b4423893a10f451f831b0846138221ec49d02f227f421e808d099e0adc0e9815f0aa6275221ec0b305aa24d414e84e50879075e05e827f03ad12a64d188db006a0a0c0e182db0a2606dc0af84d313aa0284272893489070ed41db42c587be27f215fc483058a0afa1b6c09706da17ea24ec07f02f227f2242c2d9147202f414084838d760b2c3584481850209fc5218669146111e605a893488e302fc327446585020a0c51c845384be28c2225c18b145110f6522824d13a910b646d89a3036e057c1cd8ab513a9108e16780bb0119101651882830176193a050c07d0166023204fc29d1121027604e86510142191a04ec09d013e1cfa200c2bd13a90ffe36c83fd0dd10fee2b085010a810fd635382010d5d0fc6045890687d7111c57e8abf0abd0f2e4fa8a210306273a1d7c38707a10d461a880d10a7d07f623781fc870b0e341c2429980fa0a621aec41706b90c061cf840083770c040dd437382c6173218dc02d0635070e1418372805f00bc0e143a7917a18020fec21903f90d760c683ae848f25940898908845b10ac21782ed0cc108ae1ae8453048d0056115822d00290e8e21b86990d9a08043554001800213ca102c1ff160a08121cec82910b2054c4014237846e0bba1c4ca33133205844e642ad861e2a241564381873e0f4a1b1c39b15690d0e1da8b1d09d10c2601e800f0131032e06581808153273c20d89d0814f029c0548028854f0f1c2114277801a0d0a10fc0250bcd084610882770612087c0018784843f0d8c153821e86c712a437043098f021e1c25882a70ec22a4c2b0851f0f060c5c1b142a7895207b4370421f8ec21e0c2a783088423084413b876d03da1d843a08a8f0e2e087c3c082a70f0e) (q (ReplayFast.packedGroup 6 0x14e446a413b947a27d40c68930826f02d405d88c2816f243447e818d11b901ee09d807b016e274207fc0ff146a04dc485407b827601ec0b18a3b050624220a4c14902ca23644618195119d05264cf891b032a265a010c53702ae05640b884a706de008206cc0d9029205840b188c4829f232c27388c28297232c46c818d118505264cd88d502be273a09dca2d11a2058c4e54139827604e44e9818313f104ee4f98a25030e272204bc09706be13c425282fb035504e60c8818b136504de13f8a2e81ff118c140827d120903be399874702a61d9a066c0ef0c8903163c684af0f11030e3a284af0e9102f63a184b70e8d02de14188f28147010419b404789160744359835b0916123c0238ae281430d6c58c409f8d9a12ac365409785fe0ce424f4095895e1f72049c3cf106d00c60188808810f021c266408f8bba1e44255878e810b1e2425a878a8103195c257865a80f722fc46b828311a101ae181883480af12bc3c6405180a220da02ac3a10f9d014625a8834806f1b2425786cc806b0f6425a84af110900ce36584b50d9100c6255880a805f0b1c345401b872e066c0a7400b84a20b6a004c00b02fa00c4005802f1346002400d88db057a27540b08457147d00ae01e805a8037268c1f1806702be06dc21689d5076a139452f84088013268c0058031005e09ec00488db005627f40bf890f0066031426782b7149e05241c98a31147e098c5554009934600c4005802f04f600244ea8055006a28e401589fd006e243c06280a3099e28fc262839b076a006c0c9403780aa00b413d828b14620e6412782310a261324060806a806b268c005802f04f60a141448a31121e0e6401589fd018a286c0e9402b82f2002a004c0670062002c01783bd016e09e400481af02b500260058031077a02dc017828900120b4c487893506c6030a005c031005e09ec521800b147e0e3401b890f00ae00ac51c828f083a0eac0ba851b06da27f2015c0310056236c15e89d500ae01040178a43001628fc01b890f04f601dc0ba893513fa01f40c281dd09e60b3c5378093006a114c042402b80a2015c01780311486002c51f8037121e09ec015816313aa07d40ba893513fa28a453784d10389014602b802f0062290c0058a3f071a09ec02888db057a01044ea83b100f628e420e817513fa0f7c12283ef126a14cc02c852d00e6092c1e6407b857a275403b893502ea27f41ef824480ef0a74056405180a22754018802f1486002c51f8037121e00ac02b827b02ea27f453784cf097e04e40c18a2880a300bc0188a43001628fc01b890f0056015c1c6827b03ea05d449a89fd016602841ef805109a613041f783c50be1015e0058a3f0062268c02b81b702c2100202bc02f0062290c0058a3f006e243c019827b0c06138416780c5012a025c4fe807b00fa0b8449a84b3013e18e41dd8ade806f00dc0bd89a2806f05dc4fe83df04f6015c46d82bd13aa058415e89d5076205dc4fe83df071a091449a8059162e0a7451c841d07de14cc15b829b006e00fc4b54057871a09ec18d84e109c61444260839107de28c420e82871471002e005803100270ed40d4400b805e00c403b89d50076060403b89d50026268c0af88db005e00c401d890f00660ed413d8891010224d452f805700fa0f4c04a839f099e002c5184081912209e45438059013e021c0558ae50521004e017803100ee275401d890f076a290c00989a3076e05d44fe808111b6023c131828e810300bc13d8055005602042678a6e8103092c16084c50386064c518825d1471004e017803100ee275401d890f076a290c13d80330c06138416780c5012e02544fe807d112224d414e81c714720a3c05e801311b500ee1da8a4304f605ec4d1817713fa0f7c03c815f11b6038449a8057010214bc277800b019a28c2005c03b0015038601e805908b6020c27b823d162e098c546827906660a32066c263070101de01883b5005e22cc45a82f702b6018c1e88371068e10242288279035e17dc1564031806205f403b40c3947e00bc13d88db036e02cc02882530bd20a1451c40a3805e09ec18d84e1059e1444062839114620a2c487407780ee268a005c2c1056e04dc11383990466002c0a582e3018603340d880e112d501de0188a45005e09ec0bf8179121e27f424e83e1018a05ac2654031948a290c017827b006228fc1c28531052a01dc05188db01fe27540ba89fd05e201fc0bd890e81ff010445988b502ea01744fe84e7126a103427b807306d603c41918a88814701dc522802f04f60e1429a82cf005e09ec0ba89fd02f6243c03f802b012901de522802f04f60e1429a82cf0a660adc298829513460c6c46d807713fa139c49a80c50146243a062c03314dd028e02c8b170652116a03bc02f04f60e1429982b7134614d4167807713aa05843018177121d01de4d1831b11b600bc13d836b02ee243c0198515012a01f449a81e5007e17aa018ca43148a00bc13d80a302f6243c06288db0a5205d44fe807f02aa275417884f3059e0254018803512d628c4025801304c60d5c1768076818b05ec4878a45005e09ec01581750275028e5218a45005e09ec4d180c511b603fc4878033014604ee4fe807f012a132c14a84e703ba24d42728622814700bc5228a43018a236c07f890f02aa27540ae8935014604ea0aec05906aa) (ReplayFast.packedGroup 6 0x242c0fa8933016627dc01681c30d160624511402d800a002c0c08015077a056c0068064802b005c002800b03020054016802f11ad010602d826a805b22ac456836b0716010402e80a3037a01ca00bc00b0302001400b83bd03ea011c0d4804b00ce106c016803280cf24244fa89310166070c34581891441012e002800b0302005c1de81f505ee06a415e848b158e012c02780370102106c12340658932122a023c005002e0af40058181077a0bdc0ad81a911aa106c45f801d03ea0504023806508f61144250814d00490196027809e808f122c56383a90142010a00bc005002a005c017c02f04d613c401a800500160604017848b0d2a09ac24c81e7023e0b7a017c005001606040eb802d0d1602dc04b809f008e010a016c067009d005e002800b0302005c02e80a3008201cc191838b06d608cc1b783c1077e03c42e58335006a06840174017802a075c002800b11aa22fc465807f002e09ac27880351196236423f815d0a620a540ee818b119d005e46c814f029613d434587430982022c1c24015800a002c02a8180801700540bd899d000a00b41de82bd02b6235c13b801704f6019451d828702ca002c517401582f6001401683bd002a054417b815b00d6106c4cd81ed03d60bcc0d685bb12c901ae00282f703da0422032c3bd02b6024c0c3840a80b713c401a402d82f6001402d8ac3039208cc1c5836b064603c41e083bf066a00d4247832b0059016e002801503ae01e404b803b00be09ac28481e7154a047c21481d080770524035402f891e00b61968a88802b001400a801789ca0bdc1b380f900ca05b413b80170bee181a00bc3470816297c3e6401582f6001427283b9028200541b38307001a005c278803509ba11cc065402b8c06138426382cf005a0a6451c807d0166173c048824b04f60b62009c12b0ce1003e258868e800b01e40158005121e2754004800f11b6004c020811312d6073c08082f300e1004e015800513aa243c00788db148600244d18161147e142c1eb811314721194131896b017e0a3c08082410c69003e004815f02c6268c51f83a10a36044c4b54005842a00bc00280030026016c0078245032605d403b81670361004e01780050006016c122801302ea02a401d81b0809f04dc46e80b9117d00be03d802b03020014001805b03ee070c058802f032602a403b816b016a24cc20d8930805f142c1eb802f04c60a3c07f804e816307b454285fd05c1016e02d800480f703641eb802b000a000c02d81f70356070c1a181b105a608f202dc00304a1013e25b839c801f142c0098190800b00d40078047001e05d424580050056013c16c82d50486016c188807b0236004c13880b080f704e426b81af0186022c41384ad1055016e007848b009e05d41d4802b062201e4070806b00f613a409c404381c203140458036801f0014015818100b62c341f98475008605cc0078085024201e2007c25f001d016e01581810916001416c82d5010a01e4090826904ce075c193834702360eec0b4844106b20eb42a5805a82d3122c0f781cd0bfa0294170412181b204840cd4085806e04cc0624005800a00d2017c9d1083e2732002c02b091602140028175005e013c07f80e10026064a027c6b30876013a017c191027220943a1868b005e0fc2002c02b010a01e400281930322048626e84e8800b00dc062800501c104660b588f2810b021458640e190f212bc43d40c1892a20e205ec0c1117d0216198849080870cc4571403f86b62c3419e823b0526097c021824900e50016045803f01fe23cc002816a81070ccc577403f82d22b2c01f815f133a0a04477403f91ae0a0445f403b830a058c1e5402b82ee00fc4ea89fd02f6268c5148183005618940af816111b628fc056845b023200ec194402b93aa28a40c1817b00f2268c4ea800902be236c0158123049d00fe05e803d0106048422d81190be613dc1698329053e08d4108803f01c207bc0c9843f0bda115458380848243020c0b3805183620142041c0bd007a1a5409084f7151a020a090c0030241094e099868a8243059c18240bd82f602f4090807901b209440cd81ab053a0d0a128c085026600ca090c17b04a102f60b38251017a04843424251800601e406c84dd09d204e40fb806a83f707bc37884b9021100d60fd803482430484127c1330256197a124c2d704920b62122c1d7094a113c0d4423d83562c2409b88dd11e6063c48141f783ee075a118c3bd05ee08c40ad4233857a13c41b54231802e2a1417041fb89720ad20ebc1d703f5089e4568411116107ee51d8411147907de0c8850b0335075e20a841b1481074e2ef8149038f0d9c183826500c607a4156416d838e024e1de81f505ee056c228806509420cf41f2816c8063024c0a4803083a3025c01a41c9807a121a017c02f104906ae0b4841f0355071e1da840b080e0d1c1f38a6d0f9905a60b488d2838712e42cc41b1897212dc41d41af89721a320cdc19b082206ae4ce89d102be235a0cdc9d3133e057c46c4193832628d420d8a328327107c2108a3a8323064451b84111469064620c841f1481061e13c81ae830b232c0c188ce82d326640af89cc8293052451e8931032a28820a7c14f11b1059e0b4816682d723bc0b0890882d305a448f8183124905a60c781891365059e49789c9030a27ca0aec8d711b2))) (q (q (ReplayFast.packedGroup 6 0x17c1234035805e2a3c023805d000a012c01a8001151a1a540be84bb02fe045c47d88f102be2302029c45f0791012e33a86790cee08043414035808e00bc547803500ba012c03281010206014c18886b305de0b0c5234053808e00bc1b08065151e0174080803500962a34079833b034e014c51489d5141617ac0ec869080cb00bc5478047006a0174000804b80961a7410586928097083402540638cea19e433b867f0a9e1a0202fc115022e23a202ec1ef005d016e2b985870af608042bb404b87ea1b4a024ca8f01921a4a023c1ed005f04c40174045840e011c25884b910dd00be099863b008a12dc25c804b096200ba022c0450a0600c4099805d0dfe0114087805b08ee01241b0834d0c5e18f431883170022084409f862d044218ec1fe849b0e0a0ae42b8405b8062016c1be813300aa18f202eca95008b00e402e80450006016c099863f0c7a153c318405d8092087c022c05d0072016c031813300be19042b38109008a18b2031c1330c820804318405f8266016c103863f0c8218f42178469088e151202ec133006212bc31e405b809206b202ac31715a901461038008809f08a45308239080501260998049026218ea024c1330092010c25b84b90262012e001870a809304c402181eb009218f431686330c6218ac18b832514aa11242af8153032e03940f040498092055c135855701ea0492024c0030c7e18b4318862b0416085c2e9404790d612bc4334043821204c40238b0b00621a1c18b81eb0085011e2588030808b03dc1a681330ad218f424b82a905721c1431b835b07f209e455380f30246020c1468049014d010e099863d0c6218ac020c22107d500fe135815701ea29ea01dc31707d5006600c8382807300b409981310c6500de01b812b025e196a01bc71f026619c2015ca9314e600aa019c24f0e1e04bc3234031806204c409a865a80631ba4017c1330c8100b602286de80572ccc3e04021862e157a00ec3c70639006e1ed83e9026a04c4321401982560dd200bc12b04ad005618f8236802311241a8400f84321412006c22308cd000600680090002003c272817d036e01e2007c00911b6000449a800f001200040bc89fd00220024000801502fa06da00ac015001900460048935002229140c68672802b154c0004011801a0504004800107c60ef400c80170812056c17b89fd145200740be818905d619cc1cd81b6801f02cc008400d80122754006800f147d00460bf890e801f002446d816300f1003600488db13aa00040bc89fd001a29140bf890f049a05f44d1400d88ae0002004c009001e00341c583c106d60af40088015015a0a8419f8aa6802b02bc266808905410046004800f001a08cc01a800107f2017c1b5801107160efc1e0837b06de0aac16a82d904ce10e419a822b065a0fdc246401181ee03c416f8070801b0034004800f03ea0102006c01b001e0004004840d04d60dbc1bd83bf03da07ac0f281e7002a05fc1fc800d05aa0b641d68441002206e200dc17d0001005e1f18874801f005c004800f046600d2007c009002e0af4007805d06ce0dac000817f02f20fe40968305016e04ec0f681e70246010c1e386f0802f006c00080170015006e0048001002a005e0bf804e802b04f4002400f824e1542006c015017e02f2004c00102fe003c004800102f205f410a845700a2002c08c800d01b1003e001800e802b241c05d88d2801f0024000812d08ae00140bf817902fa036408c8305001b059c03b80bf0711002e0e180328013002425284a3061a0d0408f81fb004900260028133000f021425884b90f21001601b84b109721b42000c00102ea001400080190002002c4d18a43001229141ee8007001a28fc2078177121e067c045867c801b0014000800b148613940aa893511b605dc015890e800f001400588b51166002400381b700ba014c1c5836b15860f041df81e703d6243c089896b00ea10e40084007877213941b38307037607940f581ed024600e417985ea80030004003800b148600140078a45077a07d402a82f702b628fc006801d00f200140a083c703da09d4378400f881e015451f400180f2002c45a88b3000a000452283bd057a07d40dd81b7002e0562000c00b13fa290c0038005081e104c0078a3f1472243c1dc84e5060201fc51489351462047405a818b038a0a0c000400f801627f452189a3000e00142078413147e28e4046823f0132236a003c007001627f4002800f057a07d446d893502f6243c059868b031228a2007c00b13fa00240078a44800f002c4fe88b51166001400a8a45077a0af40fa815b02b2018c00381b7002f07a40e0816c800f002c4fe8a43134600545228005057a236c1ef801b000e060200ac00b0012003e514818b04a5001e13d8006801700140058019002e22ac4568005001605d40bb801512160ee4272815506ce0c1c49988d709e200b405983d10322003c26e81d30491005e002800b002e00661de8231150d005e0178015800a002c00b801504d5005e0eb800b00f205dc0ba801909e200ec00b8035007e010a00bc90d11ba005c481401983ae001400581750a6e0dac0ab8021006200642458a77014900be002836709ca00b42088227032222bc0e38248805b00141dc8acd03a1005e0ca80c0802b021c2068379152a0752005c017000a005415e88d70016) (ReplayFast.packedGroup 6 0x151c55081470c8e04d41ff4011806e004401585610a3e005c097871b0e32008438940178cae192c0108654802b000c0054011843a0864389400d803e1ce410d8768801700040228047001607bc0f580390022003400b40118092011c008400d8c8e192c0138153042e2ac41d3400b808a011c0058019001a1dcc3c987470f1e1e2c10d82d1054d003602280470016006400681ed004600e401f804b1451003600c8045009e07c400a8a29001a007c3a54019808a087c0128427009e155c250844500321d1c3b3804d0ead006600a89d5145200645054015809e014c019401180220d2c00a844900a20422006c00d0eca2bec2cf400d8a9e0664006400b801600ea006c791001a07f40838a8c80a70d2c10487550ea61124028c3c70369013e3b887730eb61d34029876e8097086c0184049826a1b9a01fc209035900ee32c86570caa193432981450c9100ce3b3875b04121d2a013c2f50c85005e00b862680471a24323401f803e085c1108774803f1cec10c874880332cd407781d9062e0d2c3ad85550e95004609a86dc8003000423b801103d6068c0198a7703fe05e4052401180222a540114011800211dc019811102f20294212859d000200cc23b811102f2029453b801f00660fcc23b8003091e02941978359084a08442208347054a004412a801900962bec0134033955e13e424540278066009c0df4033825e0b4438c400d8e3600343b240198c86192c323865b0ca2027404d40178cb2192c323865700ba196a00ac0490dc900060008005002a023c54781f30032005c0f5803f006616bc3c787470e6603bc37385b10ece217c18b822101ce272427e85010426151c2b0850714a61184221838f078611b423582b0806700040028015011e006400b81eb151e01e4019803b009304d432b403b826a192c02e864680671b7436c86e50dc6088401d4019800200545478030802f2a3c54a81f0801b03a411181df1539000600d81ed03de0054006800102560122000c01503de07b4006800102560162000c01503de07b4006812b0002005c3e187b10fb2088418b83eb0fa9005e09580330256005c3d780550f4d005e095801106420b740a980190f72083445a860c80031f743e287b30f7a054c10689d506d60002006c08f002e003438d871f0e1e1c743888713062e015a00bc20300a1003602f800d002e1e3a006c04f0e8a1ce439b83170019013e11280610eca013c3a5406181d20fec54e405f8ed21d643c987490f2210bc18b85b914c62b5a02ec0e7044214042b080da80b31e843d2879700aa1e8a028c7350e621ccc391804f862e119a019c7c100aa1ed200cc317006e0064099812b15aa198200bc1bf062e00dc019801908ce08841128712802b2b7c1868a55002a005c12a40158a060052011c1ed0035005600a81ef00350056542801503e22a1423e8adf089a08140b8816f0aae050c21f821100220ddc011844506a6006455e82e502ea05e4117402380220ddc21f821107ae00cc00c81bf00da10cc05589e31496063c49c401582860054547832506d205bc54a81f1034a07340e58a5515b6037c17e80f505de013c1aa4015950a00541bb80510252002a00ac01b0642005423e855703de008c02c87130f6a10dc3e18799041a0f1c51f4059841e0fb41e3803302a62782011c059025603f200ac023002a06cc0638ac5070d016600d81ef041e016418b803300d2157a02cc449062e04ac3a9878b0e86078c531853c80a3124c02840578442119a025c4b900ad011e1bb85e4802b0f5c0d9836f036629e400a404580520164002804502561f443ec87d5008e0c5c59085250a3e012a022c029025607b40224029800a04ac02d805d0266017c01481ed0cc2153c331405f800a005a02ec12b026204cc0f780050c51016e0958005166d0166099812b00b20014332405982560014337805b00b200441ab8005069a0174335822d0cc6153c2248661062a035c545866680bb07b402dc12b0051016609580050cd9012e3ea87c30fb2157c3d1401182660164108812b000a1984336805b0022012a028c04700a212d43e9405b8cda12d4257866f000619c202cc12b03de00a2028c4b9096e011c00187da809704c433181ed0c5101262ed84b50129011e06a87d8808b001417c402f800a1bc2014c005026218a2002c045005e00140018a8f0052011c25a84b910d1011e082886c805301140028003008e00bc547834d009601240288211005215ec30585f90c22014e1688458805303b4546833301a6000c21a832102460434085833b151e0d840538029015a01841878445089e0ebc029819d098621a41e387fc80a70aa413982b280a30344008845d086e0b4434f4049805e03b4002812300ba04cc024404b808a00bc5478574808b00bc0768005024601140f780510191011601780ed000a048c0f780c9151a042c199804700062a3c1a680450266012c03180110a9e112410886cb0b0a160c06983c7014e130c15c86be809700bc0768005024607bc0648199040e2a340838003026617c4367846903b61a32022c02f01da001409181ef0192000c0238a8f086e0d94099806306161a9a01ec6d104021a92002c133000900d60228852800b00bc547804700ba001402d83a301da0d840258035020603ac08080ed01e6048c35e8059005201bc01e83d700a6)) (q (ReplayFast.packedGroup 3 0x1c8c2a78724801307b436b4007800e00240f7800b0006010a003c009001600040f581ef000600b40038031001a11bc37286dd0dc60c5c007400d821204d432b801d0c95002600a8001002200243b88657026a003437240118022004c002801a8027000400a801103da00140094011802a00040038019002e003600a8007001600040f6800d1452004454680f30d2a069c0bc8a1303f2280200cc7750ede1cec18b8041019e00e2004c00903da00ba004c05b0ba2081c00481330079004e00980350011004e59c8013026611bc1d183c7062e04ac2ad82190cc5004e0998012802f04241e38031062e11bc223826f08c2) (ReplayFast.packedGroup 2 0x102620004003800c80030004003800b0006001c002820e8007191436b81ef00121c8c393872f0e4a0b443988317089212e400187350432038c23780dd0cf610ac21883490e520844174872a801700040228001000e002c006c0fb0199002e00581ef0dee00a436b400b808a002439887270e66)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15716 : (runProg 6 (evenMask 217) (s15716,get4 s15716 0) p15716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h48 h78 h86 h88 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u86 Z1229 86) 88) 96)
  have u84 := (R u96 (R u88 (R u86 Z1238 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1241 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1242 86) 88) 96)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R u92 (R u88 Z1656 88) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1662 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1669 88) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5394 u84 84) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z7611 u95 95) u128 128),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,Z2810,(R Z4498 u120 120)⟩,⟨⟨(R u1 Z206 1),(R (R Z5869 u120 120) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1959,Z3173,(R (R Z4797 u72 72) u84 84)⟩,⟨⟨(R u92 Z605 92),Z6987,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u107 Z2234 107),Z3575,Z5001⟩,⟨⟨(R (R u86 Z1146 86) u94 94),(R Z7410 u128 128),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,(R u113 Z2515 113),(R (R Z4040 u72 72) u124 124),(R (R Z5179 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5538 u87 87) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1590,(R (R Z7771 u94 94) u95 95),Z1590,Z1590⟩,Z2857,(R Z4720 u120 120)⟩,⟨⟨Z320,(R Z6320 u95 95),Z320,Z320⟩,Z2043,(R (R Z3260 u95 95) u128 128),(R Z4843 u72 72)⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z7087 u95 95),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,(R u107 Z2272 107),Z3758,(R (R (R Z5074 u78 78) u84 84) u87 87)⟩,⟨⟨Z1281,(R Z7459 u94 94),Z1281,Z1281⟩,(R u113 Z2552 113),(R Z4146 u78 78),(R (R Z5205 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5594 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u43 Z1789 43),(R Z7791 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2996 u124 124),(R Z4750 u72 72)⟩,⟨⟨(R u16 Z371 16),(R Z6730 u128 128),(R u16 Z371 16),(R u16 Z371 16)⟩,Z2061,Z3328,(R (R Z4890 u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7197,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2327 109),Z3826,(R (R Z5109 u78 78) u87 87)⟩,⟨⟨Z1325,Z7517,Z1325,Z1325⟩,(R u113 Z2617 113),Z4228,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5718,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1878,(R Z3077 u28 28),(R Z4771 u72 72)⟩,⟨⟨(R Z510 u78 78),Z6903,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u109 (R u107 Z2141 107) 109),Z3495,(R Z4915 u78 78)⟩,⟨⟨Z993,(R Z7247 u128 128),Z993,Z993⟩,(R u109 (R u107 Z2421 107) 109),Z3883,(R Z5132 u78 78)⟩,⟨⟨(R Z1384 u28 28),(R Z7560 u128 128),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2694 49),(R Z4396 u87 87),(R (R Z5328 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5413 u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1526,(R Z7703 u94 94),Z1526,Z1526⟩,(R (R Z2836 u87 87) u120 120),Z4528⟩,⟨⟨(R u65 Z233 65),Z5956,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1985,(R Z3205 u128 128),(R (R Z4819 u72 72) u87 87)⟩,⟨⟨(R u45 Z628 45),(R Z7004 u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u107 Z2238 107),Z3602,(R Z5053 u120 120)⟩,⟨⟨Z1162,(R Z7435 u94 94),Z1162,Z1162⟩,(R u113 Z2521 113),(R Z4048 u72 72),(R (R (R Z5187 u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5564 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7775 u94 94) u95 95) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2937 113),(R Z4734 u72 72)⟩,⟨⟨Z344,(R (R Z6572 u94 94) u95 95),Z344,Z344⟩,Z2049,Z3265,(R Z4853 u72 72)⟩,⟨⟨(R u16 Z779 16),Z7123,(R u16 Z779 16),(R u16 Z779 16)⟩,(R (R u45 Z2312 45) u47 47),Z3763,(R (R Z5079 u78 78) u84 84)⟩,⟨⟨Z1302,(R Z7463 u95 95),Z1302,Z1302⟩,(R u113 Z2557 113),(R Z4168 u78 78),(R Z5224 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5639 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u107 Z1828 107),(R Z7798 u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u43 Z3009 43),(R (R Z4755 u72 72) u78 78)⟩,⟨⟨Z455,(R Z6797 u94 94),Z455,Z455⟩,Z2065,Z3359,(R (R (R Z4898 u72 72) u120 120) u124 124)⟩,⟨⟨(R Z906 u22 22),Z7204,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u48 (R u45 Z2331 45) 48),Z3859,(R (R Z5114 u78 78) u87 87)⟩,⟨⟨(R u92 Z1335 92),(R (R Z7531 u94 94) u95 95),(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2647,Z4252,(R Z5265 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z5748 u120 120),Z161,Z161⟩,Z1882,(R u45 Z3115 45),(R Z4778 u72 72)⟩,⟨⟨(R u43 Z531 43),(R Z6916 u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,Z2202,Z3501,(R Z4920 u78 78)⟩,⟨⟨(R Z1064 u22 22),(R Z7263 u94 94),(R Z1064 u22 22),(R Z1064 u22 22)⟩,(R u49 Z2495 49),(R Z3976 u72 72),(R Z5137 u78 78)⟩,⟨⟨(R u92 Z1395 92),Z7582,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u113 Z2720 113),Z4426,(R Z5340 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5510 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z7708 u95 95),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,Z2842,Z4546⟩,⟨⟨(R Z270 u22 22),(R Z6072 u95 95),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1993,(R (R Z3210 u94 94) u128 128),(R Z4826 u72 72)⟩,⟨⟨(R u109 Z663 109),(R Z7010 u95 95),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u48 (R u43 Z2243 43) 48),Z3639,(R Z5060 u78 78)⟩,⟨⟨Z1166,Z7440,Z1166,Z1166⟩,(R u49 Z2525 49),(R Z4108 u120 120),(R (R Z5191 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5573 u87 87) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1754,(R (R Z7781 u94 94) u128 128),Z1754,Z1754⟩,Z2962,(R Z4739 u72 72)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z6592 u94 94),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z2053,(R u48 Z3272 48),(R Z4868 u72 72)⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z7140 u94 94),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,(R u109 Z2316 109),Z3810,(R (R (R Z5085 u78 78) u84 84) u124 124)⟩,⟨⟨Z1307,Z7490,Z1307,Z1307⟩,(R u49 Z2579 49),(R Z4183 u78 78),(R Z5233 u87 87)⟩⟩,⟨⟨⟨Z88,(R Z5650 u124 124),Z88,Z88⟩,Z1853,(R u107 Z3044 107),(R (R Z4761 u72 72) u78 78)⟩,⟨⟨Z478,(R Z6849 u94 94),Z478,Z478⟩,(R u48 Z2069 48),Z3378,(R (R Z4902 u72 72) u124 124)⟩,⟨⟨Z936,(R Z7214 u128 128),Z936,Z936⟩,(R u45 Z2336 45),Z3866,(R Z5121 u78 78)⟩,⟨⟨(R u92 Z1348 92),(R Z7535 u94 94),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4266 u84 84),Z5290⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5789,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1887,(R u109 Z3134 109),(R Z4783 u72 72)⟩,⟨⟨(R u107 Z548 107),(R Z6945 u128 128),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u43 Z2213 43),Z3522,(R Z4934 u124 124)⟩,⟨⟨(R u86 Z1077 86),(R Z7277 u128 128),(R u86 Z1077 86),(R u86 Z1077 86)⟩,(R u113 Z2507 113),(R (R Z3988 u72 72) u84 84),(R (R Z5145 u78 78) u124 124)⟩,⟨⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R Z7587 u128 128),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,(R Z2759 u22 22),Z4448,(R (R Z5348 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5519 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1585,(R Z7726 u128 128),Z1585,Z1585⟩,Z2848,Z4668⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z6140 u95 95),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R Z2017 u47 47),(R Z3234 u47 47),(R (R Z4834 u72 72) u120 120)⟩,⟨⟨Z688,Z7071,Z688,Z688⟩,(R u48 (R u43 Z2249 43) 48),Z3708,(R (R Z5069 u78 78) u120 120)⟩,⟨⟨Z1255,(R Z7455 u94 94),Z1255,Z1255⟩,(R u49 Z2532 49),(R Z4138 u78 78),(R Z5196 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5583 u87 87) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1777,(R (R Z7786 u94 94) u128 128),Z1777,Z1777⟩,Z2990,(R Z4745 u72 72)⟩,⟨⟨(R u16 Z358 16),(R Z6620 u95 95),(R u16 Z358 16),(R u16 Z358 16)⟩,(R u48 Z2057 48),(R u48 Z3281 48),(R Z4876 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7172 u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2323 109),Z3818,(R (R Z5103 u78 78) u87 87)⟩,⟨⟨Z1315,Z7496,Z1315,Z1315⟩,(R u113 Z2605 113),Z4206,(R Z5244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5685,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1870,Z3073,(R (R Z4766 u72 72) u78 78)⟩,⟨⟨(R Z506 u78 78),(R Z6853 u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R (R Z2101 u72 72) u112 112) u120 120),Z3437,(R (R Z4907 u78 78) u87 87)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z7240 u95 95),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u109 Z2361 109),Z3876,(R Z5126 u78 78)⟩,⟨⟨Z1371,(R Z7541 u95 95),Z1371,Z1371⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4298 u84 84) u120 120),(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5832 u120 120) u124 124),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u109 Z1918 109),(R u109 Z3143 109),(R (R Z4788 u72 72) u84 84)⟩,⟨⟨(R u107 Z558 107),Z6955,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u107 Z2228 107),Z3557,Z4980⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),(R Z7402 u94 94),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,(R u113 Z2511 113),(R Z4004 u72 72),(R (R Z5161 u78 78) u120 120)⟩,⟨⟨Z1471,(R Z7602 u94 94),Z1471,Z1471⟩,(R u86 Z2780 86),Z4470,(R Z5362 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5395 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z7697 u94 94) u95 95),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,Z2827,(R Z4500 u120 120)⟩,⟨⟨(R u65 Z221 65),(R (R Z5870 u120 120) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1962,Z3181,(R (R Z4798 u72 72) u84 84)⟩,⟨⟨(R u92 Z611 92),(R (R Z7001 u94 94) u95 95),(R u92 Z611 92),(R u92 Z611 92)⟩,(R u107 Z2235 107),Z3591,(R Z5009 u124 124)⟩,⟨⟨Z1159,Z7412,Z1159,Z1159⟩,(R u113 Z2516 113),(R Z4042 u72 72),(R (R Z5180 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5560 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1591,(R (R Z7772 u94 94) u95 95),Z1591,Z1591⟩,(R Z2865 u24 24),(R Z4724 u124 124)⟩,⟨⟨Z321,(R Z6372 u95 95),Z321,Z321⟩,Z2044,(R (R Z3261 u95 95) u128 128),(R (R Z4845 u72 72) u120 120)⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z7096,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,(R u107 Z2277 107),Z3759,(R (R Z5075 u78 78) u84 84)⟩,⟨⟨Z1286,(R (R Z7460 u94 94) u128 128),Z1286,Z1286⟩,(R u113 Z2553 113),(R Z4148 u78 78),(R Z5206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5595 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u107 Z1815 107),(R (R Z7793 u94 94) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2998 u124 124),(R (R Z4751 u72 72) u78 78)⟩,⟨⟨Z406,(R Z6739 u94 94),Z406,Z406⟩,Z2062,Z3352,(R (R Z4891 u72 72) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7198,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2328 109),Z3830,(R (R (R Z5111 u78 78) u87 87) u120 120)⟩,⟨⟨Z1326,Z7518,Z1326,Z1326⟩,Z2637,(R Z4240 u120 120),Z5256⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5721 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1879,(R Z3078 u28 28),(R Z4772 u72 72)⟩,⟨⟨(R Z511 u78 78),Z6910,(R Z511 u78 78),(R Z511 u78 78)⟩,Z2155,Z3496,(R (R Z4917 u78 78) u120 120)⟩,⟨⟨Z999,(R Z7259 u94 94),Z999,Z999⟩,(R u48 (R Z2456 u47 47) 48),Z3884,(R (R Z5134 u78 78) u120 120)⟩,⟨⟨(R Z1385 u28 28),(R Z7566 u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2708 113),(R (R Z4408 u87 87) u120 120),(R (R Z5329 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5414 u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1529,(R (R Z7704 u94 94) u128 128),Z1529,Z1529⟩,(R (R Z2837 u87 87) u120 120),(R Z4538 u120 120)⟩,⟨⟨Z262,Z6008,Z262,Z262⟩,Z1988,(R (R Z3206 u94 94) u128 128),(R (R (R Z4822 u72 72) u87 87) u120 120)⟩,⟨⟨(R u109 Z657 109),(R Z7005 u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z2239 107),Z3604,(R Z5054 u124 124)⟩,⟨⟨Z1163,(R Z7436 u95 95),Z1163,Z1163⟩,Z2522,(R Z4060 u84 84),(R (R Z5188 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5565 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7776 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2946,(R (R Z4735 u72 72) u84 84)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z6586 u94 94),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z2050,(R u48 Z3267 48),(R (R Z4855 u72 72) u120 120)⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z7124,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,(R u109 Z2313 109),Z3769,(R (R Z5080 u78 78) u84 84)⟩,⟨⟨Z1304,(R (R Z7467 u95 95) u128 128),Z1304,Z1304⟩,(R u113 Z2558 113),(R (R Z4176 u78 78) u120 120),(R Z5228 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5647 u120 120) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1837,(R (R Z7817 u95 95) u128 128),Z1837,Z1837⟩,(R u43 Z3018 43),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨Z459,(R Z6809 u94 94),Z459,Z459⟩,(R u48 Z2066 48),Z3372,(R (R Z4899 u72 72) u120 120)⟩,⟨⟨(R Z908 u22 22),Z7208,(R Z908 u22 22),(R Z908 u22 22)⟩,(R u48 (R u45 Z2332 45) 48),Z3860,(R Z5115 u78 78)⟩,⟨⟨(R u92 Z1336 92),(R Z7532 u94 94),(R u92 Z1336 92),(R u92 Z1336 92)⟩,Z2648,(R (R Z4258 u84 84) u87 87),Z5266⟩⟩,⟨⟨⟨Z164,(R Z5749 u120 120),Z164,Z164⟩,Z1884,(R u45 Z3117 45),(R (R Z4780 u72 72) u120 120)⟩,⟨⟨(R u107 Z542 107),Z6932,(R u107 Z542 107),(R u107 Z542 107)⟩,Z2203,Z3517,(R Z4921 u84 84)⟩,⟨⟨(R Z1065 u22 22),(R (R Z7264 u94 94) u128 128),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u49 Z2499 49),(R (R Z3979 u72 72) u78 78),(R Z5140 u78 78)⟩,⟨⟨(R u96 (R u92 Z1440 92) 96),Z7583,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,Z2748,Z4428,(R Z5341 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5513 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1543 u22 22) u32 32),(R (R Z7711 u95 95) u128 128),(R (R Z1543 u22 22) u32 32),(R (R Z1543 u22 22) u32 32)⟩,Z2843,(R Z4636 u120 120)⟩,⟨⟨(R Z271 u22 22),Z6092,(R Z271 u22 22),(R Z271 u22 22)⟩,Z1994,Z3211,(R Z4827 u72 72)⟩,⟨⟨(R u16 Z682 16),(R Z7011 u95 95),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u43 Z2245 43),Z3641,(R Z5061 u78 78)⟩,⟨⟨Z1167,Z7442,Z1167,Z1167⟩,(R u49 Z2526 49),(R Z4112 u124 124),(R Z5192 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5574 u87 87) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1756,(R Z7782 u94 94),Z1756,Z1756⟩,Z2965,(R Z4740 u72 72)⟩,⟨⟨Z354,(R (R Z6598 u94 94) u128 128),Z354,Z354⟩,(R u48 Z2054 48),Z3275,(R Z4869 u72 72)⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z7141 u94 94),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,(R u109 Z2317 109),Z3813,(R (R Z5086 u78 78) u84 84)⟩,⟨⟨Z1312,(R Z7492 u94 94),Z1312,Z1312⟩,(R u49 Z2588 49),(R Z4184 u78 78),(R Z5234 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5651 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1856,(R u107 Z3045 107),(R (R Z4762 u72 72) u78 78)⟩,⟨⟨Z489,(R Z6850 u94 94),Z489,Z489⟩,Z2076,Z3380,(R Z4903 u72 72)⟩,⟨⟨Z941,Z7216,Z941,Z941⟩,(R u45 Z2337 45),Z3868,(R (R Z5123 u78 78) u120 120)⟩,⟨⟨(R u92 Z1349 92),(R Z7536 u94 94),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R (R Z2677 u84 84) u120 120),(R Z4268 u84 84),(R (R Z5307 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5792 u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1888,(R u109 Z3137 109),(R (R (R Z4785 u72 72) u84 84) u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z6950 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u43 Z2222 43),Z3524,Z4935⟩,⟨⟨(R Z1094 u87 87),(R Z7282 u128 128),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u113 Z2508 113),(R Z3998 u72 72),(R Z5146 u78 78)⟩,⟨⟨Z1466,(R (R Z7597 u94 94) u95 95),Z1466,Z1466⟩,(R u86 Z2769 86),(R Z4454 u120 120),(R (R Z5349 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5520 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1587,(R Z7732 u128 128),Z1587,Z1587⟩,Z2851,Z4672⟩,⟨⟨Z300,Z6156,Z300,Z300⟩,(R Z2020 u47 47),(R Z3236 u47 47),(R (R Z4835 u72 72) u124 124)⟩,⟨⟨Z724,(R Z7073 u94 94),Z724,Z724⟩,(R u43 Z2250 43),Z3710,(R (R Z5070 u78 78) u124 124)⟩,⟨⟨Z1275,(R Z7456 u94 94),Z1275,Z1275⟩,(R u113 Z2549 113),(R Z4140 u78 78),(R Z5197 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5584 u87 87) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1780,(R Z7787 u94 94),Z1780,Z1780⟩,Z2991,(R (R Z4747 u72 72) u120 120)⟩,⟨⟨(R u16 Z364 16),(R (R Z6626 u95 95) u128 128),(R u16 Z364 16),(R u16 Z364 16)⟩,(R u48 Z2058 48),Z3317,(R (R Z4879 u72 72) u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7191,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z2324 109),Z3820,(R (R Z5104 u78 78) u87 87)⟩,⟨⟨Z1316,(R Z7513 u94 94),Z1316,Z1316⟩,(R u113 Z2612 113),Z4208,Z5245⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5695 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1873,(R Z3074 u28 28),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨(R Z507 u78 78),(R (R Z6855 u94 94) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u45 (R u43 Z2103 43) 45),Z3488,(R Z4908 u78 78)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7243,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u109 Z2363 109),Z3880,(R Z5127 u78 78)⟩,⟨⟨(R Z1381 u28 28),(R (R Z7545 u95 95) u128 128),(R Z1381 u28 28),(R Z1381 u28 28)⟩,Z2681,(R (R Z4302 u84 84) u124 124),(R Z5311 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5834 u120 120),Z194,Z194⟩,Z1943,(R u109 Z3145 109),(R (R Z4790 u72 72) u84 84)⟩,⟨⟨Z565,(R Z6958 u128 128),Z565,Z565⟩,(R u107 Z2229 107),Z3569,Z4989⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R Z7403 u95 95),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,(R u113 Z2512 113),(R Z4006 u72 72),(R (R Z5162 u78 78) u124 124)⟩,⟨⟨Z1477,(R Z7603 u94 94),Z1477,Z1477⟩,Z2795,Z4472,(R Z5367 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5405 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z7700 u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,Z2830,(R Z4502 u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z5871 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1981,Z3182,(R (R Z4814 u72 72) u87 87)⟩,⟨⟨(R Z613 u80 80),(R Z7002 u94 94),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u107 Z2236 107),Z3598,(R Z5032 u120 120)⟩,⟨⟨Z1160,(R Z7414 u94 94),Z1160,Z1160⟩,(R u113 Z2518 113),(R Z4044 u72 72),(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5562 u87 87) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1592,(R (R Z7773 u94 94) u95 95),Z1592,Z1592⟩,(R u113 Z2928 113),(R Z4728 u124 124)⟩,⟨⟨Z323,(R Z6420 u95 95),Z323,Z323⟩,Z2046,(R (R Z3262 u95 95) u128 128),(R (R Z4846 u72 72) u124 124)⟩,⟨⟨(R Z776 u95 95),(R Z7098 u94 94),(R Z776 u95 95),(R Z776 u95 95)⟩,(R u45 Z2299 45),Z3760,(R (R Z5076 u78 78) u84 84)⟩,⟨⟨Z1287,(R Z7461 u95 95),Z1287,Z1287⟩,(R u113 Z2554 113),(R Z4156 u78 78),(R Z5207 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u107 Z1818 107),(R (R Z7795 u94 94) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2999,(R (R (R Z4752 u72 72) u78 78) u84 84)⟩,⟨⟨(R u1 Z414 1),(R Z6784 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u48 Z2063 48),Z3353,(R Z4892 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7200,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2329,Z3854,(R (R (R Z5112 u78 78) u87 87) u124 124)⟩,⟨⟨Z1327,Z7520,Z1327,Z1327⟩,Z2645,(R Z4244 u124 124),Z5257⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5734 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1880,Z3105,(R Z4773 u72 72)⟩,⟨⟨Z512,Z6912,Z512,Z512⟩,Z2176,Z3498,(R (R Z4918 u78 78) u124 124)⟩,⟨⟨Z1005,(R Z7260 u94 94),Z1005,Z1005⟩,(R u49 Z2490 49),Z3885,(R (R Z5135 u78 78) u124 124)⟩,⟨⟨(R u92 Z1388 92),(R Z7579 u94 94),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u113 Z2718 113),Z4422,(R (R (R Z5336 u84 84) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5415 u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1538,(R Z7706 u95 95),Z1538,Z1538⟩,(R (R Z2838 u87 87) u120 120),(R Z4542 u124 124)⟩,⟨⟨(R Z268 u22 22),Z6016,(R Z268 u22 22),(R Z268 u22 22)⟩,Z1990,(R (R Z3207 u94 94) u128 128),(R (R (R Z4823 u72 72) u87 87) u124 124)⟩,⟨⟨(R u109 Z659 109),(R Z7006 u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z2240 107),Z3613,(R (R Z5057 u78 78) u84 84)⟩,⟨⟨Z1164,Z7438,Z1164,Z1164⟩,(R u49 Z2523 49),Z4080,(R (R Z5189 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5568 u87 87) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7777 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2958,(R (R Z4737 u72 72) u87 87)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z6588 u94 94),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u48 Z2051 48),Z3269,(R (R Z4856 u72 72) u124 124)⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z7127 u128 128),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,(R u109 Z2314 109),Z3795,(R (R Z5082 u78 78) u84 84)⟩,⟨⟨Z1305,Z7474,Z1305,Z1305⟩,Z2574,(R (R Z4180 u78 78) u124 124),(R (R Z5231 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5648 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1849,Z7818,Z1849,Z1849⟩,(R u107 Z3037 107),(R (R Z4757 u72 72) u78 78)⟩,⟨⟨Z469,Z6834,Z469,Z469⟩,(R u48 Z2067 48),Z3373,(R (R Z4900 u72 72) u120 120)⟩,⟨⟨(R u86 Z927 86),Z7210,(R u86 Z927 86),(R u86 Z927 86)⟩,(R u48 (R u45 Z2333 45) 48),Z3861,(R Z5116 u78 78)⟩,⟨⟨(R u92 Z1337 92),(R Z7533 u94 94),(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2651,(R Z4262 u84 84),(R Z5281 u120 120)⟩⟩,⟨⟨⟨Z176,(R Z5750 u124 124),Z176,Z176⟩,Z1885,(R u45 Z3119 45),(R (R Z4781 u72 72) u124 124)⟩,⟨⟨(R u107 Z545 107),Z6935,(R u107 Z545 107),(R u107 Z545 107)⟩,Z2204,Z3519,Z4924⟩,⟨⟨(R Z1067 u22 22),(R Z7267 u95 95),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u49 Z2505 49),(R (R Z3980 u72 72) u78 78),(R Z5142 u78 78)⟩,⟨⟨(R u96 (R u92 Z1445 92) 96),Z7584,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,(R Z2756 u22 22),Z4438,(R Z5344 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5517 u87 87) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1545 u22 22) u32 32),Z7718,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,Z2845,Z4652⟩,⟨⟨(R Z272 u22 22),Z6120,(R Z272 u22 22),(R Z272 u22 22)⟩,Z1995,Z3220,(R Z4831 u72 72)⟩,⟨⟨(R u16 Z683 16),(R Z7030 u128 128),(R u16 Z683 16),(R u16 Z683 16)⟩,(R u48 (R u43 Z2247 43) 48),Z3654,(R Z5062 u78 78)⟩,⟨⟨Z1168,(R Z7443 u128 128),Z1168,Z1168⟩,(R u49 Z2528 49),(R Z4124 u78 78),(R (R Z5194 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5581 u87 87) u120 120) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1768,(R Z7783 u94 94),Z1768,Z1768⟩,Z2978,(R Z4743 u72 72)⟩,⟨⟨(R u16 Z355 16),(R (R Z6600 u94 94) u128 128),(R u16 Z355 16),(R u16 Z355 16)⟩,Z2055,(R u48 Z3276 48),(R (R Z4872 u72 72) u120 120)⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (R Z7144 u94 94) u128 128),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,(R u109 Z2320 109),Z3816,(R (R Z5087 u78 78) u84 84)⟩,⟨⟨Z1313,(R Z7493 u95 95),Z1313,Z1313⟩,(R u113 Z2602 113),(R Z4188 u78 78),Z5235⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5659 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1858,(R Z3047 u124 124),(R (R (R Z4764 u72 72) u78 78) u120 120)⟩,⟨⟨Z500,(R Z6851 u94 94),Z500,Z500⟩,(R (R (R Z2099 u72 72) u112 112) u120 120),Z3388,(R Z4904 u78 78)⟩,⟨⟨Z959,(R Z7219 u95 95),Z959,Z959⟩,(R u45 Z2339 45),Z3874,(R (R Z5124 u78 78) u124 124)⟩,⟨⟨Z1353,(R (R Z7538 u94 94) u128 128),Z1353,Z1353⟩,(R (R Z2678 u84 84) u124 124),(R Z4270 u84 84),(R Z5308 u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5798 u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1889,(R u109 Z3139 109),(R (R Z4786 u72 72) u84 84)⟩,⟨⟨(R u107 Z556 107),Z6953,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u43 Z2224 43),Z3525,(R (R Z4948 u84 84) u120 120)⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),Z7398,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,(R u113 Z2509 113),(R Z4000 u72 72),(R Z5147 u78 78)⟩,⟨⟨Z1467,(R Z7600 u94 94),Z1467,Z1467⟩,Z2777,(R Z4456 u120 120),(R Z5350 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5525 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1588,(R (R Z7769 u94 94) u95 95),Z1588,Z1588⟩,Z2852,(R Z4680 u120 120)⟩,⟨⟨Z308,Z6160,Z308,Z308⟩,Z2032,(R Z3237 u47 47),(R Z4836 u72 72)⟩,⟨⟨(R u16 Z732 16),(R Z7074 u95 95),(R u16 Z732 16),(R u16 Z732 16)⟩,(R u43 Z2252 43),Z3733,(R Z5071 u78 78)⟩,⟨⟨Z1276,(R Z7457 u94 94),Z1276,Z1276⟩,(R u113 Z2550 113),(R Z4142 u78 78),(R Z5199 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5585 u87 87) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1781,(R Z7788 u94 94),Z1781,Z1781⟩,(R Z2994 u124 124),(R (R Z4748 u72 72) u124 124)⟩,⟨⟨Z366,(R (R Z6628 u95 95) u128 128),Z366,Z366⟩,Z2059,Z3321,(R (R Z4885 u72 72) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7193 u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2325 109),Z3823,(R (R Z5107 u78 78) u87 87)⟩,⟨⟨Z1317,(R Z7514 u95 95),Z1317,Z1317⟩,(R u113 Z2614 113),Z4212,Z5246⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5702 u120 120) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1875,(R Z3075 u28 28),(R (R Z4768 u72 72) u84 84)⟩,⟨⟨(R Z508 u78 78),(R Z6892 u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u109 (R u107 Z2129 107) 109),Z3491,(R Z4909 u78 78)⟩,⟨⟨(R Z986 u84 84),Z7244,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 (R u107 Z2419 107) 109),Z3881,(R Z5129 u78 78)⟩,⟨⟨(R Z1382 u28 28),Z7547,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2682 49),(R Z4370 u87 87),Z5312⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5857 u120 120) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1955,(R u109 Z3147 109),(R (R (R Z4795 u72 72) u84 84) u120 120)⟩,⟨⟨(R Z589 u28 28),(R Z6962 u94 94),(R Z589 u28 28),(R Z589 u28 28)⟩,(R u107 Z2230 107),Z3572,Z4991⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),Z7404,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,(R u113 Z2513 113),(R Z4008 u72 72),(R Z5165 u78 78)⟩,⟨⟨Z1489,(R (R Z7604 u94 94) u128 128),Z1489,Z1489⟩,Z2796,Z4482,(R Z5371 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5412 u84 84) u120 120) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1525,(R Z7701 u94 94),Z1525,Z1525⟩,(R (R Z2835 u87 87) u120 120),(R Z4504 u124 124)⟩,⟨⟨(R u65 Z232 65),(R Z5872 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1982,Z3201,(R (R Z4815 u72 72) u87 87)⟩,⟨⟨Z618,(R Z7003 u94 94),Z618,Z618⟩,(R u107 Z2237 107),Z3601,(R Z5044 u124 124)⟩,⟨⟨Z1161,(R Z7415 u95 95),Z1161,Z1161⟩,(R u113 Z2520 113),(R Z4046 u72 72),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5563 u87 87) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7774 u94 94) u95 95),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2934 113),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨Z341,Z6440,Z341,Z341⟩,Z2048,(R Z3263 u95 95),(R Z4847 u72 72)⟩,⟨⟨(R u16 Z778 16),(R Z7120 u95 95),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u45 Z2300 45),Z3762,(R (R Z5077 u78 78) u84 84)⟩,⟨⟨Z1301,(R Z7462 u95 95),Z1301,Z1301⟩,(R u113 Z2556 113),(R Z4164 u78 78),(R Z5222 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5629 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u107 Z1827 107),(R (R Z7796 u94 94) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u43 Z3005 43),(R (R (R Z4754 u72 72) u78 78) u87 87)⟩,⟨⟨(R u65 Z440 65),Z6795,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u48 Z2064 48),Z3357,(R Z4893 u72 72)⟩,⟨⟨(R Z905 u22 22),(R Z7201 u128 128),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u48 (R u45 Z2330 45) 48),Z3858,(R (R Z5113 u78 78) u87 87)⟩,⟨⟨(R Z1330 u28 28),(R Z7521 u128 128),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2646,Z4248,Z5262⟩⟩,⟨⟨⟨Z141,(R (R Z5747 u120 120) u124 124),Z141,Z141⟩,Z1881,(R u45 Z3108 45),(R Z4775 u72 72)⟩,⟨⟨(R u43 Z522 43),Z6913,(R u43 Z522 43),(R u43 Z522 43)⟩,Z2178,Z3500,(R Z4919 u78 78)⟩,⟨⟨(R Z1063 u22 22),(R Z7261 u94 94),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u49 Z2491 49),(R Z3974 u72 72),(R Z5136 u78 78)⟩,⟨⟨(R u92 Z1394 92),(R Z7580 u95 95),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u113 Z2719 113),Z4424,(R (R Z5339 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5416 u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1540 u22 22) u32 32),(R Z7707 u95 95),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,Z2841,(R Z4544 u124 124)⟩,⟨⟨Z269,(R Z6070 u95 95),Z269,Z269⟩,Z1992,(R (R Z3208 u94 94) u128 128),(R (R Z4825 u72 72) u87 87)⟩,⟨⟨(R u109 Z660 109),(R (R Z7008 u94 94) u128 128),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u107 Z2241 107),Z3635,(R (R Z5059 u78 78) u87 87)⟩,⟨⟨Z1165,Z7439,Z1165,Z1165⟩,(R u49 Z2524 49),Z4096,(R (R Z5190 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5571 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1731,(R Z7778 u94 94),Z1731,Z1731⟩,Z2959,(R Z4738 u72 72)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z6590 u94 94),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z2052,(R u48 Z3270 48),(R Z4857 u72 72)⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (R Z7137 u94 94) u95 95),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,(R u109 Z2315 109),Z3800,(R (R (R Z5084 u78 78) u84 84) u120 120)⟩,⟨⟨Z1306,(R Z7488 u128 128),Z1306,Z1306⟩,(R u49 Z2576 49),(R Z4181 u78 78),(R (R Z5232 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5649 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1850,(R u107 Z3042 107),(R (R Z4760 u72 72) u78 78)⟩,⟨⟨Z475,(R (R Z6848 u94 94) u95 95),Z475,Z475⟩,Z2068,Z3375,(R (R Z4901 u72 72) u124 124)⟩,⟨⟨(R Z933 u84 84),Z7211,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u45 Z2335 45),Z3863,(R Z5119 u78 78)⟩,⟨⟨(R u92 Z1347 92),(R Z7534 u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R (R Z2675 u120 120) u124 124),(R Z4264 u84 84),(R Z5282 u124 124)⟩⟩,⟨⟨⟨Z182,(R Z5751 u124 124),Z182,Z182⟩,Z1886,(R u45 Z3121 45),(R Z4782 u72 72)⟩,⟨⟨(R u107 Z547 107),(R Z6937 u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,Z2205,Z3521,Z4926⟩,⟨⟨(R u86 Z1076 86),(R (R Z7271 u95 95) u128 128),(R u86 Z1076 86),(R u86 Z1076 86)⟩,(R u113 Z2506 113),(R Z3984 u72 72),(R (R Z5144 u78 78) u120 120)⟩,⟨⟨(R u96 (R u92 Z1451 92) 96),Z7586,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,(R Z2757 u22 22),Z4444,(R Z5346 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5518 u87 87) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1583,Z7723,Z1583,Z1583⟩,Z2846,(R Z4664 u124 124)⟩,⟨⟨(R Z273 u22 22),(R Z6136 u94 94),(R Z273 u22 22),(R Z273 u22 22)⟩,Z2006,(R Z3232 u47 47),(R Z4832 u72 72)⟩,⟨⟨(R u16 Z685 16),Z7068,(R u16 Z685 16),(R u16 Z685 16)⟩,(R u48 (R u43 Z2248 43) 48),Z3684,(R Z5067 u78 78)⟩,⟨⟨Z1254,(R (R Z7453 u94 94) u95 95),Z1254,Z1254⟩,(R u49 Z2529 49),(R (R Z4128 u78 78) u84 84),(R Z5195 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5582 u87 87) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1771,(R Z7784 u94 94),Z1771,Z1771⟩,Z2989,(R Z4744 u72 72)⟩,⟨⟨Z357,(R Z6616 u95 95),Z357,Z357⟩,Z2056,(R u48 Z3278 48),(R (R Z4873 u72 72) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7149 u95 95),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2321 109),Z3817,(R (R Z5102 u78 78) u87 87)⟩,⟨⟨Z1314,Z7494,Z1314,Z1314⟩,(R u113 Z2604 113),(R Z4192 u84 84),Z5236⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5681,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1869,Z3063,(R (R (R Z4765 u72 72) u78 78) u124 124)⟩,⟨⟨Z501,(R Z6852 u94 94),Z501,Z501⟩,(R (R (R Z2100 u72 72) u112 112) u120 120),Z3390,(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z7239 u94 94),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u109 Z2360 109),Z3875,(R Z5125 u78 78)⟩,⟨⟨(R Z1358 u94 94),(R Z7540 u95 95),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4288 u84 84),(R Z5309 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5819 u120 120),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u45 Z1892 45),(R u109 Z3141 109),(R (R Z4787 u72 72) u84 84)⟩,⟨⟨(R u107 Z557 107),Z6954,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u107 Z2227 107),Z3553,(R Z4950 u84 84)⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),Z7400,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,(R u113 Z2510 113),(R Z4002 u72 72),(R Z5157 u78 78)⟩,⟨⟨Z1468,(R Z7601 u94 94),Z1468,Z1468⟩,(R u86 Z2778 86),(R Z4458 u124 124),(R Z5352 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5535 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1589,(R (R Z7770 u94 94) u95 95),Z1589,Z1589⟩,Z2854,(R Z4716 u120 120)⟩,⟨⟨Z309,(R Z6168 u128 128),Z309,Z309⟩,Z2038,(R Z3258 u128 128),(R Z4838 u72 72)⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z7086 u94 94),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,(R u107 Z2270 107),Z3756,(R Z5072 u78 78)⟩,⟨⟨Z1279,(R Z7458 u94 94),Z1279,Z1279⟩,(R u113 Z2551 113),(R Z4144 u78 78),(R (R Z5204 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5586 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1782,(R (R Z7790 u94 94) u128 128),Z1782,Z1782⟩,(R Z2995 u124 124),(R Z4749 u72 72)⟩,⟨⟨(R u16 Z368 16),(R Z6722 u94 94),(R u16 Z368 16),(R u16 Z368 16)⟩,(R u48 Z2060 48),Z3322,(R Z4887 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7196,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2326 109),Z3825,(R (R Z5108 u78 78) u87 87)⟩,⟨⟨Z1324,Z7516,Z1324,Z1324⟩,(R u113 Z2616 113),Z4224,Z5247⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5707,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1876,(R Z3076 u28 28),(R (R Z4770 u72 72) u87 87)⟩,⟨⟨Z509,Z6902,Z509,Z509⟩,(R u109 (R u107 Z2139 107) 109),Z3493,(R Z4910 u78 78)⟩,⟨⟨Z992,Z7246,Z992,Z992⟩,(R u109 (R u107 Z2420 107) 109),Z3882,(R Z5130 u78 78)⟩,⟨⟨(R Z1383 u28 28),Z7557,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2688 49),(R Z4378 u87 87),(R (R Z5327 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5858 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1956,Z3158,(R (R (R Z4796 u72 72) u84 84) u124 124)⟩,⟨⟨(R u92 Z599 92),(R Z6963 u95 95),(R u92 Z599 92),(R u92 Z599 92)⟩,(R u107 Z2233 107),Z3574,(R Z4999 u124 124)⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),Z7406,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,(R u113 Z2514 113),(R (R Z4036 u72 72) u120 120),(R (R Z5168 u78 78) u120 120)⟩,⟨⟨(R (R Z1513 u94 94) u95 95),(R Z7607 u95 95),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,Z2807,Z4488,(R Z5391 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15716 ok15716)
