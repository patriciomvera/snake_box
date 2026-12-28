import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s24640 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213345) (lf 3589) (lf 3589)) (node (lf 6589011471) (lf 7261196016713758) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663940) (lf 11700580406280) (lf 8177645701663940) (lf 8177645701663940)) (lf 66444011)) (node (node (lf 20208141) (lf 33337176088) (lf 20208141) (lf 20208141)) (node (lf 48064147) (lf 7471067179277356) (lf 48064147) (lf 48064147)) (node (lf 54894281) (lf 16240641856524) (lf 54894281) (lf 54894281)) (lf 66450165)) (node (node (lf 14955017) (lf 11566088993816) (lf 14955017) (lf 14955017)) (node (lf 33738815147) (lf 8883527583068206) (lf 33738815147) (lf 33738815147)) (node (lf 63051) (lf 16786644854798) (lf 63051) (lf 63051)) (lf 6849983639570143324)) (node (node (lf 15828877659782) (lf 14182002491416) (lf 15828877659782) (lf 15828877659782)) (node (lf 8740698681) (lf 8741144852742220) (lf 8740698681) (lf 8740698681)) (node (lf 30726757) (lf 16378886649904) (lf 30726757) (lf 30726757)) (lf 218399))) (node (node (node (lf 5509637) (lf 203117) (lf 5509637) (lf 5509637)) (node (lf 5444222897855679502) (lf 8739901728136222) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 10891856397) (lf 6908799584595976) (lf 10891856397) (lf 10891856397)) (lf 66969323)) (node (node (lf 14179607584394) (lf 15419379335208) (lf 14179607584394) (lf 14179607584394)) (node (lf 93751) (lf 7050091661656108) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 24729645068) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400503)) (node (node (lf 112794) (lf 12804386476056) (lf 112794) (lf 112794)) (node (lf 8740697655) (lf 8883528656810038) (lf 8740697655) (lf 8740697655)) (node (lf 25475661) (lf 8316178505166886) (lf 25475661) (lf 25475661)) (lf 6886012574026480702)) (node (node (lf 61166247) (lf 17482160576536) (lf 61166247) (lf 61166247)) (node (lf 25953923248) (lf 8954177916565600) (lf 25953923248) (lf 25953923248)) (node (lf 62771943) (lf 13493731358776) (lf 62771943) (lf 62771943)) (lf 213303))) (node (node (node (lf 43848327) (lf 215971) (lf 43848327) (lf 43848327)) (node (lf 32128196263) (lf 8948810281147432) (lf 32128196263) (lf 32128196263)) (node (lf 16247379040964) (lf 13487304640520) (lf 16247379040964) (lf 16247379040964)) (lf 62771921)) (node (node (lf 25101) (lf 15418957792832) (lf 25101) (lf 25101)) (node (lf 94777) (lf 8739766168229932) (lf 94777) (lf 94777)) (node (lf 111303) (lf 16245742149644) (lf 111303) (lf 111303)) (lf 6777925770114281528)) (node (node (lf 25443865) (lf 14179318126616) (lf 25443865) (lf 25443865)) (node (lf 8470158879) (lf 8950600208781376) (lf 8470158879) (lf 8470158879)) (node (lf 65119) (lf 6908254392180778) (lf 65119) (lf 65119)) (lf 17346916961)) (node (node (lf 25144679083) (lf 7048440515153950) (lf 25144679083) (lf 25144679083)) (node (lf 8036632798268098) (lf 33603132) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198025) (lf 15969252575292) (lf 61198025) (lf 61198025)) (lf 202053))) (node (node (node (lf 13766479907972) (lf 217471) (lf 13766479907972) (lf 13766479907972)) (node (lf 17064493) (lf 8950596987555880) (lf 17064493) (lf 17064493)) (node (lf 8389164252630158) (lf 11702186289164) (lf 8389164252630158) (lf 8389164252630158)) (lf 8813030826419378)) (node (node (lf 55913107) (lf 17482178690124) (lf 55913107) (lf 55913107)) (node (lf 25952612009) (lf 8738254608165934) (lf 25952612009) (lf 25952612009)) (node (lf 31769177) (lf 7331012858114062) (lf 31769177) (lf 31769177)) (lf 66451187)) (node (node (lf 117421) (lf 17478134029336) (lf 117421) (lf 117421)) (node (lf 25684700831) (lf 8953898743689280) (lf 25684700831) (lf 25684700831)) (node (lf 6381115388755739682) (lf 22850598954) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198925)) (node (node (lf 8199099917) (lf 7189590321421342) (lf 8199099917) (lf 8199099917)) (node (lf 14112034313) (lf 7328125834763272) (lf 14112034313) (lf 14112034313)) (node (lf 65919723) (lf 31977430076) (lf 65919723) (lf 65919723)) (lf 216399)))) (node (node (node (node (lf 69253) (lf 197987) (lf 69253) (lf 69253)) (node (lf 14911036967) (lf 8879677144858654) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663880) (lf 6486037360566280) (lf 8177645701663880) (lf 8177645701663880)) (lf 62245581)) (node (node (lf 20725263) (lf 13423693290526) (lf 20725263) (lf 20725263)) (node (lf 16655125669522) (lf 7049404466883628) (lf 16655125669522) (lf 16655125669522)) (node (lf 59089613) (lf 12668020744204) (lf 59089613) (lf 59089613)) (lf 66448101)) (node (node (lf 81563) (lf 12803044293656) (lf 81563) (lf 81563)) (node (lf 17205419660442) (lf 7894105623393334) (lf 17205419660442) (lf 17205419660442)) (node (lf 113355) (lf 12114507882516) (lf 113355) (lf 113355)) (lf 6849983638762731580)) (node (node (lf 7663276583) (lf 17343110479896) (lf 7663276583) (lf 7663276583)) (node (lf 17071665) (lf 8954175232211020) (lf 17071665) (lf 17071665)) (node (lf 61196997) (lf 8317004481071152) (lf 61196997) (lf 61196997)) (lf 208167))) (node (node (node (lf 18098693) (lf 205711) (lf 18098693) (lf 18098693)) (node (lf 32124526251) (lf 8951420279105566) (lf 32124526251) (lf 32124526251)) (node (lf 5984022775292528652) (lf 8597649457442824) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62770895)) (node (node (lf 7693) (lf 14182430317614) (lf 7693) (lf 7693)) (node (lf 5586648824694721558) (lf 7894516598079532) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 7755433910044820) (lf 31165806604) (lf 7755433910044820) (lf 7755433910044820)) (lf 66973367)) (node (node (lf 8138255) (lf 14178781253656) (lf 8138255) (lf 8138255)) (node (lf 8740695599) (lf 8950049647657018) (lf 8740695599) (lf 8740695599)) (node (lf 32815693) (lf 14315952306214) (lf 32815693) (lf 32815693)) (lf 34291441343)) (node (node (lf 48587433) (lf 15421642156056) (lf 48587433) (lf 48587433)) (node (lf 50688176) (lf 14527762571272) (lf 50688176) (lf 50688176)) (node (lf 62770887) (lf 16792278825016) (lf 62770887) (lf 62770887)) (lf 205113))) (node (node (node (lf 43855495) (lf 199555) (lf 43855495) (lf 43855495)) (node (lf 8386960926004390) (lf 7894103744345128) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853485732934) (lf 8599298724896776) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 62247601)) (node (node (lf 41481) (lf 17480969944128) (lf 41481) (lf 41481)) (node (lf 7664849433) (lf 8739903607184428) (lf 7664849433) (lf 7664849433)) (node (lf 114375) (lf 16799258171404) (lf 114375) (lf 114375)) (lf 33481405113)) (node (node (lf 33305) (lf 17340426115096) (lf 33305) (lf 33305)) (node (lf 5733016363415923758) (lf 8880506341988416) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 130783) (lf 12117478498346) (lf 130783) (lf 130783)) (lf 197891)) (node (node (lf 31590275755) (lf 6556134180149278) (lf 31590275755) (lf 31590275755)) (node (lf 8036632797480068) (lf 9776422983688) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196969) (lf 26340263996) (lf 61196969) (lf 61196969)) (lf 211273))) (node (node (node (lf 71179) (lf 26216517656) (lf 71179) (lf 71179)) (node (lf 46489257) (lf 8950871865464872) (lf 46489257) (lf 46489257)) (node (lf 13040393805) (lf 12116920650764) (lf 13040393805) (lf 13040393805)) (lf 16808995413)) (node (node (lf 77335) (lf 17345008171086) (lf 77335) (lf 77335)) (node (lf 65372857) (lf 8738941802938414) (lf 65372857) (lf 65372857)) (node (lf 31765017) (lf 13488094214158) (lf 31765017) (lf 31765017)) (lf 66975467)) (node (node (lf 13838868007) (lf 17066889341976) (lf 13838868007) (lf 13838868007)) (node (lf 34275686047) (lf 8880507415730248) (lf 34275686047) (lf 34275686047)) (node (lf 117443) (lf 8601227433662506) (lf 117443) (lf 117443)) (lf 199957)) (node (node (lf 14645748269) (lf 7190140077239326) (lf 14645748269) (lf 14645748269)) (node (lf 14114132489) (lf 7328538151626760) (lf 14114132489) (lf 14114132489)) (node (lf 62772939) (lf 16244136794180) (lf 62772939) (lf 62772939)) (lf 218453)))) (node (node (node (node (lf 75399) (lf 199017) (lf 75399) (lf 75399)) (node (lf 6319525391) (lf 8950595645378590) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 7330462296989704) (lf 54368971) (lf 54368971)) (lf 62233261)) (node (node (lf 27824823947) (lf 14044987168798) (lf 27824823947) (lf 27824823947)) (node (lf 91797) (lf 7893829403307052) (lf 91797) (lf 91797)) (node (lf 109267) (lf 16241447165964) (lf 109267) (lf 109267)) (lf 126583)) (node (node (lf 41760403) (lf 14177439071256) (lf 41760403) (lf 41760403)) (node (lf 16793237037) (lf 8879680366084150) (lf 16793237037) (lf 16793237037)) (node (lf 114331) (lf 19897808916) (lf 114331) (lf 114331)) (lf 34022746332)) (node (node (lf 14107824679) (lf 14595394670616) (lf 14107824679) (lf 14107824679)) (node (lf 17070641) (lf 8741145926484052) (lf 17070641) (lf 17070641)) (node (lf 121573) (lf 16241452439600) (lf 121573) (lf 121573)) (lf 207147))) (node (node (node (lf 76421) (lf 200053) (lf 76421) (lf 76421)) (node (lf 25682075279) (lf 8883525435584542) (lf 25682075279) (lf 25682075279)) (node (lf 28105348805) (lf 15961199507464) (lf 28105348805) (lf 28105348805)) (lf 62758575)) (node (node (lf 12852745) (lf 14182433463354) (lf 12852745) (lf 12852745)) (node (lf 25684176551) (lf 7472853885685804) (lf 25684176551) (lf 25684176551)) (node (lf 48729) (lf 33585164) (lf 48729) (lf 48729)) (lf 17345866345)) (node (node (lf 25677344399) (lf 17339889242136) (lf 25677344399) (lf 25677344399)) (node (lf 17062723119) (lf 8881879926227002) (lf 17062723119) (lf 17062723119)) (node (lf 115421) (lf 16789862905894) (lf 115421) (lf 115421)) (lf 17556546632894)) (node (node (lf 61174441) (lf 17072526508056) (lf 61174441) (lf 61174441)) (node (lf 104131) (lf 19092514318) (lf 104131) (lf 104131)) (node (lf 8671741968485542) (lf 16242526181432) (lf 8671741968485542) (lf 8671741968485542)) (lf 205117))) (node (node (node (lf 10760713) (lf 213919) (lf 10760713) (lf 10760713)) (node (lf 90673) (lf 8738940997632040) (lf 90673) (lf 90673)) (node (lf 6020685853350202382) (lf 8601222870259720) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 32005804208)) (node (node (lf 39660179) (lf 14595423774792) (lf 39660179) (lf 39660179)) (node (lf 16257413673) (lf 8951422158153772) (lf 16257413673) (lf 16257413673)) (node (lf 126615) (lf 8385307078052878) (lf 126615) (lf 126615)) (lf 8777846451450040)) (node (node (lf 20003) (lf 13217510218776) (lf 20003) (lf 20003)) (node (lf 34276212411) (lf 7895893671979072) (lf 34276212411) (lf 34276212411)) (node (lf 15491736383696) (lf 12667234316330) (lf 15491736383696) (lf 15491736383696)) (lf 203659)) (node (node (lf 16105367754923) (lf 7259821627168798) (lf 16105367754923) (lf 16105367754923)) (node (lf 52792967) (lf 18269345800) (lf 52792967) (lf 52792967)) (node (lf 61182633) (lf 16795500060732) (lf 61182633) (lf 61182633)) (lf 218441))) (node (node (node (lf 40705675) (lf 25786598936) (lf 40705675) (lf 40705675)) (node (lf 50684585) (lf 8881877510307880) (lf 50684585) (lf 50684585)) (node (lf 25469519) (lf 12117457523724) (lf 25469519) (lf 25469519)) (lf 13097123769010260)) (node (node (lf 14433815) (lf 17345813477460) (lf 14433815) (lf 14433815)) (node (lf 95803) (lf 7895341500241966) (lf 95803) (lf 95803)) (node (lf 59093705) (lf 16374323247118) (lf 59093705) (lf 59093705)) (lf 8954181570909370)) (node (node (lf 5299825684776764422) (lf 13768878748696) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34275679903) (lf 8881881805275208) (lf 34275679903) (lf 34275679903)) (node (lf 124651) (lf 6697698719199280) (lf 124651) (lf 124651)) (lf 213273)) (node (node (lf 46488235) (lf 7049677465744414) (lf 46488235) (lf 46488235)) (node (lf 5912387943877871624) (lf 6485350165793800) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8812479994762410) (lf 16795503224912) (lf 8812479994762410) (lf 8812479994762410)) (lf 217431)))) (node (node (node (node (lf 99987) (lf 207209) (lf 99987) (lf 99987)) (node (lf 8468057615) (lf 8739764289181726) (lf 8468057615) (lf 8468057615)) (node (lf 8247326714725514) (lf 12112915095560) (lf 8247326714725514) (lf 8247326714725514)) (lf 17074789935)) (node (node (lf 27829026447) (lf 17068644167710) (lf 27829026447) (lf 27829026447)) (node (lf 125625) (lf 7190416834196524) (lf 125625) (lf 125625)) (node (lf 109141) (lf 24711819276) (lf 109141) (lf 109141)) (lf 33353271)) (node (node (lf 49100427) (lf 17338547059736) (lf 49100427) (lf 49100427)) (node (lf 21732014455354) (lf 8951423500331062) (lf 21732014455354) (lf 21732014455354)) (node (lf 104091) (lf 12116923801638) (lf 104091) (lf 104091)) (lf 130687)) (node (node (lf 14105727497) (lf 17481623703576) (lf 14105727497) (lf 14105727497)) (node (lf 33849913) (lf 8953901428043860) (lf 33849913) (lf 33849913)) (node (lf 118375) (lf 13080624921650) (lf 118375) (lf 118375)) (lf 197939))) (node (node (node (lf 10228231) (lf 203659) (lf 10228231) (lf 10228231)) (node (lf 25681548943) (lf 6767379195386920) (lf 25681548943) (lf 25681548943)) (node (lf 15146256012484) (lf 18287196168) (lf 15146256012484) (lf 15146256012484)) (lf 8953285932850350)) (node (node (lf 21258767) (lf 14044996081728) (lf 21258767) (lf 21258767)) (node (lf 8668436978558102) (lf 8950597524426796) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 60951) (lf 16244131530764) (lf 60951) (lf 60951)) (lf 6777925770117435480)) (node (node (lf 15281266961550) (lf 12804923349016) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062196791) (lf 7261750335934528) (lf 17062196791) (lf 17062196791)) (node (lf 113357) (lf 16240110262310) (lf 113357) (lf 113357)) (lf 17347443265)) (node (node (lf 7931189803) (lf 17488066179096) (lf 7931189803) (lf 7931189803)) (node (lf 5840189336398889988) (lf 29976756272) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408839208) (lf 16243326221372) (lf 12674634408839208) (lf 12674634408839208)) (lf 220481))) (node (node (node (lf 4758337233296296964) (lf 210303) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 12869161) (lf 7261747114709032) (lf 12869161) (lf 12869161)) (node (lf 32132404879) (lf 12113699413004) (lf 32132404879) (lf 32132404879)) (lf 124531)) (node (node (lf 9716662359303172) (lf 17481641819208) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 10985778093510680) (lf 8883527314632748) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 23374409) (lf 6697144399978510) (lf 23374409) (lf 23374409)) (lf 33356411)) (node (node (lf 60119721) (lf 14591904996376) (lf 60119721) (lf 60119721)) (node (lf 25954180767) (lf 8741143242129472) (lf 25954180767) (lf 25954180767)) (node (lf 30257295568) (lf 15965762910250) (lf 30257295568) (lf 30257295568)) (lf 222127)) (node (node (lf 88621) (lf 8878302755313694) (lf 88621) (lf 88621)) (node (lf 102985) (lf 5991119685426184) (lf 102985) (lf 102985)) (node (lf 29153899) (lf 16798721298492) (lf 29153899) (lf 29153899)) (lf 218445))) (node (node (node (lf 53302923) (lf 27431573528) (lf 53302923) (lf 53302923)) (node (lf 10774259678340642) (lf 8954170400372776) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 25469513) (lf 13079533868044) (lf 25469513) (lf 25469513)) (lf 34021435093)) (node (node (lf 48053911) (lf 17484863044704) (lf 48053911) (lf 48053911)) (node (lf 8202774043) (lf 7895891256059950) (lf 8202774043) (lf 8202774043)) (node (lf 48733) (lf 7331837491841038) (lf 48733) (lf 48733)) (lf 17346914877)) (node (node (lf 31052357287) (lf 17067426214936) (lf 31052357287) (lf 31052357287)) (node (lf 8950050334530718) (lf 7895482965728332) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 117349) (lf 13492657616944) (lf 117349) (lf 117349)) (lf 210207)) (node (node (lf 31721609898) (lf 8879264827995166) (lf 31721609898) (lf 31721609898)) (node (lf 29178038921) (lf 8174200038640648) (lf 29178038921) (lf 29178038921)) (node (lf 12815647313021004) (lf 16799261321324) (lf 12815647313021004) (lf 12815647313021004)) (lf 215387))))) (node (node (node (node (node (lf 5639) (lf 215393) (lf 5639) (lf 5639)) (node (lf 14911036971) (lf 7472302250819614) (lf 14911036971) (lf 14911036971)) (node (lf 7614145052117128) (lf 6696731277808648) (lf 7614145052117128) (lf 7614145052117128)) (lf 62248653)) (node (node (lf 9434640309031940) (lf 33874049048) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 63794867) (lf 7893279647489068) (lf 63794867) (lf 63794867)) (node (lf 59089615) (lf 16790399767564) (lf 59089615) (lf 59089615)) (lf 65399525)) (node (node (lf 5047131659050690568) (lf 11840967949336) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 13081846043802) (lf 8953896327770158) (lf 13081846043802) (lf 13081846043802)) (node (lf 6237280849675981850) (lf 11427313110036) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 6849983639570143292)) (node (node (lf 15829951401606) (lf 14594320924696) (lf 15829951401606) (lf 15829951401606)) (node (lf 17071677) (lf 8881882342146124) (lf 17071677) (lf 17071677)) (node (lf 28625477) (lf 16791205083184) (lf 28625477) (lf 28625477)) (lf 197927))) (node (node (node (lf 18092549) (lf 204141) (lf 18092549) (lf 18092549)) (node (lf 23802500775) (lf 8880639217540126) (lf 23802500775) (lf 23802500775)) (node (lf 14651005453) (lf 7331012052807688) (lf 14651005453) (lf 14651005453)) (lf 62772943)) (node (node (lf 14179607584390) (lf 15419380383788) (lf 14179607584390) (lf 14179607584390)) (node (lf 8470687283) (lf 7190829151060012) (lf 8470687283) (lf 8470687283)) (node (lf 6128982939130169364) (lf 25517651980) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 66973427)) (node (node (lf 57750676) (lf 13216704909336) (lf 57750676) (lf 57750676)) (node (lf 8740697647) (lf 8954172279420982) (lf 8740697647) (lf 8740697647)) (node (lf 32817757) (lf 8597653483974694) (lf 32817757) (lf 32817757)) (lf 6886012573489609790)) (node (node (lf 23800925833) (lf 14596199980056) (lf 23800925833) (lf 23800925833)) (node (lf 25953923248) (lf 8954181137791096) (lf 25953923248) (lf 25953923248)) (node (lf 64869095) (lf 14318368225336) (lf 64869095) (lf 64869095)) (lf 214327))) (node (node (node (lf 52236935) (lf 217465) (lf 52236935) (lf 52236935)) (node (lf 32123997839) (lf 6767928951204904) (lf 32123997839) (lf 32123997839)) (node (lf 106063) (lf 8177086256685064) (lf 106063) (lf 106063)) (lf 62771889)) (node (node (lf 41485) (lf 15419385626688) (lf 41485) (lf 41485)) (node (lf 8739122729) (lf 8880503657633836) (lf 8739122729) (lf 8739122729)) (node (lf 126681) (lf 27950882828) (lf 126681) (lf 126681)) (lf 6777925769845846072)) (node (node (lf 33311) (lf 14591636559896) (lf 33311) (lf 33311)) (node (lf 17062194735) (lf 7262025213843520) (lf 17062194735) (lf 17062194735)) (node (lf 48671) (lf 7330466860392490) (lf 48671) (lf 48671)) (lf 17346916929)) (node (node (lf 23533541003) (lf 7892865451577374) (lf 23533541003) (lf 23533541003)) (node (lf 7473132551373956) (lf 58523708) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197993) (lf 16244131530812) (lf 61197993) (lf 61197993)) (lf 204101))) (node (node (node (lf 13766479907972) (lf 219519) (lf 13766479907972) (lf 13766479907972)) (node (lf 17064489) (lf 7895340694935592) (lf 17064489) (lf 17064489)) (node (lf 8389164117101710) (lf 12114504722444) (lf 8389164117101710) (lf 8389164117101710)) (lf 125557)) (node (node (lf 76421) (lf 14596229081166) (lf 76421) (lf 76421)) (node (lf 33470902967) (lf 7894104549651502) (lf 33470902967) (lf 33470902967)) (node (lf 25473561) (lf 8316175283941390) (lf 25473561) (lf 25473561)) (lf 66451179)) (node (node (lf 117381) (lf 13218583964696) (lf 117381) (lf 117381)) (node (lf 34275686071) (lf 8954173621598272) (lf 34275686071) (lf 34275686071)) (node (lf 118501) (lf 8316591358901290) (lf 118501) (lf 118501)) (lf 203021)) (node (node (lf 14645746219) (lf 7893277768440862) (lf 14645746219) (lf 14645746219)) (node (lf 14114132549) (lf 8383657005292552) (lf 14114132549) (lf 14114132549)) (node (lf 62248651) (lf 32782739516) (lf 62248651) (lf 62248651)) (lf 211285)))) (node (node (node (node (lf 71301) (lf 200035) (lf 71301) (lf 71301)) (node (lf 14914708015) (lf 8950045889560606) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701662856) (lf 12112897269768) (lf 8177645701662856) (lf 8177645701662856)) (lf 62245549)) (node (node (lf 20733455) (lf 13424767036446) (lf 20733455) (lf 20733455)) (node (lf 94899) (lf 7190141956287532) (lf 94899) (lf 94899)) (node (lf 59089609) (lf 23638073356) (lf 59089609) (lf 59089609)) (lf 66448085)) (node (node (lf 79507) (lf 13215362726936) (lf 79507) (lf 79507)) (node (lf 17205014647962) (lf 8949636793922614) (lf 17205014647962) (lf 17205014647962)) (node (lf 128733) (lf 8315626333429780) (lf 128733) (lf 128733)) (lf 34021432029)) (node (node (lf 6587436553) (lf 17480549957656) (lf 6587436553) (lf 6587436553)) (node (lf 17331158577) (lf 8741145121177678) (lf 17331158577) (lf 17331158577)) (node (lf 119525) (lf 13492673349680) (lf 119525) (lf 119525)) (lf 197931))) (node (node (node (lf 39129733) (lf 209263) (lf 39129733) (lf 39129733)) (node (lf 25682075303) (lf 8741138678726686) (lf 25682075303) (lf 25682075303)) (node (lf 5984585725245949964) (lf 12662670913544) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 62770863)) (node (node (lf 12852749) (lf 15419380908078) (lf 12852749) (lf 12852749)) (node (lf 5588619561984091174) (lf 8738941534502956) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8600134121530516) (lf 31703726092) (lf 8600134121530516) (lf 8600134121530516)) (lf 64868023)) (node (node (lf 16530959) (lf 14591099686936) (lf 16530959) (lf 16530959)) (node (lf 8740695583) (lf 7895343110854714) (lf 8740695583) (lf 8740695583)) (node (lf 59095765) (lf 15965226039334) (lf 59095765) (lf 59095765)) (lf 17557085609182)) (node (node (lf 46486153) (lf 17070915889176) (lf 46486153) (lf 46486153)) (node (lf 35395) (lf 15352396292104) (lf 35395) (lf 35395)) (node (lf 62770855) (lf 24729647160) (lf 62770855) (lf 62770855)) (lf 198973))) (node (node (node (lf 52252295) (lf 201607) (lf 52252295) (lf 52252295)) (node (lf 8385998717799566) (lf 7050091124785192) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020121941324106766) (lf 14311938367496) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 62235313)) (node (node (lf 21258761) (lf 14045636759587) (lf 21258761) (lf 21258761)) (node (lf 16255315497) (lf 8951009841290284) (lf 16255315497) (lf 16255315497)) (node (lf 126687) (lf 31708993548) (lf 126687) (lf 126687)) (lf 17144231350488)) (node (node (lf 49689) (lf 17477865592856) (lf 49689) (lf 49689)) (node (lf 25954186935) (lf 8950875086690368) (lf 25954186935) (lf 25954186935)) (node (lf 114335) (lf 12254917452842) (lf 114335) (lf 114335)) (lf 199555)) (node (node (lf 25144678027) (lf 6767240414255134) (lf 25144678027) (lf 25144678027)) (node (lf 20746823) (lf 11425696716808) (lf 20746823) (lf 20746823)) (node (lf 33481411241) (lf 15970863194172) (lf 33481411241) (lf 33481411241)) (lf 213321))) (node (node (node (lf 3938827) (lf 26217568280) (lf 3938827) (lf 3938827)) (node (lf 50684591) (lf 8740315387177000) (lf 50684591) (lf 50684591)) (node (lf 21274189) (lf 12666678561804) (lf 21274189) (lf 21274189)) (lf 13097123769017444)) (node (node (lf 14430743) (lf 17482447125582) (lf 14430743) (lf 14430743)) (node (lf 65368745) (lf 8879679292342318) (lf 65368745) (lf 65368745)) (node (lf 59093717) (lf 14312731080718) (lf 59093717) (lf 59093717)) (lf 66975419)) (node (node (lf 5299825684777029154) (lf 17341768297496) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25683648159) (lf 8950876160432200) (lf 25683648159) (lf 25683648159)) (node (lf 120551) (lf 16240647133226) (lf 120551) (lf 120551)) (lf 205077)) (node (node (lf 14642600461) (lf 7893827524258846) (lf 14642600461) (lf 14642600461)) (node (lf 5912387943877872708) (lf 8313700577454088) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62772907) (lf 16793892612164) (lf 62772907) (lf 62772907)) (lf 221525)))) (node (node (node (node (lf 99975) (lf 201065) (lf 99975) (lf 99975)) (node (lf 14910510631) (lf 7262020650440734) (lf 14910510631) (lf 14910510631)) (node (lf 61709003) (lf 8174887233413128) (lf 61709003) (lf 61709003)) (lf 31869737645)) (node (node (lf 23529856647) (lf 14182426123294) (lf 23529856647) (lf 23529856647)) (node (lf 125619) (lf 8738254339730476) (lf 125619) (lf 125619)) (node (lf 108227) (lf 16791205077004) (lf 108227) (lf 108227)) (lf 33354359)) (node (node (lf 41760395) (lf 14589757504536) (lf 41760395) (lf 41760395)) (node (lf 16794286637) (lf 8950049110786102) (lf 16794286637) (lf 16794286637)) (node (lf 128723) (lf 16237694343188) (lf 128723) (lf 128723)) (lf 34022742236)) (node (node (lf 14103629321) (lf 15420031537176) (lf 14103629321) (lf 14103629321)) (node (lf 33849917) (lf 8881883415887956) (lf 33849917) (lf 33849917)) (node (lf 64342725) (lf 16791208257584) (lf 64342725) (lf 64342725)) (lf 208171))) (node (node (node (lf 51718789) (lf 202101) (lf 51718789) (lf 51718789)) (node (lf 25681548967) (lf 8954169058195486) (lf 25681548967) (lf 25681548967)) (node (lf 29717011141) (lf 16236078462984) (lf 29717011141) (lf 29717011141)) (lf 34288293551)) (node (node (lf 21241353) (lf 15419384053818) (lf 21241353) (lf 21241353)) (node (lf 25683650215) (lf 7895066353897516) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 16243326221324) (lf 61017) (lf 61017)) (lf 17345866297)) (node (node (lf 15277104901262) (lf 17477328719896) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062723103) (lf 8952248670928954) (lf 17062723103) (lf 17062723103)) (node (lf 66435797) (lf 22313728038) (lf 66435797) (lf 66435797)) (lf 8989227831901374)) (node (node (lf 61166217) (lf 17347405463576) (lf 61166217) (lf 61166217)) (node (lf 100933) (lf 28358803476) (lf 100933) (lf 100933)) (node (lf 119401) (lf 16792281999416) (lf 119401) (lf 119401)) (lf 203071))) (node (node (node (lf 19149321) (lf 215421) (lf 19149321) (lf 19149321)) (node (lf 8737021485) (lf 8879678487035944) (lf 8737021485) (lf 8737021485)) (node (lf 28105873039) (lf 16236083730440) (lf 28105873039) (lf 28105873039)) (lf 32005791920)) (node (node (lf 7400970914441363) (lf 15420057501768) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16257413657) (lf 8741140557774892) (lf 16257413657) (lf 16257413657)) (node (lf 8670640303869078) (lf 11701385712654) (lf 8670640303869078) (lf 8670640303869078)) (lf 17144228196536)) (node (node (lf 22051) (lf 13767268129816) (lf 22051) (lf 22051)) (node (lf 25954184879) (lf 8740318608402496) (lf 25954184879) (lf 25954184879)) (node (lf 15491736383696) (lf 13079533877290) (lf 15491736383696) (lf 15491736383696)) (lf 204035)) (node (node (lf 16103756617354) (lf 7470927861274654) (lf 16103756617354) (lf 16103756617354)) (node (lf 60661447) (lf 14311925749768) (lf 60661447) (lf 60661447)) (node (lf 33481396905) (lf 27950882876) (lf 33481396905) (lf 33481396905)) (lf 211277))) (node (node (node (lf 44899979) (lf 25787400216) (lf 44899979) (lf 44899979)) (node (lf 13217941772456) (lf 8952246255009832) (lf 13217941772456) (lf 13217941772456)) (node (lf 13040392777) (lf 12254897001484) (lf 13040392777) (lf 13040392777)) (lf 34022484723)) (node (node (lf 41758355) (lf 17483252431956) (lf 41758355) (lf 41758355)) (node (lf 8471737907) (lf 8739766436665390) (lf 8471737907) (lf 8471737907)) (node (lf 65389273) (lf 19092502542) (lf 65389273) (lf 65389273)) (lf 129661)) (node (node (lf 24607806119) (lf 14043757704216) (lf 24607806119) (lf 24607806119)) (node (lf 6768549873409182) (lf 8952250549977160) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 120515) (lf 8175442357940272) (lf 120515) (lf 120515)) (lf 214297)) (node (node (lf 31856089771) (lf 7190414955148318) (lf 31856089771) (lf 31856089771)) (node (lf 29180138181) (lf 11425702497288) (lf 29180138181) (lf 29180138181)) (node (lf 121453) (lf 8601235755161704) (lf 121453) (lf 121453)) (lf 218455)))) (node (node (node (node (lf 13351210519684) (lf 209257) (lf 13351210519684) (lf 13351210519684)) (node (lf 14914706983) (lf 8880501778585630) (lf 14914706983) (lf 14914706983)) (node (lf 105037) (lf 6486174799520776) (lf 105037) (lf 105037)) (lf 12886153764588622)) (node (node (lf 11978432910470) (lf 17343522076702) (lf 11978432910470) (lf 11978432910470)) (node (lf 64320149) (lf 7894104281216044) (lf 64320149) (lf 64320149)) (node (lf 15725791765) (lf 13493731356684) (lf 15725791765) (lf 15725791765)) (lf 65400563)) (node (node (lf 78996) (lf 17475986537496) (lf 78996) (lf 78996)) (node (lf 21732013667372) (lf 8741141899952182) (lf 21732013667372) (lf 21732013667372)) (node (lf 128667) (lf 8174891259944998) (lf 128667) (lf 128667)) (lf 17347436095)) (node (node (lf 14107824649) (lf 14595931543576) (lf 14107824649) (lf 14107824649)) (node (lf 33849905) (lf 8954176305952852) (lf 33849905) (lf 33849905)) (node (lf 29151847) (lf 8317829383233586) (lf 29151847) (lf 29151847)) (lf 199987))) (node (node (node (lf 10231303) (lf 211321) (lf 10231303) (lf 10231303)) (node (lf 32128196267) (lf 7893279110618152) (lf 32128196267) (lf 32128196267)) (node (lf 16245767640260) (lf 7331424369671176) (lf 16245767640260) (lf 16245767640260)) (lf 62773993)) (node (node (lf 6665) (lf 14182435036224) (lf 6665) (lf 6665)) (node (lf 8668024526163094) (lf 7262022529488940) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6165082517612825622) (lf 16793889441804) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6777925770117435448)) (node (node (lf 7824008685366414) (lf 13217241782296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8471207455) (lf 7895069038252096) (lf 8471207455) (lf 8471207455)) (node (lf 129757) (lf 16789866080294) (lf 129757) (lf 129757)) (lf 17347441249)) (node (node (lf 5370334616419582986) (lf 17488603052056) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5840189336935760900) (lf 28368240696) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12673603213496360) (lf 16380765699132) (lf 12673603213496360) (lf 12673603213496360)) (lf 222127))) (node (node (node (lf 27022135943) (lf 211867) (lf 27022135943) (lf 27022135943)) (node (lf 17064495) (lf 7472853348814888) (lf 17064495) (lf 17064495)) (node (lf 8389164252632262) (lf 12663457324044) (lf 8389164252632262) (lf 8389164252632262)) (lf 30729779)) (node (node (lf 18977855382532) (lf 15420594372684) (lf 18977855382532) (lf 18977855382532)) (node (lf 50688695) (lf 8953896059334700) (lf 50688695) (lf 50688695)) (node (lf 31765077) (lf 12113720401934) (lf 31765077) (lf 31765077)) (lf 32831035)) (node (node (lf 86661) (lf 15416541862936) (lf 86661) (lf 86661)) (node (lf 34276212399) (lf 8881880731533376) (lf 34276212399) (lf 34276212399)) (node (lf 58983) (lf 16240641865770) (lf 58983) (lf 58983)) (lf 198921)) (node (node (lf 8200149547) (lf 8948671500015646) (lf 8200149547) (lf 8200149547)) (node (lf 14112034373) (lf 6202225919532040) (lf 14112034373) (lf 14112034373)) (node (lf 28628523) (lf 31172120636) (lf 28628523) (lf 28628523)) (lf 210255))) (node (node (node (lf 13904191757451) (lf 27700010008) (lf 13904191757451) (lf 13904191757451)) (node (lf 10774259140674578) (lf 7048854711065644) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 28105874121) (lf 13491852301324) (lf 28105874121) (lf 28105874121)) (lf 66448115)) (node (node (lf 48049799) (lf 17350645315704) (lf 48049799) (lf 48049799)) (node (lf 8471209515) (lf 8741140826210350) (lf 8471209515) (lf 8471209515)) (node (lf 47691) (lf 8387368662370318) (lf 47691) (lf 47691)) (lf 17346910781)) (node (node (lf 31050256007) (lf 17342305170456) (lf 31050256007) (lf 31050256007)) (node (lf 8950050333482142) (lf 8739907902151756) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 28627557) (lf 14317294483504) (lf 28627557) (lf 28627557)) (lf 213279)) (node (node (lf 89647) (lf 8949633572697118) (lf 89647) (lf 89647)) (node (lf 31325522569) (lf 11425720323080) (lf 31325522569) (lf 31325522569)) (lf 12815647313020972) (lf 218459))))) (node (node (node (node (node (lf 9735) (lf 218465) (lf 9735) (lf 9735)) (node (lf 8468586023) (lf 7894514719031326) (lf 8468586023) (lf 8468586023)) (node (lf 8177095005538440) (lf 7330049980126216) (lf 8177095005538440) (lf 8177095005538440)) (lf 62248621)) (node (node (lf 73231) (lf 34142485528) (lf 73231) (lf 73231)) (node (lf 49112723) (lf 8737704583912492) (lf 49112723) (lf 49112723)) (node (lf 30253882057) (lf 22850589708) (lf 30253882057) (lf 30253882057)) (lf 65399509)) (node (node (lf 79387) (lf 11978407427096) (lf 79387) (lf 79387)) (node (lf 17205419664554) (lf 8954171205679150) (lf 17205419664554) (lf 17205419664554)) (node (lf 114397) (lf 6204151675507732) (lf 114397) (lf 114397)) (lf 6849983639570135100)) (node (node (lf 15829952974470) (lf 15418957791256) (lf 15829952974470) (lf 15829952974470)) (node (lf 17331158589) (lf 8952251086848076) (lf 17331158589) (lf 17331158589)) (node (lf 30722629) (lf 23655905328) (lf 30722629) (lf 30722629)) (lf 200999))) (node (node (node (lf 5511685) (lf 207213) (lf 5511685) (lf 5511685)) (node (lf 25682075307) (lf 7895889108576286) (lf 25682075307) (lf 25682075307)) (node (lf 14649952781) (lf 8175436989231112) (lf 14649952781) (lf 14649952781)) (lf 62772911)) (node (node (lf 7259959083209862) (lf 17068647837740) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 7664854567) (lf 7261197895761964) (lf 7664854567) (lf 7664854567)) (node (lf 32939281045) (lf 26324531212) (lf 32939281045) (lf 32939281045)) (lf 64874167)) (node (node (lf 112788) (lf 13766462820376) (lf 112788) (lf 112788)) (node (lf 8740697631) (lf 7894518477127738) (lf 8740697631) (lf 8740697631)) (node (lf 24422989) (lf 13078997006374) (lf 24422989) (lf 24422989)) (lf 6885977045520137278)) (node (node (lf 31319216807) (lf 15420836846616) (lf 31319216807) (lf 31319216807)) (node (lf 50691256) (lf 28355622920) (lf 50691256) (lf 50691256)) (node (lf 61198023) (lf 15967641958456) (lf 61198023) (lf 61198023)) (lf 219447))) (node (node (node (lf 39657095) (lf 219513) (lf 39657095) (lf 39657095)) (node (lf 32128196239) (lf 7893828866436136) (lf 32128196239) (lf 32128196239)) (node (lf 14919441935) (lf 8317823746088968) (lf 14919441935) (lf 14919441935)) (lf 62759601)) (node (node (lf 21258765) (lf 17068653080640) (lf 21258765) (lf 21258765)) (node (lf 8739122713) (lf 8950872402335788) (lf 8739122713) (lf 8739122713)) (node (lf 111255) (lf 16248963387404) (lf 111255) (lf 111255)) (lf 33484559065)) (node (node (lf 49695) (lf 15416273426456) (lf 49695) (lf 49695)) (node (lf 17062194719) (lf 7895343916161088) (lf 17062194719) (lf 17062194719)) (node (lf 115423) (lf 8315629286219818) (lf 115423) (lf 115423)) (lf 17346904641)) (node (node (lf 31587130027) (lf 8737290388000798) (lf 31587130027) (lf 31587130027)) (node (lf 8036082504795268) (lf 25534965310) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65393381) (lf 16381571008572) (lf 65393381) (lf 65393381)) (lf 206149))) (node (node (node (lf 26887656070) (lf 221567) (lf 26887656070) (lf 26887656070)) (node (lf 46489261) (lf 8739765631359016) (lf 46489261) (lf 46489261)) (node (lf 107089) (lf 19879962636) (lf 107089) (lf 107089)) (lf 16808995443)) (node (node (lf 109205) (lf 15420862808142) (lf 109205) (lf 109205)) (node (lf 33468804777) (lf 7261198164197422) (lf 33468804777) (lf 33468804777)) (node (lf 31765065) (lf 8386544028643342) (lf 31765065) (lf 31765065)) (lf 66451131)) (node (node (lf 30646816900) (lf 14592978742296) (lf 30646816900) (lf 30646816900)) (node (lf 25684696735) (lf 7895344989902920) (lf 25684696735) (lf 25684696735)) (node (lf 120549) (lf 13079551179818) (lf 120549) (lf 120549)) (lf 206093)) (node (node (lf 14641550861) (lf 6556821374921758) (lf 14641550861) (lf 14641550861)) (node (lf 10890807817) (lf 6484113215203336) (lf 10890807817) (lf 10890807817)) (node (lf 62248619) (lf 14319991431236) (lf 62248619) (lf 62248619)) (lf 212309)))) (node (node (node (node (lf 99973) (lf 202083) (lf 99973) (lf 99973)) (node (lf 14911036943) (lf 7895064474849310) (lf 14911036943) (lf 14911036943)) (node (lf 104011) (lf 6697143594672136) (lf 104011) (lf 104011)) (lf 66443981)) (node (node (lf 10615537167) (lf 13425303909406) (lf 10615537167) (lf 10615537167)) (node (lf 48588437) (lf 7260510700989484) (lf 48588437) (lf 48588437)) (node (lf 15421268400328) (lf 13492657610764) (lf 15421268400328) (lf 15421268400328)) (lf 64342741)) (node (node (lf 79499) (lf 13765120637976) (lf 79499) (lf 79499)) (node (lf 8740173357) (lf 7894517940256822) (lf 8740173357) (lf 8740173357)) (node (lf 113307) (lf 13488899520532) (lf 113307) (lf 113307)) (lf 17419646130396)) (node (node (lf 14105727527) (lf 14045636759576) (lf 14105727527) (lf 14105727527)) (node (lf 17070649) (lf 8952251355283534) (lf 17070649) (lf 17070649)) (node (lf 64346853) (lf 8317829114798128) (lf 64346853) (lf 64346853)) (lf 199979))) (node (node (node (lf 70277) (lf 218023) (lf 70277) (lf 70277)) (node (lf 23802498703) (lf 8881876168130590) (lf 23802498703) (lf 23802498703)) (node (lf 5984586550283113484) (lf 13487288907784) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 66969295)) (node (node (lf 21241357) (lf 14182432414774) (lf 21241357) (lf 21241357)) (node (lf 5588619561984091158) (lf 8879679023906860) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8599858840176788) (lf 31972685836) (lf 8599858840176788) (lf 8599858840176788)) (lf 127609)) (node (node (lf 5155429569463331854) (lf 15415736553496) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723127) (lf 7895480549809210) (lf 17062723127) (lf 17062723127)) (node (lf 59095757) (lf 16240104994854) (lf 59095757) (lf 59095757)) (lf 17557085600958)) (node (node (lf 61170345) (lf 17345794844696) (lf 61170345) (lf 61170345)) (node (lf 101059) (lf 18287207944) (lf 101059) (lf 101059)) (node (lf 64868007) (lf 13081430228024) (lf 64868007) (lf 64868007)) (lf 199997))) (node (node (node (lf 6977933276680327) (lf 211325) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8386960926004366) (lf 7190828614189096) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732878) (lf 8600947992350728) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 61186737)) (node (node (lf 41521) (lf 14045667956808) (lf 41521) (lf 41521)) (node (lf 16255315481) (lf 7895890987624492) (lf 16255315481) (lf 16255315481)) (node (lf 126663) (lf 32782739468) (lf 126663) (lf 126663)) (lf 17144231350456)) (node (node (lf 25461273) (lf 12530312829976) (lf 25461273) (lf 25461273)) (node (lf 25954186927) (lf 7895481355115584) (lf 25954186927) (lf 25954186927)) (node (lf 115297) (lf 12667216490538) (lf 115297) (lf 115297)) (lf 199939)) (node (node (lf 31590276779) (lf 7048715393062942) (lf 31590276779) (lf 31590276779)) (node (lf 54366919) (lf 12112894105608) (lf 54366919) (lf 54366919)) (node (lf 65393353) (lf 16245742149692) (lf 65393353) (lf 65393353)) (lf 214345))) (node (node (node (lf 11278859) (lf 26218093592) (lf 11278859) (lf 11278859)) (node (lf 46488233) (lf 8881052876580904) (lf 46488233) (lf 46488233)) (node (lf 13040393801) (lf 22295890956) (lf 13040393801) (lf 13040393801)) (lf 13096848487663700)) (node (node (lf 8138259) (lf 15421668114516) (lf 8138259) (lf 8138259)) (node (lf 33470902953) (lf 8950048037044270) (lf 33470902953) (lf 33470902953)) (node (lf 56994505) (lf 15962004813838) (lf 56994505) (lf 56994505)) (lf 65922747)) (node (node (lf 5299825134215644166) (lf 17479207775256) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275684015) (lf 7895482428857416) (lf 34275684015) (lf 34275684015)) (node (lf 124647) (lf 12255704933424) (lf 124647) (lf 124647)) (lf 206101)) (node (node (lf 14645746189) (lf 8949358694788126) (lf 14645746189) (lf 14645746189)) (node (lf 5911824443228325896) (lf 5992768952880136) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65918635) (lf 15970869497936) (lf 65918635) (lf 65918635)) (lf 210263)))) (node (node (node (node (lf 75403) (lf 202089) (lf 75403) (lf 75403)) (node (lf 14914706987) (lf 7473126884546590) (lf 14914706987) (lf 14914706987)) (node (lf 53843595) (lf 8315624722817032) (lf 53843595) (lf 53843595)) (lf 8882779749193900)) (node (node (lf 27824823943) (lf 14594742986782) (lf 27824823943) (lf 27824823943)) (node (lf 64317077) (lf 8878991829134380) (lf 64317077) (lf 64317077)) (node (lf 124627) (lf 23655899148) (lf 124627) (lf 124627)) (lf 31780407)) (node (node (lf 49102491) (lf 15414394371096) (lf 49102491) (lf 49102491)) (node (lf 21723960603692) (lf 7895342573983798) (lf 21723960603692) (lf 21723960603692)) (node (lf 108187) (lf 11704606938150) (lf 108187) (lf 108187)) (lf 17419646130396)) (node (node (lf 7663276553) (lf 17069305270296) (lf 7663276553) (lf 7663276553)) (node (lf 17068593) (lf 8952252160589908) (lf 17068593) (lf 17068593)) (node (lf 125669) (lf 14317562918962) (lf 125669) (lf 125669)) (lf 216365))) (node (node (node (lf 100997) (lf 205173) (lf 100997) (lf 100997)) (node (lf 23533014671) (lf 7189454224644136) (lf 23533014671) (lf 23533014671)) (node (lf 31864494789) (lf 16373517940744) (lf 31864494789) (lf 31864494789)) (lf 34288291503)) (node (node (lf 25103) (lf 17068651507770) (lf 25103) (lf 25103)) (node (lf 6697699689188502) (lf 8739491290320940) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 60999) (lf 14319978842124) (lf 60999) (lf 60999)) (lf 16271069753)) (node (node (lf 15281266963606) (lf 11980286482456) (lf 15281266963606) (lf 15281266963606)) (node (lf 8471211567) (lf 8953897938382906) (lf 8471211567) (lf 8471211567)) (node (lf 113365) (lf 8316590822030374) (lf 113365) (lf 113365)) (lf 17347443321)) (node (node (lf 8175442375036040) (lf 17484844941336) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 11428729413) (lf 28366108720) (lf 11428729413) (lf 11428729413)) (node (lf 16267907625) (lf 13494536666172) (lf 16267907625) (lf 16267907625)) (lf 209815))) (node (node (node (lf 19157513) (lf 217469) (lf 19157513) (lf 19157513)) (node (lf 12869165) (lf 8950047231737896) (lf 12869165) (lf 12869165)) (node (lf 28105870991) (lf 16373522684936) (lf 28105870991) (lf 28105870991)) (lf 32004743344)) (node (node (lf 76309) (lf 17069324955720) (lf 76309) (lf 76309)) (node (lf 16255308313) (lf 8881878047178796) (lf 16255308313) (lf 16255308313)) (node (lf 111193) (lf 8596688190067726) (lf 111193) (lf 111193)) (lf 17143959761080)) (node (node (lf 26147) (lf 14042147085336) (lf 26147) (lf 26147)) (node (lf 25954184863) (lf 8881056097806400) (lf 25954184863) (lf 25954184863)) (node (lf 30257297624) (lf 13491852310570) (lf 30257297624) (lf 30257297624)) (lf 205711)) (node (node (lf 16105367230090) (lf 7893140329486366) (lf 16105367230090) (lf 16105367230090)) (node (lf 54365831) (lf 18287171592) (lf 54365831) (lf 54365831)) (node (lf 8741766846058664) (lf 16248963387452) (lf 8741766846058664) (lf 8741766846058664)) (lf 212301))) (node (node (node (lf 53288587) (lf 26222821400) (lf 53288587) (lf 53288587)) (node (lf 91699) (lf 8883526777761832) (lf 91699) (lf 91699)) (node (lf 21273161) (lf 12667215434764) (lf 21273161) (lf 21273161)) (lf 33484564181)) (node (node (lf 48049811) (lf 17072546181216) (lf 48049811) (lf 48049811)) (node (lf 8471737899) (lf 8880503926069294) (lf 8471737899) (lf 8471737899)) (node (lf 65385161) (lf 8386956345506830) (lf 65385161) (lf 65385161)) (lf 17346917949)) (node (node (lf 31050257063) (lf 14593515615256) (lf 31050257063) (lf 31050257063)) (node (lf 8950050334534830) (lf 8883531072729160) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 124611) (lf 8316179847344176) (lf 124611) (lf 124611)) (lf 218393)) (node (node (lf 62216875) (lf 7471889933956126) (lf 62216875) (lf 62216875)) (node (lf 31327621829) (lf 6696456399899656) (lf 31327621829) (lf 31327621829)) (node (lf 16805844557) (lf 16248968632424) (lf 16805844557) (lf 16805844557)) (lf 210267)))) (node (node (node (node (lf 68101) (lf 199021) (lf 68101) (lf 68101)) (node (lf 14910508559) (lf 8950870523287582) (lf 14910508559) (lf 14910508559)) (node (lf 14649955909) (lf 7330599735944200) (lf 14649955909) (lf 14649955909)) (lf 12886153764588590)) (node (node (lf 14177456166022) (lf 17480961031198) (lf 14177456166022) (lf 14177456166022)) (node (lf 125589) (lf 8738529217639468) (lf 125589) (lf 125589)) (node (lf 6128983214411523140) (lf 15967641956364) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66974455)) (node (node (lf 57750676) (lf 11842310131736) (lf 57750676) (lf 57750676)) (node (lf 21732014455340) (lf 8881879389356086) (lf 21732014455340) (lf 21732014455340)) (node (lf 8811378329097370) (lf 12666679619622) (lf 8811378329097370) (lf 8811378329097370)) (lf 6886012574028586078)) (node (node (lf 46486183) (lf 15420568410136) (lf 46486183) (lf 46486183)) (node (lf 5769115597764849712) (lf 8883534293954656) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 27577895) (lf 16241720875058) (lf 27577895) (lf 27577895)) (lf 202035))) (node (node (node (lf 37556871) (lf 213369) (lf 37556871) (lf 37556871)) (node (lf 32123999887) (lf 8737704047041576) (lf 32123999887) (lf 32123999887)) (node (lf 16247379040970) (lf 7331836686534664) (lf 16247379040970) (lf 16247379040970)) (lf 62773969)) (node (node (lf 12851721) (lf 14594751899712) (lf 12851721) (lf 12851721)) (node (lf 8668436978551958) (lf 7473128763594796) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111315) (lf 26340263948) (lf 111315) (lf 111315)) (lf 6777925770117427256)) (node (node (lf 15897) (lf 13766999693336) (lf 15897) (lf 15897)) (node (lf 17062196783) (lf 8739493974675520) (lf 17062196783) (lf 17062196783)) (node (lf 49759) (lf 6274935689863210) (lf 49759) (lf 49759)) (lf 17347441217)) (node (node (lf 5372023466279846922) (lf 6063278089326622) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 30789702341) (lf 33596988) (lf 30789702341) (lf 30789702341)) (node (lf 6489412817325690920) (lf 25534954556) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 198981))) (node (node (node (lf 22584560772) (lf 213375) (lf 22584560772) (lf 22584560772)) (node (lf 8737020457) (lf 7895065817026600) (lf 8737020457) (lf 8737020457)) (node (lf 7825252091006094) (lf 19074653196) (lf 7825252091006094) (lf 7825252091006094)) (lf 65923827)) (node (node (lf 18977856170500) (lf 17069861826636) (lf 18977856170500) (lf 18977856170500)) (node (lf 48590505) (lf 8954170937243692) (lf 48590505) (lf 48590505)) (node (lf 23374361) (lf 8386131711779854) (lf 23374361) (lf 23374361)) (lf 33355323)) (node (node (lf 117417) (lf 17065815596056) (lf 117417) (lf 117417)) (node (lf 34276212383) (lf 8952249476235328) (lf 34276212383) (lf 34276212383)) (node (lf 58987) (lf 16378081343530) (lf 58987) (lf 58987)) (lf 206089)) (node (node (lf 6588487181) (lf 6767377853209630) (lf 6588487181) (lf 6588487181)) (node (lf 9816541705) (lf 9776435043336) (lf 9816541705) (lf 9816541705)) (node (lf 29152811) (lf 16799258171452) (lf 29152811) (lf 29152811)) (lf 213327))) (node (node (node (lf 20191755) (lf 28505319448) (lf 20191755) (lf 20191755)) (node (lf 10774259677545490) (lf 7189592200469548) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253883085) (lf 14316489167884) (lf 30253883085) (lf 30253883085)) (lf 64349909)) (node (node (lf 14955029) (lf 17488084270200) (lf 14955029) (lf 14955029)) (node (lf 25684698795) (lf 8881878315614254) (lf 25684698795) (lf 25684698795)) (node (lf 63069) (lf 8177087061991438) (lf 63069) (lf 63069)) (lf 17346902589)) (node (node (lf 12530342776454) (lf 13769684058136) (lf 12530342776454) (lf 12530342776454)) (node (lf 8949980942916766) (lf 7895895282591820) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 30724709) (lf 15966568216624) (lf 30724709) (lf 30724709)) (lf 215327)) (node (node (lf 6589011495) (lf 7050089782607902) (lf 6589011495) (lf 6589011495)) (node (lf 29180138121) (lf 6204150064894984) (lf 29180138121) (lf 29180138121)) (lf 12814616116631596) (lf 207763))))) (node (node (node (node (node (lf 4650039322884967428) (lf 220075) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6589009423) (lf 8738939655454750) (lf 6589009423) (lf 6589009423)) (node (lf 8177644761352328) (lf 6274931126460424) (lf 8177644761352328) (lf 8177644761352328)) (lf 66444005)) (node (node (lf 12336655) (lf 13423424854046) (lf 12336655) (lf 12336655)) (node (lf 63796915) (lf 8878442073316396) (lf 63796915) (lf 63796915)) (node (lf 54893257) (lf 12255702310924) (lf 54893257) (lf 54893257)) (lf 34021427925)) (node (node (lf 15482395) (lf 12528165338136) (lf 15482395) (lf 15482395)) (node (lf 17205419664538) (lf 6768205708162102) (lf 17205419664538) (lf 17205419664538)) (node (lf 113363) (lf 11702191019028) (lf 113363) (lf 113363)) (lf 6849983639568037948)) (node (node (lf 86569) (lf 17068231524376) (lf 86569) (lf 86569)) (node (lf 17071673) (lf 8883531609600076) (lf 17071673) (lf 17071673)) (node (lf 62247653) (lf 7331842055243824) (lf 62247653) (lf 62247653)) (lf 202023))) (node (node (node (lf 18094597) (lf 197999) (lf 18094597) (lf 18094597)) (node (lf 23802500751) (lf 8740314044999710) (lf 23802500751) (lf 23802500751)) (node (lf 5984586550283113540) (lf 8316174478635016) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 66969319)) (node (node (lf 3938825) (lf 17343525746732) (lf 3938825) (lf 3938825)) (node (lf 8470687271) (lf 7472304129867820) (lf 8470687271) (lf 8470687271)) (node (lf 8600134121530564) (lf 27938289676) (lf 8600134121530564) (lf 8600134121530564)) (lf 66973415)) (node (node (lf 81439) (lf 14041341775896) (lf 81439) (lf 81439)) (node (lf 17062723131) (lf 8738943413551162) (lf 17062723131) (lf 17062723131)) (node (lf 32815701) (lf 13491315439654) (lf 32815701) (lf 32815701)) (lf 34291445439)) (node (node (lf 24874667657) (lf 17344989535256) (lf 24874667657) (lf 24874667657)) (node (lf 50691248) (lf 29966235656) (lf 50691248) (lf 50691248)) (node (lf 61197991) (lf 16242520913976) (lf 61197991) (lf 61197991)) (lf 198969))) (node (node (node (lf 43851399) (lf 221561) (lf 43851399) (lf 43851399)) (node (lf 6697148857535630) (lf 8738253802859560) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14918915599) (lf 8388192490790920) (lf 14918915599) (lf 14918915599)) (lf 62247633)) (node (node (lf 25097) (lf 17343530989632) (lf 25097) (lf 25097)) (node (lf 16257413687) (lf 7895478670761004) (lf 16257413687) (lf 16257413687)) (node (lf 126675) (lf 31172120588) (lf 126675) (lf 126675)) (lf 33484559033)) (node (node (lf 25461279) (lf 17065547159576) (lf 25461279) (lf 25461279)) (node (lf 17062190623) (lf 8739768852584512) (lf 17062190623) (lf 17062190623)) (node (lf 114383) (lf 8597104265027626) (lf 114383) (lf 114383)) (lf 17345856065)) (node (node (lf 25144153739) (lf 6415396690745374) (lf 25144153739) (lf 25144153739)) (node (lf 8036632260609156) (lf 29985144912) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197001) (lf 16793889441852) (lf 61197001) (lf 61197001)) (lf 209221))) (node (node (node (lf 26887656068) (lf 26213891096) (lf 26887656068) (lf 26887656068)) (node (lf 25950510761) (lf 8880503120762920) (lf 25950510761) (lf 25950510761)) (node (lf 10892384841) (lf 16237689055244) (lf 10892384841) (lf 10892384841)) (lf 16271074901)) (node (node (lf 55913093) (lf 17070130262094) (lf 55913093) (lf 55913093)) (node (lf 50688681) (lf 7894516866514990) (lf 50688681) (lf 50688681)) (node (lf 23368217) (lf 12663476219918) (lf 23368217) (lf 23368217)) (lf 66975475)) (node (node (lf 7394316839) (lf 15417615608856) (lf 7394316839) (lf 7394316839)) (node (lf 34275686063) (lf 8739769926326344) (lf 34275686063) (lf 34275686063)) (node (lf 124645) (lf 8319477576945706) (lf 124645) (lf 124645)) (lf 198933)) (node (node (lf 8200149517) (lf 6767927609027614) (lf 8200149517) (lf 8200149517)) (node (lf 14112033289) (lf 10188751906824) (lf 14112033289) (lf 14112033289)) (node (lf 65920747) (lf 15969258885188) (lf 65920747) (lf 65920747)) (lf 217429)))) (node (node (node (node (lf 71303) (lf 207203) (lf 71303) (lf 71303)) (node (lf 8468059687) (lf 8739489411272734) (lf 8468059687) (lf 8468059687)) (node (lf 20748875) (lf 6908249828777992) (lf 20748875) (lf 20748875)) (lf 66443949)) (node (node (lf 23529856651) (lf 13426109218846) (lf 23529856651) (lf 23529856651)) (node (lf 64320179) (lf 7471616935095340) (lf 64320179) (lf 64320179)) (node (lf 43603) (lf 14317294477324) (lf 43603) (lf 43603)) (lf 8883537143515348)) (node (node (lf 95899) (lf 14039999593496) (lf 95899) (lf 95899)) (node (lf 16794286651) (lf 8738942876680246) (lf 16794286651) (lf 16794286651)) (node (lf 128735) (lf 16237689075732) (lf 128735) (lf 128735)) (lf 34022746348)) (node (node (lf 7661178377) (lf 14183076237336) (lf 7661178377) (lf 7661178377)) (node (lf 17331157561) (lf 8883531878035534) (lf 17331157561) (lf 17331157561)) (node (lf 62245573) (lf 8601228238968880) (lf 62245573) (lf 62245573)) (lf 203051))) (node (node (node (lf 51712645) (lf 199029) (lf 51712645) (lf 51712645)) (node (lf 32124526247) (lf 8952244912832542) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283110412) (lf 14311925774344) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 66969263)) (node (node (lf 7689) (lf 15419383005238) (lf 7689) (lf 7689)) (node (lf 5588619561984085014) (lf 7191378906877996) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600133718083732) (lf 32779565068) (lf 8600133718083732) (lf 8600133718083732)) (lf 17345867369)) (node (node (lf 25677346447) (lf 17065010286616) (lf 25677346447) (lf 25677346447)) (node (lf 8740691487) (lf 8741142436823098) (lf 8740691487) (lf 8740691487)) (node (lf 66437853) (lf 16377544472614) (lf 66437853) (lf 66437853)) (lf 17557083503806)) (node (node (lf 48583305) (lf 17483234322456) (lf 48583305) (lf 48583305)) (node (lf 102083) (lf 28355657736) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 13493747091512) (lf 60657319) (lf 60657319)) (lf 203069))) (node (node (node (lf 70153) (lf 212349) (lf 70153) (lf 70153)) (node (lf 8386960926002318) (lf 7894516061208616) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020685853485730830) (lf 15961205821448) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32005804240)) (node (node (lf 13380115) (lf 14183106911304) (lf 13380115) (lf 13380115)) (node (lf 8739115545) (lf 8740315924047916) (lf 8739115545) (lf 8739115545)) (node (lf 102039) (lf 11426507803662) (lf 102039) (lf 102039)) (lf 17144231342264)) (node (node (lf 49729) (lf 12805191785496) (lf 49729) (lf 49729)) (node (lf 25954186911) (lf 8739906291539008) (lf 25954186911) (lf 25954186911)) (node (lf 6345578553394901072) (lf 8316179042037802) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 201607)) (node (node (lf 12805221734026) (lf 7189452882466846) (lf 12805221734026) (lf 12805221734026)) (node (lf 60658375) (lf 12662652016648) (lf 60658375) (lf 60658375)) (node (lf 65393321) (lf 16383181627452) (lf 65393321) (lf 65393321)) (lf 216393))) (node (node (node (lf 11279883) (lf 26221245464) (lf 11279883) (lf 11279883)) (node (lf 50684589) (lf 8741140020903976) (lf 50684589) (lf 50684589)) (node (lf 21274185) (lf 22313716748) (lf 21274185) (lf 21274185)) (lf 13097123365570644)) (node (node (lf 8138247) (lf 17070935568468) (lf 8138247) (lf 8138247)) (node (lf 17068248624296) (lf 7262022797924398) (lf 17068248624296) (lf 17068248624296)) (node (lf 65385173) (lf 16236883769358) (lf 65385173) (lf 65385173)) (lf 65918651)) (node (node (lf 5299825683971458054) (lf 13219120837656) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275683999) (lf 8741144315871304) (lf 34275683999) (lf 34275683999)) (node (lf 118467) (lf 12668021796912) (lf 118467) (lf 118467)) (lf 211225)) (node (node (lf 5408123594653062156) (lf 6768202486936606) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 5912387943877872648) (lf 6203875186985992) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61707947) (lf 16245747406928) (lf 61707947) (lf 61707947)) (lf 214359)))) (node (node (node (node (lf 99979) (lf 204137) (lf 99979) (lf 99979)) (node (lf 14910510607) (lf 7895339352758302) (lf 14910510607) (lf 14910510607)) (node (lf 61710027) (lf 8597099701624840) (lf 61710027) (lf 61710027)) (lf 122479)) (node (node (lf 27829018247) (lf 15419376713758) (lf 27829018247) (lf 27829018247)) (node (lf 94869) (lf 8949360573836332) (lf 94869) (lf 94869)) (node (lf 108179) (lf 14317562913804) (lf 108179) (lf 108179)) (lf 33353331)) (node (node (lf 49100435) (lf 17063668104216) (lf 49100435) (lf 49100435)) (node (lf 11126791401141292) (lf 7895480012938294) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 128715) (lf 6486041387098150) (lf 128715) (lf 128715)) (lf 34021169372)) (node (node (lf 14107828777) (lf 17344184225816) (lf 14107828777) (lf 14107828777)) (node (lf 17331155505) (lf 8883532683341908) (lf 17331155505) (lf 17331155505)) (node (lf 117445) (lf 23924340786) (lf 117445) (lf 117445)) (lf 216367))) (node (node (node (lf 69127) (lf 207221) (lf 69127) (lf 69127)) (node (lf 32123999911) (lf 7893141671663656) (lf 32123999911) (lf 32123999911)) (node (lf 8318658068976836) (lf 16785836374024) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288279215)) (node (node (lf 41487) (lf 13770118172736) (lf 41487) (lf 41487)) (node (lf 8668436978558118) (lf 8880228779724844) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 36375) (lf 15969252575244) (lf 36375) (lf 36375)) (lf 17345860153)) (node (node (lf 15281266963598) (lf 12530044393496) (lf 15281266963598) (lf 15281266963598)) (node (lf 8471211551) (lf 7191381591232576) (lf 8471211551) (lf 8471211551)) (node (lf 66435789) (lf 13079014308902) (lf 66435789) (lf 66435789)) (lf 17347443297)) (node (node (lf 87595) (lf 17350626701336) (lf 87595) (lf 87595)) (node (lf 5840188786643076100) (lf 29976721456) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674634408839240) (lf 14319173532732) (lf 12674634408839240) (lf 12674634408839240)) (lf 211265))) (node (node (node (lf 9808654857) (lf 219517) (lf 9808654857) (lf 9808654857)) (node (lf 8737021481) (lf 7191378370007080) (lf 8737021481) (lf 8737021481)) (node (lf 32132931215) (lf 16785839548424) (lf 32132931215) (lf 32132931215)) (lf 31736307888)) (node (node (lf 18969802318852) (lf 17344202864712) (lf 18969802318852) (lf 18969802318852)) (node (lf 10985779033828392) (lf 8952246791880748) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 25473621) (lf 12113702576142) (lf 25473621) (lf 25473621)) (lf 128635)) (node (node (lf 88745) (lf 14179586563096) (lf 88745) (lf 88745)) (node (lf 34276212407) (lf 8951424842508352) (lf 34276212407) (lf 34276212407)) (node (lf 30257297616) (lf 14316489177130) (lf 30257297616) (lf 30257297616)) (lf 207763)) (node (node (lf 16105367754378) (lf 8737565265909790) (lf 16105367754378) (lf 16105367754378)) (node (lf 60657287) (lf 5850382196022280) (lf 60657287) (lf 60657287)) (node (lf 120427) (lf 16386402865212) (lf 120427) (lf 120427)) (lf 216397))) (node (node (node (lf 44906123) (lf 26894700568) (lf 44906123) (lf 44906123)) (node (lf 10770410849977362) (lf 8953895522463784) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 25469517) (lf 22832763916) (lf 25469517) (lf 25469517)) (lf 65399539)) (node (node (lf 41758343) (lf 17347424090208) (lf 41758343) (lf 41758343)) (node (lf 8202774059) (lf 7895478939196462) (lf 8202774059) (lf 8202774059)) (node (lf 17072551995592) (lf 13075793083406) (lf 17072551995592) (lf 17072551995592)) (lf 17346914925)) (node (node (lf 24606232199) (lf 15418152481816) (lf 24606232199) (lf 24606232199)) (node (lf 8950050334534814) (lf 8954174695340104) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 16661580728514) (lf 13080339183664) (lf 16661580728514) (lf 16661580728514)) (lf 220441)) (node (node (lf 62218925) (lf 7894102402167838) (lf 62218925) (lf 62218925)) (node (lf 28104297097) (lf 7329775102217224) (lf 28104297097) (lf 28104297097)) (node (lf 16805829165) (lf 16798724450408) (lf 16805829165) (lf 16805829165)) (lf 212315)))) (node (node (node (node (lf 3412485) (lf 200045) (lf 3412485) (lf 3412485)) (node (lf 14914706959) (lf 7895476791712798) (lf 14914706959) (lf 14914706959)) (node (lf 14651005509) (lf 12662653087752) (lf 14651005509) (lf 14651005509)) (lf 12885122300288046)) (node (node (lf 14179603649670) (lf 14182428744744) (lf 14179603649670) (lf 14179603649670)) (node (lf 32797451412) (lf 8949635451745324) (lf 32797451412) (lf 32797451412)) (node (lf 6128138514200037396) (lf 16242520911884) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65400551)) (node (node (lf 57750676) (lf 12529507520536) (lf 57750676) (lf 57750676)) (node (lf 97855) (lf 8952248134058038) (lf 97855) (lf 97855)) (node (lf 25475669) (lf 8175441015762982) (lf 25475669) (lf 25475669)) (lf 6886012574028577854)) (node (node (lf 44387977) (lf 17344721098776) (lf 44387977) (lf 44387977)) (node (lf 25954185905) (lf 8953903038656608) (lf 25954185905) (lf 25954185905)) (node (lf 29150759) (lf 13081412925496) (lf 29150759) (lf 29150759)) (lf 210231))) (node (node (node (lf 39654023) (lf 214393) (lf 39654023) (lf 39654023)) (node (lf 25681546895) (lf 8878441536445480) (lf 25681546895) (lf 25681546895)) (node (lf 16247378252996) (lf 8316999112361992) (lf 16247378252996) (lf 16247378252996)) (lf 62773937)) (node (node (lf 21240329) (lf 15418957791267) (lf 21240329) (lf 21240329)) (node (lf 8668436843023510) (lf 7895341231806508) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114393) (lf 15970863194124) (lf 114393) (lf 114393)) (lf 6777679273082794040)) (node (node (lf 17055257) (lf 14041878648856) (lf 17055257) (lf 17055257)) (node (lf 17062196767) (lf 8880231464079424) (lf 17062196767) (lf 17062196767)) (node (lf 48719) (lf 12117460672554) (lf 48719) (lf 48719)) (lf 17347428929)) (node (node (lf 5372024290913567754) (lf 6766965536346142) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 27567426181) (lf 55377980) (lf 27567426181) (lf 27567426181)) (node (lf 65393383) (lf 14319978842172) (lf 65393383) (lf 65393383)) (lf 200005))) (node (node (node (lf 26879528068) (lf 215423) (lf 26879528068) (lf 26879528068)) (node (lf 12868137) (lf 8739490753450024) (lf 12868137) (lf 12868137)) (node (lf 8389164252632206) (lf 19092478988) (lf 8389164252632206) (lf 8389164252632206)) (lf 65922739)) (node (node (lf 76435) (lf 17344739735628) (lf 76435) (lf 76435)) (node (lf 65368759) (lf 7893829671742510) (lf 65368759) (lf 65368759)) (node (lf 25473609) (lf 12663458394126) (lf 25473609) (lf 25473609)) (lf 66976507)) (node (node (lf 88709) (lf 17340694551576) (lf 88709) (lf 88709)) (node (lf 25684700847) (lf 8883529998987328) (lf 25684700847) (lf 25684700847)) (node (lf 58947) (lf 16790399776810) (lf 58947) (lf 58947)) (lf 208137)) (node (node (lf 14642600491) (lf 7048852832017438) (lf 14642600491) (lf 14642600491)) (node (lf 14114132551) (lf 6694807132445704) (lf 14114132551) (lf 14114132551)) (node (lf 62773995) (lf 31708993596) (lf 62773995) (lf 62773995)) (lf 215375))) (node (node (node (lf 20191749) (lf 30115938328) (lf 20191749) (lf 20191749)) (node (lf 49114803) (lf 7259960945171500) (lf 49114803) (lf 49114803)) (node (lf 54894285) (lf 15965762901004) (lf 54894285) (lf 54894285)) (lf 34022484709)) (node (node (lf 7656974857) (lf 17488621141116) (lf 7656974857) (lf 7656974857)) (node (lf 25684694683) (lf 8952247060316206) (lf 25684694683) (lf 25684694683)) (node (lf 42571) (lf 8389842563551246) (lf 42571) (lf 42571)) (lf 16807942717)) (node (node (lf 15829952975015) (lf 14044563013656) (lf 15829952975015) (lf 15829952975015)) (node (lf 98881) (lf 8740320219015244) (lf 98881) (lf 98881)) (node (lf 27576901) (lf 16241447172144) (lf 27576901) (lf 27576901)) (lf 217375)) (node (node (lf 8468586027) (lf 7190827272011806) (lf 8468586027) (lf 8468586027)) (node (lf 31327621769) (lf 6485625043702792) (lf 31327621769) (lf 31327621769)) (lf 6561611424266754092) (lf 211297))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d497560e9839e2b98bde2f585e217f988e13b8f363a78f0a0b5881610e806e5f08036069899e09888b60524417622801601a83a65e9987a21d8bd621283da105988d06ed85e00098922ca97ee13e803a61197525d58c9262198961c7832235b81ba6028bca11283a20e985fe18080f228e8e1629c8c2906ec00262497ee0a8862e5f484fa00e9846149983a067854a17b84ee16b8f324248f4d00ac52660e40035fb862e5f484fa3318002617802a621835a717987a24d8c9255e402b6179c9613e803a6118d6a2be862e5f483222ce802a2de87b216c8ce241b8eae3b681b918ec75a01a8b2e1e241bb13e803a18b97d25e9804a6fd81b916cc93224d987a06cc75a01a8b2e1e3402b13e803a6118d6a2be946a60e862e5f490263a78f5a40f90623388cd624c89362ae8cb261e875a01a8b2e1e48836617802a6228bfe0f697a500ad85e15097a61c7863218e85e20f08512602802a002cbca0ea40035fb862e5f484fa00e984606c830e0d698862be8d6a2ce800224c893661e875a01a8b2e1e387b22de902e3aa8f5216c40035fb81b20d698862ce84fa00e984635a8afa0c3862e5f48b720a890224098e963a78f063b48816000800a06d45b316c9845726c9de25641b318b97d213e803a6119c5e61e8b0a0148936726988635a8b3a0c881b2728cf063a590222dc41b361183222ce82a25f488160028b724098e9e3b49bf606c5c9f3ab8ed9726c62e5f484fa717987a24d9c9955ed7a661e9752622887621283da55e8a6a2574f174248f15726d85e5e9987a3318c92622887637f884a0f6958655e8a6a38b546b0a8862e5f484fa00e98460678cb615284f63cc8e96417946a717987a2c289363368d66625546b13e803a611854a0a88cb618b97d206784f63cc8e963d3830e0d6988635a85b36fd85b118bc4fa018862e6228b220b2835a148853a621985e60e98922be946a725cdf26255c933c290963cd462f18b97a551accb60aa84fa00e9c92611462f18b980a01884fa00e9846148853a617983a62483da37f82aa32d8b0251a9c5e724c30e0ce835a5fb98861528d6a335905e3a58f063cc881600284f551ad89260e8be613e803a611987a21d884a51a82ca0ce835a5fb98861528d6a545958235085762628da151ac4fa00e98462b18aca2c582ba621946a0c897ee11188830c0801e0e9462f03683ca18b985d21dc8822848875721dc3e09144fb13e987a2cb83ee622985e5e983e260282be0368bb60ec862e5f48ece60e85266248b026248dfe5f4804a0368bb60ec97527219c8f2ff9c8b041904a3b2cffa3b25c871d688361e28792720c9da71eca6a2554ecf012875a03682a617b819e0df8f163a58ec23b3810606d883624c879118bcbb60a9852e148853a611983a62485ee2c08dfe32d837e3c58f1e3a58ea23d5905e3ce862e335858e13c44fb5e983e260280da0fb988a2ed82a661783b22c1884a0139c7a60e85ee0df84fa3c55c7b013875614885265f4989224d81061dd8ec73b19c7341c8f8113ece9671c403b0d49c5e61e9c7a005803a01897d2145853260e989261782aa0678cb624d81b63b38e963cc84fa17885ee179980a61d844a0e75c7f03683ca0415c7b0d49c5e61e82ca14b851614c8aca2bc8b225f4983a624985e622819e24d82aa32d8dfe337905e3a58f3213e85e217b85e6602987611283a1717c06a2cb82c955dc0da5e9441753e842610e980a5f0841610fc0e60e744172f5988e2f78bda5d497560e694fa10597ee7178436608987617e85fe60e8a3a55d843e545557715282ce611835251a443f1a586c2551939e0a38a6255f44172f58bde0e694fa10f988e2b5808e0c2830255d9876105833a6085577158869661798461c6954510fd88e5d597c222f843e55d987630c811a56286d24e75c772f780f20ea5c733b08105406cea24068ac1717d7ee12894fa717840e104981b5f0988e0398bd60e958072fe8f1642490393bcca562758aa5051d0b63bc4143050801e051523f168858e169923d5fac59616a92c51c7d85e625871e61157db01c8b3a0b6440b5fa97da5fe840a60157eb60697ea0ff97dd606c41e0fe981971bc5ce1d45c6b3148aed719c97e25e80e203a8a39718c0e62f283ad421d0863e7d05a3e75c5f5fb98220fe9809716ca8a715c9e62aa5c530848265713ca8e7075c4b2f683a5711cdde3768aed710c22600d48172ce82dd202c8162608809252c75a2528b261e44bd30fd810e7104bcf2f48bce28e5c4348281164885c3f085821a00d5c3b4009c374288fc970cc22603d5c2f207885170aca922698e4e28e5c272a3879a20888f622e5c230e08611707c79a2305c1b3758e5d705c82221b5c135f798120c89825703cbd60eb460b0e783a60878bda2f78a39181c60a28d8605702cbb62fd5c071218309700c22a09a5bfb274859a35e49f327c940e5ac82824c349f36fe945609f9361258c91e25889f22505bff08482696fec29a0a3922d6fdd7d207e9845) (ReplayFast.packedGroup 6 0x743ca927435d132da89ca02a879623787dd743cc5e3975c1334f8b7e3655c032a59c0168dda360cd9c11742c2ce1575c4f2409c4d427d0c23cbd05a3cb456f15b909d741dc8235e5d0306f81c600d5cff2a581f208a8275299ca6638a5cfb135874573dca3221f456f428907915ac56a268856d72adcaa35c5cc73548a927315cf32858a1a1835cef2478cd22504f4f34589553a7ca963d346c71b18e9d73ac8ae0505c8370d907951bcd263ba537b2489c8148ed46e4de827a48e5ce7247876a24e5caf29882413e2cdb23e24f3f42d8f3d51bdcae51b4c673199cd9733c21e7335ce329d9469737d05e41d4fdb42d8fda25d5cdb3518d4e2bb546f51b9cd72989469734c4ea1565c7b2489c793ddca8a24589e22a84f733dd8f71733ca7608f5ccb4308fc34168fc1731cdbe3965cc33458a663885cbf2a586d27005cbb084957972dc92a28e5cb370f824172bc29648e5c9f2df9c9e3708e2172ac96a1f75ca729689122a85c9f2e28aee386cc023718e19725ca967255c9b01e80c1265c9962689c971a79c013d1d0823d14ee74208ee5724cd3e34d8aed715ca766fdcdca3884f632a28f61624cc5a22d588f2a486ba3968a3609a588b2a486ba6ff58873748dce2bb587724a8dce33058472489c9960eca9237586d239958232488955253c922253500b4039009033ca921b88c5e39840cb0328012033581b2978e213c1cb8a3c14c6b3198c6a2bb580b33b8d062bb580713f86055fbcdb61878e095f4ca76389575713f860d5d4cc423138aed55eca961aa81f209a55773488da551ac212090506f298823d3f2c9ea2e68da53cdcf363f2506b2f283a5419cffe417d0b642c502f372902b29b8c1a389457335081f213f85be15c4f972a08d321968e3d3e2ca8234c868a38f4f872a28a627154f1b2a28f193d9d0a24274f632988aa93d6c7e23d5cfca3d4d0a23e54f4f1b081f27004eeb2a08db239c8eea38f909e3cdd0a242e4ee33f290a23b84f333758d3a2a486a23964f1b2798ef13c3cb423954f0734e8a922df8aee3748c423954cff3398cfe2bb4f034038f013bcca5e2aa4eef402900e4224eeb39c8edb36c8e093b4ca8a3bc4eb33428eaf2778d9d3aac9da29a89513a8cb5e2d689a53a7cdd63a6cd523964e972be8d622dc48832d788813a4d00e3ba4dab2d38da903bc0ee28e4e372f283a1387ca7221c4dab0238309037cbba10b80de0de434b1168b4e0d281b9366d0523d84ce303784220de4bff0398bfd335ca763884cb33fe8f892ffc44e0e94abf1e880352aec75624d8771252cc0a2bb48830258305205c0662524793366898636a471f41c902908cc23208b80351c0ca7638a462f41c904116cc7562c289361dd45af4248f3113eceb23bb41b733781b6727906d105ce1e2858e2d000d7a6000818260843771d687910b8cf864149069034cbb60a980da21280d106ec08e0c040d3601837901bd0923c1403b2f08bc628e402b3c290963c6400313e80020ce8692602806e61d845600e82ca00482fa159983a00a85ee617402b13e80021a4980a0ce806e61d845600e82ca00483022d5988e2ee82fa159983a5e980da150837618b97d200a8f3a6178ea20f08f1e0df406f000837616b80d100ec62e5f48b2a62484fa000833a7178b1620285b200e98466218d6a2bc8ac61a4980a0dd987a01487560bf830201b808e5f080de0b8841661d856660e819e32d800e33681ba3a442e3150862e5f48b2a62484fa000833a7178b1620285b200e98466218d6a2bc8376034987615982e11a4c33a11186920b28ac62b288810ddc33a13e82a60aa980a60e84461a482ca2b18aca0bf84fe0dd469300480160c086332b583a516bc33a13e85e2105980a11183760e785472b284ef00582c9105c5ea617437711183a10b8d83a32d802a3368f3206ed09241740d318b97d213e80020ce9c5e61e80d262489362c2803a611985e1c0957a72586323d78ea24198ce235a8c9262140d3000833a18b97d213e803a6118b2a0b2801614997a660e985e06785e6151870213b8f323a58f5618a83da0f0988a6028bca11183a5000c002617402b06784ed000c0d261d800262481ba179802906ec4fa5fb80d261d81ba602841600e98461c0854e00098920a8837616b8452113988e5f08b3e01d82e23c38ea23d9869238d98950ddd7ee13e803a61180d261d854e00098922ca82a218b97d200580e60b297c20c3835a1498076621983a205819e0dd45af0e79c4a1498433087860d105c3f610d843260641bb13e803a61180d261d87025fb82a210785ea06e97a50dddc9213b41bb03683c218a83763c58f55034c00262481ba617988a034980a0f18bb65fb82a218b97d213e803a611852660e819e15285ee13b8f3a3a88f1e55d837d034c00262481ba6178b2a5fb82a218b97d213e803a611844a10582ca0c3835a149988660e819e15285ae03480e65f097a601d804a2058f0a3a78e9a3cd800e2af84f516bd7d260e819e2ce82a2)) (q (ReplayFast.packedGroup 6 0x1a59e770879d1d79ccdbe3355e6f2c68bbe2bb4ff33fc8cb21db5dd70059dd579acdd61835e672e98da5798ca7228e5e5f1ab98863965e5b79692862719599796c9ba26b9289795cb9e1e4422708981220995e530449de1774c93a774885d793ca4a70b9dd224e5c837208d71792cfe63e9508b05488953a9cea6422420b082823d791cb261e05e431e688b578fca022165d6f3039d6d78ecd3624b5e3728c8879424c7964245dcf28f89ae239876a7735e3309d8127047812600d5c070239c05751cb6a7515c1723f9c1572ac0aa2da9ca978bcd3a3694aa734e8aa578acd3a3955dbf29c9d8d556cd3276f55572cb8375550c99a23153971b782693d3c9d63d34f5b1da8a4a3d6893d49dd54249d827a7389395554dd06250554f29d8241550d2760a595522989542551c8ca2ab554349d82965548a6255189aa2738aa22459541551d27609e939608482965548a625569daa5509546553823b0728239551d27602982965549c5a5558a4e33495462ab5e27072895177bc93a759dd66380554b77b90c1551c9122419546552876a1e597da24e5e232688269787c1f27065e1b01e9c19785ca2e21f4e6735486de3995e1301e80bd783c6d2782cdd63965e073f08efd780c80e77fc99a3694d4b352850624b5dfb25d8f9e1f75df72bb9df320b8c4622d4ddf3778bfd77bcfc22265deb36c8d2638e5de708a82753d5cada34747e31f885033d5893907ac1ea14048b32f388b220c5d431669d41778c7962255ddf2dc8fee40950631d9893907dc1f64185ddb36c8e0170edc3a24e5dd729c9c85224dcca224484f1da893e2139dd33eb8fcd390c89e7328e41773c93e70d90022a74feb3fa90c5772c1ca3475dc70798035770cd2676fcdb238f5dbb099822a1ba450314081a576dc82222d5db31e5889d2acc9e62ac5daf0729c5174ec81e2255d0b087823d71aca3e3a08cd22a79c3a2505c53084989329a82395fac1e606957db3d587d942dcd5239650a33a08cd26fe509736f8e5533cccf239550932078891420c4fe15a507f1e68801418c1ea00d505b2138892415cfb63e950532ef9c69413c9b274e503f34c9d09034c3ca03450372409891338c2a2338500f16897e913dc3265f642ab0aa84f513cc2aa13c42db0a882d90b5c2a20b5437b0a983790dfc2a60df476f1d5876d1dcc7561dc47771d58775251c91e251489729f8895250c91e250493b24789392a7ca7a2a74e3f2a08e3d096ca860964e432a08e4138eca8238e4e4b2a08e49228ca7e228489f29f889d224ca7e224489b29f88993fad00e3fa4ea74038ea53e8d00e3e84fef4258fed407d0964184f7f4258f7d405d09640f4faf4168fad3cad05a3ca4fdf4208fdd404d08241f4fe34288fe13ead0a23ea4fe742d8fe53dacf6a4154ffb3da90353e3cf6a3e34ebb3fe8eb93b5d0523b54ac34248ac13fdd0924134ac34048ac13fcd01e2b04fef4058ac1281cff22814feb3fd8a053f9cfea2814fe33fb8a0525dcfe225d4fdf3f789753a9cfe625d400f3a9800d0b7c2a20b74e472a08e456fecd2a6fe4d0f2a48d0d707c9027074eab2488ea916cc05216c40df0a980dd706ca967144cc32a49c191e0c75a1e0478f1d6878d24bc92a33041a724b81a52abca8a2ab4aa32a28aa1257c92225749532488951256c92225648331d888311e1c75a1e1478b1d6878922eca8e22e4ab32a28ab122fca8e22f48b72a388b5230ca8e23048c72a388c5399ca923994e572a48e55397ca9239742732a58271099ca96099426b2a58269396ca923964e632a48e61242c9e22425cff1b09cfd731c6ae731587735198751a4c3e21a45d3b23a9d3976aca623dd5da70178871768cdd23738c4e3c1980a1e45d9f08481f21b582772a58275727ca763409c9e1e45d9b18f9bff2a59bfd255c9de29a89220728955765ca1608f49573428955764dd361f65d8f0848239762cb9a365426f2a5826d761ca763409c123888e2e3715d837378d7975fca9207c86de6ff4f0f075855d343cd4e3c34cf33438cf25d45d7b38b9d6e3895d7733d975175cca6a0904f4f29a89220728f4d75bcc027364b472d18ba938bcc0e3448e2d242ca8a2424f832fe862f18b8f8175ad0ae3ecd00e3ec5d673f490ad729ca8a7294f531e59c2e1f68f523ea4d9f0b39a652a9cd9e3698cee3c1490b296890a2a95d631658d2a35e5d5f15b8e09371cdc63708aed3e6d0823e65d277498791755cc0e7555d5b2978f75755cc022bb5c1f3189c1d754c8ce55f5d4f36f9d0f1b89d0d42ccd8241d907342d8a8242c8e3d3bcca8a3bc4f3b41c8f39752cdba2a0867234c8e3d751c596750cd2a3605d3f2f98e2574ecb6a02a876a1f84e9b2a586de3a65d373ed8f91707ca9604c9c1d24fc91e24f4aab2a28aa974cc0aa60c5d2f1e587dd74acd3a3675d23748853d749cc7610546c72a486c5748c0620b258931e698913f4d00e3f44fb742d8fb5747cdca5d55d1b02880aa49e5d0b1a19d09745cd9661d8f05) (ReplayFast.packedGroup 6 0x832c75a1d8887d82dc3560b25f630a2827a43f4e2329d828a8209f6229d8e26388853682d87523258aad831cc1e82f60c328d8e2582fe08238960bb1388b9e0da60b743f8a7651a91c117fc5fe28e60b323a9a8d82bc5ce82ac4e21d460a71378751828ca761d88926827c21e3728a3921bc75a1d8886d826cdbe2a487622498a760848a39825e0963a38e7e47e60974628e7646459771d6876229b8c1a21f596f65d8d6265b60931d8875e7a2608f3078415822cd02821ca76388a08328d824181fc1f215e51e71a6874d470c27a44b51b347091b21da91e5759c9ae2a74f972939d662504e13240907d254ca562544e0739c8f9527ece0627e8e1181ec11204394fd71ac9c271a5fc70398bd67f1607709e928981cd68a81bc8ea59d4c4b3158c4a2bb606b11c8099576d5ce5768e7657445470e785460e8601380494f1819c92e2bb44f70a884f5818c08202e605f0ea8ae600d605b2b282c90a3c27e0a39289815cb4e0bf605356a8e7e56e604f2c58366812c05a0b24f5f3fd90213cec53238844f33d78f3a13c60472d38305810d4061da93f9801e006505560f19f960d034cb06034603f2ed837980ecb560bf6037145860d80cc08e0be55cb04495c980bcbb22fe602b3a28e7257f602739a95f5808d5ce39b95d9807c0820c0601b02082f9805cb4e0c04a0b2878a0a7d260138048e6e39a94dd804d4ea39d94e153bd4de39b94ed4f2c666196864e4f2600f1a286724f7600b01c94b1801c66e59460032d583017ffc0720b75ffb3a38e865d05ff71f48b757fccbba0de56db23b88d623a96d97fbcb362dd5feb01d843a52c5fe7173874152ccb3e0b654af52e94b223494ad7f8c0e67035fdf2dd8ffa3c45fdb7f593860a592017f5c28a09e925925ccb5606e45572888a0a090455315589721545fd327a80c57f3c0e611a83a50f9cbca0f98bfd7f2c7ee18e5fc711e83a57f0cc521e988b5770ce6a7705f831fd8b12017878d6a3c9b26a3478b0178b121fd87896cdcd267e04b272c78b261055b2b316891a32b592f6ca992e0f69b357efcdbe5f45fbb36f9fba5f45ac70b39239659dfbe7f09ac60f099657f0c3c60f698f17efdb726a983ca6515fbb36f8e5e31f874d7edcb227e982c97ecd93235b99617c9c46e0bf5f237c982967c85faf1149fab2f583a17e9c01a7365c072d59c054b6ca562758aa91eece324b687b9377c22a1838606377826d33cccf23895fa36578d626545f9f3978e6235398857e6ca422a75f9704a812200d5f9332b88ae3285f2f2438c1a32b4eff7cb900127fcefe3f08efa2a181121e58fde27f88957e3c21e0905c4b712860d7e2ca1628686110bac2ea2d85f8739a8db27e0cd7a7378e397dfcc5e3988e5e2618d4e28589526088b266215f7b1a1889330c879620788923924cf336f9d6e33c49772258fc225d5c43079827209b81ee710424b7368e6108dc23628682497ddcdb63824c673968c663975e3f380810278f5f731a7874d7dbcdba41c5eeb29d9eea3885f6b08a826d7d9c98a267880d7d8ca760925f230a29211088cd267c841e708881e609a5f5f39b93715fac2225fa5f5b1a7826d7d5cd7a15b8e117d4ca7676349973758996396489b20788997d3ce7648d5f4b3078e257d1c3821815f4328b8e5d771c1ee7715f3f26d89ca4c8588f7ce8aaa3a9c986262988d360cea63605f3b2868a161ae9e227cdc6ba3965eef3178ca1781ca5a7bb5dfb29f879677e53f34fc827a4bd5dd378182596a3ca4a1da9dd1423cd2a7be4edf2fb8e0d258db0664983c26a349474da827a51747c32709f351edc91e1ed8fc63f59c363f684fa41e82061f08d7d1eecd324b447b7247896225187ba0818ede13e8fda42387b51eec7ba1f38fda41d8d7d419d0662a75f3726d89d24d45f3329289414d5ca3e25049c74d589c65c85f2f3ea88597c8ce767c85ea37a8820541cd0722a75f2b4b3827a4f55f274fb827a4bb5f2328f95517c7db2605a9a017c6ca4a5545f171da893d7c4c27a51856ff2938a525bf5d8336c9d8238f56333498d2a58c4eef35e8eee2a752db3498d2a4b65f0f7c3922e0a293617c3c29609e94557c2d3667c1c27a5165e4f1da9e4d7c0c9062ab5eff29c82410e4c3922bb5efb26d9ef73348a4e5545ef3133874d7bbc9122ab5eeb28d823d765ca367655ee76fe9cde7525ee31e689022045edf0879e696d6c5aa19e9b597b6cd121055ed73178e617b4cc1a7055053388841628b8dc24145ecf1718d423f2507341c8ffd7b2cb7e1e4486f29b8c1a21b505341488b57b1c59a4e35ec33348d79768cd3a3969da23985ebf00580bd213c9b22135ebb03980357adcd021e45eb304c88c5712c0e67124ac32b08f79781de062275eaf36e867a38f5eab1058c921e45ea71d88a397a8c09e2025e9f2ca8d1d7a6ce6e56d5e9717084e21d15e933178cc11edc7b635f5e8f135869a1d15e8b31688b52e5cb961e45e871da9b7d7a0c9a209d5e7f6218e55747c22a7475e7b))) (q (q (ReplayFast.packedGroup 6 0xf74f033548e6125fc97e28e4cdf18892ed051ca522a18146334935e4d193223e28db220780aa42e975a3f841470788d2a7cf8a5235e907641e814670d825a0448cdd386df3e495a1164924cdf4d19ce64c747d708d81aa19d87d629089c2337829648c8a76386821e7158dca3318e262f98c1e23b92062a781024008faa70d885a7cc881a207922648889222a38a39386d23229d89c2290921223b8a9e3ff8fb64179d7a48d8d2636e9eae41c920a18fa15d33ccc320458899337c29606a88ee71a81ca48947d748a87d63c0945a29d9f8e06a89d234a859a3c0945a33c945e29d81d64fb867275290ba42f81ca70d90123b98f465129f3275082061578cce33783260fd93861738e1933cd12e79c8cf23319f1a5124f031668d2a06a9efa07294491f5d22a4f587d65168a767e39cc65178d2629d89d206a93ee36e81ca16d944a6d68a4a18f86a683e90ba42f9c3640489423868cc616aa08e4e184e273e47d74f5912e48a81aa1f586961b1945e3498db207281be07185b613f944a181856a8339efa2fb85aa4ea93860e3a18d1f5d3d648a81aa4fb8db607285b6512a0ce2fb93aa137a16e5178d267be85aa0ab938519dc28a19d46832349f9919dc67608d868209e936629d87d60879c563728e263008c1e4a2810214d852a7a386164ad83a604380e662f47d70788a8606a92ee19b820e5e2936a36e9d4a42e90c60729c363c087c24d4825a29287d6044810e7c5881a4d2a19e4ad578b29d90fe33c9e727eea1561ad87c24d48cc64d292b67cc811a3f18146096468306a8a5209e978a1a0936a3e290ba70d81ca1f09cee4d4578b34a81aa4bb8db607293528339efa2fb8582829928919dc28a19d505312c99b525bc38e18446772a1823609e92ce414936a1b186ae3549cc64bb9ed63988e5a4d9820e4ad8c2e3168dae29486764d2978a207811a3f88ef63ee825a25b88a1414c1aa41492ee087869607284fe79e87c24d4860e18193662929cee36b8fc6833905e2fb9dc24a2868e0e092b5414d0fe2a181aa083867e36ea0fa42e9c3607287c24d48a4a20e87d67cc9f164d9881e331932629d8e2e4d289021e69051831ca768315d7775d867e1a395c575dd66619d95fd585dd7639546831a88682861537b29a937a58559ef2c68d1d1a0cc5e31692b605086822f499ed867e12a4c94cf329d8cf279c616736f8e2573ed3c685993a9386d3c64fb8d7a331a08e38693aa0e883726a85b5b73e9e964f19b5a4e1619b29a8a39865ccd26a361930dc9a99863c2ee00d618b039849d860ca6a2575d7b433a18275e61871a88cc1860cc2e3178c5a48292222f488997a8c76624d9ea185fd2ea85a928585eca1228c823d0b9c2e612461770dc9ac133ccdbe33c617318f9dc185bc6ae1d1616b36da1696cadb2a32841eb08581e96b4c6a21d24f9707e8f956b3dad26b3616b1888edd859c10212a9929858ccd26085ddb3348bee776615f135874d856c6a278261573169d7b36f9d7a39561532fb8102216612b240a129853cdb241c5e3f2619e0920ecf6670d8a5226d8cd224e883a1f55c3b239876a70e8a9d27ecbee27e483b20e8e01608cf663ea8a522fb9e3d585c63a25753f770f954d4f2c1aa08d496715b89651e1e1321e14657195864a5854d874f28d864fd52cb3318cd260892c9852c0120058135420c6be420614715b8e01850cb862e4988584fd2fa09e93f984dc6ce375a13584ed41209e931184dc21e7086133071823584bc21a0905ad36a78d6a6b45bcf09e94016dbc75e24989a56cfd2de09e93dd631d92624d98c56bbc76a2da9bcd6b8daf26c193db24d9a111c8db726da883e6db47131c4871a1c3872a6bb47131c49ae21c89b3d1c4c7121c19add361c64a4f64d770a1829e51247d72478a4a3f8450314087d5259cd762598d8584acc627906127391a1237328899833c9b683351174458035846c64e187a119700c6ca700611f28e88322f18e2508eca6a0878239094ca8620787961f58f923ed8fda0948895846cd262928cd23ba6117294876a7415e771af9e75844ccc6608ca62608610f0a19231608c9d60729821842c1f21b59bfd407c2864814cdf33783260814cdf2be8b3a08184f63c28f124078ffa3378b76841ca4a7c541a307b81a200d53db190864e4f661030a1829e48a5f873499f85088c9c20884f5b26c8f5935fc9d235f60bb176a0b9803c65a80349971b48995271c7c22715d432749d4183fce7a83f5d6728f9d65381cdb23815f272d59f257cfc9d27cf539707c9395747c6c274750372a49035254c9d625460ff36e864e83ecd2638f60f73538d4662197523975d073349d0624e48b328e80ea22c505b207905935fcd2a1668d7d83cc75a29a9e2583be0ee3a28e8246260ef4638e8e47d60eb6d399322129b41839cd0210560e329d9f8d79ace224435b8f6e39bba212995d295c21e1a89e69253c9d6295894d837c75a836c9d62959e25835c76a2fb9971834cde228e60cf3348f95) (ReplayFast.packedGroup 6 0x39b96bd863c59240f617f2e6880985bc5c67a3616b009802e1d7813622e61571748745845c1c609145a316985a249360f72e3a0f515fc98a15f60f72e08aed7a9c9267a95a930f09a9159cc8e259c60d32918ed9833cb662f984d232860a720888fe21e608f13084c648e60832e888017e6db566d883c66a85f57208a129769cf7e40941eb06f81e9309ca723098b2e21f5cb77698245418ccd24185c4720888f6790477b23f88227f08a8e1e69df27118c121de9c15711caee7119cb57cfcd521ab8e617a2c82223f9e8976dc8fe76d5cc30729cc228d98917cccb822025c83720894161dd8765d45f1b83d8e597c5cb1e0dd504716385a64b34d9b36690457b5cf6a3c442531da825142ccd2642c465719986554c6c00e4c65cab13f9ca9345e1324fd4a673458a657b0c79623387d97abc08e0c14d83274859a34a8d817a4ce5a3958c5e1b94f377708f364145da729c8a327699c3d79eca320905e5378d9efd78fc9b67b05d7b272a115751c9ca7515d6326d8cd275857ef33497ed73eca627425cab1af9f45673c1aa7be58bf023813519fc76a19f90915e2df0231697632418a1228588b62668e55424c8ce424560f06a9053293905157bca4e5fb532f0879efd439cc2221e4eef2708eed438c3827e24f4f1a2960d19fc67e3d34f8b1da8f4f26d8a4a24e4edf3168c5e57b4e2f13095ad0b9cb1e1e041df0b395f9076cd2a7d5414729486263b7400f051800e4cb40fb04380f903fcd1233d8aed003c28600340fb04492ad003c27a0b9800e4c58dbe43a8e2d003c27a43990e20b98d263e293023d393060039d5a4be400f29289b624788d62078a861e5876a41b8fba3ef8faa70d8fde2149f1607681de03f80fa0034f8b09e82e620d9d5a24192fa3b488ea4c1876a66d9bc93d3cf4e0b94e3b2989f0120ccbde20c49772359c2d0b9c2860b9483b6df884a65342e776a827a4c4883a4b78a524be89ca23a897655593163498db25d88382132978a4c1876a334893a3f18fce70d905e3e7907a7708f8a38e9caa18f92c630b82e6491578b09e931220e8ef64b7576309e92fa23a92760408bee3bda1964c1506f23a881e7944ef7087906d25dc27a4be88ea272883a4b78a622a1824e4a8810e3bd93167c086c64c081424b1881e1e5976234a81e225d4ef709e92fa23a89ca2948d2636c868e2248e3e4c090ba2419c363b48ef64c1483b76a827a29892fa23a9f024c0881e04487962258fba20e96174b69305555c6ce7a455530ab85dd2afc75e2af49fb18989f941bc1ca41b4fe335486da7b54ef73349ce53b5cd5239541af3f88ef5003c00e3b581ad35ecd2a1638d794d3cdbe38b532f09e81464c2824e840531f294a16938bca763899d6e38b4d1b0728d194baccd23824e2f36f8a7638b96163354d1b3469c79217dc0e21792e30868a3919fcfc23f3464b192964a1999665192c64a19f96b90a3c28e49d52632ba8ae61d8a0d1495c80e3238805494c0aa23a8b6a3d64feb26d955120eca860838db620e46771ad9ed5051c1461f58fea19d524302a9255413c06a5554feb3fa827a41388363bc89e266d8a622ab89aa7c084e23258c9a1058e263318dae28d8dbe372823e67381aa34985361d2863e490a0fa42e90be70d90127cc8d722da9321413ca6276a84e22ab932e49880ca3268b6a02a989d3faca6209e904e3bc87521d3898626a89e216085ce838863e20d99b62ab9f0273b80ca2a1924249492ea4b893223fa931d4bacb6a02a98be620876a4ba52535e2933202a9881490ca86495924249492663fac91e2928fe9413ca624d69daa7c08aae4cb934e232881e04487962258fbe3e6904e71b926173bcdbe3899a0331e8e553fac20e36e881e3faa0f9281cfde28159b72c9878119dc24e19d58bf3498dba19f90b158cc21a553535f11c9c61470d1c243f49f70be82fe0248ea1217c0f20eb485721589f62175347261898a15d52cb1a89e3e2aa52b31338741414c9b673b4fa32989f8d051c14608d4e1b0878dd618447d70728235051c1ca62f85ce160853a09387d62989daa7c08e1a137874e3e88cd216d81461ad814209e934649592b20449051051ccd218f8a622ab88ca58c81461a6827a4d793464c892b236c8891051ccd2032827a4b292ea05192553e8c5ce03298ae0639b25386c24e1f58a622aa898676a81ca62f85ce7c08a52386a15a66d8cd209ea17e4d1932249590ae3e89d1166dc24e1f59daa62f85ce032853a66d4e1b09387d62989daa07298be17380ca7c0858214e99b616d9f8e3349632032827a4d792ca38692ea1a28147083814566dd8ae05d999962fe0a614e824e1f58a627c08aae1d484d63258c9a66d98be35a9bb637f9be962fc24e0509bf262f9a016d6ca622aa89862ab8752322a0823955aef26289868638575673d35e4999aee4cc59b709381426d899ce62fcbee81e4cbb32e8de15f5c07a02e578b4d7876a4cc50b71ab90b55d6caca2b88d1d492c1fa08097d50f7c372)) (q (ReplayFast.packedGroup 6 0x56e840a1b7a1b5102e00248e95ba3f88a9a3f584ae1bf8f02316840a892865e05084e681e99b1102cd523968a163dd8a363c08c5a48e8fe22a68fd613e86fe07c82761399e8225c9d1a10255bb56e8e7239e95b1893c27e49d55bb56d8e8656e624b4eb8e864ec62474a38e764a56003173a0017a6de9a89195ae39a95a9891ce8239d95b97a6d5a67a695b1800c5d649da00239e8e860a490d64a4934e4a560038009275890ca622ab623b49da052754a22e88ea23f451934d88ee22e8149d5288dce8e452934d814ce8a3a195a5754d5aa3a395b1557e0523a28e7256b48db55788da754555f55988d255762330a6929588be22e56d8e8e56b622f39e8e7e56960030a4928d7f7c2924a540e309780e21eac7aa0504f8f117a001010c1fe01080b10aac3262ce87ce2c19fde13d419f06782a901fc07e02e462f18b8bf13afcf8e3af80b188ac0b23af8ffa2dd62272ce99f182dc05a82d62232668d95841cae230a5f431ec80bd06dc19e32d81b54d0c2924d058bf11698bd780c9ea78053977d0a105399d39628d8e65343cd0e2ea48570408bee21547471ad8745390cc323906153207a151745cd3a74548a330c879620788a1760ccd23499d81370cdc23525f433f18fb642455437d09541728cba6728621f30c8e49793c9ca3349e4d886c3d661962171da9ec16c3c76a6c35e733409e71884c1ca71e620727a8da5880c67a30c8dba3925ca327a881167fca7279e887d67edf8a7e354ff2bf94fd67dc22a37586d218459f372882d95f1c8de5f18c8a67c99f95f1d9fe67d87ce5f159f35f087ce67c61ff8738c9d87ddbc26b08426699546f2938cd251b444312c844171ddc762f280ee0ea61d33409b671759e5562ccd2a6734feb2928fe93b1cec6041579b05781525e6550b084911e70f5507038821204e508b5ed817662c4fd73f5950515cc6c215c4fd77818fd63e195093f5d08a49a44fb1b19c0e7ea8e55128c4a287f95bd128c4a257d9b6687482364ad81d612895f66d98cc606a8d0a57c8a4e26e89423f584fa138947687cc5920288205874cd0257e5d23321a1cd128d2b612895fe1aea1f1128d2b6880863e12884de541827a4f1869e5719ce257e862239aa1d16d9c4de13895066d9873e7485b671cfa2121e495f62c89b668819bb16d9c41657ea1f66d59b6637f9b6187dc41657e8e6a87d95fe18886a257162130d6873e883c4de2c59d23748a20b14882356ece20a35b8d666ec620b6f18d6a6ed61f787d9b51881e20682195f9881c622571869e87e620387f95be16692b587fc6aa87ed3c609e92b587dc4166d38dee57e61f309e93c587bc3e6105496f08c896d1f8c8ea1da87e17b6cc0e7b661eb3119e41774c7962378112774426b320a1cd068c22a09a9cca07181a209080e67e261e71a78749878cbee655615f1aca15d7cedf3a51a61df29c9469876c6b21d061d775b8c7e42561d36d59b0a1cf9b79025c0960c061cf3c18dce78a61cb07c9bfd52dca7682f4c133048aed4c8c1f209a4ff31d58ff1490c3a61a683a9336cd3a398446b11a8b4e06e4b132c480a252d4b1349093212aecb121e342e324d8aba0b88cd90dfcbb60df4093220830602489a583be0ee76ed18647b8e8647a55d376e95d257d8e8657355d33a28e825745dbb58095fa3a395d51bdddba1bd61c759d88de5a65f4f0faa04d7c2ce8239d9375251df4e2518e6a7c25f4f0a282967d34f13007801602e42ab15282a9001cf123c982da0018379870ca3609d61bf3169cda79f61bb2788aa14e2d25e86e94de09e9cd64e261bb0a5925d7eec6ba7ee61b70a4901d840e102485828a4c261b361c87ce6e45e0b1e7880d06bc20e36d825a20781ad2adc0e60eb45af1b4822a7828cc22689fc609d42ab01b85ae7ff8ab60aa5a6f0b39a6d096c20e078866e09650e729c882223f90e51deca721de5ff72bd8b3a7fd61a72bf84f61db8f7e3c25e8301e80be005813d22cc8b27a0618b0e8a18a0ea5eab2f683a97a7cd027aa5cdf2a582127a948bf16d8749110c2ce11047ab22d88be1ea8135732c21209b581b36f9819703cbda0e8507f29d8dca38948f723d907d391cd3239f9071228ce4673288a1543cdd6395550300f8af621294ff1f3876d53ec5fa70354f7176a0a9422c9d253e8a625438ef275689d653d9f0254088ea1da80a653f8a4a3d49ec21e5881e3e48fb6422550f54392da54057db0a49275543d50e2748cd276a9f022ab94f653f88ca1da8f8a02987965f657372f783a55b0de9e14f56ab7378e055a0d68239f8e8a5cd56835aa8e6e5ab567f59f8e6e3a29681361d6c23a2a1a5195c656361535726b9355841c9b284147b727387b53b3c3c23b349ff23789fd224c8ce2245f7b34c9f791f8c9b21f85e5f3549e5d3d4c8ce3d461af34e8675550d54239861ab32a886a3285dff37f982d5bbc98277f567f59f8e7e5bb61a75af8e7e5d154b702994b5383cdb238361a302994bd867cd02715619739b93115b0d6c2) (ReplayFast.packedGroup 6 0x18f9c1a084897a221850206b8a8a102958a3929f8636b9586719a11d227c2064b693a61da9e064e747471e5850206b82062a682521d193b639e92761d49e06135939e3f58c3242447470818a622aa898a706810a225889e207840b14081ae0818a9a0949e065628e7a30c92761028fd519fc20649f8a5a2449ced140d5664a38292559820676a956a0818a9a094867e49d840a3f59566781958206b95b623a85022629c9654e8dba2989cba7c095267de959119fd56608193ae19f92da567467f0818a623d8928e76a9f022ab89aa781956a56488ca56080a61e5906e1da9d9106bc1ae49d829206b92766c395664a38e864a441af42d81ae081988e2a6874654489ca3f68c5e3f5814254695161d18fda317820662381ae76a951242d89ca2a68fd6050951a81e8c2e09488de670827a2448c7a4b6928619f99c5546cc2e08182524e892061e588de04580a622799c23ef891231e8f9a4e799c662d884a7b04fdb1d1951242d82066239b0e7cf951a4ec93a24e3920629f879634a81d627282064b69e064e9939e2478cd23f68fc63e2551b7cfa18642d874654489ca081988e545811209e926e49c956234a89ff27f8259545c27a4a05513081988e76a939a09e927942dd566081988e4eb827a4a347473169d29140cf6208141af1d19b0e08184e248e92da76a9e0606b8d6e359859642d9f3e5d8952a5479512545850254650b71d184e248e81ae165820662395663228aae42d9df506bc2067819daa2a684d63f584e248e988e55993ae55a958202a810e23a81ae3228c5a05080ca5f041af55982064b6959e247988e4eb8a866c395b278196fe560a1867cf976254e952606b959177ddd2249b5d2b08197635d89f01140ca521405d2309e9c9d19fdb0e55992924a3927a49f928237b867d73bcaae0815c9f4eb9ec64815b0f0818a5e3d8898673b8aad66cdd5a4e655673e18205557c99a34d9df5140c9b21da88ce1e585013a4c44e10f4a6f29b9ed10a3cd3e2df8da509acd3e34d8cae79b8ca9081c26a0a382060a58e913d2c1d68634e934a58e6e4a442074a2a2560a3826a4a29e9a3a4923a08189567964e9309a955e49d94f67a6420709a955e0819275102c4d6876420772e952216481d609a95ae8578fd68638f4a0288e924f282050a3c40a0a3927609a914688b8252727440b0a3927609a8e7e88c428f0a3854209a82521d4874a10295ae4a281d613884d67a7923a3f595a6028859286389d23d28e9208181aa891440b094875209a9e9e0a584090a3c28e55995bb0a5926d0a3d5660a3957e09486aa1d255670a3952272e93a90a3c28a81d426b559826a49d9fba0a3958f0a2957f0a59205559c28e09aa23679c826b09a828e89295ba49d54ff0a592913a9c04653f428f09aa23e56a426b379826a66c828e8149276236c27a7ce93a90a3cde609a829666c426b09a8e8a0a388da0a5927634e82524818ea64359d21236c28a09a428f09a8e8a788426b094a0021e48b9e48e82528009d2a27a879234e8eae4a2828e3f591468738c5a2e2826a3218b7e31d958e23684ae49d9e5e548a03a16482ce6908dee69148db4a2956648e80ae566a25a7e0887655f88da6c3625b60b8dee60a4ea73a98da5895c27a4ea6003800a253313a23b78aa1ef28d8a1609060034518d066219e2a3109809788d2761d1c2521d4428f094828e3a287450a3de220a393a9788cc5e1b880ce7888e5d0a3c2520a3a0521d1d27613587450a3e1ae0a35e8386d9275452da3266b842269f42530948f86452825217492767a092923a292897a0c25217497d93d4c76a3d45d872a4a03a27d8a2678a55bb0a69291452c25279c914a3e18251452d14a49d95ba7618e7e4a55d874a295bb452a00249d955e094923a56e91463408956761959a27a84165598c1a02b957e66d876a032a08e23a981e325987956ed14a0a69275147c51e87b514b1748253094914a56e9e6b81d93a956ee23a7ce825279a514b56e828a45293ad56ed5ba452c2524529e6b7389e9956ed14a094828a56e514b88e82527a0914a7ee9e697a0d34e7a08e8288ea24b0a29f3a4ec5e2328d9e217a0e23a4d39e8188ec25288e62477339f521be5e837ce93ae094828266c514f0bfa03a3539095452d1464538e824525e4309c826e2688a367cd5dfb0bfa0320be8ade0049c41479c4d64795d532409e4166cd28a4a48e824a3556349b81e2481440b8919289094c40a8008a622ab88ca3d889aa3dd92da7819f0251a82524e3827a49b425348e99b256795624e98d2a09459b348e891e66c8d2a754927a0949205754cd2a48e81d6028827a74642532da8251746d39a4e88b6a77e59b34a3827a51a93ad094c252606c27a4a14253247827a49f82524a047e329287e1102c5b610255bb4ed8e764ea440b56e927639e8e8e10299b249d9fde14c981966ce23e88b55bb4a385b65f6440b10285b649d4ee33b8820542dca1642d465f09e93ad13ec2964a3440b102a052754440b)))) (q (q (q (ReplayFast.packedGroup 6 0x44190fa43b8e6e38fc9ae70e4d23174875a006875e00989ea2e6880e82a80b91accf862ba85e227991861748e2200c8e3e72e8512457874a0318ae600b8ade00981221ac811630c8c7204f830a3484e3f3e191c1388d10a0a591f1348d9ba672854a6684a7b0a29185253c28625349e70a782923e190fd253c292433493f04f9c191efcf9e7b0429b02898710a0c9e6729425334e80cd031cfbe0318f8647340c709491d63ef829a43d80c645d875a169893e44987be458a09a4749d7e4568d2a83682811efc2524758fbe37587b72a28a620879ea5094d0f603191761ed87be47482523ef493f43d80c609f91751efcfbe0a690f6031917625391c629e909a429905e4048e061ef915a4738d42279893d29ec0c645d8fbe29e861e3e8916129ec94e4718a4e0a68eda3348fda473494f1d6a0da3ef493f3e487b51efc5a63499e3d0a6d0f603191761ef829a47247bf031917629887be4758e7a71691cd1efd0f603191763e191ce3a191d282687b709f91250a0d1c678f8cd241e8f6657b41fb2a5822a7a940c707e91d229d80c607e91d23729cde3e642232a2a0a107ecfda47381fa4728e8203187b616082824718cd208d81aa0889efa4758d22856428307e91ca031a0f243d898a0a09c9644947b7031823a4f28fda47391c633481fa47293563f1905e71a8de62ba8ad234780c63a08ae600b80266b491d63cd9dea18f874213584de454813e0e9816e10a99a907ecde60318fda473875a2ba8ad229892ca74291d606a9dca3498e6a25391c67be8f36160863e1d240c71ef91d23f691ce07e915a34a90f616687b6031912676b91c66738235031d0f6031828247247b71ef91d23f691ce3a08e6a47291d6031988e44940c71ef91d23f691ce1d6a0da4718cd22ba8ad23478a6207e915a0788a8634a8032144801a2b7802643d8f76166919e1ed81aa5b085ce44f8baa0318b6a02b98991efc7be4728a5e51a8f991efcfda47381fa4568d2a4588a7a2708e224499fba4758dba19c8e7638f90ba42f90c670d90123b9900a3f991c62478a3e75988ca7d481aa250893e43d859a0759d423f78b661ef9ea24674fe73889dae44941fb43d81fa4729cba0a0912507ec5b61d690f683691c63f991d21d28fda47389d218f86ae4758e6a07e8f353f9dcba3e64fdb3e18fbf472829643d4f9b38891253e4ca9607c9b6d287ca2628789a53c6cbca7f34dc3286a0c1357d5fe191966533dccf6361973d33ddffa5b18e825ae494b30589492afc84a6584a7f0f8a0b5102ca7e2078fe61024a5b14c8d9527fd8161eec16a5ee412373581211aac7961da881e7b09d3622541231a786b204895c61ac869e33d412329686aa1ac86ba18f9ce227f88a20a592c24af90da4ae87ba36e8a46270907223888f223b92ae4a992aa7099dbe048812a74049ff1aa86b21ae863e56f95fe57d92b627f95f9296ca5a2af86b282282964af4abf1a786b22af8cf70a5929d2afcabe39b86aa1ac863e33d955a0a590ba3d98d5e8348cc653d85d21d4a20e1e44d5f188926a137861133dc2964a64abf1ac86ba0a592c1296c6b2128861127fc9d21668e6a7609dae57c48a32288e763a09609228d60639b9601227ce6a760484f6c2831a69946131748751147c10a706426f08a8dca1a7826e1d2860e184851e7dc420b1d1825208247db162858e4a342532979469082c746082a1b649d8f6226a8a5e2ab8f1a08187da4a3920649b956234a825223ea0e24a0927204489fd1f6caae2328f6226a92da08187b206b80a609e9c9e4eb93a64e38d2a24781d67c09e0674687864e7923a1da85ce6d7420b1d1820a1f68dbe3a69cc67a047db7f7927672e929609e93b51dfc812202877e2af420b1d187da082889e082827e49d86a622f420b2a08a5e84282063c6920627393ae3bc89d64e9891e79d939236e9f027818aae4e8939e02988ca2078a4a1da9ec22138f9206a820a3f9484f292881e494939648e8f5a2138c2e833489333d8dc11f6c7461f688923c6928d224c89249d9cba481889f7818251224ca9a3f586623498a5e06b9d5a49e9f02781928249f811622847db0a487461f6927616d875276a82063c6865e02984e206b923a03285aa61547df3508b9e1728da51f6dcba5f647474a4874609e93b11d1d4fe73595a919fc5d60da45032779c79102cfa621641db26d8cd2076420776a8205094ca9a06b927e3e1800e4a34207081927907ec1fa7604207298827a51a939906bc20609481ae2979daa49e946a09e99b106bc25206b82061029daa55c440b14082520818e6a76a956d094c2520818a622ab840a7c0946a09e93a1102c2062419281094c50206b82062a682522988746102867e4a58e6a39e8d264a4927673b87521d284d6325863e3f58e2636b88911d1c2062989545102c27a029879614089ca1d18fbe3f08f9a4309d121f787da48e8d6e3588d5e22782064b6850227281ae094840a1da95a239ea0aa49d440b0819e062988aaa2629bfe) (ReplayFast.packedGroup 6 0x3884f8f3f98f8d3e2ccd23e24fe738e80c53e3d1560a590d93d3c0468694a8b39a8a89282ca4e282494f294894d3ccc6ba7904e3f2908e3d3bfc02e775482f20ba1e9388ce6a77a49fb11d94f920cc76227e40f303c8831382c0f25cd4d7b82480c531bc4b612a9275217cbd62174b0b26d9c812a2ca527764a0b26d9d05249c92649849fb85a80c5265ca5e7d249731998f4d257ca7229a8375020c0823e3448712189710b8cb0a0b847771dd895e68d832e0ca97f1257c7765f89a2e0cc9a3d1ddc77625783160c69849257c77660483266b947770c483220c7982518bcb0618b8775253c8d685448d311e9fe121bd44a5168cd251547b75049406334940d1acc6e231b8132550468f36f8e5d1a2c68a3a08e7647f468b47b8e6a47c411b40291ed031c0c60469f61194c00e46d411b3e881190c0cc1e41f41fb2619095046c0c60c0827a43740c703183021a2811a7359165046c68a0318a96046868e43fa0a247b81fa72e9c96457898a34a859a83c91da08d81aa7be8e6a26591f107ec68e1a280c62a5a0a247b811a43f89d2356918676e85a61ac915e34a81d61ed81fa4768cd278f907641e8f3e4178f6638191f21b49ede42684ea46d855a27e8652451a13645541fb2a5a0a247b875a29a895e07e8cc63758d7a5aa91f11edd0fe4578d2a46185a63569dba47b81aa7be81ca47646b33a780c51a3c0c608a9cad1a2cfe603146834f29c69127c94e468422308898390c1de0e088c9a272f414b155a0a1031c11a052830244680c600c801a009802e44b90ce08891360c19116238849e1ac9d09127ca463a089c22a78ffe41784fe1b19cf285c91390c1ca463a089c22388a9e40190121d690a26fe912a3318fbd088d12e08888ca234886e4484223441912e2708e76828907e40b9786282978e2f98c96448910e5dc881e29086820f38efd052c302446814a0889135052e0de046814a447830244680c644a8cd229389b63a1801a00c802e00987b636b8dd644e8d260c19e3e6cd9d8241e8c321968f664449116382862672a910d0c1c5a6433414b2a28302446811a8378a62828912a74292ca44d89b606a913a3cd8d2639a863e7bd85821d2411b41c8f8643b90f241c8302459811a47c912e3cc8286461411b0c190f238891860c0916638c90ee44b90720318ae600b8ade009849e1a68696455814a31c915e0c2811a66882ce53d9141127d07243c8e2246183060c0916638c90ee44b80c62b9802e2b7802604e8112127915631c868e67a449f00680267a3a16e176915e43f80ba450868a02897bd0c1d0f238891860c0916643b9072031802e0098c2e30c91561a68306135813a1274e2343c8e2243bd0f244290fe0a490ed442cf8641c50ef41c8f8643c918643c830243b9165441d13a2a4a0a1440cd3a54350d32fb81026654fe74348fe543ec9ea20350f7029a215434d0d243bc02e00990ed0c1cade0099e8e85b85da0c150f3434802e009828a0a5829e43390ea43bc69e7daa15e04f50d30c0829643750c74318e7e3a291fd431d18e39b919142dcd3a783509b3758a921d889260879e6141cc30245a90b6431869a426821e440802e009907204e9bfe2628f61431d0b60c0916a087910200b802604f90737d6907142dd1020a49189426d1ea0a59101402ccd247643030c08f923e6c9e61d44f930068ad21378d8313882c9279c52e08d494f33491ad1acc1aa0729c6a44a43030c089e63f986b23e4480725397ed1acc75a006875e00989e21ac8805253c56e78f48970758d810c0c9e63e6900a0c08896253493f33498ad225c02e0098f62261898a033893d147c2864334303781830203182921e58a9a43c910244288de2078e7a83f800e43090ce3f08f62225898a147507309e9131402c9e60a490ed3f9c29e2794f9b279829e3e64fdb6b09b0a0ef9bbd3efc1ca8604f9b2798f930a490fd388c28644b480724580ba2014d230a59185279c01a00989e62988d225428241348c27a43a49e73e491851acc75a1d789e2245a08115ec6de3a681f28704303279857a3e480c615e88e21ac85e21d6801a2b9802e2b7802634880be3e690ee38890d202aa1ae0eb813e0c090da04584b25f097b25eb97b61098c9a5f14e23006802634880be1ac8ade3ef8e220c2a0b93efc5da1ac86b64ac4f9b0a58579388c6ae7a54a1f27a8f9915ec6b234e8f86279875e46191c27cd857a27a8e222874f9b1769e65388c9ea1d6801a1d78fca2e685da01f880d15ecf861ac8d3a279918603191c21ae8cda7cd8a3615e915e43f801a00b802602f91a6029a1ae04f9156045866a5ef457b00b802617181f215e8276121813d1acce221aca08a44146b30a586b1388c6b23888f9a0a590f13e6cf861ac9f622ba85e22b98de63788a7273782964334e231ac89e63888f930a590e9388c5d220d80c61ac88e23e18e2200680268228f92795879202e8b9a246829644190d243b8e6e02a98953e4c6b28228f863888cc63428d220a58a42)) (q (ReplayFast.packedGroup 6 0x2b3a1055cbc686556572b2fb9a8d525c0a602894955c9c67a1a196115c8cc32235811684956ff045948d449dbc244999e55bed8166bd87ca6bc566b04381123b74c3b2ee80722cf84260b6c2da7b58c3945ac37258482ce5244f3b34a8805073cdd6783822212686c61b4822a45a99f63518c427018f3a22b81cd499c0a602a9265201ca4e20142e301482e148fcaf680b51171bf9115402ce8240249b72939669227c9b6227515b0c99ff5376c75e48f4d372129159143cdda1434ce734d8ce53bfc01e3bf482f240882d5b1cc4e3108c5a0318aed201ce8620141db29381d9557cd3e55755834a6a1fd357d582357566b3a197ed067c31e06740e328c80e130fc8ce793458f16385a6483488b222843a30f55a31b88249070c6e23179f7e0709541547ce7e59a548f207951d48fcad22ba95a12e4e1d63258d79073d48e2e4923d070c1ce0708125319c75e1d89509092c24a31956af0dc95a5547c8ce778546739f8e8a519548b522951d5a0d80a6d95607581968239c97255aac46e31c56530329871549cc32549564f3229ba5591cc5a78a4da335085be36856075a09729531d5e258a82ce53148bb22e80c5522c58a1679489580d66657f837256b4eb335085be3ac46ab26c88ce1aa55f31da9b9157bce7251655b734f8d3625255b3198865a56f55ab196864e58455a331287627ac80c5567c4c612d9475564d63e53982ce57f558726289a23654e132e689ea38445cb1729e55560c66219395c54f9d3e639c8e7e58e53e75918e8a58f53e34dd8e8a4da409702585753a8d3e21da93e5025c9a63a8809555cc22a1b29c2155bc7962338fb674e54635158e8a518541f1da941d55ad636190965d3cec4da3ce44ef13b83a5559cd521b7a07d472c6e21ac81e603191c954ad52a60e55474a79b09550ce6239789a2870552b1b489a277951332bf9131549c116110551f54792cd44dc76244d551f1619259546d88678a4f3b3058b9232b4e2330c88d68488e21157d72239e9729126c6d27da448f3ce83690b4c2d215740930e08a96779849a123898a2688c560ab8091441cba21389f2d2c9c8fe29b8b26441513b44e9f19545dc0e78a5513371902953fc6de44e8e9950ad4fe50a8e765a94c133018c112d4cbd62d48c71542c8c603154ff39f942953ec38a0fc548f80d836916bc5ae67d542b5ab8e8e5cc533750a96fa0a59335521c4d67bb48b337588b150ad4867359429521c27a4cd426b2e7826922cc22a2a586d278388b233053ef18fa1c94ecc94e75a81454e8c0f217f539f18e9e254e6c0f228e52b36589bbe0f29ac1108da9a10899bd4abd38a4ab92b14e5d31686593094d5d6825a852d352992c352a8e6e52752bf4af8e8e39f96054afd5fe39e95f54acd4a25278e7652a52af3a38e7a53952a7594964a39d964d185ca1a18540f72848a1a03d529f4a79ac20f399094a7c3ba0ed99614a6c75e1d888b603152934a4929a64483d264f529b0f683ce6ba52936b799320f59b4d498c98288852531749eb548fcb862bb50cf29290cd312cc620318c49473d1ce75d93c619e945d475cd027b2496325891d665783ba6af51d70f383b6641510b0c798d1441ca2e7f08dc50efd1060ef91d60ee9109475c3be6ad83ce64043bf0f483d60ef98ed474c40e68a51cf75d93ed472c1267104f572b18f55471cd3a88141fb07e8ef1470c0a64e051a301e8f1204f519f17380c9464ca2e39488c5143c50e24b51770458e4145acdd67c64e471968e45459ca4e36c8e721698d263349d5e78f516384091620a5827a50251630a4a101445d15248f91611f6d1161f69525458c59e16192d122cc98e22c515f27a8d3a762515707c86d678c40ff03f8dc6335426b79584e209a8da522bc47a01e88ae455515b2c1804e1db5157039813d454d152491923e4975153454948616694a1454c58a48f948d0decbba1098379339cce624b4c6b1758da527ec9fa81949c714e82351f0c9c61f089ae26e9361092cdce3748c6a092514380c99e544fd86e61c8dee61945f76de85f66cb513b3738dd25d4824917dc5f66b051371d780c64368c5a2314f5f3d78c3944cc0762ce840e67c512b2ca9885449dc066995123108842e697511b60583266be511716987da49b42d710482d53dac56211fa031120cb5612083090b5c3121528b3e0b54f272ee909a2cd8f263da8c39426c4067fc4d871ec80c933dccf64268d865ac4f4f1f38f4d444ca2a283824125fc97a25f510f053800130fcb3e7fa9ed630f510b0ed9955441d10644298e20f19915442c3da0f29a7d441d9226a283c26bf50f34d0969543bc9228664cf73568cf5437da766fb832662b50db009802e04d4cf733d909a39d8e6a5ad50cf26c9ce541cd07265e9bca2119bd1428c76a5cb509b33d8e7e39e8e725ce507341c9bde210999541cc83e2129985419d7063a19689180c6e63b586f100acbba10980da802802a0de45ff18085fd020c346020502f6319919402ca462709066) (ReplayFast.packedGroup 6 0x75830a58686866de8d322e79bb6356830e45f91820c084da5ad9b0a294955a44990ba42f9ac23d98f4617e8eda5cf9b2e3318afa2fa8cb61e49dde16082d1122d5ce5ac961a4c2859a6d583526c282ae31b441b095800610690b6122959e6c284e60c0959e5df97860ff948a27a89f6699959256c873a3db905e46784a20b38e06538448b42d85d66d59e56331a19e1c384a2162936a4ce936634c8a523ba441b1be841a1229b55106c41a0d49b0a13084b63f5441b1368419128c2924b342570958005122d0464d8858a58d425719d8256120c4d645842e370d90cd095d162138a1fa0b882561a597725ab425787e82e209599e609e8d9d0b8c2e2103c69622f42e34e193d65eb82ce61c9a6605791410a6d68a5a8876a59d41c31468235042c6e23179541001c29a0849cae0a6810a842810a0fd81c20a682e26c2840e1909b7a1208132122847211f9bc26b08006699448367982e205a9b09103c2e26c2a15e08496ba5a2964a5868672752816a6de90ba43099e63d98fc204c848a553969a066818e5ad948e6e998722948e0e59d8be61ff8ca1001cbba2cf84c6130819a06380066e998723fe891a1ec87ee1ff9b926ed8afe7fb42e313284d2135834e1be948a6d582e20ffd3ea03298720288b8d0b8cd5a1ec9c5e14c852e1459b926f19a226cb8cb60b8434f5a2830b49d8102658410b19d829a07083fe0c28d5e0d382924ce92ee4da8dba042840e4fa84da3a4941d042c10a42c84824d2430b0d3830a72e96ba5a2964a19e8dba4c284a210396761e180a60d59871128c10a5a690b2120d72225a8e41103c90250643ff0a681c278783090d3c30a72e919d0c2c6120c29b0a1d381224499ac20d39c622348ca26f08daa4f1434f679840e706430b18484de13893ba10fa0326b09a66580830a45a9ac6548430b57184a256f86726de41c30a681c272e8fe21b7857a3998e9a6de8c5a2348dce6b096c60c2834e6e98c8a31e9b0a3f6959e12d82b23f5434f0d3864659588d6596434f57888d63b7430b573968a5a683fe235964e6c241c30a6830a033825231786e274386b226189a22669b7a55080c6622811e07086fa55a84d24119b56568a1423288caa3058b1e2469eaa203834e12441c37539d0e31782524c2961a5ac96b61669b5617781c2134a1425a88ca22f981d90c2c29a7ce830a170841b6c284b6467440f07b841a1039bc21209a65170df3a0c285c246782924bb8d9e136843e507e1764a24d9f4b3a0323679259506d0b26e953eb032925a0b99871170df3a6799c1a732919e26789a21709193316919239545c30a481164d2430b57385c26c29126063816a6b098726798ab6234807a2b59bc20c293c71049a65170d64a4ee93be136843e17053bf58695ce80c8d9e52753bb6798152658538386c9bb52afcabe6e4531b2f68ab5473c38603d464356a9666190963d470c2924da46131ba9b7a35786125c995cd467d5ce0a492b542cc1866584613599963e19a95fd0a6c29a1844ea34c693292abd2fa02a924526ac9aa48680aa4804a1f48788ea48649ab02891c1213c84e04395c9213d40204593b91e1c0ca52598711bed1161779b55170c5c26b046134588a6276a92da71687866e486125079735184d2da1e19b920a182925d845c3573837249d429b0a685c2184884e3e191ce6de86fa7b394f6287484f21386131358611213cf864739b7a1be85c67b387525219229170c29a1708a6276a9f0221394521359b0a1d485ce032818e61c484f76a8f6227587866e489aa2988aae7c093ea5088ea236e884e1359b0a1d4874e16085ce18f80ca42c987286c83324e0484f6e4976205099e605a9b0a138948632680ca6de9bb686c867a4ef45c30a685c213586776c2818265845c35ab91ce6de86fa51593c66de86764e185c282a467712c9b0a1cf9b5616a92290a6c6763e1867621382992e3c0a652e484f86b8d3a53d9f227f5919e7ca866e6de8a1e3f28b9a27a873e6ed9d862134a1f7f580ca61c827a0b9c0aa4c9429b19d944e48a942e34ea1ae0a68b9e1768a1e1389e2e6ca941a27782e657c94490a6d3865eb829919dcb8e59a978a3d8898619d945305099e609e8bd2514566b5e28a6276a8f624b687862618aae6e486765d88142679816a6c28c8a3989487138873e0329b5608098712e3d6ae2e3519f7cf8fe2316814259a99e52e3d22a515944e4f58b8e166941a6d585ce4e180ae4679871513df3e3f88c5a4f1943e050944d2e3d3d61669b56173938644b80a261c97ae13586b66c2824a12f8b8e4ea8c1652157af4e193d64f1a01a36742570959b7a05a810e1289b09513c116679541f09e978d4fad432507944d3a8cea24fa578f4bf800e4c354534aa800e4ae542350e94521da94215dcc5c61d251270fe840210191250ebe12e0eb56af5dc800e7c355f759796ae57d577309e93395d8d21e489876a4864abf2af9bbd259ccd2259575309e92fd5cfca52383573781093fd5ccc44e7674acf))) (q (q (ReplayFast.packedGroup 5 0x41a822e1428dca11c860d0ffe1b23a99da67fb42a71fa8639001d9620ff80066e482a62c784061fb9ba61e18519035c8121e880d5101d96261c82a61a58303658848a61c42d705399e50a9c0066e483fe6589bbe18487ee1e283026ed8af64138cae2cb8a7e82d9ac20ec81ca0368bb66888bfa0129c89035c1ca72140b70f8844e0398609001c3fe1ec9962184805a0359b0a1b89bbe2c888861ff9bb62bf80060ec95460b28bca0c380b60cf835e30a890231e9a666d58a760319bc27219fee14890226cb806e0b540070ff86121ec80d66589b0a1b89bbe22187fe6ed8afe232804e1d580062be9ac20a980da1c38a4231e9bc21018bba2cd909a3c98f1e1c79c724069fee2db877234b832e3338eed2becb220168bca0fa8c2a24082ca29d80c602d9cb1221db0a658818a6e946e31ec83022c18d360f58cb2062870e055904a6e980da67986e26b040d718480d66ef87fb2c887870fba0b5035c6120d583fe1ec99620c080d66e987fe1fe9bb61e183b20f2a0b66b08b2a34686926f193366998936688852e6d587920c89bb2532478734d8cb2412923e3229bc1035c0d60ec83ca82d9ac22b28bfe05699e5035cd3632c904a2c1870e80b80da0359bc26b099e61dbc3e27f1470f0138ec61db46fb0619ba51b8c7fe22b9bb648f9bc11a5c17a6c246470d6864384c82c9184d96205d98710d3c34e08d45c314b8791162c05a01e9f920d980c10ffd9620ff81826c2451b0629b090ffc3fe65880062a681866e98c8a246835601680c2021807a23184a32849e790ffd96261c83fe6ef848b325841b05f9ba50ffd8720018a9a05f9ba63268c8a6f083fe22189190ffdbb661c80060ff863a6e443ff2ec8b362bd803e21287ce54091963de8cb23fc8ff6412903230d8bf22dd8b6e3498a460cd8cca3bb434f14ea0850c0c8462129ba61fb9b91024dac20f29961001c0063e880910b4cea2486425758695ce0b3949d024c2560018e9e09580065df82d28578302024834d0c0e15e1b2830210683fe7079b7a555977e8678092470865a58a952258b963a36c93b1024c4ca024441b1be85de586930a52785926d5430b1ec89190c0c4d2857977e0c0968a02483090c0db0a1b29b7a555977e0248e2e19684c254840931b28dda0879f46438850a845812602442d309580060b4869e8799f7213781c237742d30958006106961a57382d24ef949e67982ce04583fe699969a80e9c4d0b4d5ce12290b65ae968a586930a) (ReplayFast.packedGroup 4 0x6ef803e02d80920ec9bbe2ec88360d5a04e82d86927179bb62b28af22ca9a666e48b362ff9bc60a88756679807610e80de0c89b5614b85161469a21037c2a22cd8bb252ca2263c290163fb8cca2fc40b700f83b26f09bbe02498726ef867600188361a49a660de9bb62bd832603799620ff80b60b543ff219841902dc6765df978602d437b19d80060d69c5e3268875037d8720ff9b9100fdbc26ef867600188361229bb648f903a4108f1671c803e61c80de69984f66b0837a036996113dc35629f83e22ca8b2e48e9bc66e4832216c9b5614b9a21037c05a0d586926b080de5f599e500fdbc2001883648f904a3b2904271c871e40e806e19d977e5e18ea66e4803e699832645684f67fa9ba60fda1f610d99e621888660f89b7a17f843d00fc67600188361a49ac265880da00f8105122dbbe6f0867600188362c5835a658848a61ca04e29f9ac2036860e699837a3c88eca041804e6e487f6032460f2d384ca807448b19d99626f0800620d803e122835a2c58bb21a483e269982ca48e9c5e0a88b3e018831e6e49a226d587562c185321459bc6146db2e16c8cb62b0448b6b080da0418ec23c580de80f99e60d2a1f5101c7fe032422f01e80e600d800a)) (ReplayFast.packedGroup 1 0xfc91a33da0ee86f400719d80066588c8a1be400719d80061fe8301001dbc219d8006))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,27952979976),(1,65596),(2,16311525660298),(3,8812358572575),(10,2001149307240847881),(14,8354875116201114),(15,312561624265692423868125380737),(16,4758338403678032390),(27,199463),(31,22588232324),(32,32124522121),(37,595841864647464786880712854),(49,105667),(50,52514953),(51,34290097823),(52,7499696068109),(53,1097622064492535723135108),(56,8388199889581711),(59,4511425704497862283),(60,27702433451),(61,29706755211),(62,14179574231055),(63,17417494972610),(66,34271477390),(70,4547524318470662752),(72,25954172462),(73,6837815472627332),(80,27694546063),(81,6849983639559897645),(82,66422459),(103,13690644608068105),(104,13357128957589),(105,12252775786643),(107,45154860),(108,55677125),(109,2237908869945502212),(110,15828877659791),(112,94899),(115,4600510262313046687),(118,1182847685273247051831),(119,2328331109168385380903),(121,49888915),(122,93843),(125,13356179985540),(126,34291965153),(129,30244114476),(130,30244141100),(136,34288006815),(137,27824827531),(139,2337789375381929529988),(140,13356717902980),(141,148),(142,109243),(146,17554119163055),(148,34290884255),(149,2069500516304773218343),(150,19661703626254),(153,21381065870),(154,4493199372972290217),(155,34007774879),(156,25543126158),(157,13078081645710),(160,65389261),(163,33480880312),(166,2069861580121076435520),(169,31327623365),(170,3842321375841801),(180,2291078250185218887704),(182,1164148211437266816518),(183,10351222039006726),(184,28671613377097),(185,7895056138907657),(186,4439931887864602281),(193,66942623),(194,15421268400201),(210,31319215759),(211,253),(221,15696548432516),(223,10492441101620746),(228,4367592539003116203),(235,16109934304427),(239,31721608237),(247,2768959281218686048780),(249,31856088719),(257,31327604873),(258,577126495305366597022732),(259,50689719),(261,66447596),(264,3320640435233250855),(268,33604335282),(271,12805221734031),(272,5444222898795205134),(282,16034633436815),(288,30111260318),(289,32122162831),(291,2338024902867904973960),(294,34274623118),(295,4547101281371875912),(296,203),(315,8248834508543656),(316,21799390178355),(318,17065547186732),(320,33484286612),(323,33081648827),(327,26213909016),(337,12805221734056),(340,10911423485731878),(341,223),(343,2347211964076680849473),(346,13081444705446),(347,195449),(348,33469329055),(350,34273574542),(351,8670293209736358),(354,8317763634405001),(355,6414429654905374),(360,7189173038514745),(363,34274629791),(368,33484296341),(370,33484271273),(381,6697285614336059),(383,4006951489216804523),(384,4511986727751605406),(385,25550480554),(386,4006951485453719178),(389,17209580414122),(395,2237627807292230148),(396,15897598187146),(398,53579973),(400,59857064),(401,31332590252),(402,4583551739885551135),(404,4042416295539687455),(405,8949636802314815),(407,8737565265909785),(415,8776875235429512),(416,8606200408656),(418,8954177934656121),(419,34291965118),(420,46487207),(426,2996110820121608),(428,34279874207),(433,66942647),(445,4582425770742852750),(448,34022746348),(451,1804118820301838858),(452,25549692993),(455,203625),(456,4258729892171250748),(465,33868019756),(475,32124524175),(477,8175442374234153),(478,7297279543834266),(479,2143720755092259411080),(480,15696548434117),(483,15696547383940),(484,33484296376),(490,4294759099380866698),(493,2328764796420014506014),(494,9776435061256),(495,7659221030466258952),(496,33344825433),(501,213),(502,8738254325314092),(503,33476931241),(504,4088545416614408),(510,62218889),(513,2256065243031828024),(514,15970888681608),(517,32936921749),(523,61710025),(524,27968494750),(526,7331833062660668),(531,7261198185168911),(533,11689812225722413),(535,2310156276534583319723),(539,2328765220006869123102),(541,31730014916),(544,26757124263),(546,3912760448536079),(548,66447031),(549,1182775028582410907161),(550,11759150178277902),(551,4477021452532792),(552,4584540748992791086),(555,16452051345033),(556,17553048041119),(557,16383207118022),(558,14320815146638),(559,50691255),(560,16383207115918),(561,16383071587470),(564,32126883471),(566,4601566205235451929),(573,8177645568496324),(578,59087561),(585,4584538968477758618),(587,17212950832818),(590,11970670340647492),(591,4400307123819686408),(592,11970670340647444),(593,8954177924956793),(594,16661983364269),(595,22831664241197),(596,30254925972),(597,127701),(598,16796599290004),(599,30659676804),(600,16791219267629),(601,6867998037942250040),(603,2309344500429028658308),(604,6768205724679711),(605,11687544348772364),(607,17209454072986),(613,34022736557),(618,13766485359625),(621,13378667591008827),(625,245),(633,185),(636,17072545414264),(637,4006810749039628455),(638,310080955790626680631388362378),(639,12113722505224),(641,295536007888346133676176406),(642,2310249386641492024),(647,7191377029119000),(661,34276210354),(662,17144228196537),(665,34022742229),(667,34011454148),(670,15419385610271),(674,6849948455055694381),(679,12393708111573072),(680,30256771280),(681,17556943504568),(682,59095256),(683,7050091122667529),(684,65389264),(685,16105367754383),(686,16040144767620),(687,16244136778300),(691,17349985278124),(706,1182775522678407211540),(708,14595416696841),(713,17419770632898),(721,8742729321386152),(724,8953282166611115),(740,34291964593),(741,17143958958249),(755,8425243860378778),(756,14177430941711),(767,16104159270543),(772,16661983369922),(777,30789702829),(782,4440864526978569),(783,2256062974486942220),(786,32543459503),(793,62490254),(794,17144228196521),(795,25814917679),(814,8954181571695802),(816,34288008379),(821,66450676),(822,34290916542),(823,4041778162167994904),(824,10492233063878159),(825,17419647444658),(828,11760318409382447),(829,8954181163516033),(831,8918790232984770),(835,4602484786702946472),(837,66421894),(840,15419385610265),(845,22279759104525),(850,33618519735),(855,4583551325958079039),(861,15421658409025),(862,66953411),(863,13237654558633497),(864,15693991204996),(865,44110409),(870,187197),(872,17143959761079),(880,66443419),(881,17419776673986),(886,51207839),(897,26267918565943),(898,27291900075),(900,33474581188),(902,34275423914),(903,27971130564),(904,2292234982895410702),(909,16311526185131),(910,115407),(911,4511584128113225),(913,1173569424516829970999),(914,13449173917031486),(917,34291182830),(918,34291182782),(919,34291178686),(920,34290130110),(921,34288004767),(932,12805624387215),(933,12675254495530024),(935,49114783),(937,22279223282185),(938,28641167508),(939,17144231340728),(940,65383095),(942,207625),(943,5857215542374697988),(946,207629),(947,1078518944019884937062925),(948,59091664),(949,34291178679),(952,6146009968129091592),(953,215833),(954,1173624208233972661308),(956,66437848),(957,59091643),(959,53815435),(960,34288008375),(961,17556950340290),(963,5588619561984085017),(964,44111497),(965,199467),(966,16309646347919),(970,217901),(971,217903),(972,34276195982),(973,4477021452532756),(974,2256062972603166775),(975,211767),(977,215863),(978,10915890115400217),(979,3699591022661129),(980,850138490570293909512),(981,17350658477780),(982,1876493624525727752),(983,12710231904144430),(984,115416),(985,213885),(986,13150294462095),(988,222017),(989,59095241),(991,201541),(992,11442425605167148),(993,127713),(994,11971292707461705),(995,51207214),(996,51217073),(997,605618033157360290394649),(998,98992),(999,217929),(1000,115387),(1002,213837),(1003,217933),(1004,219981),(1005,211791),(1007,64072388),(1008,217935),(1010,33484804792),(1012,219989),(1013,11980299590700),(1015,7588219999861902358),(1016,66940591),(1017,115395),(1018,1182775522675853127700),(1026,4477021459104336),(1027,13218598908457),(1028,215929),(1031,11840973461528),(1034,66450637),(1035,4402421487757451276),(1037,34279888073),(1039,5588935808879710742),(1041,7893822558208569),(1043,55679173),(1044,23381431069204),(1045,171853),(1046,1016519721563463126084),(1047,211839),(1048,6131835420724473941),(1049,2328332169376918978636),(1050,16309915047562),(1051,22962928652831),(1052,16245765242957),(1055,66443451),(1056,12875286273702),(1057,193353),(1058,12113722499086),(1059,2310249382204698132),(1060,22967089928777),(1061,34291969262),(1063,196399),(1064,2328764791741979333189),(1069,34290890399),(1073,8954174041555553),(1075,23380213668425),(1076,16235009186349),(1078,26218151055),(1079,4403687436358576169),(1080,15212554837677),(1081,54368941),(1083,17209721459866),(1084,17482177903692),(1085,5911824787632853529),(1086,8776878598490248),(1088,34290916539),(1089,17413595038377),(1090,3176378666898954249),(1091,14311925751309),(1092,211),(1093,17066901930553),(1094,4185542257601958439),(1096,8385296055686671),(1098,17557219560642),(1100,2165426928438234639),(1101,34276727966),(1102,34285388990),(1103,8601222872594440),(1106,3176526907431739439),(1107,8989425383592103),(1108,8738942889259560),(1109,3501244098221253764),(1111,34290919625),(1112,58818718),(1113,2292234983697578009),(1117,1182883747329690074159),(1124,8988947709001358),(1128,14179610205833),(1132,4583130353959238725),(1137,17556947702456),(1138,34271477380),(1139,15210537884811),(1140,3068292482136298511),(1141,34022477496),(1145,50689711),(1166,23129511976),(1168,8246431608559242),(1170,8313700577473049),(1172,34022478017),(1173,8353566621796488),(1176,33484296391),(1177,17477328736777),(1181,25814925356),(1188,16242538737709),(1190,62496963),(1191,22850593325),(1193,2347211962709950365754),(1195,4584398364663153192),(1196,16240647108653),(1199,4584398362236977710),(1200,2346778489588897054760),(1202,17553723327163),(1204,2347284020301572374568),(1206,115413),(1208,8811378329097355),(1210,3507191623460580272700),(1222,17273598858895),(1223,13378874284209709),(1224,25549422234),(1227,105147),(1229,28507678796),(1232,17482160576577),(1233,14936870577318),(1235,66976450),(1237,2347284021679183145024),(1239,16312200418959),(1246,32805066900),(1248,8176261629252156),(1250,33330098216),(1253,4584539102141251608),(1254,2309849960703451027098),(1255,15147331852488),(1256,2051559162755627710123),(1266,21),(1270,3175749476343380016),(1272,4584539093684748824),(1273,4584539100799074870),(1275,48053823),(1276,17342314117178),(1277,34008009860),(1290,4584397540019192404),(1304,2328765216292125835806),(1305,4584534558191682078),(1306,112799),(1307,2292234983697579068),(1315,22962928652814),(1317,7050091122668041),(1323,2069753493726794387496),(1325,129772),(1329,2069716689086887008295),(1339,2347211961053031493672),(1341,65372841),(1342,16249383902893),(1343,17554119159455),(1345,27689557638),(1346,16382399448718),(1347,34290130107),(1348,17416957565634),(1349,4602448908813686955),(1350,8989158036588738),(1351,2347210621365617197626),(1353,5444822202293444137),(1354,17555459489422),(1361,12117478504493),(1362,13483184410629134),(1363,129690),(1364,17068248624301),(1365,66942639),(1367,8777913017147074),(1368,6415396688113687),(1369,17548210687135),(1371,28391767314958),(1372,17205013863071),(1373,17142344937591),(1374,25952075418),(1375,11840981850142),(1376,17556949293264),(1377,33484296343),(1379,23126917676),(1383,7893279110627889),(1384,17554119155359),(1389,17144363713709),(1390,12530055670828),(1396,4548369567645762094),(1398,2347211962708339753006),(1403,2328330546566200853022),(1405,2291438046679622795307),(1409,2347284021679183145025),(1411,23384653361749),(1413,15487674122264),(1420,129675),(1425,34291184335),(1428,13766477510664),(1436,3718016174550978624),(1439,4584537452873826888),(1440,17142617048233),(1450,4584082397619377831),(1456,4548370807283344532),(1457,34289082084),(1462,15420864111181),(1467,33481133752),(1470,3753903139802347568),(1471,22962928652847),(1480,2310319543990647855),(1482,1155014171013486500364),(1483,13449243309403695),(1484,12599466743455),(1492,14044563013663),(1493,17205419667098),(1494,17350658479828),(1496,3826243861036153880),(1506,66962127),(1507,2291077966644354498072),(1510,23657996303),(1524,66450668),(1525,22586135172),(1526,25814915097),(1530,23932512403),(1537,25550483114),(1538,17144094510274),(1542,14591636559903),(1544,7516516383606217261),(1553,17143954770068),(1565,8988814572881074),(1569,17557215627458),(1571,34284602015),(1572,55915668),(1580,2688657583737434167),(1583,12185803234954),(1611,8317829375878189),(1625,16243342474285),(1627,4403689497001494540),(1629,66427587),(1645,17414535352517),(1659,8883537143519956),(1661,34274628767),(1662,49903274),(1663,61971140),(1664,17557085608657),(1691,3428585126997286441),(1700,3176524285216840205),(1715,2254762350482360162346),(1716,34276210360),(1720,4402421487757457456),(1723,1026546182058183462818948),(1743,13219145482298),(1750,34284602040),(1753,65398953),(1763,8601230923307580),(1772,16798722586681),(1779,7261196016713753),(1789,34021161147),(1790,13238136269205017),(1791,49888918),(1792,25144671894),(1793,32125832847),(1794,12815647311419435),(1795,17273598859435),(1796,33484295896),(1797,16247378778820),(1798,41757838),(1802,1206236493492571726492822),(1803,5984022775561750540),(1804,13904193068171),(1805,213845),(1807,26078940292),(1808,13357121608836),(1809,31998188233),(1810,1755815654322231653519),(1811,31998186126),(1812,55918228),(1813,66447547),(1814,65389276),(1815,51730600),(1819,50684073),(1821,2310120247737564354731),(1823,9436912354597380),(1825,15144361987204),(1827,586580704477760980259844),(1828,17144362944706),(1830,13766481482372),(1832,8775229331034760),(1835,115354),(1837,3970500135050351238),(1838,50687647),(1839,34274623126),(1840,129749),(1842,49888910),(1843,66418324),(1844,5590769657777778198),(1845,115359),(1846,17556679805122),(1848,129695),(1850,16452052139151),(1852,29712021170),(1853,16247378249883),(1854,59078292),(1855,25146769038),(1858,57767572),(1859,34291146399),(1861,8989158838207666),(1863,34006199967),(1864,4473986227043063833),(1865,17419511914168),(1867,5912387943879447048),(1868,6201812535500841),(1871,34022733933),(1873,13238136257932841),(1874,26268053304887),(1876,31998186697),(1877,17418570550466),(1880,6777926045389844009),(1881,24206461151824),(1882,195405),(1883,17557488523970),(1884,109210),(1886,1182847685960446284344),(1887,66940575),(1889,4602447396448325799),(1891,57753236),(1893,128660),(1894,41757759),(1896,17556937735352),(1898,115401),(1899,109215),(1900,11759150178275854),(1901,31998188230),(1904,26267918594622),(1905,13352958760068),(1907,4510276845343252),(1908,1984368426289476630),(1915,605618033157360828066372),(1916,31595798214),(1918,6697561039654559),(1919,2253678104809418547208),(1920,8776878597959816),(1921,115405),(1922,8178677567555720),(1923,34290103967),(1924,26881102468),(1925,17280321821380),(1926,21380010631),(1930,34291184366),(1932,1792763079078849356932),(1933,16247379040923),(1934,17213353486002),(1935,6777926045398510136),(1937,16864779538629),(1938,6003093669052716058),(1940,31733162189),(1941,33484271785),(1946,15416289706028),(1951,8988951878158530),(1953,3753896878814827068),(1954,34279889606),(1955,25953136815),(1956,4602484643750046878),(1959,34022453425),(1963,15829951401615),(1965,34022478008),(1966,6837538849098884),(1967,26880053894),(1971,33473004215),(1974,129765),(1976,15971963998856),(1977,2310319755110411801),(1978,66447508),(1979,17555202859183),(1980,25953918633),(1982,2310249386641485844),(1983,105114),(1984,59095247),(1985,8881876168130585),(1986,8954165164556824),(1987,33344797816),(1988,8883525435584537),(1989,16315023723140),(1991,16791211933812),(1992,30113610810),(1993,16448427479207),(1996,15902169204872),(1998,66945695),(1999,34288009911),(2000,18423023689),(2001,13081846046381),(2003,31870768777),(2005,27836912303),(2007,4584391827307676184),(2009,15969947823752),(2011,605636407174237379394619),(2012,25953132703),(2013,6849983638758520891),(2018,29712021162),(2019,112827),(2020,16248989376655),(2021,7296517979840132),(2022,8316179047280685),(2023,17555470255294),(2024,8600947054114828),(2025,17556679805061),(2026,16448965138603),(2027,16448965925035),(2028,12660651620364),(2029,8989020464437416),(2031,66976492),(2032,31058927306),(2034,28105083529),(2036,8775843361131652),(2038,30108892200),(2041,25953919145),(2043,12674015933009960),(2047,10351222039006729),(2049,2346201817042747686455),(2051,6768202503454263),(2052,2347284866925525792808),(2053,16035036089990),(2054,12530342776457),(2055,15828877659785),(2056,2346778490001213915182),(2057,2291437621368742789166),(2058,4583550495292162606),(2060,12530342776463),(2065,16036109831814),(2066,30646816905),(2067,61167753),(2069,16036111405223),(2070,31586340996),(2071,3356741605425482884),(2072,22592426628),(2074,1829674582451022270599),(2075,4042275347587439168),(2076,4042416647720444480),(2081,129780),(2082,129785),(2083,23129522737),(2085,8953899163648609),(2087,8916931445363899),(2089,31733161677),(2091,98985),(2092,4088820294521356),(2093,30648129673),(2094,17137098116232),(2095,66443484),(2097,129709),(2098,31733160643),(2101,2180251026703606110732),(2102,59091652),(2104,129723),(2105,66450156),(2106,8317005546682424),(2107,8883534312603777),(2109,16661581501122),(2110,13449243308651070),(2114,48062111),(2115,17338547077656),(2116,59091573),(2117,57750661),(2118,2292234983700726331),(2122,27836125871),(2123,112779),(2124,133),(2126,17343119423552),(2127,13769706606656),(2128,17557216396457),(2129,6795940444041697372),(2130,23395376773),(2131,605636534014242895994942),(2133,33470905520),(2135,50683551),(2136,3848456388750652512813),(2137,34291964124),(2142,104084),(2143,17139119786120),(2145,34288009915),(2146,2199384611858842474150),(2148,3320634800101940781),(2152,4474619265758016009),(2154,16386427816624),(2155,34290893487),(2158,30256767177),(2161,4042487016464622144),(2162,49901215),(2163,17556949291714),(2164,66450089),(2167,105119),(2168,8312112098073100),(2169,25953136799),(2171,251),(2172,5047131592479484948),(2176,13449173369910831),(2178,179),(2180,64073941),(2182,4256187252598905352),(2183,6885977045511994415),(2185,2165429058339360262),(2186,496791068624949675822084),(2190,66974446),(2192,115408),(2195,13217236532761),(2196,66974439),(2197,7893140329486361)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24640,get4 s24640 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24640 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbd94a05599d11c8c6763208b9e2e28b9a2ac862e1e082da1e287161cb96061c8a0ea11d8d8e14b959e1be967e2399b7d1e2d3561e888ea7a14787150828d1a8d0ee413454314c9c1112bddc670643af43191f247b8e720eb427777182750ebd0c646142b300f800615084ae19d87560ac8c423178a721d386a20eb42b32448c5e0ac878606b475729c8cae21e8b1628b8a3220a824614e87550accc5a0318c4e3178a9229c89120a882b25b1988624a932e217478712a95d11ccc18262e4543150803e12b8c42317800619d87321d482c21458a560e8473331680c61cc87511d5cc5a0318c4e3109cda27e9139150c00600f84ae1d58c5e0a88a623dd85420328cae19d82d673a88b223442a30a895d11d5c2360ae873731680c614e852261d4733145853261d460f31680c63138c5e2a496c6621913a24a93a2217458b0509e0e23444af3e684ad15dc16a676831a667440310099a60fe999d141c50615d440310091d1065c19605e994d12bc03e0018cf62988f7612b80ca16282d611e8675162c00633d803e2988f7612b854232b8906032867616288d20b5458b16281420b5458b3a785de0c0873652994a239a94a9150cb422c58ba912bc00600f867633d8a623dd8bd612b88d20b5805a02f801e0ab83a9146c2ae7ea44af3e88cf50ffcbd62d596a90d8cc8289042a30d884ae0a8436312c8a250d0c3360c8981668c8053016a06100fc0063298ca2014803e24482a72e68b9e3e6888500fcca20148ca600f9afe6c08bb200182a66bc8342363852e6c19a126458dee0ff43433e187523298ca20a99af25da9afe645867652d884a0b6a1ce78a8cda2b9876202d8a1618380c50b6c78a1e140533e6805106dc5326c140533288ca600f9afe6c08bb2001805224488fe24388860318a722c59b025da830e2e183660d095126059a3233d807238c913a85082da30e8e560fd843a69f8986268899a73699ae2f781420849c29014cca2329803e6bf8006150836214b9a121468052245863a0329af225485326058b1224d9b05014cb160d8852e001858a14b9a1200187ea6bc8b0601485321459b0606d9ad9162dd9621845433288b163299afe6b7858a245863a6bc87322ea80ca2cc8b4e6059a320c791521509ffe3c28f7e645884a34d80a64934733329858a245863a6bc89060318a626b78ca22c59afe6c08bb25da976e0c38b860d98342024981668c8072645867621280f21d5873243c82da44ea1420fd93a228e821218047575a4970e169933d1ccce7239a967a029930d162dade1cc94b63288ca66bf8cf683b87561624a7f0a88a2752782a25298e8252847572c58b821fa98863958ed635187566c1853a3aa8d1d1d5cd6637b96be53a8586590458b3288b1644e8e323299b022ea8b462468b4a2d387564649a3269f858a605831e30e473332887326bf498f82591f24618e7a47a47330d998162e8863a6bc9ade64582021cc884a4bf42db2cf82d9228e1de050448b2638a26395403f279800619d8ca600f88fe031890e2448ca21d48006221836612248872c594b61b9886267f886701a89561e348633438cf51b9ca7228b9d9621f8062072878d122cb1629c80060d08b862e780921228cf62a4a1423958ed6268898e2669cda209887e28e85fe01a821270fa06a1b947ff78a9d961fdc53a1e4403f00f8ca11b6c6da3c047ef2608986101cb6279f403f101803d1eec1121aa44070d9840632947a359f96751e2c78a5c28e725c1478b3a28e7e5c446fb1be89366e347875a4969639b96891beda1e632884a686462f2778a6a4e7448b001913a11ac09233d403f279803d0ffc84a013893618b403f1d4848a2e6848a00f80060ff8469184da62693893668143ff18e852e3648d8e25683fd11ac03e001867618e846a001448b00f800619d8ca61be878612287b21fa818e5e8986661a86126168d362ec884a2c18f81122c52e18e891a25485320ffc41606397a2619985a12283fe21284c65a447872c589062408baa2d18ade2d287561468cf51bec0061e187ea11ac2d611a86f91e1cb16001863a2ea8b4e1bec18e1be477352d8cf51d5d13a395919254384724c646fb5e898665f9983e61683121cb884a52646e35e8986621298591a5d7a2062800119dc3f20ef81ad00fc0060d88b162e88b862e7875200f461388697a1183ca8e11c88a617f8ab5106c41a4db403f52d82b618e8ca60ab81ae0ef92921cb803e2418a6283680c6184860e359968e4c396a659e969e04089ba29280a63d4461314e975a7219d0a00783a9183d95e0f59bb900fc03e83b8cf62468bda2f7913a3958c6e26695d211c88c5182ddaa03245b336989822d843330cc831669541b724d8dee06d451b14c841513dc8a257fa02657e448b5f383fe61b985a24d94d90a8c2a25378e8a53a441b7d793610ffd86637b986d0dee02257543030c098620ca9b490c0c3320cb983d0b5c18e1ee42a33a18e8e53840df29c860902dc75e542409337197d1) (ReplayFast.packedGroup 6 0x10dd4d25338e6a532442f19d98d9107cbfe852a059034cc9e00f80e213884de279800606b84d6034841e10d9cba153842e1e485c614ea17910bc4f610b810215d810e1cd457767783ca669442f65698ee10b98b9153c1ba8528ac60b2441f00f89e6001848a71784f60d0841e0b9873e08d853a15385767e89bb205d983d15dc41a0a59701153c6e283a9bb24e240d37cf84360348cda1cf87fd10dc2fe0be8ac600482c9034df3e71781ae15d80d210da0b62ca9f3a153873e2ad9bb27c3454f71799663979d9614b8ab61539bb25704577861841e1cf86ba08d853a7c39f226eca19110dc0d22958ab257a94c63a095e50b9c05a5f540e300f80060b980e20d6833a0d484da10d85761228cf515dc4da382835a327833a0d58a92244892a254a0ee26189a22668e4e15d88c6026891a203806a4139c3e43b45773a48222458443706b8436122c9c61e444375748b42040836365698da10998ed038c2e600f80062cd83e20388cf60b6837a21882b2326851a2cc9b850acc72233d40e30f882b23268b164a695827e795d20d880e22d2a055038d5d20d080e208d824201881862d0895e14699550ace23a327848a2a483e229f95d22d187720ac8b4a80689f61e2886624680a215d87e610d4b4b87b8ed510dc5de83a900e445930d0acc4360aca0312d1ca7e0d082360188b422d181ca4134b475f586e12d0c62e0a7968e3a096911b8cab21b881766364b370b984e600f4b33327851a0d88ac32109955239cb1619042e700f800613284d206b9c5e04282da2b088e60b986921138b321be81026524b331b88ab2636814e66742e706b82da2399c5e0fd8af21be86e22c4845a11591620b99f6609c4b132ac80d11beccf6717a0b62ca89561e4852e1be8afb58193552bcdb8665283ca6aa4ac3326a04e14686e26e6817e6554ab310a86e20c99baa2129951042c10a0949161042c03e001a0ee2ac810a45840d368a9a5a63680d26934ab76a699326d380d26d04ab31188e5e765806206f81264584a5751e94763a0947d28ecd3a78a87925bb8b6244a42b30ac8ed5289c0565f549fb440931a78a45c71719ece5bb88c624646330be82fe0078631254ce565439c0d24accc27038e5d244d10254548e722088df040a1e10a9d67e0a98e725b948af3a3943d0b9c0aa028967e0b9488353894f239f94a5219d80261a842e5ee437b0dea02a57e8e7e582483b10997e510adb826168326693441f20e842a697841e6ae483b6a99b761099a491e2c8820bf8d4e46447731228a923c08e6226189f510de03239998bd10ac43610a9a291d5c8c643e89191a5c78a1da960519dd95a10e98b918bd0665c0460f636815a667458b05d985d146c83a211883e65243430d09a5e68a842e66743636e79aae10b8426675834a69443430d0912210999e10d0daba10e99a50a0d5de23895e106dd6da21788f223796f100fd4b60248f8600f834202481b632b891224582826be80066bf8a6218e92da6bc858a6c18b2a18386750d0c0922989c5a02481b632b891224582826be9afe00f80060d8863a6bc92da1629b0614c9ade35b851a0d094d6532876a52f451b6bf851a19d458b3588dee18b90a25c3451b0c383f62bd846e11e9a3266b991601d814e889981635b835e6b74363298891224189166bf863a6bc836203298161f3858a146862f3588dee5ba458b275939d0d8c36219d451b6c1975a3d58c710d8ca627e3851906dc03e0d8809302481b61c842a759f96e106dcf9a0a0803e3209af66bf80920018b9a1c59af220fa0e606d82a618b93363208d7a3108b8a2d0980a6c1987614893d906dc2a60b640933e6800600f80921a5828200f80061629afa32b87727ef8c5a19d8a7e574875666b81162348d6e35881b66b7475712188ae68c8326605458b162867511ac98e11a458b3209af62c58bd664594b633da0ee3169cda056858a66b409331880c63178c5633d84162ca80911a5dc6e1a5473750e943239a94351a5c282001803e1a59fbe1d588666c18b2a1cd8235234d71e5a78e8a5c548b305499ad219dafa6bf8d6237b973a0a796bd1d5dfbe6bf8c822e89af60d99816219875619d486718e9af220f87ca217d6ca5b38e825b446971dc80050e3c38e771419706586950a0d4b60a047874af95d90acca1684b428f2968da50a0c0060ac828e0a087851fae08e31b84be51c47870a98cae243873367f87172cb886517fcd3a45785323f2428f17f803e0a380060ac87161c8c236170c53a170471719d8c5e2e68c5a34e858a03282d517fc03e0ac800619d828e3138bd631680c65a045774bf933a3a2933d0a3cf9a0a343ff17f885d0a3c00619d82b200f872232b873224582da0a3886224083fe27a89162f588b21e18c7211d87ea1c585764b4478727a878522ccbd611e88ae7828c710a3c9160a38863255904d0a3c3ae2f5968227a9e0a0d7828d1fadb6a6dc884a651478b1e8876a4d54733001803e0ac87223e18cae2469f9205a8731)) (q (ReplayFast.packedGroup 6 0x91c6a23e682450d8d8ca6528936657431f0c797e668e832a68c41970d8817a043417f0659816645817e6bd44072c88c0203f42471ab86420918e321a8803e123a0ee1178caa1048b223088c0a736840639588aa621879e24644131a8803e0918e3219086ae123845e83b830e2a48b2206b841257495a21b8805a01e9c3e7bf81ae1048c2a2eb8bc62f090ee5d689621b984c211a81027e889f11b9da326c09afa2cf8f5e3a546e312386a200f824619086ae06b84125748e32117836a83b86e1117c30e0d98c8e06586e6117448f00f86a209186421ab8b223008dbe4259d6e7e980c64a689023238a76784848d1abc2461a88c661c34643091803e2c886ae83b86fa190803d1becc0a736a1ee39546af3008c1e7ed9095104c4260d883ba104424700f8cf630786a2091878631b8425091ccf61a886fa2638246016807a4fd42471a8803e1be824626386ae32386e20da471706397a11b8c2b614b851645897ea04946af00f8cf6300898e2c886e232a424700f8cf63078c022638b220b292ae00480620169d96335824614c8c8e1dd46a300f8c961c584e213486ae1a88091091ca7603f824628c9fc2541471700f83ee190cb22190441368a84126ae470f00f8402125867a57446fb10084961e1440773684051b9da7e6c08c3a605460f736860d1b8cb8603f46a31a886af1e18b9257444932d88cfd048c4920fd81227f646a3061836119edd6e425442768c9a7e1099b010c0c3026be9ade0cd9815059c67a5ae40d305980d118bcd52453460f8508e55057c15e27f443b65498ba7ec913110bc5fe60542d733d8c5e574415f0b5815e66b40772bd807635b843a889416710b817e05998b9100c40245245ff05d991515de01253b8e8215d45c729f90964ab457739a94e50c6d11a0c68316618431f0c783160c4983d0c7d8160c79add153c1925e8451b27789ea06c44f72869e3511ad6925a28e825a3445f63697e605f9a51115d6965a28e765a3443717f80c9108d47651f8e6e52042e71ab8d520b94343117845633643232c587910b9e1ee396410b60098660f297a1037dcf27e340936949aae1099b9d00fc09200f80de0ce834203780920ce94b600f800604282e6322890e1cc8cf62d282fe2b18d4e1b98e55037c03e29c80920c883e203784e21359c5e382887d037c0920c883e200f8a72001810a0b98e0a243887e06c855624881ca3bf80dd0c8c03e024832213883431379c5e67f4323001810a02494b600f8a7282982e63228342574890e0c89e2a1c59e150d0c8a20d043231cc8cf50b9c2e652d8a72832887a21d8c9e28c8b2e091853a14b85221e4987633d42e729ca0ca3268b160d6887a2218a2e28c88262e08b9a091a0f614e846a1488d4624b410b02494b600f8a7200184ca1349c5e21f887628c8c8a3268246042853a14b879233d42df0388cda29f42a75bb9ca10a0c2a61e8410f600883a61a40d74729161034d85e5e8815a5ee403f00f80060348c8a03584e213784d606b810e6e6994e0f29aae1db854e44399d5043c4e21378c8a32194b613589e6717851a043a0b60b9854e2ca87920208c8613781ae0b784d613894b60c88c5a3cc82821088d6e7c3432313d8436183832210842df6ea9ab20f29951043dc5e202810e06dc6760b7410f21796ca5b4879239b8b2a5b58cee5b140d7001803e03494b63218c8a04380820ce848603581b6000842f653814e67541b7202851a06d86fa0b7db821f4985906dc80a171410f001803e03494b63218c8a15d830e0d5835213684d206b81b66e580026e69a526539b4601c8af60f28b3a35ba2262dc9aae408876e7eb806e67582de043854a795852664b41b713484da0d4835652d8c86322842e2f59fae38283a600b81b65bb9ca25a0863a313851a0b641b70878cf606d8a9237586a2202442f06b842e5bb9ca218e8af2171c51a19d86f910bc1ae33d81b6316880a18b904e10b810223b823a63b9fb257d4577001803e03494b63218c8a17183b20f8857601686e26e59b9a6ab9a521c389c66e8470f2ce8bb62bd8d6237b9c0a40e90423c5871e3388b6e67587b272646e303286e21468b2e41388621fc8cf68848cfa5b146e30b68c5a17f862d146c51a1b89b8518bc62e23896863a396f51b8c51a2b041b733d8c5a06d4577035880a15d80e231686e26e580026e69aae6539b7e2bf87ce14680da1c346e31b8994a05f9859035c75a2cb806a18e904e25789da035457715d8429171c00600f80d217184e51b8c67652b457720286e215d86fb59b96ca3a296d115dc67615d9b9519dc7c61f29861171dc5e06b94b632183f61148c5e2bc82da03886fa2c444231089a3915dc0020c99a5110bdbaa2119951043ccf631685ae045810e21388ae234441f0ec84e5038c8824b08e8a39c94e5034d4b600f80e213884de239803e03884e213789e671784d60018c9e03486921518e0a879841e153842e5bb8755153e0b62b28f120e9442f86184f610b815205d97b9) (ReplayFast.packedGroup 6 0x16f80c20c042b300f831a0ac801a0cc898d0acc03e2249d55092c03e06180922c8847e0c681220239eae8118ade09282b20248186048808e811803e2c8847e7ab8ade09280b7279831a048803e30780b50c6c09206181221d48f6a1d341b71758319056c1b6056431f0fa8f190c6c9c67954123024833e048405f032805e02e41732b18171061c186024831a0d180510c6c186108803d061c092061805205742a302e825f0158235061c0920cf815d05ccad630a40b700f8b220b2805a0c092ae03891d630080b5043c62e42540b733f8791024c172043803e0248c7a35e8c5a3178c7e2c8805a44e80b605086ba09782ca10d8c1e0a899160619af5097c10e00f809231e8d7a2c8913a02d8c5e31681420978bbe0ab834e11542d723588ee5a6418b0628186153428f4c2859a58642832a48e520ff424771086f60e386e9062c58a653415b6e5985e1f39b7d017c9ea017880102dc03e0248c7a31f80b60628159043c03e043809231f8f9908bc08620041970ee994d05cc092091803d043c03e0248c7a31d8c7e05c822e0658c1e3088cf60eb837a0b6824601e83ea0a395b60d78fca369863a0a089de043869669383fa6aa424731e8c7e05f419705c803e0248c7a2ef824601e8b2201682ca0b58cf60eb8c2a0659b650b5c03e05c8246016807a0cc898e3454247024803e31d8c7e0c682460b5867e03842d700f8406091c03e0248c7e31d831a4ab836a33d8532091422f05c803e0248c7631880c60b58c1e33d822e01e805a0a395b60d78fca78442d70248c620318c560fd803e2ef822e2c8805a0b2968203f82d508bc09231880c6315803e31d8c7e2ef831a2c88c4a08b841237183e508bc09231880c631583f60c782d5043c10e645417300f809231e8c7631f8bbe0348b220e88c1e0fa8c2233d84020b69c920de8c4a05c904e08b89ea2968fc90e8c03e2c8809231e80d231d8c7e2ef83a233d8c2a109837a10083a613b801e1759b660da819714e8195109c3a233d803e2c8809231e80d22ef8c56109805a5a082c9109c3a2024803e31d8cf62ef8c7a0348c5631f831a104d68203843a300f809231f83a2104805a0cc8786100a0e238d441300f809231f815d101e1320cc43e733f8ce61459d250e8c03e0248c7a0348c560c7c40600f422f0a086961cb9af105cc9de33a8d95034c75e1d888b902dc17262e4093024803e2f2822e03480b686183ea86286b60e840b7024803e0fa8b22034822e2f280b60f9831e30a8c6600582ca104a1aa0c3815e0d7842610b44577bf8c29104cb0e18343e702d83e683b89fa11c8cd90f9cbca7369f9e543935d0c7d06a5558009056d9ae0569af502dc67a307868e00b876202d847241a41736458172653424714b9ee908bc0d20c79c6e0c78246034809200f8b222f2822e33d83ae72484120d783e5104c67e33d422f024803e0fa8b220918bca08b8332005801a41a800a7248412700916108bc09200f8c1a0c7830e09180d232a83ea06b898e048805a7f2835e08b842e040843b11590f239e8e7e5c0442f64598da10e9949048c42e04887150c7c246034809200f83ea2c88bca0b284ee005805a002831a0c792427a3a156145853215d9cf26fd431f0348246024803e0fa8b220b2805a0c68016002801a15580e24ab8c1a3409bf6283831d0f9c5b25a040d300f8c9602483e61fe80d110ac01e7af442706088b1108cc960344413262899e1248d9503cc8a603c436729da09d0c7c03e0248246307815e039800a71592ae2f28c0e7248dca3858cfe2d8821e1e993990c5c3ea2c38bca2e78b7e72482ca2bb980a005850e002424700f80920919f4e0304247024803e0fa8b0e191418b0628156675419729c9cb5048c18210b409300f81221fe8f9a0244123024824600f8b220488cda78aa1ae1ae8bc237391362bba1ce0c74123024824682e83160d9831a4948122108819610943670c5803e024824682e8b220fb84d632582ca4a6801200585d21e496ee034813e5579df22d898090c5c03e32480c3323817d024c316091809278a8a2e01684360d9835e28e91c678480b5024c31610a8092091803e117807a0eb805a030828e016807a030835e122428f0168b220b29fd256d828d030cb9e2e680c10c5c42a02482460c5831a19f8411117c4021258379104c0e278a85c2765431f28e87ee150431710a8092091803e2c88b9e3238b9a2df929a54680e20a0831e14b8d8e364841230882da18e96fa2568afa1a586120c59859104c52e03881ae71796fa25684ba2be93960d880ae10443332c88c1e87482c90c6c31a0cc9a3110ae08a091410f6bc88426bd4093091803e0248b2234e8c92325929a1fb8a5a28e409300f87fa10a845e32584d20de810e0648091117c24610a835a0d49eb510ac03e1fe83ee0918b2232482ca7178c96006880a1178282038842a19d80021f39b95117cb223009e9e3409c921458d962608b627558dc633943330c68331104c3ba60043330cc97e5))) (q (q (ReplayFast.packedGroup 6 0x48e91062e8826a1d188f6418928d078d5ba04341a3043829606881e204341a306886fe04389ae28f81ae084957a082926e23c8a9e3ff900641790127529d4649c923a184869e7f9420b0a5810d068c10e0a581a2081821255e86fe04389ae28f81ae49b88f22a78ffe4179d4a49c9f72479869e53d861249a9dfa1ba4207563810d078c28a48141a313e810f06b81a208281e249d82060b987a23348a4e08d81aa0438d263cd870e2c2863e1608b6a1848741043c1a20b987a2082823606a90523f38f9e0a082060438a627819f024a5958a43d95950b9c1a23e1928e0688f860b9865d0a0c1a20818f8627289ce4a341e30a181a20788a6251a82810b9dcd606841e7079812673242832989c5a4eb41e304381e216982820b9953e09f821e06887a20438a6208281ae4ed8e9e08f98b254b42e70a081e206887a20438a62082827e26d93b642b82123f4960e08f428307885a6068820a1e891661c1889d078c1e23e881a1078c10e068820a4a59272193861e1f1410f0688a6251a82820789276068820a06b82e60d293ae1e885a6043938e34a908e20181aa73e9391043c20a1e881ae1b193921878db60439b5616e923a2da82050d2cf8606842e70a081e289342830789276068901e298820a16b9d7e49c926e4b69c5a1e2928e1f68f39078c1a2082853e36d92da1e28a4e89082066238f8606b82e60a09206558928e49b8a86003820e19b8d2a49f88fa07892810a0c1a20b9988e3e19d22068988e3e1865e06882e6623828209e938d0a0c1a208292da1e28cd214f8f62261897a29881ae0758d2a6fe908e104907606a8f3e08f8a3228d8e56396828218f86b60d2855a3f582ce17b923a1739aa114fc1a229892ca6238f8606b953a4e4800e7819531068c1a25f69289068d28a06888da56b41a31ce95a61f995221f487464a281a254d81ae09e853e4ea9dae1e2473b1f995224a281a254d81ae1fa95ae75290be3b9895608d878a06a89ba1ce94f648e47eb7ce9e691f9d28a72ea255068c1a24a247d37389e6914fccd27b941a389597da45181a113fc1aa14f446f60184fe16f846e15a47cb291a14d1f1c20a51b87a31f5878b1e2959a6069cd64e9478b0a592851dcc3b6630893663d476f0f383c268289366a047570f69b211d3d1ce84b473f1a197211cec1d687c432f0cb989d137c4de3e647372908a3e4cd441b0a58419078c1e277446f71bd82967c146f71bd93651ccc03e6ed472f6cc85ee6b2472300f9b2d1c7cdf6628471700392a91c3cd2639a9ef91bec9ba25041a31a781a208d46f70a292311bac68669b46e73498db239a8cd28519e3d1b8c02e007801625b46db0f59af51abc2c253e8aed1a8c63e3cd460f183909e19f469723c96711a3d7aa6508336663441b2a69f0a106467f34c8686887467b0b094fd19dce6e5894657554853d191d30e39d9315176c6c208a980673f84fe712459f6ec9b550a3d0460a3428311d8281166c5da40a445b23384590d2c59a0d243ff16783fd190c3b21fa462f2bd9fed184d23a1389275176d9762c9426b1768269183c68654945c70458e21049c13203181250a9cba60a945c300f9b09096c8e25a141e3078891e08389b21e58fde2818efa223825916cca1a73d458b0a5829e4c4457b1758d062e545776859b1224d9b1d121ce66121857915bd6c67659e29158c2924d9454f23c88ee59b454320184ef75c9351139c2924bb44c72fb9991123c8d612344bb3a1800d125c292486445b1da8a4a116449355b8fa5123c94e4158899122dd6a21642f326c82f111cc4c674c446b62097aa21298a50ccc9ba0298331117c286487445b1e59059115cf8a30f8fc63ed81525234437040972910bc28648644273a19231108c4224dc8e864dd442339e8e724db44133348a4e78f856e7dd435f195835d100c4024db440713185861ce440348c800e4cf43ff4038592587410f259810d0feddc66ff416b05a979a422416b063816a06097910e3c38e060818e5e743e74df827a49143af5d493fd0d7c35e80196250e8c1825e7435f25c835d0e3d81205d99110d7e00e4f3434b34a8f0d0d1e112489433f0a492110ccc2f20c6c1521aa43034c79d6a25342f32928f510b7c29248842b309e940d092d00e45441bb5e39215061c29248d41230a4a10d043ca4e4ba40eb503827a4c340c30a4828648040930a4828648b408302880aa4ca405f868925d014d2665304007001803f00f8092061808e014834a11680c20d18082807a01a2d7810e1398c96307805e03a8e6633d410f02480520308346061845a8078b5e806803e0208c9603a91a27f08a3255e40eb116814262f80ea22d40c300f805202dcc960624053024812201480920618122121808e030a01606e8b5a80c831a02d877215883021ff85c502dc09206180b6048808e030a01680c831a33d80e216f830102dc092048818612180c204381ba2b7808e80580b5030c092061847e0c68122121803e09282f21b682b233d82de) (ReplayFast.packedGroup 6 0xb8d0921168fba37b82e11fbc1a600d42770ea822a09d47eb11f82651f9cb220b286fd1f6ccf609a45af14b85165fa41e71b581e50ecc3b216b474f0ec8acd043c74e043401b006810d1f4df4604346e31b8810d137c4de0434657195810d176c3b217641730ec8171194c65204347c70eca04918cc3b218c4247091810d073c1ce04347a355c810d1e2c3b271d400b0ec8009129c4a6043477b0eca0b51dcc3b2490476f0ec9c0d1d8d0e6043443f0ec843d1d7c3b2382475b309810d1d1d0e20434743265810d1cfe0c6043473b0eca04d151c3b2151470f0ec9c5d0fbc3ee04342bf0af810d0fac3ea04343e30f8810d0e2c38a04343870e1810d0abc2ae04342cb0ec82c90e7c3b20e74707302810d136c4da04344cb132810d1bfcc2204346eb0ec8c290eac3b20ea46b7305810d0b0c2c204343830e0810d1abc81a28b9d3e2164663198810d1a7c03e6d5468b14985220d8468300f9ac119ec8d65c8896a45d46732978e2919bd2f2188936d15dd73a188965d020c08264383b663940830f383c269e405f020805d0e4c39215d83ce0f4997266489366334363258866e6b883620ee9a0e24d9aa915dc5760f6902d19bc76e1dc902d105c4de08d81c614e82ca2c88415025c982267899a02543936b883620f59a1e6e189366ee401b0068391198c01a1ab465f0069f95194c01a19e43170068315091c01a09144af00684ad09dc01a09d46130069519173c01a5a045a700695a1073c01a073455b006987514fc01a30440ff00680fd147c01a72444ff006915513ec01a78c44c70069139129c01a252449f0069d5511fc01a77144430069d1510dc01a8734413006a0f50fec01a4d343f30069aed07dc01a07d423300682310efc01a76843a70068dc50dac01a2a9434b00698090b9c01a3c142830069cd909bc01a62142070069c85078c01a70f41a30068aed00dc01a00d414b16a86e5046c01a0fe40d33379365031c03e02fdf2218886f500ccc1e043402f34c873d009deba006c7d60318e3a02f80d20318762006a0ee009803200b918e462917a45c8cd238f916e40d9d5230b811904dc662770411b00c802603480be006a0ee2ba8ad234780c61d69bd60469be2402890246c411b1d680d202f801a83b8aea2b48d1e6f58842666402f0a78027006802629c80d247a80be0469186031875a4398206705810e3e384a600b402703480be006a0ee47691ea04691862ba8ad2347814a46d8dda3e384b600b8026031875a6f5883e1da9be224091a500bc0d202f801a83b8aea2b48d1e0a09b25009c0d202f801a83b8aea2b48d1e6fc401b00c801a02f802603491ea04684de0438aea2b48d1e2b991b630a8102664402747b84de0438bee00c91b5006c13600984de2b480be031801a1d88ae600b81a284a83a600c8c2a3608209068c03206884de04380be2b98ad230a826e034875a47781e246e426f23c826e1a0933509bc4de2b480be2b98c2a434810d068c4de0438aea0348ad202f8d1e2b991aa127803230a919a04084c504dc02602f91e2137810e031875a2b98ad200c8c2a46f810204d890246b876a65e41371d6907100cc0c61d6876223f8e1d009c4de0438aea0348ad202f8d1e031875a00687622b9803200b8026068826e47d91e21a28e760b990365b18c2a46f91ae86181021daa05e65b8136082426f137810e02f80d2031875a1d88ae61d78ad23a08e6e47791fa40d9e8a46a91ba30a81e3040a0d5068c0be03480c61d8875e47a91da47b811a1a290367a28d7a46991b6232843502fcfe602f9ce206880be29e9ce2078426b09a9545052c0d247a865244b40bf0528a76031801a1d8803200b8ad200984de817946a09b84d684a8c62082929a3198c8e0b29ef2173847e02f836909bc0c61d8875e09b42e7031875a1d78a6e7a291fd034c34a0b980d243a9cd60a790fd0d2c2e6034851e43a42e73e180d20a48d2109bc832436826e23142833258c7e4a6426f31e8c8a08241373268d79034cf921378ae600b80d2082924285540d382284de0318a8e2b9875e00b8ad20098c2a29c9e8a08180d204d82127dc892509ad29e6a49929068c1a2447420b0ef83f2043420703188fe3189299078c286068c29e44b416f1c9803d034c0c623f80d1043c10e0a581a2081816e7ce929505bc16e1e841af51b871a227416f05b81a349d829e043416f05b828a043416f05b9cba068416f043828a05b81a355f810d05bc16e068826e1d141a30688ffe41781e206b972e082a15e49a41a3043829606b810e759816e068821e04388ee23890d649e927e1de928105bc10e05b829649c416f0788d3204389ae28f81ae19c9f6e238810e0a592820438a3e26b8d3206b86727db88ee0a581a249f927a20b810e28f89ae34c81ae19c9f6e05b82960a288ca75290c23cb90ba70d8e3229c88227119f5630b920649a826a084844227a897e48e928e44185ce1d18cba3788f3632f84fd09adc4630b9f5604389ae28f926a4358442)) (q (ReplayFast.packedGroup 6 0x1ea82a90cdc3366fa44d71269c0608844d34e593e239c8e7e4d941a3312851e0ba81a1100d3e619d43d314381a109bc3d2100417305c86ea09b8c4239544cb51995ee517449316784dd11fc6f67c38cd211f92260a5886d120da860f0991d11fc28a09e9351118ca720909f8e0868009114d04e24281b10aacafe0aa444f0a5829e49142d70b59689059cd5e573816659244471919309107c04e2c1884a72343d30f483d60f39bbd0f4d9960f499610fdd4623a38e8651643a711f84f90aac7ce2ce87ca2de422f01483a5053c41e014c05213284d213040530aa8446053822e0149cfa14b908108bc2aa05384d2132822e111844e1c384d60fd883a2c58f8612040530aa84d21328446112a20a15a853216f852e15f814e3f8822e135a1ca2989d9619c845201481363dda13a2178715014ca622a88f76326805212487165d1445313284d6216414f0aa84d613f814d0d7caca0ea414f135916220e8b162b2835e0aa8446113845213484ca1c384d60fd8462094952a09283aa3c4814d13fd732458422f1c3873a08b42ab13484ca13f84d60aa8fe20d08a623dd80ca04284232178136014c05249980a24cc434300f92b10aac4fe13584d20aa84227358462092869d0aac83a2c58b2a0d784d2132870e0fd8f86457834200f80ca0aa44231b3883a2c58b2a13f84d2132870e13586be3dd822e177824a108805e60f46bf13484ca1c3883a2ca8fbe0d784fe13586bd1b3c4d2132870e20e8b2a3ef835e13f84d629886bf00f86be1bb9b9268889361ff44ff1b384fe135883a0b180d60d744ff1b384d607a84fe08d46cf13284d67358a6282f86ce21646ef13581c603544ff07184fe45846cf1c786ce0d744ff08484fd1b3c6ce386469721e8439118c4d6134835e09485dd0d7c462735835d120c5de092814d04ccc6204c88c108bc05a03280ba24589e208b446313484d6132883a1bb835e1208b162ca95866ff846270644832c88cf6177824a1fe9f9910cdd9610c435f120a2421a58c9620e84ca135852e2b28a620b18206742801e0ea835d1a5c83a2ca89163268c9613284d6134869609283f60f2844e111870e032814d220c34a1e446ef7b688390d7c6ee0d742ab6ef87326e49a660aa987121ec8d623b82d65c58e7a5c6480f23b88ea20396de39e96e5053c14e21e9a3a6d2a0ea60f8f4e6d0414f64f99c6053984d21ec3da5e798d664e82aa64d48776d883da65048670a4925914dcda614d8d950d7c35e65948472e69e0120ec4ca134859d1a5cc9a1e4401700582c9153c54e81c46171a5a1c50f2c83a18583ca0f69a99185d8ea0f1861520eda9e64f83c26d347cb4098f7e0408ea51efc9e66d647ab1ea9bf235a9be91eacd6e3599be51dcd82a6058df660c476f0328142213885e5ee455f50a855e20e47575d9977607f975d1d0c1024cf46e71378b22138859d1afc03e6f143730dc98f1065daae0659af5077c1de58e46675388622524403b1ba8a6a00e464f1f5878d185db4e0f29931170c7ce3a980463af458f07887aa16345a35ff83c25e7439f2989cae7e3821a0e7459f84c82c9163c9822628099130c236127cb2201882c911bc42211b83da0f09acd124d86261c8d6261b44732f28b221ba446f11b98ea0f1993d11bc46e0f1998a35b999511bd8fe35b9909108c59e6ec9b4a3589b5103bc75e1db80ee0e74403170875664a42d32b582d10e9cc4a328434727a9ee10b4cae20b440972648095052ca4e052433f39b87c90bcc6be11b424729386e5073c772137417b1378245058c4da0734157235876a055817a058849270b42df3f387be09fcfce3eb8fc63ed876a2928976053948d04dc13639e8f8610041374b682867819cd62988f760a48a1e04d827e66d97626e49bca0b78dca484861a0ab42df1d08e261308c966c542d312783a6389413704d9cd604841571aa81560bc427f0a182922988f7603281367359e0648c9202287921a26a85a211c98963258c8a241907e62a92224848c3218684ca48241372989c5a735809239c8de67359e062a6813600387d609f933504dc33e39c8de62988f767358e327818a9a0a482d2108921e04d85c642e82de70d89063e28ed2489433f73580920a18d267359e06163833e0a49212487864e8468a520d1433f735861e0cf458f7358a623dd8e7218583820a4858e3bd9225185c6261309b0a13485a326a9651163c71e1638846483440373580910d1c3463ba43ff285861509fc6662a683fe09f84010ffc89e51b85a218982ad092c24a44591520ff930d03ecbd203e9209217d4962ab485b216a13a18693f1216c6261889b3d1c7c6be601471744f87161c798ad1c5cdf237f98a5108d20a4ae84221c54847196889d210c1c606f8035009c1be0718025002c00a0fa483f66083d2647457f261857d20ed42a5a84833060a0b119dd62219d961920bd40a39b9415209c17660c480f23ba06d1ffcd76501828a5a847fb113844a73247f34be829e4c9445b3a19635) (ReplayFast.packedGroup 6 0xacc44e2198509030c0c20ac466f61a9b8a1f39bad199d7e669387ce695415b202815a0bd46571f382f5193c2ae06c464b40d82f5190c79a0bd457f86e82f5079c21284581e5055cb0237f81562fd4007001857d153c00615343af00183ad100c00610041670018165113c0061134447001844518dc0061a54633001880d185c006185455f001855d092c006092462b001a139180c00621745df001882d174c006195458b0018589038c006038428f001828d10ec00610e45c3001864116ec00629f437b001837916dc0061e1425700182550a6c0060a6458f00187b50b6c0060b6457700192a515ac0062be44d300184d1158c00618045470018cf5146c006574450f0018649142c006527414f001814d141c0064ff44ff001968913dc0064c044f30019401138c0065a644df0019305133c0065a844c300196b5125c0065af449300192fd11fc0064c3446f0019311112c0064c2442f00192c5108c0064c5441b0019245105c0064b7440f00196490ffc0061bc43e700195cd0bbc0064a84283001940d09bc006502422b0019405085c0064f741f7001941106ec00648541b300185dd067c0065ac40ef00196b9035c006586405f03b8c061c380d62e7851a01740d700180ee30680de0359efe28d8a2228a8a1a78187da087878903bc00603780d67bf8a3678184f62438b2e01a878e299895633d826d037c00606780520359efe78184f6243814e0018dc22888a2a28681b20378cf606e80ee08a9161067c0527bf8a3628c8a2228a8a1a21a8b1e3248c7e1c3806a0ce877a07d819e084858d07dc06a28d8a2228a8a1a06782161df864d035c70e00181f63108c067bf8a3628c8be22868a2228a932e03b9e0601a80d507dcb2e7bf8a360a08e565b1932e0019efe28d8a2228a8a1a01a819e08481e27a482ee16e81f614140df17580dd0f2c03e4e043c300185610efc00610843a720282f50e7ca2e1ab8e260408031017c5d6017438708a86c25d5436f00f9b910cdc6de16f83bd0bdc0060bd9cd60cd87f10d0c62623742f70cd842e0bd43370a482f700183360bd82964be43370019cd684f411f1b2821e1e887d21d18a2e142a11604783a50bdc00659d82924c942d777f981500ec74e2c6803a67b42b71eb82f62d842b300183e5096c1e21fb411f047838670c41ff00182d623b8259034c1fe0348151048c07204842ab001916108ecee21be41cf0ff9d09037cd0a15a40c708c87ed017c7923698d3e0d2400782b841613780c684c84c216782362ca8b1614b85220c8846e01180061829daa735805e04287167c4866d031c9e603184de1d28752112839d031e0ae1378416001840e0318632279874a8799ad284c859e08d823a2b28b2a2c583220738f1211f40c788280061a680dd02fd9266488dfe64540470ff9f8d001c0061b99c6e0018b221244007279874a00194b603184de08d8046106853a15a4047001803e52d84de1ae80bd001c4de09b84de15581ba0db91120aa82ba0d5835a13382b6001804603b42ab06e80521514047257804507fc1fe1b6994d07fc3da20f40d36c683ce66040c700180d21378f9a01480c6138854652d81fe199859613789e60f240d33e6805213784e215194b603182aa07f857619985d20f2859203442ab13785460d041ff58e862258440c716d875222f86a672e84de13894b615184de03181bb0f092b1067c82a4b841573668635048c32617040b313c8629011c4de0118692143404727984de21d80461a383da0cd98a5011c4de04881560f698a66f49bea69c82aa01187ce01c853a02c9a263ad819e1499b39055d97a665998e5ea98de2c187ce01180722cea229048c4de04883da08097a9048d8a60aa81fe14e9a2503acca632884122464093735812202481220a181222988f76735849673580ea2988f76048978a78182b206e815650942b301486ce050987267980a603e41bb1e597825de9e066c284b605593c248784fe3f88b6622593d1055ca623dd9e0606e412303a8a623dd9fbe735978a1ef9e062a6815284e83ae2fb8a521bd9b0a048800e50093fa05586e906ec63a2af41231ef9cd63e19e062a680ea0ac81b903adcd63e187be04880ea1ef978a7358a623dd81220549fbe84e9e060eb8dee1bb92164c092fa41b8fba70d90ce58546ef1ef978a73581221bb9bcd1bdc052136876d1bbc1527359fbe5e287be2988f76048a13a78183ae37b88d609e93fa02986ee27487be13f8fe22d993ce74b908635f46ef1ef93fa0eb884e1aa86eb4b69405024cf8602446cf0d580c9048dfbe7358f860248e8604846bf297a165054c1526bf818265541531af8356655805a05497d667746bf61981766554677735814119cc7d6413464731f8e5515fd6b20a5930d0c8c2ca14b832111fc47e7c39fda25190dd158c58a15896b515ac56a1e440670198ab915acb8a2e7859d0f0c3c2143dad60f699090f0c3c20f1999513fc0527bb44fb6139842212979d0aad8a66f49bea6659a72)))) (q (q (q (ReplayFast.packedGroup 6 0x1da1de0aa407715180361008d423f282f60b680923ac856900dc066002837a05b8036138811602f4037151800a0de806602b803600f84da01d8d321a1816e1308dea02c80b62e785d65bb809615a8df237d9db60b6810282c82f624082a502fc0b200f80ae00d84da019816e130809615a854600284d226e81d624785d637a807634c8a820de8c3219f848e42f82da3f7805e1e588460bd40b71758c2e322809a39282a613890c20bd86160458fc276c40b3151803602b84da15e877901dc0ee189974100dc0e2019800a0de854600f809615a84d226e827a01d80b200d8f4a3d087260f09c3687780b637e893a1d98e120a640b301980b102dc066002837a00f84c21388dea18340b305b80ed02bc54602b81b603840af0c38001026cc4631485cd00dc06600d803d025c9561514093019800a0de84c203b84e230c82e101dc4ca02440670a584d1002c052002806d00dcdf2005c16e130400b01980162f28546014800a0c58b2227180be01d851e56192621f18c560ad8b6202d84660c78271005c0661518052005800a2f5847a11d8c560e580b202582f200d801209d4067014820a15180522719b661c3849e611836215a40171518052328800a0e680b1002c546014809a0028b9e2df83160058cee1678661018c4c2188840d005c09a00285460c5805201982be018806a0054067026800a1518b9e0388b9a0bd83162df8b6601482ca0e2866214784d202b823606a852214b892e3ab8a1628b856a019887e0b688ea3d6409b15180520b08b220b18b2e0ae8b2a0c88017611839215a400b15180be026800a00583e9026c54602680523288c562798881026cae202640bf1759b665bb8cee068809b2f2822d00dc5460e680b200d82ba17585ce14796ee31582e900dc5460e680b20e0803602d80120b28b222ca8ca256192627c9847a02640b32c580b102dc3960e0839a0258ac62b68c5608b8caa11c88fe04e8169025c8820d2807614b851656182c603140370e583820e6854601687c61ce8ac62ca809622095860c8823200d851606940b32df8075025c5460d280120e0873a0c888821458431024c5de07d40770d2851e0f4407343e82f501bc2ae00040572108205011c46209a4043128887100ac072011802a3258c92056402b01c8092056806e0158046010891605382f602a8352029866600aa0ea6d281226d0404301c80920568046322815201b805600f804201d836e1cc99626f087ca18b4093024804501bc0460ce814d015c05601b8109024c35a0534057011814e61c803e01186920c38352015983d01cc0721f5845101cc046053830e0ce835200a869d01bc0b6011c06e057817e605974a5d397a201183ba05498022f280e60ea807211c80f20d9407321a8c8e01c408f24382f501cc90e78183ca0bd406f06385fd011d8160f597a1010c03e1cc98720c99a6500ac18a015803e0118c96322873261c9a660549bc201c8b3a00a84da01d862e408903201b8eba7ff80421529a22148872101dc7b20f280de18e402b00f9872053803e0f8868200a9961015ce3a7818a627358f760bd863a0148142011815a4e086663258c8a054866e01580a603e99da1f399d1015d86201d97b9011c0523248c9a32180460548e3a01597e661a985e2ec888a19d97b9015cc92024835a76a83bd011c03e61c803e32681926e9403300c951e597403339e8e8e599400308d800201581822898f1212b401b1ad80e9000c9e60e381e20aa808e160804605a823607181be0498032170a1ee0e1824a04685fa00081e214e82c278e801a2df87760ac408f160800205a823607181be04980bd000c16a08d81c606f8126000811900cc23616081c606f811a05a81e20308032000c08e02c80260258002082403307880320ac8176442403306081e208d858206f81c6030811a87b803260597de01185fa0e1871a6038256152829610b418307882a902fc0be00c40c305a81260aa404708d852201140b308d808e0be8026159804500cc23605a8096148853a00c81e203098165f7982e603871a1528cb602c85ee5fe83ea60a82d60f040c30ac8312060979502fc20202f832a1ca841902fc236160809e05a809614e803207880020f0817602f409710f849e082400308d85220fa853a07181ca87b81e21bf9f160259e3a08680021298b7e056871a0e340971bf823614883ea011853a44481ca155811a05a81e212880c227b821e0e3824a35280961298d567f089a60988141087c1c606f8c7a158865e24640c308d81ca07186fe7c58706148853a00c81e2087892e12984127cc9a02151838e030868e209832a0cb421f261899a495411b0e38712078823607281c6046820a1f9904e000824a87282a9000c21a85f854e1808001046c236071816a07880e604682a9086c20a32387f500cc2365538a36086853a00c8701078c60a08da13272b852e07885220e3816a0238a623e18aaa4d18249086c21e086823684c849e0b2835e08240c30309cd6) (ReplayFast.packedGroup 6 0x72f849a022813d011c046013c04e1bf99fd011defe011805e16c40470159e060018045015de06001805e0238c9a325805600a80820f6998e5ea87ce65e404329c804101dc222042406f48a8286112406b1b48109013c67201b83ee08d8b2e01a895e7948b2e01a81ca03a808d012c07604d979e0fb984e0f897fe2ed804e614983e37f80da10798422c08122702983641285223b297ca012810620d937a413407701d81360d3983e0258116613404f60f8152613804e045c3da5e7404f01397fe0f88135013c152045984213e804d045c116054984e60f979e2ca8bb601a88165f28ece04e41171498836013984201a8152613983e5e78b2a2ed8141013c152613983e0f1979e036804e71f8ec23c58526045837d054c34e04d983e14e80965ff852660d85ee0738109025c3ee03e8c96025414314e98363b397c904ec52660d41370e89811045c5ee60d4027735800600999fa042852217d80061488115009dbfe07b8026732411704d8115039c0ca03780e504dc72e17a85e66a5412f1228e01024c8f2024412317b8bb60554117181810902dc93602d410b04281220459cd609e821502cc0b215f41230a48115042c1160a58109046ca4e77b40e303280e1045c41604584162a69cd678192124b98f860d392f212e92f5045c29e04240e3037864203841132d987e2032410b139840d039c0c219080e503fc9b20b7401b006844900dc34e00d40fb11c83e903cc7b21e040eb1ec878d039c8120bd40e320082f5037c9020bd40cf2e882f5032cb9a0bd40c71e782f5030c9ea0bd40bf189802902dc8560ab4093024989502cc9160bd40af2358cf1029c19612083ce0ed98f9025c052037875e38740936f687ce6f240836fa98a61f39bd101dc5a200a40631868029015c356053403f65a97a665f880a195403373485d1008dcd6890802200f803204d81860a1803300c802276a8ef227582f67358e3a0158062019c27a13d4063044906e3ee8faa09e84de1da8a4a1aa817625d40570bd81ba08a833213c4033890802200f9cd6781803100fc6be31e81f900cc3ae04d9341008c7d676a82f63e19cd638e9e06008803e00c9232488922e115922500cc03e0bd828613784f600c87b900fc45e0eb40330bd849218a84de13d847e09f8f89008ddaa78182f63e19cd638e80a609e82920a0850607d84f208a831a30f401b4d9861e4bb400b13782961334007002a08a00140170538001002c00683880060fe802200280321388006006857629d9eda0b4819e03b8d2601583aa36e800600f9cc2157891e52d8be6306843a18d8a4a0408016102904e16d85f2014868a020405758c800500cc00629da12e001801a008857629d9cc2157891e00280ee2a08dba7b682d203f8c521e9859a10e8a4a00c826e083806214381020eaa132015812e16d83fe0dc40630019c4e23186322069e4a0e740337388005002c00a008c01a00f861a00c401b1cf8005005c81e30ca2020459549002c2961114007002801a3a280160198005006c016019816e12540170028e82162400b05b803e00580360088076002806231780ce74386b21698d4628b8dd21d68019018c00a01d803e00580361948212018809280c82fa004801e1fa4093019819e002807600f801600d802219480d601885ba1658256146809212c9a2d018c01600f82ae00dc036018402301d809200284da0088486559402305b806613685ba014803e00580760848092002819e13080d60958df637e8df216580ae00881aa07284ce02587c207580a208e4023624802102bc0522b68dce35182fe1919a41008d6c214480220be9a4667b9a4101dc16e01d827a025401701980b200583f609b4017005800a0ec86d213186b61b184d602f806602d85ba024803e37d80ae69a9a421c2859606740bf01980b616e800a555851a1b182ce02b81dd02dc16e02c80b600240af11680d5024c0b205b80ae002809202dc0760ec816102cc24e0aa40af019800a02486c606c409305b809216284c1024c2aa019800a00f80921038622194864d024c066024407701981f601d8281025c06611b844a3a0847d024ce8200140773a0826d019c9e6002836a0198b8a10d8d8a8828559019c00a89487923418882310861100dc61a1899661002c16e00d8402019800a0de854600f84c237c80ae0248b662e68b9e2df82f603884b202a8eb215a87e20b68076053982e1dc8cee14f407715180922e682f62e780e202a803e01984c237c8b6600d840201d8eb215a87e21d882d9024c0ae01d803e01984c237d854600d8402350800a0de84d20d182f602480a61e48da627780b2153829a791987e61e8c9660784b202580e102cc54602496ee01d88fe2089df27f0888102bc036100854616f854600d84023508fca032854600d84023508fca10a87de172823607181be14a83f1025c54600d84021f789de15a80760bd803e01984c237c8df6002837a12a876220c82d9024c54600d85be100407700d840215185be)) (q (ReplayFast.packedGroup 6 0x334814a3498a0a2129999015c0020078012008803214280a201384ce82184c2001805624f819d015c01600f8056019406b000801e004802201140670108012008801e01384ce13f876a000803214280a282184c200187161ad80f2620405b04783e5005c05a005801e004802200c850a00080d616480a209ea13209b8212018804a019826612b898a043a12e03d81c21108179019c0020078012008803214280a2035859284c827a09b8062012806616b8125019c0220078012000803214280a2001825680c97f5016c01e004802200c850a00080d616480a200381b2012805a018c07e78680b9005c03200540570078012008803214284be05380020288006361983100cc012008801e00080460048022007804e133a08613080020019b660678cd201883e601984da01a9d7e01580d60a3866a0758d2a6fe908e41d81aa3cf803101ac0420088012007819e84c80620f9a086130804e1338cd213f800603b9b267c785c6066818e1389be262b812a7d080dd019c042004a086008801e130804e1338cd200089ba13f80062fb806603b8db23e58245019c042004a086008801e13084fe2fb804e133800675f8122035828e00d81d9018c042004a086008801e130804e1338cd213f8002001a10a0359bfa41d907a4178f660188a8a4c7813e03b4063008801e004a10a035800684c811e4729d4a03b405300480220118001013c1ca29a8012008801e1409d8e003403f03080ca368402f010801200880060f984fe03b867a138401f0a58001006c012000802214285aa06740130a48001002ca768454003019821275c834e006829e002900270d800211b84de11f93ca414400b010802200087c2006873600180622a7400300b80020a880020198012007807a12b4003002802e000400b0108862255805200b801a001803e2328c96013846a0028ffe3ed829e01a82ee10680ae02a80de13d400b0068022001829e7598009013c04201b801900fc04200b801a001803e0328c9223c989641c80aa493403f006800602483a500bc042822801a2e7802e021804e136895602683a623c808200f80be1d0409b0108861013c08600b801a0108b9e25582ae013904e23c83a5021c02e0ab80420068356013806323b806d00bc0620978066084802e03780620908a127d0808601e809a23140630ab8042006802e03789be232a08a01a806600189561cd80822a780be01890024d6933e03a8faa1da810221492d62808e4500bc04200b80220c289a20308b9e31a402f01080220c280c22328b9e822895617595760199d9a01a801a00b846e13789ae0cf4083010801a26f800623c87362a7900270d8faa124846e13790ce02d9dcd01ac06a00b842202080c20328075020c042001801a00b849223b842201a89561379d663ff8fb601982520bb9dce5bf81aa13d9d96591407734e8d9614d8cee341856d01ac0660849d72010801a00b8492290800623b847e2708a9e4019012400834e11b84de858806a10b9d620ab841901ac02e1089d7e019402f0a7801b01080660088006112933a01aa08a4d980764b3802e4da825204592b600684b66c2808249682ce699a01a761987202a80c1020c04234ea08a136857a05c834100bc04200880764b3933a01aa08a4d9844a0018e0636c90ba3d98146029804200b8006008806a822936636c844a4ce80764b38e0642e8f6605190ca3dc865a0198406006811d00bc042001802201aa08a4d98db2112933a01d92ce38190ba3d9814642f8f4601992b600b934a02080a70ab9259020c65a0b3858640f85520749c1a089a13213a812a210825901dc0660849322010802201aa08a4d980660cd936a36c933a001863e1b592b619e934a07c81ea706a132197406b01a80224d8844a01982128729d7e18f936a7389d724d981ae4d4406b008806a4d98a7651a806501ac0224d8828e019821201d863e020806a4da889e13b408300893624b38d2a0a3844a0198212150407700893624b38d2a0a3844a019802601d8806714935101dc0224d892ce34a828e1128066001808229a935278f907604f8075020c10a01940774178e064da406f0a78491019c02201b829e0a281b9015c076316812201a808204e8055001c0063e18066029800673580b248b834e10940b30a4806702980660018a6202c9cd606e89ce4b68f86010850608a8a4a1da80fe24e8cc6821858d029c27a01080660018a6202c8286124906e3ee9c360d38f8611b847e3e292da1374067029800638e80660a180a70019cd638e84f20d38f865118e86510400f09b8042001800e13f405f03080e1003c00e067404f010834e02980fa0344043010804d011c27a09b4043011805e010410b084802608f4057015810900dc5e200d401b1788019054c386042411f0478109050c5e2059413f0c1810904ec6e204241371768109048c3b2042411742d8109041d9f604240eb15c8109036df8a04240971b18109023dcce042408b7478109020cdd60424057) (ReplayFast.packedGroup 5 0x2a1320ab8061001c042004802213f80163318002001834e04084c22948bee006819e003802600781fe1389822207830241e812e6fe8dae05480d5009c042004802213f834e1308bee0408016331a0b21f584cd007c0420048022006800e13f834e1308bee29480163318006037864204c801e380931e36c80ee041875e192401f010802200483e612a801a003819e13f834e1308bee0408016331800200190a642a90123ca9bfa035813600d83dd006c012008834e1308956133801e36c801a03b401f010801200884fe0d384c22fb8016331810282c800226e8a520018e0204690ae1d98fb2017894e138401b010801200884fe0d384c22fb8016331810225584ce82c80c2002809e0448075002c042004802213f80163318002001800a82284c2294801a2fb810200a803625584ce82c80e607f84e2207812e36c827a03b811609b401b002801634280420048022133800a82284c200680ee36c84fe0058cc600080063418cee0ab850a028811200c802684c8376620801e1da8c4a039807200b8b5218f81420364033000801200882120114027010801200884fe0058cc6133800a00082ae14280a20448d06155800684583765d79882007876a2f380720318349007c042004802213f8016331800a00082ae14280a20448cee341801a03b800662098aa1da80e601c84e20318c32129822e0f9401b010800a004802213f801600080062558d0633b82ae13396c60b9850a78a86120288a1628da1160dd98821da80c601c400b004802200284ce76b800d002c042004802206784fe0058cc6000800600780ee349801a00280d60a39ee63fa81aa023400b0108012008800e084819e00084fe001801e03b8d26006800a24c8016344837629d89d2331808a079814236ea0fa00b90ba42f9c3640490ce35c80de2d983a5006c0420088012067800213f800600780ee00382122a580161308032160801a00987560ab803a2fb9249009c1aa1a8802500cc012008800e00780ee130803206793ee22740330108022004819e00084fe001800e0058cc6035828e7b9889e09186862fb8059007c042004802206784fe000834e130801e035828e00c850a06c80a201240330058cc600180026fe8d2a282876641e9d7a03383a6232a1620ab401f00480220678096007850a0ab803600a401f005800202885aa14c8049005c01601a9d7e010801600780120088032142804e13384fe82184c2000800603b8056361803e067801a))) (ReplayFast.packedGroup 0 0x82960148006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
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
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2552:=zu 49 1 [48,51,17] (by decide)
  have Z2555:=zu 49 1 [48,53,17] (by decide)
  have Z2557:=zu 49 1 [48,57,17] (by decide)
  have Z2558:=zu 49 1 [48,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  intro h8 h16 h70 h76 h78 h82 h90 h94 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u81 := (R u113 (R u82 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 82) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24640 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1151,(zp true [14,31,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1884,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,(R u120 (zu 53 1 [52,55,61] (by decide)) 120)⟩,⟨⟨(R u8 Z263 8),(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u90 Z1283 90),(zp true [21,22,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2081 120),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1507,(zp true [22,59,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,57,63] [] 0 0 (by decide)) u128 128),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z985 u81 81),(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1626,(zp true [37,47,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1173,(zp true [14,38,59] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1956,(zp false [3,27,33] [] 0 0 (by decide)),Z1956,Z1956⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨(R Z350 u72 72),(zp true [19,47] [32] 0 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1360,(zp true [21,31,35] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2178,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u128 128),Z2178,Z2178⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (zp true [11,19,28] [] 0 0 (by decide)) u76 76),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1573,(zp true [26,59,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.2.1.1.1,(zp false [18,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u82 Z1019 82),(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [47,61,62] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 8 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1192,(zp true [19,22,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z1995 u70 70),(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(zp true [31,47] [32] 0 0 (by decide)),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1413,(zp true [21,37,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1589,(zp true [31,35,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,23,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z1070,(zp true [14,19,35] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1778,(R (R (zp false [29,63] [46] 0 0 (by decide)) u94 94) u128 128),Z1778,Z1778⟩,⟨(R u120 Z2660 120),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 62 3 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1215 8),(zp true [19,35,62] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2047,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u90 Z495 90),(zp true [37,62] [32] 0 1 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1444,(zp true [22,26,59] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,27,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u90 (R u82 Z927 82) 90),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R u90 (R u82 Z927 82) 90),(R u90 (R u82 Z927 82) 90)⟩,⟨Z1610,(zp true [31,59,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u49 Z2505 49),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 5 0 (by decide))⟩,⟨⟨Z1103,(zp true [14,22,37] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1847,(zp false [3,6,39] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1155,(zp true [14,31,61] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1888,(zp false [3,23,27] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨(R u8 Z309 8),(zp true [14,22] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1306 u81 81),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u120 Z2089 120),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨Z994,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z994,Z994⟩,⟨(R u16 Z1633 16),(zp true [37,61,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1178,(zp true [14,41,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1965,(zp false [3,27,57] [] 0 0 (by decide)),Z1965,Z1965⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zp true [22,38] [32] 0 1 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1381,(zp true [21,31,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2203,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2203,Z2203⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 Z729 16),(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1577,(zp true [28,31,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u82 Z1026 82),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(zp false [3,39] [40] 1 0 (by decide)),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1196,(zp true [19,28,47] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2017,(zp false [3,39,57] [] 0 0 (by decide)),Z2017,Z2017⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1421,(zp true [21,38,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1594,(zp true [31,37,61] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 0 0 (by decide))⟩,⟨⟨Z1077,(zp true [14,21,28] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1782,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1782,Z1782⟩,⟨(R u120 Z2667 120),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z194,(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),Z194,Z194⟩,⟨(R u120 Z1234 120),(zp true [19,37,62] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2051,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z512,(zp true [38,61] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u90 Z1452 90),(zp true [22,31,59] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z954,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z954,Z954⟩,⟨Z1614,(zp true [35,37,61] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 9 1 (by decide))⟩,⟨⟨Z1110,(zp true [14,26,37] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1856,(zp false [3,9,39] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1160,(zp true [14,35,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z341,(zp true [14,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R u90 (R u82 Z1341 82) 90),(zp true [21,26,47] [] 0 0 (by decide)),(R u90 (R u82 Z1341 82) 90),(R u90 (R u82 Z1341 82) 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1528,(zp true [26,31,61] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨Z998,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨(R u16 Z1639 16),(zp true [41,47,59] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (zp false [23,53,63] [] 0 0 (by decide)) u128 128),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.2.1.2.2 82),(zb 57 1 (by decide)),(R u82 bk65.1.2.2.1.2.2 82),(R u82 bk65.1.2.2.1.2.2 82)⟩,⟨Z1182,(zp true [14,59,61] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1970,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1970,Z1970⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨(R u8 Z359 8),(zp true [28,38] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1391,(zp true [21,35,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.2.2.2.2,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94) u128 128),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z767,(R (zp true [11,19,61] [] 0 0 (by decide)) u76 76),Z767,Z767⟩,⟨Z1581,(zp true [28,47,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R u82 Z1030 82),(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [6,63] [40] 0 0 (by decide)) u128 128),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2626,(R (zp false [27,53,63] [] 0 0 (by decide)) u128 128),Z2626,Z2626⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(m.conC 7 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1201,(zp true [19,31,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2022,(zp false [3,53,57] [] 0 0 (by decide)),Z2022,Z2022⟩,(R (R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120) u128 128)⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1431,(zp true [21,41,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,18,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1602,(zp true [31,41,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R Z2482 u128 128),(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z1090 u81 81),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2673 120),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zb 35 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,31] [16] 0 0 (by decide)) u76 76),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u120 Z1245 120),(zp true [19,47,61] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u8 Z2058 8),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [41,61] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1466,(zp true [22,37,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨Z962,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z962,Z962⟩,⟨Z1618,(zp true [35,47,61] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.1.1.1,(zp false [23,27,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u82 Z1122 82),(zp true [14,28,35] [] 0 0 (by decide)),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1863,(zp false [3,18,27] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2731,(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),Z2731,Z2731⟩,(zb 42 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 51 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1165,(zp true [14,37,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1939,(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),Z1939,Z1939⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z346,(zp true [14,59] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R u90 (R u82 Z1348 82) 90),(zp true [21,28,37] [] 0 0 (by decide)),(R u90 (R u82 Z1348 82) 90),(R u90 (R u82 Z1348 82) 90)⟩,⟨Z2155,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2155,Z2155⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [26,41,62] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.1.1.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z1008,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨(R u16 Z1644 16),(zp true [41,59,62] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2575,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),Z2575,Z2575⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1188,(zp true [19,22,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R Z1991 u70 70),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R u8 Z363 8),(zp true [31,37] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1409,(zp true [21,35,62] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1585,(zp true [31,35,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z1044,(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),Z1044,Z1044⟩,⟨Z1755,(R (zp false [23,63] [46] 0 1 (by decide)) u128 128),Z1755,Z1755⟩,⟨(R Z2650 u56 56),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 62 0 (by decide)),Z165,Z165⟩,⟨(R u8 Z1207 8),(zp true [19,35,38] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2038,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R Z483 u26 26),(zp true [35,62] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1437 u26 26),(zp true [21,59,61] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u82 Z922 82),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1606,(zp true [31,47,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u128 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1095,(zp true [14,21,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1837,(zp false [3,6,20] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1276 u26 26),(zp true [19,61,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2067 8),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [47,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1472,(zp true [22,41,47] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk45.1.2.2.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z980,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z980,Z980⟩,⟨Z1622,(zp true [37,38,47] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2522,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(zp true [14,28,61] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1878,(zp false [3,18,51] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R Z2755 u56 56),(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(zb 44 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1152,(zp true [14,31,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1885,(zp false [3,20,30] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨(R Z272 u14 14),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u90 Z1284 90),(zp true [21,22,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 Z2083 120),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨Z589,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z589,Z589⟩,⟨(R Z1513 u94 94),(zp true [22,59,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R Z986 u81 81),(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u16 Z1628 16),(zp true [37,47,61] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1175,(zp true [14,38,61] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1959,(zp false [3,27,39] [] 0 0 (by decide)),Z1959,Z1959⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨(R Z351 u72 72),(zp true [21,47] [32] 0 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1361,(zp true [21,31,37] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2179,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2179,Z2179⟩,bk107.2.2.2.1.1⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1574,(zp true [26,61,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.2,(zp false [18,27,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z1021,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1021,Z1021⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [59,61,62] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 59 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1193,(zp true [19,26,31] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1996,(zp false [3,39,51] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zp true [31,47] [32] 0 1 (by decide)),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1418,(zp true [21,37,61] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1590,(zp true [31,37,38] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [20,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z1071,(zp true [14,19,47] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1779,(R (R (zp false [29,63] [46] 0 1 (by decide)) u94 94) u128 128),Z1779,Z1779⟩,⟨(R u120 Z2661 120),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨(R Z191 u76 76),(zb 62 4 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u8 Z1218 8),(zp true [19,37,47] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2048,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [38,41] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1446,(zp true [22,28,47] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,27,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u90 (R u82 Z929 82) 90),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R u90 (R u82 Z929 82) 90),(R u90 (R u82 Z929 82) 90)⟩,⟨Z1611,(zp true [31,61,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z1104,(zp true [14,22,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1849,(zp false [3,6,54] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 48 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1157,(zp true [14,31,62] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1889,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨(R u8 Z310 8),(zp true [14,26] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 (R u82 Z1335 82) 90),(zp true [21,26,37] [] 0 0 (by decide)),(R u90 (R u82 Z1335 82) 90),(R u90 (R u82 Z1335 82) 90)⟩,⟨(R u120 Z2092 120),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z995,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z995,Z995⟩,⟨Z1634,(zp true [38,47,59] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (zp false [23,33,63] [] 0 0 (by decide)) u128 128),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 54 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1179,(zp true [14,47,59] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1966,(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),Z1966,Z1966⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨(R u8 Z356 8),(zp true [22,47] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1382,(zp true [21,31,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2204,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2204,Z2204⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1578,(zp true [28,37,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.2.1.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R u82 Z1027 82),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,39] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1197,(zp true [19,31,35] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2018,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),Z2018,Z2018⟩,(R u120 (zu 55 1 [53,39,23] (by decide)) 120)⟩,⟨⟨(R u8 Z372 8),(zp true [35,37] [16] 0 0 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1422,(zp true [21,38,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1599,(zp true [31,37,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1082,(zp true [14,21,31] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2669,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u120 Z1236 120),(zp true [19,41,59] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u8 Z2053 8),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [38,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1454 90),(zp true [22,31,61] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk109.2.2.2.2.1⟩,⟨⟨Z958,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z958,Z958⟩,⟨Z1615,(zp true [35,37,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z1111,(zp true [14,26,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1858,(zp false [3,9,53] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1161,(zp true [14,37,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk109.1.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z343,(zp true [14,38] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R u90 (R u82 Z1342 82) 90),(zp true [21,26,59] [] 0 0 (by decide)),(R u90 (R u82 Z1342 82) 90),(R u90 (R u82 Z1342 82) 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1534,(zp true [26,31,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨Z999,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨(R u16 Z1641 16),(zp true [41,47,61] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,57,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1185,(zp true [14,61,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1980,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1980,Z1980⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R u8 Z360 8),(zp true [28,47] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1397,(zp true [21,35,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1582,(zp true [28,47,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u82 Z1031 82),(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1731,(R (zp false [9,63] [40] 1 0 (by decide)) u128 128),Z1731,Z1731⟩,⟨Z2628,(R (zp false [27,57,63] [] 0 0 (by decide)) u128 128),Z2628,Z2628⟩,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 61 2 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1203,(zp true [19,31,61] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2026,(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),Z2026,Z2026⟩,(R (R u120 (zl 55 1 [54,53,63,39,23] (by decide)) 120) u128 128)⟩,⟨⟨Z455,(zp true [35,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1432,(zp true [21,47,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1603,(zp true [31,41,59] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R Z2483 u80 80),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 0 3 (by decide))⟩,⟨⟨(R Z1091 u81 81),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2674,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),Z2674,Z2674⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,31] [32] 0 0 (by decide)) u76 76),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1248 u72 72),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2060,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1467,(zp true [22,37,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z967,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z967,Z967⟩,⟨Z1619,(zp true [35,47,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,27,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨Z1125,(zp true [14,28,37] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1874,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1874,Z1874⟩,⟨Z2734,(zp false [51,53,57] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 51 5 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1166,(zp true [14,37,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1943,(zp false [3,24,27] [] 0 0 (by decide)),Z1943,Z1943⟩,(R (zl 54 0 [55,52,50,62,38] (by decide)) u56 56)⟩,⟨⟨(R Z347 u72 72),(zp true [14,61] [32] 0 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1349 90),(zp true [21,28,47] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2175,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2175,Z2175⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [26,47,59] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.2.1.2.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z1009,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨(R u16 Z1645 16),(zp true [41,61,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.2.1.2.1.2.1,(zp false [24,39,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 59 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1189,(zp true [19,22,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R Z1992 u70 70),(zp false [3,30,39] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zp true [31,38] [32] 0 1 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1410,(zp true [21,37,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u43 Z2225 43),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z776,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z776,Z776⟩,⟨Z1586,(zp true [31,35,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z1063,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1063,Z1063⟩,⟨Z1756,(R (zp false [27,63] [40] 1 0 (by decide)) u128 128),Z1756,Z1756⟩,⟨(R Z2651 u56 56),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z177,(m.conC 6 (by decide)),Z177,Z177⟩,⟨(R u8 Z1209 8),(zp true [19,35,41] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2043,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [37,47] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(zp true [21,59,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u90 (R u82 Z923 82) 90),(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),(R u90 (R u82 Z923 82) 90),(R u90 (R u82 Z923 82) 90)⟩,⟨Z1607,(zp true [31,47,61] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1097,(zp true [14,21,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1840,(zp false [3,6,23] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1278 u26 26),(zp true [21,22,35] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2076,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [59,61] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1477,(zp true [22,47,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.2.2.1,(zp false [6,33,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z981,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z981,Z981⟩,⟨Z1623,(zp true [37,38,59] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨Z1148,(zp true [14,28,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1879,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z1879,Z1879⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56),(zb 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1153,(zp true [14,31,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1886,(zp false [3,20,39] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z300,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z300,Z300⟩,⟨(R u90 Z1286 90),(zp true [21,22,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2086,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),Z2086,Z2086⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨Z618,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z618,Z618⟩,⟨(R Z1514 u94 94),(zp true [22,61,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z988 u81 81),(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1629,(zp true [37,47,62] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 53 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1176,(zp true [14,41,47] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1962,(zp false [3,27,51] [] 0 0 (by decide)),Z1962,Z1962⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨Z352,(zp true [21,59] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1362,(zp true [21,31,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2201,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2201,Z2201⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1575,(zp true [28,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.2.2.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z1022,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1022,Z1022⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 59 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1194,(zp true [19,26,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2006,(zp false [3,39,53] [] 0 0 (by decide)),Z2006,Z2006⟩,(R u120 (zu 55 1 [54,39,23] (by decide)) 120)⟩,⟨⟨(R u8 Z369 8),(zp true [31,59] [32] 0 1 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1419,(zp true [21,37,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1591,(zp true [31,37,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [20,23,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨Z1072,(zp true [14,19,59] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1780,(R (zp false [30,63] [40] 0 0 (by decide)) u128 128),Z1780,Z1780⟩,⟨(R u120 Z2665 120),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(zb 62 5 (by decide)),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u120 Z1231 120),(zp true [19,37,59] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2049,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),Z2049,Z2049⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1448,(zp true [22,31,38] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,27,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1612,(zp true [35,37,47] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z1105,(zp true [14,26,28] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1850,(zp false [3,9,27] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.1.1,(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1158,(zp true [14,35,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1890,(zp false [3,23,30] [] 0 0 (by decide)),Z1890,Z1890⟩,(R u120 (zu 53 1 [55,61,37] (by decide)) 120)⟩,⟨⟨Z320,(zp true [14,28] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u90 Z1336 90),(zp true [21,26,38] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u72 72),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(zp true [26,31,47] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩,⟨⟨Z996,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨(R u16 Z1637 16),(zp true [38,47,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.2 82),(m.conC 9 (by decide)),(R u82 bk65.1.2.1.1.2.2 82),(R u82 bk65.1.2.1.1.2.2 82)⟩,⟨Z1180,(zp true [14,47,61] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1967,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1967,Z1967⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨(R u8 Z357 8),(zp true [26,38] [32] 0 1 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1383,(zp true [21,31,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2205,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2205,Z2205⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z750,(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76),Z750,Z750⟩,⟨Z1579,(zp true [28,38,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R u82 Z1028 82),(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,63] [40] 0 0 (by decide)) u128 128),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,30,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 61 0 (by decide)),Z139,Z139⟩,⟨Z1198,(zp true [19,31,37] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2020,(zp false [3,51,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u120 (zu 55 1 [51,39,23] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1423,(zp true [21,41,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1600,(zp true [31,38,47] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2435,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 0 1 (by decide))⟩,⟨⟨Z1083,(zp true [14,21,35] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2671 120),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u120 Z1240 120),(zp true [19,41,61] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2054,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),Z2054,Z2054⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk43.1.1.2.1.1,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1457,(zp true [22,31,62] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z959,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z959,Z959⟩,⟨Z1616,(zp true [35,38,47] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.2.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z1115,(zp true [14,26,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1859,(zp false [3,18,20] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1163,(zp true [14,37,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk109.1.1.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨Z344,(zp true [14,41] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R u90 Z1343 90),(zp true [21,26,61] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u128 128),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [26,37,47] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z1006,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨(R u16 Z1642 16),(zp true [41,47,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.1 82),(zb 57 3 (by decide)),(R u82 bk65.1.2.1.1.2.1 82),(R u82 bk65.1.2.1.1.2.1 82)⟩,⟨Z1186,(zp true [19,21,37] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1981,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1981,Z1981⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [28,59] [32] 0 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1407,(zp true [21,35,59] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1583,(zp true [28,59,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [18,30,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z1040,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1040,Z1040⟩,⟨Z1742,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1742,Z1742⟩,⟨Z2648,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 61 3 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1204 8),(zp true [19,31,62] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2029,(R (zp false [3,54,63] [] 0 0 (by decide)) u128 128),Z2029,Z2029⟩,(R (R u120 (zl 55 1 [54,51,63,39,23] (by decide)) 120) u128 128)⟩,⟨⟨Z459,(zp true [35,59] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1433,(zp true [21,47,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2242,(zp false [6,20,57] [] 0 0 (by decide)),Z2242,Z2242⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1604,(zp true [31,41,61] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R (R Z2484 u80 80) u128 128),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z1093 u81 81),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2678,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1254,(zp true [19,59,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1468,(zp true [22,37,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 61 0 [60,63,29] (by decide))⟩,⟨⟨Z969,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z969,Z969⟩,⟨Z1620,(zp true [35,59,61] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,27,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u82 Z1128 82),(zp true [14,28,41] [] 0 0 (by decide)),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1875,(zp false [3,18,30] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2742,(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),Z2742,Z2742⟩,(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 53 0 (by decide)),Z35,Z35⟩,⟨Z1167,(zp true [14,37,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1949,(zp false [3,24,39] [] 0 0 (by decide)),Z1949,Z1949⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨(R Z348 u72 72),(zp true [14,62] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 (R u82 Z1353 82) 90),(zp true [21,28,59] [] 0 0 (by decide)),(R u90 (R u82 Z1353 82) 90),(R u90 (R u82 Z1353 82) 90)⟩,⟨Z2176,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [26,47,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2328 109),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u82 Z1016 82),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1647,(zp true [47,59,61] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [24,53,63] [] 0 0 (by decide)) u128 128),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 59 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1190,(zp true [19,22,59] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R Z1993 u70 70),(zp false [3,33,39] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨(R u8 Z365 8),(zp true [31,41] [32] 0 1 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1411,(zp true [21,37,41] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1587,(zp true [31,35,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,23,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z1065,(zp true [14,19,21] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1769,(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),Z1769,Z1769⟩,⟨Z2652,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),Z2652,Z2652⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 62 1 (by decide)),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1212,(zp true [19,35,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2044,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z2044,Z2044⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [37,59] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),(zp true [21,61,62] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk43.2.1.2.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u90 (R u82 Z924 82) 90),(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),(R u90 (R u82 Z924 82) 90),(R u90 (R u82 Z924 82) 90)⟩,⟨Z1608,(zp true [31,47,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1098,(zp true [14,22,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1841,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1841,Z1841⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1279 u26 26),(zp true [21,22,37] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨(R u16 Z577 16),(zp true [59,62] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1503,(zp true [22,47,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.1.1.1.1,(zp false [6,39,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 0 [63,45,29] (by decide))⟩,⟨⟨(R Z983 u81 81),(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1624,(zp true [37,41,47] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk49.1.2.2.1.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z1149,(zp true [14,31,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1881,(zp false [3,20,23] [] 0 0 (by decide)),Z1881,Z1881⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(m.conC 10 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(zp true [14,31,59] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1887,(zp false [3,23,24] [] 0 0 (by decide)),Z1887,Z1887⟩,(R u120 (zu 53 1 [55,49,61] (by decide)) 120)⟩,⟨⟨(R u8 Z308 8),(zp true [14,21] [32] 0 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1287 90),(zp true [21,22,61] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u120 Z2087 120),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1515 u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z989,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z989,Z989⟩,⟨(R u16 Z1631 16),(zp true [37,59,61] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.1.1,(zp false [23,33,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 54 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1177,(zp true [14,41,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1964,(zp false [3,27,53] [] 0 0 (by decide)),Z1964,Z1964⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨(R u8 Z354 8),(zp true [21,61] [32] 0 1 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1365,(zp true [21,31,41] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2202,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2202,Z2202⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z724,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),Z724,Z724⟩,⟨Z1576,(zp true [28,31,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z1023,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1023,Z1023⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1195,(zp true [19,26,59] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2012,(zp false [3,39,54] [] 0 0 (by decide)),Z2012,Z2012⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [31,61] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1420,(zp true [21,38,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1592,(zp true [31,37,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [20,23,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z1076,(zp true [14,21,26] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1781,(R (zp false [39,63] [46] 0 1 (by decide)) u128 128),Z1781,Z1781⟩,⟨(R u120 Z2666 120),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1232,(zp true [19,37,61] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2050,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u90 Z505 90),(zp true [38,59] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1450 90),(zp true [22,31,47] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u128 128),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z941,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z941,Z941⟩,⟨Z1613,(zp true [35,37,59] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨Z1109,(zp true [14,26,31] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1853,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨bk113.2.2.2.1.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1159,(zp true [14,35,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk45.1.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u120 (zu 53 1 [55,61,21] (by decide)) 120)⟩,⟨⟨Z340,(zp true [14,31] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u90 Z1337 90),(zp true [21,26,41] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(zp true [26,31,59] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩,⟨⟨Z997,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1638,(zp true [38,59,61] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk113.1.2.2.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 57 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1181,(zp true [14,47,62] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1969,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1969,Z1969⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [26,47] [32] 0 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1385,(zp true [21,35,37] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2206,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2206,Z2206⟩,(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨Z764,(R (zp true [11,19,59] [] 0 0 (by decide)) u76 76),Z764,Z764⟩,⟨Z1580,(zp true [28,47,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.2.2.1.1.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R u82 Z1029 82),(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,63] [40] 1 0 (by decide)) u128 128),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,33,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 61 1 (by decide)),Z141,Z141⟩,⟨Z1199,(zp true [19,31,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2021,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),Z2021,Z2021⟩,(R (R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120) u128 128)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1430,(zp true [21,41,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1601,(zp true [31,38,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2456,(zp false [20,27,53] [] 0 0 (by decide)),Z2456,Z2456⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z1089 u81 81),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2672 120),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u120 Z1242 120),(zp true [19,47,59] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u8 Z2056 8),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u70 70) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [41,59] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1464 u76 76),(zp true [22,37,38] [] 0 0 (by decide)),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z960,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z960,Z960⟩,⟨Z1617,(zp true [35,47,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z1119,(zp true [14,28,31] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z1862,(zp false [3,18,23] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1164,(zp true [14,37,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z345,(zp true [14,47] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R u90 (R u82 Z1347 82) 90),(zp true [21,26,62] [] 0 0 (by decide)),(R u90 (R u82 Z1347 82) 90),(R u90 (R u82 Z1347 82) 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1541 u26 26),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨Z1007,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1007,Z1007⟩,⟨Z1643,(zp true [41,59,61] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 57 4 (by decide)),Z88,Z88⟩,⟨Z1187,(zp true [19,21,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1990,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1990,Z1990⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [31,35] [32] 0 1 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1408,(zp true [21,35,61] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1584,(zp true [31,35,37] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.2.1.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z1042,(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1754,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1754,Z1754⟩,⟨(R Z2649 u56 56),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 61 4 (by decide)),Z161,Z161⟩,⟨Z1206,(zp true [19,35,37] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2032,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),Z2032,Z2032⟩,(R (R u120 (zl 55 1 [53,51,63,39,23] (by decide)) 120) u128 128)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [35,61] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),(zp true [21,47,62] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u90 (R u82 Z920 82) 90),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R u90 (R u82 Z920 82) 90),(R u90 (R u82 Z920 82) 90)⟩,⟨Z1605,(zp true [31,41,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R (R Z2485 u80 80) u128 128),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z1094 u81 81),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨bk107.1.2.1.1.1,(zp false [3,6,18] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2681,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1275 u26 26),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2064 8),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [47,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1471,(zp true [22,38,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R Z2294 u76 76),(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z970,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z970,Z970⟩,⟨Z1621,(zp true [35,61,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u82 Z1134 82),(zp true [14,28,47] [] 0 0 (by decide)),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1876,(zp false [3,18,39] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2754,(R (zp false [51,57,63] [] 0 0 (by decide)) u128 128),Z2754,Z2754⟩,(zb 44 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 53 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1168,(zp true [14,38,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1955,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1955,Z1955⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨(R Z349 u72 72),(zp true [19,38] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [21,28,62] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1572,(zp true [26,47,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u82 Z1018 82),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1656,(zp true [47,59,62] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 59 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1191,(zp true [19,22,61] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R Z1994 u70 70),(zp false [3,33,53] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨(R u8 Z366 8),(zp true [31,47] [16] 0 0 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,(zp true [21,37,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1588,(zp true [31,35,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z1067,(zp true [14,19,31] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1770,(R (R (zp false [29,63] [40] 1 0 (by decide)) u94 94) u128 128),Z1770,Z1770⟩,⟨(R u120 Z2659 120),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 62 2 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1213 8),(zp true [19,35,59] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2046,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u70 70) u128 128),Z2046,Z2046⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [37,61] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1443 90),(zp true [22,26,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u90 (R u82 Z926 82) 90),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R u90 (R u82 Z926 82) 90),(R u90 (R u82 Z926 82) 90)⟩,⟨Z1609,(zp true [31,59,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z1099,(zp true [14,22,35] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1843,(zp false [3,6,30] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1281 90),(zp true [21,22,38] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2078 120),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨Z579,(zp true [61,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1506,(zp true [22,47,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R Z984 u81 81),(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1625,(zp true [37,41,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z1150,(zp true [14,31,37] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1882,(zp false [3,20,27] [] 0 0 (by decide)),Z1882,Z1882⟩,(zl 53 0 [52,49,61,37,21] (by decide)),(zb 47 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
