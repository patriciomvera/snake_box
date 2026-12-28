import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s31288 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220471) (lf 3589) (lf 3589)) (node (lf 8200149541) (lf 15413589088280) (lf 8200149541) (lf 8200149541)) (node (lf 17071677) (lf 26891292726) (lf 17071677) (lf 17071677)) (node (lf 64342725) (lf 7329639273875476) (lf 64342725) (lf 64342725))) (node (node (lf 27829018247) (lf 209251) (lf 27829018247) (lf 27829018247)) (node (lf 46489257) (lf 7894102402167838) (lf 46489257) (lf 46489257)) (node (lf 31327621831) (lf 17484844941388) (lf 31327621831) (lf 31327621831)) (node (lf 32138698415) (lf 8597653215539236) (lf 32138698415) (lf 32138698415))) (node (node (lf 14868143221896) (lf 22566168616) (lf 14868143221896) (lf 14868143221896)) (node (lf 33199842983) (lf 45636652) (lf 33199842983) (lf 33199842983)) (node (lf 109141) (lf 14527771484202) (lf 109141) (lf 109141)) (node (lf 34559341241) (lf 8386135469876266) (lf 34559341241) (lf 34559341241))) (node (node (lf 6587436581) (lf 58769475) (lf 6587436581) (lf 6587436581)) (node (lf 17205419660442) (lf 8738254608165934) (lf 17205419660442) (lf 17205419660442)) (node (lf 6237280849675981850) (lf 11700580406280) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 201607) (lf 9020279879662642) (lf 201607) (lf 201607)))) (node (node (node (lf 18106885) (lf 215361) (lf 18106885) (lf 18106885)) (node (lf 6319525391) (lf 11566092144670) (lf 6319525391) (lf 6319525391)) (node (lf 34544647857) (lf 25818595386) (lf 34544647857) (lf 34544647857)) (node (lf 119401) (lf 9019451219403796) (lf 119401) (lf 119401))) (node (node (lf 4938833749578622995) (lf 205173) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32529540754) (lf 8951420279105566) (lf 32529540754) (lf 32529540754)) (node (lf 28088907) (lf 34150087776) (lf 28088907) (lf 28088907)) (node (lf 15733664309) (lf 8177090014781476) (lf 15733664309) (lf 15733664309))) (node (node (lf 15277104901262) (lf 13424771230766) (lf 15277104901262) (lf 15277104901262)) (node (lf 7664849433) (lf 47737900) (lf 7664849433) (lf 7664849433)) (node (lf 36375) (lf 14524552343602) (lf 36375) (lf 36375)) (node (lf 66975475) (lf 8316591358901290) (lf 66975475) (lf 66975475))) (node (node (lf 7663276553) (lf 6133646028722200) (lf 7663276553) (lf 7663276553)) (node (lf 8740695599) (lf 17478134044718) (lf 8740695599) (lf 8740695599)) (node (lf 48671) (lf 9019861925654536) (lf 48671) (lf 48671)) (node (lf 212243) (lf 17617720998972) (lf 212243) (lf 212243)))) (node (node (node (lf 9804452357) (lf 216397) (lf 9804452357) (lf 9804452357)) (node (lf 32124526247) (lf 15414394378270) (lf 32124526247) (lf 32124526247)) (node (lf 5840189336398889988) (lf 8741142436823098) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16042568028328) (lf 6204153822991396) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28494080658) (lf 215423) (lf 28494080658) (lf 28494080658)) (node (lf 15718443557) (lf 12804386482216) (lf 15718443557) (lf 15718443557)) (node (lf 6020685853485732934) (lf 12251956012052) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31247927) (lf 12116923801638) (lf 31247927) (lf 31247927))) (node (node (lf 7125357093) (lf 14594749278262) (lf 7125357093) (lf 7125357093)) (node (lf 24878338713) (lf 27669338156) (lf 24878338713) (lf 24878338713)) (node (lf 126615) (lf 31733897276) (lf 126615) (lf 126615)) (node (lf 6886012574028586078) (lf 6697698719199280) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 31319216805) (lf 17475181238296) (lf 31319216805) (lf 31319216805)) (node (lf 5730834862954798110) (lf 13219120837684) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 54887) (lf 8599298724896776) (lf 54887) (lf 54887)) (node (lf 204069) (lf 16799258171452) (lf 204069) (lf 204069)))) (node (node (node (lf 13766483841670) (lf 221527) (lf 13766483841670) (lf 13766483841670)) (node (lf 8385998717799566) (lf 21226350622) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8106588688450694) (lf 33336389696) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65918635) (lf 7330466055086116) (lf 65918635) (lf 65918635))) (node (node (lf 3361483273) (lf 15419375140888) (lf 3361483273) (lf 3361483273)) (node (lf 5588619561984091174) (lf 25813876776) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 10892384841) (lf 16385209064484) (lf 10892384841) (lf 10892384841)) (node (lf 6777925770117435480) (lf 17614499772454) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 5299825134215644166) (lf 26894702664) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8202774059) (lf 17488066179116) (lf 8202774059) (lf 8202774059)) (node (lf 56994457) (lf 5992631513925640) (lf 56994457) (lf 56994457)) (node (lf 17347428929) (lf 8317829114798128) (lf 17347428929) (lf 17347428929))) (node (node (lf 5372024291182269986) (lf 6556820569615384) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25684696735) (lf 17070915889204) (lf 25684696735) (lf 25684696735)) (node (lf 28627557) (lf 12113702576142) (lf 28627557) (lf 28627557)) (lf 198961)))) (node (node (node (node (lf 5639) (lf 212283) (lf 5639) (lf 5639)) (node (lf 89647) (lf 27688737816) (lf 89647) (lf 89647)) (node (lf 17071665) (lf 7895892329801782) (lf 17071665) (lf 17071665)) (node (lf 118375) (lf 6204151675507732) (lf 118375) (lf 118375))) (node (node (lf 90767) (lf 207209) (lf 90767) (lf 90767)) (node (lf 91699) (lf 7050089782607902) (lf 91699) (lf 91699)) (node (lf 31329718981) (lf 28508203086) (lf 31329718981) (lf 31329718981)) (node (lf 16455422287022) (lf 14315683870756) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 81563) (lf 15419379335208) (lf 81563) (lf 81563)) (node (lf 8668436978558118) (lf 25786607660) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128983214411523092) (lf 16383600024618) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 9024343486083256) (lf 8316179042037802) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 7663276583) (lf 65111672) (lf 7663276583) (lf 7663276583)) (node (lf 8202775085) (lf 7471892081439790) (lf 8202775085) (lf 8202775085)) (node (lf 128723) (lf 8315212405953544) (lf 128723) (lf 128723)) (node (lf 207763) (lf 15967641958456) (lf 207763) (lf 207763)))) (node (node (node (lf 10231303) (lf 200005) (lf 10231303) (lf 10231303)) (node (lf 14910510607) (lf 7892865451577374) (lf 14910510607) (lf 14910510607)) (node (lf 34410429624) (lf 26892341306) (lf 34410429624) (lf 34410429624)) (node (lf 12673603213496360) (lf 13076581087252) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 47003283) (lf 213369) (lf 47003283) (lf 47003283)) (node (lf 7664330261) (lf 33327476766) (lf 7664330261) (lf 7664330261)) (node (lf 14651005509) (lf 14522662278152) (lf 14651005509) (lf 14651005509)) (node (lf 13096848487663668) (lf 8319476771639332) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 7824008685366414) (lf 17480965225518) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8739121689) (lf 14181197181996) (lf 8739121689) (lf 8739121689)) (node (lf 114393) (lf 28368205880) (lf 114393) (lf 114393)) (node (lf 65918651) (lf 8317003675764778) (lf 65918651) (lf 65918651))) (node (node (lf 23800925861) (lf 11565293129752) (lf 23800925861) (lf 23800925861)) (node (lf 17062723119) (lf 28499814446) (lf 17062723119) (lf 17062723119)) (node (lf 114335) (lf 15961199507464) (lf 114335) (lf 114335)) (node (lf 211225) (lf 16381571008572) (lf 211225) (lf 211225)))) (node (node (node (lf 9293627404848132) (lf 216399) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 25681548967) (lf 11978409008158) (lf 25681548967) (lf 25681548967)) (node (lf 15696547384002) (lf 8953897938382906) (lf 15696547384002) (lf 15696547384002)) (node (lf 120427) (lf 6696735035905060) (lf 120427) (lf 120427))) (node (node (lf 14433815) (lf 203137) (lf 14433815) (lf 14433815)) (node (lf 15719492117) (lf 44066856) (lf 15719492117) (lf 15719492117)) (node (lf 6020685853350202382) (lf 14523474927652) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66973427) (lf 6486178826052646) (lf 66973427) (lf 66973427))) (node (node (lf 5263725831013024772) (lf 13426116558906) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33470902953) (lf 33317492780) (lf 33470902953) (lf 33470902953)) (node (lf 23374409) (lf 34418262076) (lf 23374409) (lf 23374409)) (node (lf 6885977045520137278) (lf 9019867294363696) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 24876765833) (lf 7259958260816920) (lf 24876765833) (lf 24876765833)) (node (lf 25954186927) (lf 15418957791284) (lf 25954186927) (lf 25954186927)) (node (lf 118501) (lf 8384070127462414) (lf 118501) (lf 118501)) (node (lf 200999) (lf 8177093504442430) (lf 200999) (lf 200999)))) (node (node (node (lf 9502945590383622) (lf 218459) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 90673) (lf 41445406) (lf 90673) (lf 90673)) (node (lf 9816541705) (lf 27701320776) (lf 9816541705) (lf 9816541705)) (node (lf 12814616116631596) (lf 8597103459721252) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7656974857) (lf 26213898270) (lf 7656974857) (lf 7656974857)) (node (lf 25684176563) (lf 15415736571944) (lf 25684176563) (lf 25684176563)) (node (lf 23100636305480) (lf 15349182918694) (lf 23100636305480) (lf 23100636305480)) (node (lf 6777925770114281528) (lf 6486041923969066) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 23532490375) (lf 27700010060) (lf 23532490375) (lf 23532490375)) (node (lf 5660817894048293914) (lf 13767268132910) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385161) (lf 6907425195051016) (lf 65385161) (lf 65385161)) (node (lf 67501793) (lf 12668290232370) (lf 67501793) (lf 67501793))) (node (node (lf 31590276779) (lf 8949357889481752) (lf 31590276779) (lf 31590276779)) (node (lf 34275684015) (lf 17484844941364) (lf 34275684015) (lf 34275684015)) (node (lf 28625477) (lf 14312731080718) (lf 28625477) (lf 28625477)) (lf 199987)))) (node (node (node (node (lf 75399) (lf 199997) (lf 75399) (lf 75399)) (node (lf 14911036971) (lf 8740313239693336) (lf 14911036971) (lf 14911036971)) (node (lf 17070641) (lf 8741141899952182) (lf 17070641) (lf 17070641)) (node (lf 27037223) (lf 8385582761268244) (lf 27037223) (lf 27037223))) (node (node (lf 54878863) (lf 200045) (lf 54878863) (lf 54878863)) (node (lf 5516420955310679586) (lf 8738939655454750) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8177645701663940) (lf 8953900622737486) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 124531) (lf 16789594470436) (lf 124531) (lf 124531))) (node (node (lf 49102491) (lf 26221245484) (lf 49102491) (lf 49102491)) (node (lf 94777) (lf 30089963564) (lf 94777) (lf 94777)) (node (lf 16796599297220) (lf 15349185540144) (lf 16796599297220) (lf 16796599297220)) (node (lf 128635) (lf 13079533877290) (lf 128635) (lf 128635))) (node (node (lf 14107824679) (lf 6555171302161432) (lf 14107824679) (lf 14107824679)) (node (lf 21723960603692) (lf 8949635720180782) (lf 21723960603692) (lf 21723960603692)) (node (lf 128667) (lf 8315624722817032) (lf 128667) (lf 128667)) (node (lf 198921) (lf 17616915691576) (lf 198921) (lf 198921)))) (node (node (node (lf 52236935) (lf 204103) (lf 52236935) (lf 52236935)) (node (lf 5444222897855681550) (lf 21220055070) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 35395) (lf 17479744657466) (lf 35395) (lf 35395)) (node (lf 33481412297) (lf 17612083853332) (lf 33481412297) (lf 33481412297))) (node (node (lf 11415071237) (lf 219513) (lf 11415071237) (lf 11415071237)) (node (lf 15719492147) (lf 12804386478120) (lf 15719492147) (lf 15719492147)) (node (lf 11688645606021706) (lf 15352396292104) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65399525) (lf 8601226628356132) (lf 65399525) (lf 65399525))) (node (node (lf 25461273) (lf 26894700596) (lf 25461273) (lf 25461273)) (node (lf 8739115545) (lf 17479744648236) (lf 8739115545) (lf 8739115545)) (node (lf 108231) (lf 16385214307384) (lf 108231) (lf 108231)) (node (lf 67496685) (lf 9023165023965226) (lf 67496685) (lf 67496685))) (node (node (lf 24876765863) (lf 11977602127896) (lf 24876765863) (lf 24876765863)) (node (lf 17062196791) (lf 33331671086) (lf 17062196791) (lf 17062196791)) (node (lf 34553049809) (lf 7331424369671176) (lf 34553049809) (lf 34553049809)) (node (lf 220441) (lf 16383181627452) (lf 220441) (lf 220441)))) (node (node (node (lf 40178311) (lf 214357) (lf 40178311) (lf 40178311)) (node (lf 32128196267) (lf 7048852832017438) (lf 32128196267) (lf 32128196267)) (node (lf 27038279) (lf 17068231530560) (lf 27038279) (lf 27038279)) (node (lf 6525512327493358634) (lf 8315216164049956) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 48050839) (lf 13423691717656) (lf 48050839) (lf 48050839)) (node (lf 5552519983500118036) (lf 7893828866436136) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 32132404879) (lf 28362962980) (lf 32132404879) (lf 32132404879)) (node (lf 8953906156129462) (lf 8386547249868838) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 59855013) (lf 26222827584) (lf 59855013) (lf 59855013)) (node (lf 17068248624296) (lf 17482429013036) (lf 17068248624296) (lf 17068248624296)) (node (lf 31769177) (lf 17623379935336) (lf 31769177) (lf 31769177)) (node (lf 9024756340350174) (lf 15966568216624) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 6486041818646664) (lf 13214557431832) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 25954184863) (lf 52465716) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 7329638468569102) (lf 120551) (lf 120551)) (node (lf 208167) (lf 9023168513626180) (lf 208167) (lf 208167)))) (node (node (node (lf 41754247) (lf 213345) (lf 41754247) (lf 41754247)) (node (lf 8737020457) (lf 6767927609027614) (lf 8737020457) (lf 8737020457)) (node (lf 14112033289) (lf 8741144315871304) (lf 14112033289) (lf 14112033289)) (node (lf 17074789935) (lf 7330603494040612) (lf 17074789935) (lf 17074789935))) (node (node (lf 24870465161) (lf 13426109218846) (lf 24870465161) (lf 24870465161)) (node (lf 25684176551) (lf 30108860456) (lf 25684176551) (lf 25684176551)) (node (lf 59089609) (lf 14523744937002) (lf 59089609) (lf 59089609)) (node (lf 34559356601) (lf 8174891796815914) (lf 34559356601) (lf 34559356601))) (node (node (lf 24607805063) (lf 54101582) (lf 24607805063) (lf 24607805063)) (node (lf 33738815155) (lf 17065815599150) (lf 33738815155) (lf 33738815155)) (node (lf 48733) (lf 9018487536109576) (lf 48733) (lf 48733)) (node (lf 34560918209) (lf 13492926052402) (lf 34560918209) (lf 34560918209))) (node (node (lf 61437099) (lf 8738526533284888) (lf 61437099) (lf 61437099)) (node (lf 8950050334534830) (lf 6768205708162102) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 26511909) (lf 17611278546958) (lf 26511909) (lf 26511909)) (lf 212277)))) (node (node (node (node (lf 9703941) (lf 203071) (lf 9703941) (lf 9703941)) (node (lf 8468585999) (lf 33325903896) (lf 8468585999) (lf 8468585999)) (node (lf 33849905) (lf 7050093540704314) (lf 33849905) (lf 33849905)) (node (lf 61197991) (lf 12251946837012) (lf 61197991) (lf 61197991))) (node (node (lf 54878857) (lf 201071) (lf 54878857) (lf 54878857)) (node (lf 32664022707) (lf 27690310686) (lf 32664022707) (lf 32664022707)) (node (lf 8177645701663880) (lf 33341632596) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64874163) (lf 9020278000614436) (lf 64874163) (lf 64874163))) (node (node (lf 8138255) (lf 30115938348) (lf 8138255) (lf 8138255)) (node (lf 16255315509) (lf 12806265531436) (lf 16255315509) (lf 16255315509)) (node (lf 45639) (lf 15972895346736) (lf 45639) (lf 45639)) (node (lf 130811) (lf 16240641865770) (lf 130811) (lf 130811))) (node (node (lf 14105727525) (lf 7892177451498520) (lf 14105727525) (lf 14105727525)) (node (lf 8740697655) (lf 26889195566) (lf 8740697655) (lf 8740697655)) (node (lf 24422989) (lf 12662653087752) (lf 24422989) (lf 24422989)) (node (lf 208137) (lf 14319173532732) (lf 208137) (lf 208137)))) (node (node (node (lf 52252295) (lf 216393) (lf 52252295) (lf 52252295)) (node (lf 23802500751) (lf 13765120645150) (lf 23802500751) (lf 23802500751)) (node (lf 104131) (lf 28502960186) (lf 104131) (lf 104131)) (node (lf 31332864681) (lf 11429460593700) (lf 31332864681) (lf 31332864681))) (node (node (lf 9716666117399556) (lf 213919) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8202250789) (lf 6556272961281064) (lf 8202250789) (lf 8202250789)) (node (lf 14919441991) (lf 28357195790) (lf 14919441991) (lf 14919441991)) (node (lf 126583) (lf 6274522836128806) (lf 126583) (lf 126583))) (node (node (lf 20003) (lf 30115938356) (lf 20003) (lf 20003)) (node (lf 5624718865319612440) (lf 15420031537196) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 126687) (lf 31197024316) (lf 126687) (lf 126687)) (node (lf 65661164) (lf 6486180168229936) (lf 65661164) (lf 65661164))) (node (node (lf 31321313959) (lf 14176633772056) (lf 31321313959) (lf 31321313959)) (node (lf 8470158879) (lf 13218583964724) (lf 8470158879) (lf 8470158879)) (node (lf 17622443339984) (lf 8316999112361992) (lf 17622443339984) (lf 17622443339984)) (node (lf 203041) (lf 16386402865212) (lf 203041) (lf 203041)))) (node (node (node (lf 44380809) (lf 210263) (lf 44380809) (lf 44380809)) (node (lf 32123997839) (lf 12528165349406) (lf 32123997839) (lf 32123997839)) (node (lf 60658375) (lf 8740318608402496) (lf 60658375) (lf 60658375)) (node (lf 62248619) (lf 6486041118662692) (lf 62248619) (lf 62248619))) (node (node (lf 48053911) (lf 13426107645976) (lf 48053911) (lf 48053911)) (node (lf 7664854567) (lf 7894103744345128) (lf 7664854567) (lf 7664854567)) (node (lf 8389164252632206) (lf 15352403632164) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17345866345) (lf 14315952306214) (lf 17345866345) (lf 17345866345))) (node (node (lf 85543) (lf 50366016) (lf 85543) (lf 85543)) (node (lf 17068248617112) (lf 17072526508076) (lf 17068248617112) (lf 17068248617112)) (node (lf 31765017) (lf 7328125834763272) (lf 31765017) (lf 31765017)) (node (lf 8989227831901374) (lf 17615841949744) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 8175442375035016) (lf 15413589075992) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 34276212383) (lf 34124372020) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 11426507803662) (lf 120515) (lf 120515)) (node (lf 204075) (lf 9023445002147920) (lf 204075) (lf 204075)))) (node (node (node (lf 54345359) (lf 197987) (lf 54345359) (lf 54345359)) (node (lf 20899323730988) (lf 8738252460682270) (lf 20899323730988) (lf 20899323730988)) (node (lf 5911824443228325896) (lf 54041676) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 34288293551) (lf 12666411184164) (lf 34288293551) (lf 34288293551))) (node (node (lf 12664958429320) (lf 51199006) (lf 12664958429320) (lf 12664958429320)) (node (lf 33200369319) (lf 12530312829996) (lf 33200369319) (lf 33200369319)) (node (lf 109267) (lf 29975148586) (lf 109267) (lf 109267)) (node (lf 33484559033) (lf 9019316733239338) (lf 33484559033) (lf 33484559033))) (node (node (lf 15828877659782) (lf 55617571) (lf 15828877659782) (lf 15828877659782)) (node (lf 33737762475) (lf 7049404735319086) (lf 33737762475) (lf 33737762475)) (node (lf 63059) (lf 8174200038640648) (lf 63059) (lf 63059)) (node (lf 34559345345) (lf 16379155085362) (lf 34559345345) (lf 34559345345))) (node (node (lf 14642600491) (lf 7472851201331224) (lf 14642600491) (lf 14642600491)) (node (lf 8949980942916766) (lf 8949636793922614) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 61196965) (lf 6274108103346196) (lf 61196965) (lf 61196965)) (lf 210231))))) (node (node (node (node (node (lf 5637) (lf 201017) (lf 5637) (lf 5637)) (node (lf 14642600485) (lf 39884824) (lf 14642600485) (lf 14642600485)) (node (lf 8740696625) (lf 15417615620150) (lf 8740696625) (lf 8740696625)) (node (lf 64342693) (lf 8596276678510612) (lf 64342693) (lf 64342693))) (node (node (lf 27829026447) (lf 199017) (lf 27829026447) (lf 27829026447)) (node (lf 50684591) (lf 25005945886) (lf 50684591) (lf 50684591)) (node (lf 31325523593) (lf 65073228) (lf 31325523593) (lf 31325523593)) (node (lf 34288279215) (lf 9019865683750948) (lf 34288279215) (lf 34288279215))) (node (node (lf 14868143220872) (lf 26216523816) (lf 14868143220872) (lf 14868143220872)) (node (lf 25683644055) (lf 17478134029356) (lf 25683644055) (lf 25683644055)) (node (lf 15725791765) (lf 15352405205034) (lf 15725791765) (lf 15725791765)) (node (lf 33481405113) (lf 12667216490538) (lf 33481405113) (lf 33481405113))) (node (node (lf 7661178405) (lf 58820192) (lf 7661178405) (lf 7661178405)) (node (lf 17205014647962) (lf 8949360842271790) (lf 17205014647962) (lf 17205014647962)) (node (lf 128735) (lf 6907837511914504) (lf 128735) (lf 128735)) (node (lf 203659) (lf 9023990731434034) (lf 203659) (lf 203659)))) (node (node (node (lf 69127) (lf 220481) (lf 69127) (lf 69127)) (node (lf 14910510631) (lf 6555859302240286) (lf 14910510631) (lf 14910510631)) (node (lf 34544644785) (lf 8738943413551162) (lf 34544644785) (lf 34544644785)) (node (lf 16267907625) (lf 12664263700500) (lf 16267907625) (lf 16267907625))) (node (node (lf 39660179) (lf 207221) (lf 39660179) (lf 39660179)) (node (lf 16655125669522) (lf 30106239006) (lf 16655125669522) (lf 16655125669522)) (node (lf 20223499) (lf 8953903038656608) (lf 20223499) (lf 20223499)) (node (lf 16271067733) (lf 8317827504185380) (lf 16271067733) (lf 16271067733))) (node (node (lf 15281266963606) (lf 13425308103726) (lf 15281266963606) (lf 15281266963606)) (node (lf 16255315497) (lf 17479207775276) (lf 16255315497) (lf 16255315497)) (node (lf 60951) (lf 29977245746) (lf 60951) (lf 60951)) (node (lf 66975467) (lf 8386960103603242) (lf 66975467) (lf 66975467))) (node (node (lf 14107828777) (lf 11565286838296) (lf 14107828777) (lf 14107828777)) (node (lf 8740695583) (lf 27694505006) (lf 8740695583) (lf 8740695583)) (node (lf 115423) (lf 13074970474504) (lf 115423) (lf 115423)) (node (lf 198933) (lf 14319978842172) (lf 198933) (lf 198933)))) (node (node (node (lf 9808654857) (lf 210255) (lf 9808654857) (lf 9808654857)) (node (lf 25682075279) (lf 41441310) (lf 25682075279) (lf 25682075279)) (node (lf 30791799493) (lf 8952248670928954) (lf 30791799493) (lf 30791799493)) (node (lf 8741766846058664) (lf 6274522567693348) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 77335) (lf 217471) (lf 77335) (lf 77335)) (node (lf 15718443541) (lf 13766462826536) (lf 15718443541) (lf 15718443541)) (node (lf 6020121941324106766) (lf 15346766466084) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66974455) (lf 8174891259944998) (lf 66974455) (lf 66974455))) (node (node (lf 13569905189) (lf 15419383005238) (lf 13569905189) (lf 13569905189)) (node (lf 33468804777) (lf 28476217388) (lf 33468804777) (lf 33468804777)) (node (lf 8670640303869078) (lf 32002333756) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6886012574028577854) (lf 8175442357940272) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 24874666633) (lf 11977603701784) (lf 24874666633) (lf 24874666633)) (node (lf 5733016363415923758) (lf 15418152481844) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 58983) (lf 9021511193108488) (lf 58983) (lf 58983)) (node (lf 207141) (lf 17623895038012) (lf 207141) (lf 207141)))) (node (node (node (lf 11279883) (lf 210267) (lf 11279883) (lf 11279883)) (node (lf 8386960926004366) (lf 14177439082526) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 102985) (lf 34141699136) (lf 102985) (lf 102985)) (node (lf 61707947) (lf 8174890991509540) (lf 61707947) (lf 61707947))) (node (node (lf 6565385) (lf 51195928) (lf 6565385) (lf 6565385)) (node (lf 5588619561984091158) (lf 8738940997632040) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 13040393805) (lf 16797525927972) (lf 13040393805) (lf 13040393805)) (node (lf 6777925770117435448) (lf 8386959566732326) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 5299825683971458054) (lf 14183106911304) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471209515) (lf 12530312833070) (lf 8471209515) (lf 8471209515)) (node (lf 59093705) (lf 6203737748031496) (lf 59093705) (lf 59093705)) (node (lf 17345856065) (lf 8319478382252080) (lf 17345856065) (lf 17345856065))) (node (node (lf 5372023466279846922) (lf 7471614250740760) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34275686063) (lf 17483234322484) (lf 34275686063) (lf 34275686063)) (node (lf 30724709) (lf 12663458394126) (lf 30724709) (lf 30724709)) (lf 201009)))) (node (node (node (node (lf 34315) (lf 215355) (lf 34315) (lf 34315)) (node (lf 6589011495) (lf 8739900922829848) (lf 6589011495) (lf 6589011495)) (node (lf 8740172337) (lf 28501911606) (lf 8740172337) (lf 8740172337)) (node (lf 29151847) (lf 6274520420209684) (lf 29151847) (lf 29151847))) (node (node (lf 107151) (lf 209257) (lf 107151) (lf 107151)) (node (lf 7933291059) (lf 13215365890078) (lf 7933291059) (lf 7933291059)) (node (lf 31325522569) (lf 30118821966) (lf 31325522569) (lf 31325522569)) (node (lf 17486886575278) (lf 15964957603876) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 79507) (lf 17480963652648) (lf 79507) (lf 79507)) (node (lf 8668436978558102) (lf 26862446636) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128982939130169364) (lf 16795916888106) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8777846451450040) (lf 8386547786739754) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 6587436553) (lf 66684542) (lf 6587436553) (lf 6587436553)) (node (lf 8740170285) (lf 7894104549651502) (lf 8740170285) (lf 8740170285)) (node (lf 108187) (lf 12112897269768) (lf 108187) (lf 108187)) (node (lf 218023) (lf 16242520913976) (lf 218023) (lf 218023)))) (node (node (node (lf 18632199) (lf 202053) (lf 18632199) (lf 18632199)) (node (lf 14914706983) (lf 22590017566) (lf 14914706983) (lf 14914706983)) (node (lf 34410429616) (lf 8950599403475002) (lf 34410429616) (lf 34410429616)) (node (lf 6489412817325690920) (lf 14313536387092) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7400970914441363) (lf 214393) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15718443571) (lf 34132786206) (lf 15718443571) (lf 15718443571)) (node (lf 5984586550283113540) (lf 15348101308424) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 13096641922902068) (lf 8389845516341284) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 17055257) (lf 26220194868) (lf 17055257) (lf 17055257)) (node (lf 16257413685) (lf 15418152481836) (lf 16257413685) (lf 16257413685)) (node (lf 111303) (lf 29978818616) (lf 111303) (lf 111303)) (node (lf 67499765) (lf 8177090820087850) (lf 67499765) (lf 67499765))) (node (node (lf 24874667685) (lf 7259545943953432) (lf 24874667685) (lf 24874667685)) (node (lf 17062723103) (lf 8951422426589230) (lf 17062723103) (lf 17062723103)) (node (lf 115297) (lf 16236078462984) (lf 115297) (lf 115297)) (node (lf 213273) (lf 17618526308412) (lf 213273) (lf 213273)))) (node (node (node (lf 4758337233296296964) (lf 203089) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23533014671) (lf 6415534129699870) (lf 23533014671) (lf 23533014671)) (node (lf 30657317570) (lf 26893914176) (lf 30657317570) (lf 30657317570)) (node (lf 29153899) (lf 6907841270010916) (lf 29153899) (lf 29153899))) (node (node (lf 40185491) (lf 13421544225816) (lf 40185491) (lf 40185491)) (node (lf 15717386773) (lf 17065010292776) (lf 15717386773) (lf 15717386773)) (node (lf 28105873095) (lf 15348108648484) (lf 28105873095) (lf 28105873095)) (node (lf 64874167) (lf 12254362756134) (lf 64874167) (lf 64874167))) (node (node (lf 5263726380768838660) (lf 15419384053818) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33470902937) (lf 34124372012) (lf 33470902937) (lf 33470902937)) (node (lf 31765077) (lf 16385215880254) (lf 31765077) (lf 31765077)) (node (lf 34560931567) (lf 13080339183664) (lf 34560931567) (lf 34560931567))) (node (node (lf 31321318057) (lf 23393754136) (lf 31321318057) (lf 31321318057)) (node (lf 25954186911) (lf 50364468) (lf 25954186911) (lf 25954186911)) (node (lf 120549) (lf 5992632319232014) (lf 120549) (lf 120549)) (node (lf 202023) (lf 9023167708319806) (lf 202023) (lf 202023)))) (node (node (node (lf 9505146761122822) (lf 221531) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 6589012521) (lf 17063668115486) (lf 6589012521) (lf 6589012521)) (node (lf 14112034313) (lf 7895894745720904) (lf 14112034313) (lf 14112034313)) (node (lf 62248164) (lf 9019315927932964) (lf 62248164) (lf 62248164))) (node (node (lf 14955017) (lf 26213902366) (lf 14955017) (lf 14955017)) (node (lf 24878343847) (lf 44079144) (lf 24878343847) (lf 24878343847)) (node (lf 30253883081) (lf 29974100006) (lf 30253883081) (lf 30253883081)) (node (lf 6777925769845846072) (lf 12117460672554) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 31050257063) (lf 28505319500) (lf 31050257063) (lf 31050257063)) (node (lf 5660817894048289818) (lf 23373834286) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56988313) (lf 7329637663262728) (lf 56988313) (lf 56988313)) (node (lf 67501761) (lf 7331017689952306) (lf 67501761) (lf 67501761))) (node (node (lf 48848043) (lf 7471889128649752) (lf 48848043) (lf 48848043)) (node (lf 34275683999) (lf 65073204) (lf 34275683999) (lf 34275683999)) (node (lf 28625445) (lf 15962004813838) (lf 28625445) (lf 28625445)) (lf 202035)))) (node (node (node (node (lf 99975) (lf 203069) (lf 99975) (lf 99975)) (node (lf 8468586023) (lf 8951419473799192) (lf 8468586023) (lf 8468586023)) (node (lf 33849917) (lf 8952248134058038) (lf 33849917) (lf 33849917)) (node (lf 62771943) (lf 6274932737073172) (lf 62771943) (lf 62771943))) (node (node (lf 90761) (lf 203117) (lf 90761) (lf 90761)) (node (lf 5516420680164066322) (lf 8950045889560606) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 7614145052117128) (lf 30120394836) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 30729779) (lf 17614231336996) (lf 30729779) (lf 30729779))) (node (node (lf 79509) (lf 26894700588) (lf 79509) (lf 79509)) (node (lf 8739122741) (lf 26668) (lf 8739122741) (lf 8739122741)) (node (lf 14872050501780) (lf 28366108720) (lf 14872050501780) (lf 14872050501780)) (node (lf 33355379) (lf 13491852310570) (lf 33355379) (lf 33355379))) (node (node (lf 14103629321) (lf 7047752515075096) (lf 14103629321) (lf 14103629321)) (node (lf 21723557161004) (lf 25815449646) (lf 21723557161004) (lf 21723557161004)) (node (lf 17209720673434) (lf 9019312169836552) (lf 17209720673434) (lf 17209720673434)) (node (lf 200969) (lf 7331843128985656) (lf 200969) (lf 200969)))) (node (node (node (lf 39657095) (lf 211273) (lf 39657095) (lf 39657095)) (node (lf 5444222897720151054) (lf 12528165345310) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 36419) (lf 27697650746) (lf 36419) (lf 36419)) (node (lf 33481412265) (lf 5992772710976548) (lf 33481412265) (lf 33481412265))) (node (node (lf 11422413333) (lf 221561) (lf 11422413333) (lf 11422413333)) (node (lf 7126927893) (lf 13216704911400) (lf 7126927893) (lf 7126927893)) (node (lf 11688645605233732) (lf 15972884860936) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 65399509) (lf 9023439096567844) (lf 65399509) (lf 65399509))) (node (node (lf 38671498264) (lf 51157044) (lf 38671498264) (lf 38671498264)) (node (lf 16257413673) (lf 50364460) (lf 16257413673) (lf 16257413673)) (node (lf 126675) (lf 29980392508) (lf 126675) (lf 126675)) (node (lf 34425399532) (lf 8390121199556650) (lf 34425399532) (lf 34425399532))) (node (node (lf 23800925833) (lf 20414748696) (lf 23800925833) (lf 23800925833)) (node (lf 8471207455) (lf 34136980526) (lf 8471207455) (lf 8471207455)) (node (lf 30257295568) (lf 9020274242518024) (lf 30257295568) (lf 30257295568)) (node (lf 210207) (lf 16795500060732) (lf 210207) (lf 210207)))) (node (node (node (lf 44372615) (lf 217429) (lf 44372615) (lf 44372615)) (node (lf 32123999887) (lf 7893277768440862) (lf 32123999887) (lf 32123999887)) (node (lf 19172871) (lf 27699223616) (lf 19172871) (lf 19172871)) (node (lf 62773995) (lf 8596691142857764) (lf 62773995) (lf 62773995))) (node (node (lf 41758355) (lf 26212329496) (lf 41758355) (lf 41758355)) (node (lf 5552520258781464596) (lf 24471694376) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32132402831) (lf 29973575716) (lf 32132402831) (lf 32132402831)) (node (lf 127609) (lf 9019865952186406) (lf 127609) (lf 127609))) (node (node (lf 59855013) (lf 14594751899712) (lf 59855013) (lf 59855013)) (node (lf 17068248624280) (lf 15421642156076) (lf 17068248624280) (lf 17068248624280)) (node (lf 25473561) (lf 17623383081064) (lf 25473561) (lf 25473561)) (node (lf 9024756340341950) (lf 16241447172144) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 8175442375036068) (lf 13764315342872) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 34276212407) (lf 17069305270324) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 8174063404992526) (lf 124647) (lf 124647)) (node (lf 197931) (lf 8601230923323460) (lf 197931) (lf 197931)))) (node (node (node (lf 45948551) (lf 215393) (lf 45948551) (lf 45948551)) (node (lf 10700453750265896) (lf 7471615056047134) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 14114132489) (lf 33338486856) (lf 14114132489) (lf 14114132489)) (node (lf 12886153764588590) (lf 8315765919867940) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 24870464137) (lf 13770109259806) (lf 24870464137) (lf 24870464137)) (node (lf 25684176535) (lf 33330098216) (lf 25684176535) (lf 25684176535)) (node (lf 30119664840) (lf 14524550246442) (lf 30119664840) (lf 30119664840)) (node (lf 33485083321) (lf 8315629286219818) (lf 33485083321) (lf 33485083321))) (node (node (lf 31052357287) (lf 17070110579747) (lf 31052357287) (lf 31052357287)) (node (lf 25684694683) (lf 17478134032430) (lf 25684694683) (lf 25684694683)) (node (lf 47699) (lf 6203875186985992) (lf 47699) (lf 47699)) (node (lf 67498721) (lf 14317562918962) (lf 67498721) (lf 67498721))) (node (node (lf 31455796395) (lf 8949632767390744) (lf 31455796395) (lf 31455796395)) (node (lf 8950050334534814) (lf 7471893155181622) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62247653) (lf 8386956345506830) (lf 62247653) (lf 62247653)) (lf 214325)))) (node (node (node (node (lf 18092549) (lf 209815) (lf 18092549) (lf 18092549)) (node (lf 14914708015) (lf 34131213336) (lf 14914708015) (lf 14914708015)) (node (lf 5769115597764849712) (lf 13219123986490) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 62770855) (lf 6697282644239380) (lf 62770855) (lf 62770855))) (node (node (lf 27963497608) (lf 205711) (lf 27963497608) (lf 27963497608)) (node (lf 25012299410) (lf 8739901728136222) (lf 25012299410) (lf 25012299410)) (node (lf 8177645701662856) (lf 34146942036) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65922739) (lf 7331840444631076) (lf 65922739) (lf 65922739))) (node (node (lf 16530959) (lf 99884) (lf 16530959) (lf 16530959)) (node (lf 8739122729) (lf 24447577132) (lf 8739122729) (lf 8739122729)) (node (lf 61017) (lf 16246162642992) (lf 61017) (lf 61017)) (node (lf 128755) (lf 16378081343530) (lf 128755) (lf 128755))) (node (node (lf 7661177353) (lf 21246262296) (lf 7661177353) (lf 7661177353)) (node (lf 8740697647) (lf 8950597792862254) (lf 8740697647) (lf 8740697647)) (node (lf 49759) (lf 6908799584595976) (lf 49759) (lf 49759)) (node (lf 197903) (lf 15968447265852) (lf 197903) (lf 197903)))) (node (node (node (lf 6977933276680327) (lf 211277) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32124526251) (lf 21226346526) (lf 32124526251) (lf 32124526251)) (node (lf 100933) (lf 8740317803096122) (lf 100933) (lf 100933)) (node (lf 33481396905) (lf 7329778860313636) (lf 33481396905) (lf 33481396905))) (node (node (lf 40184467) (lf 210303) (lf 40184467) (lf 40184467)) (node (lf 8202250773) (lf 6767379195386920) (lf 8202250773) (lf 8202250773)) (node (lf 10892381711) (lf 29967808526) (lf 10892381711) (lf 10892381711)) (node (lf 33354359) (lf 11704606938150) (lf 33354359) (lf 33354359))) (node (node (lf 22051) (lf 99892) (lf 22051) (lf 22051)) (node (lf 25952612009) (lf 52465708) (lf 25952612009) (lf 25952612009)) (node (lf 114327) (lf 31703737916) (lf 114327) (lf 114327)) (node (lf 67234028) (lf 12255704933424) (lf 67234028) (lf 67234028))) (node (node (lf 31317118601) (lf 15413589071896) (lf 31317118601) (lf 31317118601)) (node (lf 17062194735) (lf 15417615608884) (lf 17062194735) (lf 17062194735)) (node (lf 52837) (lf 8177086256685064) (lf 52837) (lf 52837)) (node (lf 198949) (lf 16798721298492) (lf 198949) (lf 198949)))) (node (node (node (lf 52769417) (lf 213335) (lf 52769417) (lf 52769417)) (node (lf 32128196239) (lf 12803044304926) (lf 32128196239) (lf 32128196239)) (node (lf 52792967) (lf 30115151936) (lf 52792967) (lf 52792967)) (node (lf 65920747) (lf 12116655366180) (lf 65920747) (lf 65920747))) (node (node (lf 48049799) (lf 13770107686936) (lf 48049799) (lf 48049799)) (node (lf 8470687271) (lf 25008567336) (lf 8470687271) (lf 8470687271)) (node (lf 8389164252630158) (lf 15972892200996) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17345866297) (lf 15965226039334) (lf 17345866297) (lf 17345866297))) (node (node (lf 7394316839) (lf 51216448) (lf 7394316839) (lf 7394316839)) (node (lf 95803) (lf 17484844941356) (lf 95803) (lf 95803)) (node (lf 59093717) (lf 5991532002289672) (lf 59093717) (lf 59093717)) (node (lf 131713) (lf 8316592164207664) (lf 131713) (lf 131713))) (node (node (lf 87595) (lf 39872536) (lf 87595) (lf 87595)) (node (lf 25684700847) (lf 54041652) (lf 25684700847) (lf 25684700847)) (node (lf 124611) (lf 11701385712654) (lf 124611) (lf 124611)) (node (lf 207147) (lf 9023448223373416) (lf 207147) (lf 207147)))) (node (node (node (lf 54353551) (lf 200035) (lf 54353551) (lf 54353551)) (node (lf 20899323730984) (lf 8949358694788126) (lf 20899323730984) (lf 20899323730984)) (node (lf 5912387943877872648) (lf 55617612) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32139746991) (lf 7331015810904100) (lf 32139746991) (lf 32139746991))) (node (node (lf 14863981684872) (lf 17068644167710) (lf 14863981684872) (lf 14863981684872)) (node (lf 25683650215) (lf 12805191785516) (lf 25683650215) (lf 25683650215)) (node (lf 108227) (lf 14525355555882) (lf 108227) (lf 108227)) (node (lf 33484550841) (lf 6486179362923562) (lf 33484550841) (lf 33484550841))) (node (node (lf 15829951401606) (lf 55617603) (lf 15829951401606) (lf 15829951401606)) (node (lf 13081846043802) (lf 7260510969424942) (lf 13081846043802) (lf 13081846043802)) (node (lf 63051) (lf 9018624975064072) (lf 63051) (lf 63051)) (node (lf 17695061950656) (lf 16791473518642) (lf 17695061950656) (lf 17695061950656))) (node (node (lf 8199099941) (lf 7895063669542936) (lf 8199099941) (lf 8199099941)) (node (lf 98881) (lf 25817546806) (lf 98881) (lf 98881)) (node (lf 64346853) (lf 6485214337452052) (lf 64346853) (lf 64346853)) (lf 213303))))) (node (node (node (node (node (lf 9733) (lf 205113) (lf 9733) (lf 9733)) (node (lf 14645748269) (lf 17062862821400) (lf 14645748269) (lf 14645748269)) (node (lf 17071673) (lf 47749174) (lf 17071673) (lf 17071673)) (node (lf 60132005) (lf 9018489146722324) (lf 60132005) (lf 60132005))) (node (node (lf 14179607584390) (lf 201065) (lf 14179607584390) (lf 14179607584390)) (node (lf 50684585) (lf 8738527338591262) (lf 50684585) (lf 50684585)) (node (lf 31327621829) (lf 66649164) (lf 31327621829) (lf 31327621829)) (node (lf 17486886587598) (lf 13078728570916) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 79387) (lf 13424769657896) (lf 79387) (lf 79387)) (node (lf 33201942183) (lf 24441808940) (lf 33201942183) (lf 33201942183)) (node (lf 6128983214411523140) (lf 15971283161130) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 9024343486091480) (lf 6908804147998762) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 5513169417) (lf 17072546181216) (lf 5513169417) (lf 5513169417)) (node (lf 8740173365) (lf 6768204634420270) (lf 8740173365) (lf 8740173365)) (node (lf 114331) (lf 7330049980126216) (lf 114331) (lf 114331)) (node (lf 205711) (lf 13081412925496) (lf 205711) (lf 205711)))) (node (node (node (lf 3936775) (lf 222127) (lf 3936775) (lf 3936775)) (node (lf 8468059663) (lf 6766965536346142) (lf 8468059663) (lf 8468059663)) (node (lf 25953923248) (lf 8950049647657018) (lf 25953923248) (lf 25953923248)) (node (lf 12674634408839240) (lf 7331013663420436) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 47000211) (lf 203659) (lf 47000211) (lf 47000211)) (node (lf 8202250803) (lf 8741138678726686) (lf 8202250803) (lf 8202250803)) (node (lf 61710027) (lf 34156379256) (lf 61710027) (lf 61710027)) (node (lf 16271059509) (lf 8599302482993188) (lf 16271059509) (lf 16271059509))) (node (node (lf 15281266963598) (lf 15419380908078) (lf 15281266963598) (lf 15281266963598)) (node (lf 16255315481) (lf 13219120837676) (lf 16255315481) (lf 16255315481)) (node (lf 6165082517612825622) (lf 15349991373874) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975419) (lf 7331841249937450) (lf 66975419) (lf 66975419))) (node (node (lf 14105727497) (lf 6415121007530008) (lf 14105727497) (lf 14105727497)) (node (lf 17062723127) (lf 8951010109725742) (lf 17062723127) (lf 17062723127)) (node (lf 114383) (lf 13487288907784) (lf 114383) (lf 114383)) (node (lf 205077) (lf 15969252575292) (lf 205077) (lf 205077)))) (node (node (node (lf 9291426234108932) (lf 213327) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 32128197295) (lf 17063668111390) (lf 32128197295) (lf 32128197295)) (node (lf 28506688194) (lf 33334816826) (lf 28506688194) (lf 28506688194)) (node (lf 17073763356840) (lf 6485628801799204) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 8139287) (lf 219519) (lf 8139287) (lf 8139287)) (node (lf 8201194005) (lf 14178781259816) (lf 8201194005) (lf 8201194005)) (node (lf 6020685853485732878) (lf 14522669618212) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65400551) (lf 8597103728156710) (lf 65400551) (lf 65400551))) (node (node (lf 5262036981152760836) (lf 51211318) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 33468804761) (lf 30089975852) (lf 33468804761) (lf 33468804761)) (node (lf 111193) (lf 32807643196) (lf 111193) (lf 111193)) (node (lf 6886012574026480702) (lf 8316179847344176) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 31321313957) (lf 6556270813797400) (lf 31321313957) (lf 31321313957)) (node (lf 5733016363415919646) (lf 48788532) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 58987) (lf 8319473013542920) (lf 58987) (lf 58987)) (node (lf 208165) (lf 17624163474492) (lf 208165) (lf 208165)))) (node (node (node (lf 73231) (lf 212315) (lf 73231) (lf 73231)) (node (lf 8386960926002318) (lf 14589757515806) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 10890808901) (lf 15420031539272) (lf 10890808901) (lf 10890808901)) (node (lf 121453) (lf 8315628480913444) (lf 121453) (lf 121453))) (node (node (lf 6564361) (lf 17068642594840) (lf 6564361) (lf 6564361)) (node (lf 5588619561984085014) (lf 7895065817026600) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 13040393801) (lf 14522670142502) (lf 13040393801) (lf 13040393801)) (node (lf 6777925770117427256) (lf 8177090283216934) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 5299825684776764422) (lf 15420057501768) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5658706694147429402) (lf 12805191788590) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 65389273) (lf 6485212726839304) (lf 65389273) (lf 65389273)) (node (lf 26405626245216) (lf 8601228238968880) (lf 26405626245216) (lf 26405626245216))) (node (node (lf 5372024290913567754) (lf 24467500056) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34275686047) (lf 58769460) (lf 34275686047) (lf 34275686047)) (node (lf 27576901) (lf 8386544028643342) (lf 27576901) (lf 27576901)) (lf 203057)))) (node (node (node (node (lf 34323) (lf 217403) (lf 34323) (lf 34323)) (node (lf 8468586027) (lf 7895888303269912) (lf 8468586027) (lf 8468586027)) (node (lf 17070649) (lf 8951423500331062) (lf 17070649) (lf 17070649)) (node (lf 27577895) (lf 6485626654315540) (lf 27577895) (lf 27577895))) (node (node (lf 46472841) (lf 221547) (lf 46472841) (lf 46472841)) (node (lf 15450532403) (lf 7472302250819614) (lf 15450532403) (lf 15450532403)) (node (lf 31329723081) (lf 33340059726) (lf 31329723081) (lf 31329723081)) (node (lf 17486885526702) (lf 16239836559396) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 95899) (lf 51144748) (lf 95899) (lf 95899)) (node (lf 8668024526163094) (lf 19949612) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32940337813) (lf 17620550615082) (lf 32940337813) (lf 32940337813)) (node (lf 9024343482937528) (lf 8597654020845610) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 14105727527) (lf 10878089968664) (lf 14105727527) (lf 14105727527)) (node (lf 11122667829094444) (lf 25010140206) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 128715) (lf 7330462296989704) (lf 128715) (lf 128715)) (node (lf 220075) (lf 16379960391736) (lf 220075) (lf 220075)))) (node (node (node (lf 37556871) (lf 206149) (lf 37556871) (lf 37556871)) (node (lf 14910508559) (lf 8948396622106654) (lf 14910508559) (lf 14910508559)) (node (lf 17618139967664) (lf 15418152491066) (lf 17618139967664) (lf 17618139967664)) (node (lf 12674634408824872) (lf 16237689075732) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 76309) (lf 215971) (lf 76309) (lf 76309)) (node (lf 8201201189) (lf 8953894180286494) (lf 8201201189) (lf 8201201189)) (node (lf 11687544482993220) (lf 15349175054344) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65399539) (lf 9023164218658852) (lf 65399539) (lf 65399539))) (node (node (lf 25443865) (lf 26221245492) (lf 25443865) (lf 25443865)) (node (lf 16255314473) (lf 48788524) (lf 16255314473) (lf 16255314473)) (node (lf 126681) (lf 15349992946744) (lf 126681) (lf 126681)) (node (lf 67499757) (lf 8317828309491754) (lf 67499757) (lf 67499757))) (node (node (lf 22726658697) (lf 22588444696) (lf 22726658697) (lf 22726658697)) (node (lf 8471211567) (lf 30110433326) (lf 8471211567) (lf 8471211567)) (node (lf 33866321) (lf 16373517940744) (lf 33866321) (lf 33866321)) (node (lf 214297) (lf 15970863194172) (lf 214297) (lf 214297)))) (node (node (node (lf 9293627408781830) (lf 211285) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 32123999911) (lf 6556271619103774) (lf 32123999911) (lf 32123999911)) (node (lf 101959) (lf 8739493974675520) (lf 101959) (lf 101959)) (node (lf 28628523) (lf 7330053738222628) (lf 28628523) (lf 28628523))) (node (node (lf 41759383) (lf 13422886408216) (lf 41759383) (lf 41759383)) (node (lf 5550549658663143444) (lf 17477328726056) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 32132931275) (lf 15348377084964) (lf 32132931275) (lf 32132931275)) (node (lf 66973415) (lf 12666679619622) (lf 66973415) (lf 66973415))) (node (node (lf 5263726381305709572) (lf 51213370) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33468797593) (lf 15420836846636) (lf 33468797593) (lf 33468797593)) (node (lf 23374361) (lf 16385220598864) (lf 23374361) (lf 23374361)) (node (lf 34560929471) (lf 13492657616944) (lf 34560929471) (lf 34560929471))) (node (node (lf 31319216777) (lf 12527360043032) (lf 31319216777) (lf 31319216777)) (node (lf 34276212411) (lf 17068231524404) (lf 34276212411) (lf 34276212411)) (node (lf 124645) (lf 6203738553337870) (lf 124645) (lf 124645)) (node (lf 204071) (lf 8317831799152708) (lf 204071) (lf 204071)))) (node (node (node (lf 9505146765057546) (lf 207763) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 8737021485) (lf 17475986548766) (lf 8737021485) (lf 8737021485)) (node (lf 14114132549) (lf 28506630216) (lf 14114132549) (lf 14114132549)) (node (lf 122479) (lf 6486178557617188) (lf 122479) (lf 122479))) (node (node (lf 5047131659050690568) (lf 13424767036446) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24878343831) (lf 27692932136) (lf 24878343831) (lf 24878343831)) (node (lf 54894281) (lf 14523476500522) (lf 54894281) (lf 54894281)) (node (lf 33485089513) (lf 6697148158074922) (lf 33485089513) (lf 33485089513))) (node (node (lf 24606232199) (lf 30115938380) (lf 24606232199) (lf 24606232199)) (node (lf 5660817893911712794) (lf 14591904999470) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65385113) (lf 8174062599686152) (lf 65385113) (lf 65385113)) (node (lf 34560930529) (lf 8597655094587442) (lf 34560930529) (lf 34560930529))) (node (node (lf 31455796395) (lf 7894101596861464) (lf 31455796395) (lf 31455796395)) (node (lf 34275679903) (lf 66649140) (lf 34275679903) (lf 34275679903)) (node (lf 30722629) (lf 16236883769358) (lf 30722629) (lf 30722629)) (lf 205107)))) (node (node (node (node (lf 99987) (lf 197951) (lf 99987) (lf 99987)) (node (lf 6589009423) (lf 30104666136) (lf 6589009423) (lf 6589009423)) (node (lf 17068593) (lf 33333768246) (lf 17068593) (lf 17068593)) (node (lf 64869095) (lf 12114507882516) (lf 64869095) (lf 64869095))) (node (node (lf 107145) (lf 207213) (lf 107145) (lf 107145)) (node (lf 5516420955041973266) (lf 26885001246) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8177095005538440) (lf 8741145926484052) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64875251) (lf 8175853064191012) (lf 64875251) (lf 64875251))) (node (node (lf 78996) (lf 51157036) (lf 78996) (lf 78996)) (node (lf 7664855593) (lf 33317480492) (lf 7664855593) (lf 7664855593)) (node (lf 16796599297172) (lf 29976721456) (lf 16796599297172) (lf 16796599297172)) (node (lf 33355323) (lf 14316489177130) (lf 33355323) (lf 33355323))) (node (node (lf 7663276581) (lf 10878098357272) (lf 7663276581) (lf 7663276581)) (node (lf 21723960600620) (lf 8738941802938414) (lf 21723960600620) (lf 21723960600620)) (node (lf 25475669) (lf 12250336224264) (lf 25475669) (lf 25475669)) (node (lf 201993) (lf 8319479455993912) (lf 201993) (lf 201993)))) (node (node (node (lf 43851399) (lf 213321) (lf 43851399) (lf 43851399)) (node (lf 23802500775) (lf 12803044300830) (lf 23802500775) (lf 23802500775)) (node (lf 101059) (lf 8739905486232634) (lf 101059) (lf 101059)) (node (lf 31333388969) (lf 6203878945082404) (lf 31333388969) (lf 31333388969))) (node (node (lf 9714463336047620) (lf 199555) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15717393957) (lf 44062760) (lf 15717393957) (lf 15717393957)) (node (lf 11688645606021700) (lf 14522663851022) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 64342741) (lf 9023988852385828) (lf 64342741) (lf 64342741))) (node (node (lf 38679886872) (lf 27700010036) (lf 38679886872) (lf 38679886872)) (node (lf 16257413657) (lf 26863505452) (lf 16257413657) (lf 16257413657)) (node (lf 108183) (lf 28374507580) (lf 108183) (lf 108183)) (node (lf 67237108) (lf 8601227433662506) (lf 67237108) (lf 67237108))) (node (node (lf 31319216807) (lf 12802238994456) (lf 31319216807) (lf 31319216807)) (node (lf 17062196783) (lf 8953896327770158) (lf 17062196783) (lf 17062196783)) (node (lf 34418834648) (lf 7331836686534664) (lf 34418834648) (lf 34418834648)) (node (lf 218399) (lf 17620136927292) (lf 218399) (lf 218399)))) (node (node (node (lf 52761223) (lf 218453) (lf 52761223) (lf 52761223)) (node (lf 25681546895) (lf 23395327006) (lf 25681546895) (lf 25681546895)) (node (lf 5876288089845695494) (lf 8739906291539008) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 65919723) (lf 9018903611069476) (lf 65919723) (lf 65919723))) (node (node (lf 48049811) (lf 13424765463576) (lf 48049811) (lf 48049811)) (node (lf 93751) (lf 8738253802859560) (lf 93751) (lf 93751)) (node (lf 8389164252632262) (lf 15349987703844) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17345867381) (lf 13078997006374) (lf 17345867381) (lf 17345867381))) (node (node (lf 59855013) (lf 15419385626688) (lf 59855013) (lf 59855013)) (node (lf 17067308306584) (lf 55617580) (lf 17067308306584) (lf 17067308306584)) (node (lf 31765065) (lf 5780013451320328) (lf 31765065) (lf 31765065)) (node (lf 9024756338244798) (lf 16378886649904) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 8174891678910600) (lf 20421044248) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25954180767) (lf 17481623703604) (lf 25954180767) (lf 25954180767)) (node (lf 118467) (lf 8314800894396430) (lf 118467) (lf 118467)) (node (lf 199979) (lf 8319482677219408) (lf 199979) (lf 199979)))) (node (node (node (lf 54337159) (lf 218465) (lf 54337159) (lf 54337159)) (node (lf 10700453750265896) (lf 7893827524258846) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 14116229641) (lf 34143796296) (lf 14116229641) (lf 14116229641)) (node (lf 12885122300288046) (lf 8597240898675748) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 29173822101) (lf 26213914654) (lf 29173822101) (lf 29173822101)) (node (lf 33201943223) (lf 34135407656) (lf 33201943223) (lf 33201943223)) (node (lf 43603) (lf 15349183967274) (lf 43603) (lf 43603)) (node (lf 34559355625) (lf 8385998030921770) (lf 34559355625) (lf 34559355625))) (node (node (lf 12530342776454) (lf 17070110579779) (lf 12530342776454) (lf 12530342776454)) (node (lf 33738815147) (lf 6556823522405422) (lf 33738815147) (lf 33738815147)) (node (lf 47691) (lf 11425702497288) (lf 47691) (lf 47691)) (node (lf 67498689) (lf 15966836652082) (lf 67498689) (lf 67498689))) (node (node (lf 6588487205) (lf 25809682456) (lf 6588487205) (lf 6588487205)) (node (lf 8950050334530718) (lf 7894105623393334) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 64344805) (lf 5992633124538388) (lf 64344805) (lf 64344805)) (lf 219445)))) (node (node (node (node (lf 9710085) (lf 211265) (lf 9710085) (lf 9710085)) (node (lf 14911036943) (lf 8953893374980120) (lf 14911036943) (lf 14911036943)) (node (lf 25954185905) (lf 7472306008916026) (lf 25954185905) (lf 25954185905)) (node (lf 64868007) (lf 7330601346556948) (lf 64868007) (lf 64868007))) (node (node (lf 75283) (lf 209263) (lf 75283) (lf 75283)) (node (lf 32529542323) (lf 28495620126) (lf 32529542323) (lf 32529542323)) (node (lf 104011) (lf 8953901428043860) (lf 104011) (lf 104011)) (node (lf 125557) (lf 8176265381054500) (lf 125557) (lf 125557))) (node (node (lf 5155429569463331854) (lf 34142485548) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8739122713) (lf 14180660309036) (lf 8739122713) (lf 8739122713)) (node (lf 45591) (lf 16247773255728) (lf 45591) (lf 45591)) (node (lf 128747) (lf 16790399776810) (lf 128747) (lf 128747))) (node (node (lf 14107824677) (lf 8736602387921944) (lf 14107824677) (lf 14107824677)) (node (lf 8740697631) (lf 15416541878318) (lf 8740697631) (lf 8740697631)) (node (lf 48719) (lf 7331012052807688) (lf 48719) (lf 48719)) (node (lf 203023) (lf 16243326221372) (lf 203023) (lf 203023)))) (node (node (node (lf 70153) (lf 212301) (lf 70153) (lf 70153)) (node (lf 25682075303) (lf 14177439078430) (lf 25682075303) (lf 25682075303)) (node (lf 11428729413) (lf 8951424037201978) (lf 11428729413) (lf 11428729413)) (node (lf 17073763371208) (lf 8174203796737060) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 55913107) (lf 211867) (lf 55913107) (lf 55913107)) (node (lf 15719494197) (lf 23397948456) (lf 15719494197) (lf 15719494197)) (node (lf 14919441935) (lf 16385203297294) (lf 14919441935) (lf 14919441935)) (node (lf 31780407) (lf 6274935152992294) (lf 31780407) (lf 31780407))) (node (node (lf 26147) (lf 34142485556) (lf 26147) (lf 26147)) (node (lf 25952611993) (lf 17069305270316) (lf 25952611993) (lf 25952611993)) (node (lf 126663) (lf 31730751548) (lf 126663) (lf 126663)) (node (lf 130687) (lf 8315767530480688) (lf 130687) (lf 130687))) (node (node (lf 24876765861) (lf 39868440) (lf 24876765861) (lf 24876765861)) (node (lf 17062194719) (lf 47737908) (lf 17062194719) (lf 17062194719)) (node (lf 54885) (lf 8317823746088968) (lf 54885) (lf 54885)) (node (lf 199973) (lf 17623358165052) (lf 199973) (lf 199973)))) (node (node (node (lf 52777609) (lf 214359) (lf 52777609) (lf 52777609)) (node (lf 6697148857535630) (lf 13215362738206) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 60661447) (lf 8741143242129472) (lf 60661447) (lf 60661447)) (node (lf 62772939) (lf 6697147352768548) (lf 62772939) (lf 62772939))) (node (node (lf 6414433838244998) (lf 26212341784) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470160935) (lf 8949634914874408) (lf 8470160935) (lf 8470160935)) (node (lf 8389164117101710) (lf 16246159497252) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16271069753) (lf 16240104994854) (lf 16271069753) (lf 16271069753))) (node (node (lf 5298136284355380230) (lf 17068653080640) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471737907) (lf 65073196) (lf 8471737907) (lf 8471737907)) (node (lf 56994505) (lf 7328538151626760) (lf 56994505) (lf 56994505)) (node (lf 17347441249) (lf 7331842055243824) (lf 17347441249) (lf 17347441249))) (node (node (lf 7931189803) (lf 17062862809112) (lf 7931189803) (lf 7931189803)) (node (lf 25684700831) (lf 15421642156084) (lf 25684700831) (lf 25684700831)) (node (lf 16661580728514) (lf 8315213211259918) (lf 16661580728514) (lf 16661580728514)) (lf 208171))) (node (node (node (lf 23529856647) (lf 202083) (lf 23529856647) (lf 23529856647)) (node (lf 20899323729960) (lf 6768202486936606) (lf 20899323729960) (lf 20899323729960)) (node (lf 5912387943877871624) (lf 58769484) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 34288291535) (lf 8175440747327524) (lf 34288291535) (lf 34288291535))) (node (node (lf 14868143221908) (lf 17480961031198) (lf 14868143221908) (lf 14868143221908)) (node (lf 25683650199) (lf 23373831212) (lf 25683650199) (lf 25683650199)) (node (lf 124627) (lf 15349989276714) (lf 124627) (lf 124627)) (node (lf 34559349465) (lf 12254899627050) (lf 34559349465) (lf 34559349465))) (node (node (lf 15829952974470) (lf 55674452) (lf 15829952974470) (lf 15829952974470)) (node (lf 17205419664554) (lf 7893829671742510) (lf 17205419664554) (lf 17205419664554)) (node (lf 38427) (lf 6204150064894984) (lf 38427) (lf 38427)) (node (lf 197891) (lf 17616110385202) (lf 197891) (lf 197891))) (node (node (lf 14641550885) (lf 26883428376) (lf 14641550885) (lf 14641550885)) (node (lf 8740698681) (lf 8738942876680246) (lf 8740698681) (lf 8740698681)) (node (lf 62245573) (lf 11289874155540) (lf 62245573) (lf 62245573)) (lf 214327))))) (node (node (node (node (node (lf 34309) (lf 210235) (lf 34309) (lf 34309)) (node (lf 14645746213) (lf 7895475986406424) (lf 14645746213) (lf 14645746213)) (node (lf 17331158585) (lf 27696602166) (lf 17331158585) (lf 17331158585)) (node (lf 8601235784829092) (lf 6203876797598740) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 73353) (lf 202089) (lf 73353) (lf 73353)) (node (lf 25816292520) (lf 8949633572697118) (lf 25816292520) (lf 25816292520)) (node (lf 28104297097) (lf 7895895551027278) (lf 28104297097) (lf 28104297097)) (node (lf 17486886587566) (lf 13491047004196) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 15482395) (lf 13425306530856) (lf 15482395) (lf 15482395)) (node (lf 6697699689188502) (lf 24979728428) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6128138514200037396) (lf 16246161070122) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 9024343486091448) (lf 8175441552633898) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 14103629349) (lf 17484863044704) (lf 14103629349) (lf 14103629349)) (node (lf 8740173357) (lf 12805196510254) (lf 8740173357) (lf 8740173357)) (node (lf 108235) (lf 8174474916549640) (lf 108235) (lf 108235)) (node (lf 206083) (lf 14318368225336) (lf 206083) (lf 206083)))) (node (node (node (lf 10228231) (lf 198981) (lf 10228231) (lf 10228231)) (node (lf 14914706987) (lf 7259546749259806) (lf 14914706987) (lf 14914706987)) (node (lf 17618139967664) (lf 7895068232945722) (lf 17618139967664) (lf 17618139967664)) (node (lf 12674634408839208) (lf 8597651068055572) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 47001235) (lf 211321) (lf 47001235) (lf 47001235)) (node (lf 7664330277) (lf 8952244912832542) (lf 7664330277) (lf 7664330277)) (node (lf 31461054146) (lf 15346490689544) (lf 31461054146) (lf 31461054146)) (node (lf 15729994293) (lf 9021514951204900) (lf 15729994293) (lf 15729994293))) (node (node (lf 15281266961550) (lf 51207214) (lf 15281266961550) (lf 15281266961550)) (node (lf 8739121705) (lf 24984450092) (lf 8739121705) (lf 8739121705)) (node (lf 111315) (lf 16797529598002) (lf 111315) (lf 111315)) (node (lf 65922747) (lf 8176266186360874) (lf 65922747) (lf 65922747))) (node (node (lf 14107824649) (lf 6766964731039768) (lf 14107824649) (lf 14107824649)) (node (lf 8740691487) (lf 7895891256059950) (lf 8740691487) (lf 8740691487)) (node (lf 130783) (lf 14311925774344) (lf 130783) (lf 130783)) (node (lf 206101) (lf 16244131530812) (lf 206101) (lf 206101)))) (node (node (node (lf 9293625257364484) (lf 215375) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 32124526223) (lf 17475986544670) (lf 32124526223) (lf 32124526223)) (node (lf 30654171842) (lf 34140126266) (lf 30654171842) (lf 30654171842)) (node (lf 17073762832552) (lf 11704338502692) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 14430743) (lf 221567) (lf 14430743) (lf 14430743)) (node (lf 15719492133) (lf 15415736559656) (lf 15719492133) (lf 15719492133)) (node (lf 6020685853485730830) (lf 15347303339044) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65400503) (lf 9019316196368422) (lf 65400503) (lf 65400503))) (node (node (lf 5263726381306497570) (lf 17480967322678) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25952604825) (lf 38956) (lf 25952604825) (lf 25952604825)) (node (lf 25473621) (lf 34415116348) (lf 25473621) (lf 25473621)) (node (lf 6886012573489609790) (lf 8386548592046128) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 31317117577) (lf 11977609993240) (lf 31317117577) (lf 31317117577)) (node (lf 25954186935) (lf 14594320924724) (lf 25954186935) (lf 25954186935)) (node (lf 6381115388755739682) (lf 9023160460562440) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 197927) (lf 17624968783932) (lf 197927) (lf 197927)))) (node (node (node (lf 10615537167) (lf 215387) (lf 10615537167) (lf 10615537167)) (node (lf 8386960790473870) (lf 15414394382366) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14112034373) (lf 52467784) (lf 14112034373) (lf 14112034373)) (node (lf 25028547102764) (lf 8385997225615396) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 14955029) (lf 17480959458328) (lf 14955029) (lf 14955029)) (node (lf 5588619561848556566) (lf 26887622696) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 13040392777) (lf 15348109172774) (lf 13040392777) (lf 13040392777)) (node (lf 6777679273082794040) (lf 6274935689863210) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 24607806119) (lf 52528712) (lf 24607806119) (lf 24607806119)) (node (lf 5660817894048293930) (lf 13217510221870) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 59093657) (lf 11288263542792) (lf 59093657) (lf 59093657)) (node (lf 67501817) (lf 9023440707180592) (lf 67501817) (lf 67501817))) (node (node (lf 5372024291182003210) (lf 8738251655375896) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25683648159) (lf 17072526508084) (lf 25683648159) (lf 25683648159)) (node (lf 27576869) (lf 13488094214158) (lf 27576869) (lf 27576869)) (lf 207153)))) (node (node (node (node (lf 4650039322884967428) (lf 220475) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6589011471) (lf 28494047256) (lf 6589011471) (lf 6589011471)) (node (lf 17331157561) (lf 30112530486) (lf 17331157561) (lf 17331157561)) (node (lf 29150759) (lf 11702191019028) (lf 29150759) (lf 29150759))) (node (node (lf 54861449) (lf 199021) (lf 54861449) (lf 54861449)) (node (lf 5514450355327091730) (lf 25811255326) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31329718921) (lf 34145369166) (lf 31329718921) (lf 31329718921)) (node (lf 8953285932850350) (lf 16377276037156) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41760403) (lf 26220194860) (lf 41760403) (lf 41760403)) (node (lf 8668436978551958) (lf 27669325868) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32939281045) (lf 12255710962736) (lf 32939281045) (lf 32939281045)) (node (lf 9024343214502072) (lf 9019866489057322) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 7661178377) (lf 6414433812757528) (lf 7661178377) (lf 7661178377)) (node (lf 11122667829094444) (lf 8738529486074926) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 104091) (lf 8174887233413128) (lf 104091) (lf 104091)) (node (lf 222127) (lf 16792278825016) (lf 222127) (lf 222127)))) (node (node (node (lf 43848327) (lf 209221) (lf 43848327) (lf 43848327)) (node (lf 14914706959) (lf 11978407434270) (lf 14914706959) (lf 14914706959)) (node (lf 34410426544) (lf 48797754) (lf 34410426544) (lf 34410426544)) (node (lf 12674634408300584) (lf 16787446986772) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 11415071251) (lf 217465) (lf 11415071251) (lf 11415071251)) (node (lf 8201201173) (lf 22562232360) (lf 8201201173) (lf 8201201173)) (node (lf 11688643994620996) (lf 14527762571272) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 64349909) (lf 8390120394250276) (lf 64349909) (lf 64349909))) (node (node (lf 25461279) (lf 26222821428) (lf 25461279) (lf 25461279)) (node (lf 16255314457) (lf 17067426214956) (lf 16255314457) (lf 16255314457)) (node (lf 111255) (lf 15972897443896) (lf 111255) (lf 111255)) (node (lf 65923821) (lf 8319477576945706) (lf 65923821) (lf 65923821))) (node (node (lf 31317118629) (lf 8737289582694424) (lf 31317118629) (lf 31317118629)) (node (lf 8471211551) (lf 8952247060316206) (lf 8471211551) (lf 8471211551)) (node (lf 6345578553394901072) (lf 17610473240584) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 218393) (lf 16245742149692) (lf 218393) (lf 218393)))) (node (node (node (lf 9293627408781828) (lf 212309) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25681548943) (lf 6767377853209630) (lf 25681548943) (lf 25681548943)) (node (lf 20746823) (lf 50370624) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 8174478674646052) (lf 29152811) (lf 29152811))) (node (node (lf 40185479) (lf 26212325400) (lf 40185479) (lf 40185479)) (node (lf 5552520258781471764) (lf 6767928951204904) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 28105873039) (lf 15349182394404) (lf 28105873039) (lf 28105873039)) (node (lf 66973367) (lf 8175441015762982) (lf 66973367) (lf 66973367))) (node (node (lf 86181) (lf 13770118172736) (lf 86181) (lf 86181)) (node (lf 13219017609368) (lf 54041644) (lf 13219017609368) (lf 13219017609368)) (node (lf 25473609) (lf 17622171189328) (lf 25473609) (lf 25473609)) (node (lf 34560925375) (lf 14317294483504) (lf 34560925375) (lf 34560925375))) (node (node (lf 31321313929) (lf 12802238998552) (lf 31321313929) (lf 31321313929)) (node (lf 25954184879) (lf 26863505460) (lf 25954184879) (lf 25954184879)) (node (lf 117443) (lf 11289068849166) (lf 117443) (lf 117443)) (node (lf 207143) (lf 8319481066606660) (lf 207143) (lf 207143)))) (node (node (node (lf 9505146765057542) (lf 211297) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 8737021481) (lf 6556821374921758) (lf 8737021481) (lf 8737021481)) (node (lf 10890807817) (lf 30117249096) (lf 10890807817) (lf 10890807817)) (node (lf 17074804303) (lf 12254094320676) (lf 17074804303) (lf 17074804303))) (node (node (lf 24870465173) (lf 13425303909406) (lf 24870465173) (lf 24870465173)) (node (lf 33200369331) (lf 28498241576) (lf 33200369331) (lf 33200369331)) (node (lf 59089615) (lf 15348110221354) (lf 59089615) (lf 59089615)) (node (lf 33485089465) (lf 7330466860392490) (lf 33485089465) (lf 33485089465))) (node (node (lf 31048683143) (lf 99916) (lf 31048683143) (lf 31048683143)) (node (lf 25684698795) (lf 45639726) (lf 25684698795) (lf 25684698795)) (node (lf 8741146621743256) (lf 8314800089090056) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 34560930497) (lf 13080607619122) (lf 34560930497) (lf 34560930497))) (node (node (lf 61430955) (lf 25004373016) (lf 61430955) (lf 61430955)) (node (lf 6768549873409182) (lf 17488066179124) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 30722597) (lf 16374323247118) (lf 30722597) (lf 30722597)) (lf 211253)))) (node (node (node (node (lf 50930822) (lf 201023) (lf 50930822) (lf 50930822)) (node (lf 14911036967) (lf 8741137873420312) (lf 14911036967) (lf 14911036967)) (node (lf 33849913) (lf 34139077686) (lf 33849913) (lf 33849913)) (node (lf 61198023) (lf 6486176410133524) (lf 61198023) (lf 61198023))) (node (node (lf 107185) (lf 209261) (lf 107185) (lf 107185)) (node (lf 25146779283) (lf 41457694) (lf 25146779283) (lf 25146779283)) (node (lf 8177644761352328) (lf 8952252160589908) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64349875) (lf 8316590553594916) (lf 64349875) (lf 64349875))) (node (node (lf 81439) (lf 27700010028) (lf 81439) (lf 81439)) (node (lf 7664855577) (lf 34124359724) (lf 7664855577) (lf 7664855577)) (node (lf 48729) (lf 15971284734000) (lf 48729) (lf 48729)) (node (lf 32298555) (lf 15965762910250) (lf 32298555) (lf 32298555))) (node (node (lf 6587435529) (lf 7469964983286808) (lf 6587435529) (lf 6587435529)) (node (lf 97855) (lf 8950048037044270) (lf 97855) (lf 97855)) (node (lf 25475661) (lf 7330599735944200) (lf 25475661) (lf 25475661)) (node (lf 206089) (lf 9023166903013432) (lf 206089) (lf 206089)))) (node (node (node (lf 43855495) (lf 214345) (lf 43855495) (lf 43855495)) (node (lf 25682075307) (lf 13215362734110) (lf 25682075307) (lf 25682075307)) (node (lf 102083) (lf 7895892866672698) (lf 102083) (lf 102083)) (node (lf 33481411241) (lf 6485353923890212) (lf 33481411241) (lf 33481411241))) (node (node (lf 9716662359303172) (lf 201607) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 15717393941) (lf 11979751185448) (lf 15717393941) (lf 15717393941)) (node (lf 106063) (lf 15349176627214) (lf 106063) (lf 106063)) (node (lf 17075377129684) (lf 6204154091426854) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 18979) (lf 28505319476) (lf 18979) (lf 18979)) (node (lf 5622748059043647512) (lf 14183076237356) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 114375) (lf 29985120316) (lf 114375) (lf 114375)) (node (lf 67237100) (lf 9023439901874218) (lf 67237100) (lf 67237100))) (node (node (lf 24874667657) (lf 20421040152) (lf 24874667657) (lf 24874667657)) (node (lf 17062196767) (lf 12806265531444) (lf 17062196767) (lf 17062196767)) (node (lf 34418834640) (lf 8176261622958088) (lf 34418834640) (lf 34418834640)) (node (lf 220447) (lf 16248963387452) (lf 220447) (lf 220447)))) (node (node (node (lf 27017941639) (lf 221525) (lf 27017941639) (lf 27017941639)) (node (lf 32128196263) (lf 8948808938970142) (lf 32128196263) (lf 32128196263)) (node (lf 54366919) (lf 28504533056) (lf 54366919) (lf 54366919)) (node (lf 62248651) (lf 6274934884556836) (lf 62248651) (lf 62248651))) (node (node (lf 41758343) (lf 13425302336536) (lf 41758343) (lf 41758343)) (node (lf 8470687283) (lf 7049678807921704) (lf 8470687283) (lf 8470687283)) (node (lf 7825252091006094) (lf 14527769911332) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16271600233) (lf 13491315439654) (lf 16271600233) (lf 16271600233))) (node (node (lf 116901) (lf 50364451) (lf 116901) (lf 116901)) (node (lf 8738943295639704) (lf 58769452) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 23368217) (lf 9776435043336) (lf 23368217) (lf 23368217)) (node (lf 9024755801373886) (lf 16791205083184) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 8175442375036040) (lf 14588952209432) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34276212399) (lf 38964) (lf 34276212399) (lf 34276212399)) (node (lf 124651) (lf 9018488341415950) (lf 124651) (lf 124651)) (node (lf 203051) (lf 9023170124238928) (lf 203051) (lf 203051)))) (node (node (node (lf 45956751) (lf 220075) (lf 45956751) (lf 45956751)) (node (lf 20897309677608) (lf 24469072926) (lf 20897309677608) (lf 20897309677608)) (node (lf 5912387943877872708) (lf 8953899817431112) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 34288293583) (lf 9019453366887460) (lf 34288293583) (lf 34288293583))) (node (node (lf 29173822089) (lf 15419376713758) (lf 29173822089) (lf 29173822089)) (node (lf 24878337687) (lf 8953895522463784) (lf 24878337687) (lf 24878337687)) (node (lf 42515) (lf 28364535850) (lf 42515) (lf 42515)) (node (lf 34559355577) (lf 8597104265027626) (lf 34559355577) (lf 34559355577))) (node (node (lf 15829952975015) (lf 15421668114516) (lf 15829952975015) (lf 15829952975015)) (node (lf 25145726619) (lf 6767929756511278) (lf 25145726619) (lf 25145726619)) (node (lf 63069) (lf 7329775102217224) (lf 63069) (lf 63069)) (node (lf 67486401) (lf 16241715607602) (lf 67486401) (lf 67486401))) (node (node (lf 8200149547) (lf 8738938850148376) (lf 8200149547) (lf 8200149547)) (node (lf 8950050333482142) (lf 25012237366) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 61196997) (lf 6203739358644244) (lf 61196997) (lf 61196997)) (lf 220469)))) (node (node (node (node (lf 18098693) (lf 213313) (lf 18098693) (lf 18098693)) (node (lf 8468059687) (lf 6133646834028574) (lf 8468059687) (lf 8468059687)) (node (lf 34544647865) (lf 7894518477127738) (lf 34544647865) (lf 34544647865)) (node (lf 60657319) (lf 8597238751192084) (lf 60657319) (lf 60657319))) (node (node (lf 13380115) (lf 218023) (lf 13380115) (lf 13380115)) (node (lf 32528492178) (lf 8740314044999710) (lf 32528492178) (lf 32528492178)) (node (lf 20748875) (lf 33344778336) (lf 20748875) (lf 20748875)) (node (lf 16271074901) (lf 8317002870458404) (lf 16271074901) (lf 16271074901))) (node (node (lf 25677346447) (lf 26218096686) (lf 25677346447) (lf 25677346447)) (node (lf 16257413687) (lf 15417615608876) (lf 16257413687) (lf 16257413687)) (node (lf 60999) (lf 17622162800688) (lf 60999) (lf 60999)) (node (lf 128699) (lf 17615036643370) (lf 128699) (lf 128699))) (node (node (lf 14103628297) (lf 8947708622027800) (lf 14103628297) (lf 14103628297)) (node (lf 17062723131) (lf 45652014) (lf 17062723131) (lf 17062723131)) (node (lf 65119) (lf 8316174478635016) (lf 65119) (lf 65119)) (node (lf 206095) (lf 16380765699132) (lf 206095) (lf 206095)))) (node (node (node (lf 9804452359) (lf 215373) (lf 9804452359) (lf 9804452359)) (node (lf 23802498703) (lf 14589757511710) (lf 23802498703) (lf 23802498703)) (node (lf 5840188786643076100) (lf 30113579066) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17073763371176) (lf 9018628733160484) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 55915157) (lf 213375) (lf 55915157) (lf 55915157)) (node (lf 7664323093) (lf 8948810281147432) (lf 7664323093) (lf 7664323093)) (node (lf 14918913551) (lf 14522665423892) (lf 14918913551) (lf 14918913551)) (node (lf 33353271) (lf 6486041387098150) (lf 33353271) (lf 33353271))) (node (node (lf 84517) (lf 13426115510326) (lf 84517) (lf 84517)) (node (lf 33470902967) (lf 17481623703596) (lf 33470902967) (lf 33470902967)) (node (lf 102039) (lf 31703744060) (lf 102039) (lf 102039)) (node (lf 17347436095) (lf 12668021796912) (lf 17347436095) (lf 17347436095))) (node (node (lf 23800924809) (lf 17062862805016) (lf 23800924809) (lf 23800924809)) (node (lf 17062190623) (lf 17066889342004) (lf 17062190623) (lf 17062190623)) (node (lf 58981) (lf 8388192490790920) (lf 58981) (lf 58981)) (node (lf 202021) (lf 16386939738172) (lf 202021) (lf 202021)))) (node (node (node (lf 27022144137) (lf 218455) (lf 27022144137) (lf 27022144137)) (node (lf 8386960926004390) (lf 13765120649246) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 54365831) (lf 8952249476235328) (lf 54365831) (lf 54365831)) (node (lf 62772907) (lf 6908253586874404) (lf 62772907) (lf 62772907))) (node (node (lf 78361) (lf 14594741413912) (lf 78361) (lf 78361)) (node (lf 5586648824694721558) (lf 7261197358891048) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 107089) (lf 16247770109988) (lf 107089) (lf 107089)) (node (lf 17345860153) (lf 16377544472614) (lf 17345860153) (lf 17345860153))) (node (node (lf 5299825684777029154) (lf 17480969944128) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471737899) (lf 66649132) (lf 8471737899) (lf 8471737899)) (node (lf 65385173) (lf 5851894024521736) (lf 65385173) (lf 65385173)) (node (lf 17347441217) (lf 8317004481071152) (lf 17347441217) (lf 17347441217))) (node (node (lf 5370334616419582986) (lf 17475181242392) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34275686071) (lf 55617588) (lf 34275686071) (lf 34275686071)) (node (lf 117349) (lf 8385581955961870) (lf 117349) (lf 117349)) (lf 216367))) (node (node (node (lf 27824823943) (lf 207203) (lf 27824823943) (lf 27824823943)) (node (lf 25950510761) (lf 7471889933956126) (lf 25950510761) (lf 25950510761)) (node (lf 31325523653) (lf 17072526508108) (lf 31325523653) (lf 31325523653)) (node (lf 34288291503) (lf 8316178236731428) (lf 34288291503) (lf 34288291503))) (node (node (lf 7612489329617032) (lf 13423695911976) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24608853655) (lf 15416541862956) (lf 24608853655) (lf 24608853655)) (node (lf 108179) (lf 14526160865322) (lf 108179) (lf 108179)) (node (lf 34559349433) (lf 8315766725174314) (lf 34559349433) (lf 34559349433))) (node (node (lf 86569) (lf 58769443) (lf 86569) (lf 86569)) (node (lf 17205419664538) (lf 24473267246) (lf 17205419664538) (lf 17205419664538)) (node (lf 63003) (lf 6485625043702792) (lf 63003) (lf 63003)) (node (lf 199555) (lf 8316592432643122) (lf 199555) (lf 199555))) (node (node (lf 14645746219) (lf 8739488605966360) (lf 14645746219) (lf 14645746219)) (node (lf 8740698673) (lf 8950049110786102) (lf 8740698673) (lf 8740698673)) (node (lf 62245541) (lf 6696320571557908) (lf 62245541) (lf 62245541)) (lf 219447))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bb9b1a1469ad6269853614f8d2e6e0a15a1469ad62f786b609ba0e66c286de6d89b4e1ff858e854828d839cfa63e383c20ef8b8200482c1269cfa66c6851a6b5826e00a814a6ae803a269a15614e8b9a3488d2e6e08bde16582963e09136450851a6b585962f7a0e5855c51a6b5a156856c4026d361571ad851a6b59aba00e826e0f09b0a1b79b626d3a03e1ffa1520a249a71469ad60529aba00e8fa63e39aee6c6826e2de8b820af82c200480526ac89a61ad94426c286de6d89b4e80f84021ff8296854cf7e45295834098719510c26e0fa83bd269cc921469ad60529aba05381526c6996214e8b9a2e98d3234b9b8216589a60ea956e56083e26c28c9e6df84b66d8875e0919441847c3e66c249a71469ad61658c92657996284783e66c28c9e6df8d122698a863818c7a8078aba6da8a065b6611f1469ad609b8c920f89b0a32783ea6df83be12da11e6d8614f1469ad609b85aa1759aee0c082bd852c02214d6147176814e14f61432fb86a21ac85da17781ea84fe01e2a18c2e321613b2ae8a8584dcbea320613301c82f584bcc3e2a1612b1469ad66d3a03e156858e6cb9b82175a12734b9fbd387cd2e14e4e0f3838a5a38740170f180162e3510f3f2914a443612330d806a7f9611f1af9b4d846c2763e38fa60b080120f161172eb8539844e0f60eb610f6df84b66ac610b45e914d841ce3e1c161033279b7d83fc7a634360fb2eb8d0d3becefa00760f72fc82ad81acc2681a60ef10491460149b6283b82c13c0cd2e6e0451b3c0851a58960f309c84120af82c216e80526d8849e6ac60ef30784a26df5147104827216d82be0ae8c1e0149b7e1299ab13d8ccc22c94f1f82f84f53c4cf1e3d84d5735581723c49145839e0e635560eb12b9b61839ca0228188966da60e321a889581dc0722a1606b3a78d0d448ccce13a9022448562b01a82f1408d16e3f147233469b7d146c29e1c886b61469b3a4089b2e81c9b82161a0e1146e0726e0851a81d9b2d146c38a6dd8bc60d59aee30682fe81a872258a851a14582ae2ff8c0a6de9b6a218a0e66c2a03632682be2e38f9245b90f5839dfc61c886b60f860771c886b681da0e36ae814a0ab8b9a15060df6ae9b82836c14a82260d71b09b4d833d16a3e3606b09c9aee0a783566ce82ae301a069831cbfe0a847231c8829d829cc060aa47231c89b2e0ab8c066e085626d34f073c18f953c0d62a6c682ae2ff8f026de5023155a0a51c8d62a6c6a0766ae9fc60ab8b9a2ff9fbe6dea0ce3c0872210483de8314f031029b4d1c8c2fe13a8fc63c090221c89b4d834cc9a0f060cf81d9aba0ab8b9a7ef8c066e0962a6c69b4e15e87fe6ce85d26d860cb32a8cae2c960c76c29b1a80d841a17d9b61830cd3639c60bf3e3916a3f060bb21c8b2581de0760ab4eff3e98efe3f084ed82dcf9282cd16e3ea60af2e883dd816c43e8169b093c2cf0a3f660ab08686fd816c412115a059829e0726e060a30e0a095827c86a302888d826ce9e3bd4f4f32c83e13c4cf123d360972fc82a1821d16a3e9562b58a9b7a81bcbfe0ab60673e4916e3f4562b8219b3a0ab8bf23019b766e0a06e6c2a0666e08dba332a0966d383fe58a8eea39d60976d3881a0ff961181bdfc60a7a0866cea06e0f7846e13f9b622029795824c02222d81822b58931823caba28a50574529055822cd2e15060870de829d820cc0a0a946e71b98b2581fd14a3df607b33183e181dcc066e085926d3607330182ad81bc29e0ab837a3019b3a81adb82819c57a6d360630528541817cf0643e8b8d816db7e815ccbe0f7605314e8b9a0ab604f2ad8b65812c27601484420b04f6745e8f65811cbee31e604317486a580fdad66d3858a6ae534b199863e19a9349457c216086854141cc04e30682c13c6ccb20f94f17455915a4104c8f323952923dd15e4588f163c690723d788f629081d980ed15e44f907180ddaee6c684166c260332d18ac62788b6580bc0e28094c8f5158c465544c8b3238b92322602b0c683026b6602708482417fecb4a7fe602309c826e09d9c65807c91223f8a85394ccc20f74e4f1c18e523938bb924dcc1a0b1492b24d8a5624a601b21a8a1e3008895805cc0a0ab60133a68ef5803ccba32d8b2507fcad607f600b085802d801cad608060034388c5f45c909d316cc5e2dd8c597ffc93e2565ffb22b89b57fdce4a3aa5ff338f8e71346ccbe0f94d173468ba23455fef1a28ada08046fb3da90ee46242070f583de0868cc23318b2507cc20629781f11bdc6fa2c886f57facc9a3335fe712c82f97f8cbea31e5fdf2e88b923355fdb08882457f5c6261cc9fcf14585c562ec0be24b554b145870a16755232ac864a37253ef07d81fa02c86a12b8cae254898ba09693ed2b8dfce552825650b4a2f27a8a2e2b88a117f4c21209157fb7f59fd25fe862e5e65fd74fb93ce18993b97f4c65218e977d7f3c26209793397f2daba0739b397f1cb960ab5fc309d844e1af83c17efc14a14f5fbb09b8291) (ReplayFast.packedGroup 6 0x16382fe6dd9b8237c8be686761a71469ad60fd826e7f083be6df80c61239ab1859c71e1759aee1749b62816946e6d3815216a86b6005851a6b5826e32c8f4a0f7903204484764529ab26df8f96859546f51b9b79868cb820b2619f35b8c7e3228a1a30b892551bc71e05485d2176801651b9b4d866c21a38f870151bc51a6b5840e6d899620449fda6ac880208d946d3d2c1126ac88021c9c2361e0416b2fa81691c7c51a6b587266de871e3c0c40e6d3471f1c98f4a864851a6b5871e00e9aba8309fbd1c7cf4a1c78f026d3471f1469ad63d2a1926e08bde05486b609b829a3df914a409a19a6c286de6d39b62200871d866cf7645a8fa61c99b7a1469ad605486b6005826e0f2cc9a0f2a19703181126ac618f8218f751c9c152863821a1c9619334b853d863cf4a862cd3614f505b4369059861c4720f74f031469ad61638f0214f61838338f7584fcbae14f611f20e836211e850d807cb9a225cbae33547231469ad62f3826e1c8472765799622c9822a32b9fbe2e68cd51c8c29a0a4a12a10d46ef3df914a409872510dc30e6bb41730d882f505ac39637ca13d054e17e005851a6b5816a1fd9b4e10d9b760e5815217685de19f81726e0858e1bb417334ba08a45781711bbc51a6b5826e65799622f7872a409914a3df829a0108c8a8079b69054c51a6b5853a14d8d2234b813a054814a6e09aba80f8bde00e88963554437005816a2119b8685f851a10d853a14d8d2e0529b826aea03e36c86ed10dc51a6b58bce005816a6d3883a6d8a17e16a85d66bb8c1a0c387223dd916a10d47231469ad609b828e847829110dc51a6b5826e3e38fa60af9fe6104872105ae17e1469ad609b816a16a85d21759b626bb8436847a1826dd8bce306830e0a48f7645a8f8e0af841210f872311587226c2618305a85de176801665799620e5a1826e08d2e8228df22fa814a84fcd6e1ac8ac284f8a25860c4361469ad61639b4d847c51a6b5803a6ae814a8229b4e1639b8110dc16a1759aee1749b6217785da16aa17e005851a6b5826e65799623d285428228b9a2ed9b822f784360a6828e010830e6da9b76807888d10dcbae1469ad609b8f7645a8f8e10d9b76306830e0af841210fa11d10dcf8244d91421469ad62f78d222e98b9a0e58435339ce7e3394f4b0548173052822905ae17e005851a6b5826e14e85362e68bb634b813a0529b826ae8bde00e85960a68f7a3e0916e44d910a3d2817205a8a0228181be6da86a61a7889236982fe0e583622319b766bb8c1a315617f1469ad685a9b0a85ec3f66d3616b6d3851a6b5840e85a61770fd840e6c2a16b3d39b79859cc1e852c0520b25fe710f86be0f083be2e080120b24897657996232188966c24c870f8a07a3d848972819b6a1469ad609b8bde00e829a3df914a44988962fe9fea6de48972819b6a280802a22549a722d802d1bbcd221469ad609b8bde00e829a3e091364508d5110dcc7e3698d51005db1a1469ad600583026bb82fe17583326dd8c320bd806e01c8022657996214f8b9a34c8a8638186aa2b58c85005db1a26985d600586b610d84121bb9b0a852a1667f99b4d859c51a6b58ba630d8c326df9b762f3a169852c6b601aa14a6ac46ef6c689a60058436104a17910dc6b6175851a6b586ee85982ea0be837230d9b766df8bce85a9b0a1b79b4e6d8840210da17585ac51a6b5826e0fa842232783c23eb914a3df829200e9fbe6ae6167175802214f544303194411bbc6b617599622e982fa01b806a6aca14a6c286de1bba12a6d8825210c8236524614b1469ad609b841e0fa80c60ef8fae4528f7e85a401726985d6005a1662e9a14a0be6167175853983acba22eb82fa43cc022151401726985d643ca14a00550f326985d62e98539005db1a26985d685b851a6b5826e65882f60dc9b762f3a17e6c283ea14e85363488d2e054814e0529b826ae803a165828a3dd8f7a45a916e3e990f23f180166df84ae12c9b620949ab2031944213a873a1cc94b1005cc9e30580157f9c51a6b583ea175a1663dd916a3e9a0ea0319ab27f984aa6df9b627f0cc9e7f0617f6c689a6175a16e85ec51a6b584926d89b4e100a17785987fe85ccf7a40884e983ac51a6b5840209b83c65108c9e1afa0ea6df616f104a16e0be802201a85466ac8bae107a11d85bc4122e88c360f99b7e1089b09269db1a6bb89a6104a03610b84266df9b6232f86de0f949a76c689a645a8f7685adb4e859c51a6b5826e100a14e6e08d2e851a1666de8bd60a3829280f80427ef814a6da8c0228781827fb8d6d859cd2e851851a6b5826e65799622fda1620a2829280f8be22f39fbe6da9b76177886a287a01e22461632fd851a6b5804200e9b6a6ae886a2878895853c26e2f7858e0a349a76bb9b1a85389a5857db7a6dfa1573258ccd853d02a3e98f8e1469ad609b85aa85385d20ae8c122e08c1e6d880120149b7e6aca0e60f19b0a32f84a60f986b66d387fe1e18e7a34360e7146a15a6b549a7)) (q (ReplayFast.packedGroup 6 0x17fc41a10480066ce816a6c688060efa0de1469ad60ca83ea17f441b0019b3a05a9b1a20183be837851a6b5832a1c99b0a0fa841a17f47270ef83d517fe1721b745b74088f790efc0066ce851a6b5816a6c686b60ef9b622019b4e15c840285485fd054c5b630781511b8cc3286e46df0019b3a1469ad605a9b1a0ca900517fc0066ce851a6b5816a6c6832a15c9fe50efc6b61b780066ce851a6b59b4e15c816a6c69b0a0fa88160caa1527f9416b05aa17e0ef9b4d0f2c48a840851a6b5826e10484860f180c66ac43bf00186e205aa0de7f98f7e45290266ce881a1ca416b1b885fe0019b3a1469ad609b86b61b79b0a6d385720fd9fe63dd916a3e9816a0f29b7905ac5fe1b79b0a1469ad66d383f61ad80066ce85721b89fe63dd916a3e9826e05aa1960ef46e317f80066ce851a6b583060ce9aee8509b7505ac5fe1b886de6c281126ac845205a8ca66df416b10484521109b7e6bb8c363438cd63a7816917fc51a6b585fe1c984126d3840e0fd9b7a6c28cdf32c83dd1c9c72617f86b66d880066ce851a6b59b4e10383f66de9b0a32c83de11a80166bb8f9616d878345290323d245ff0019b3a1469ad658185fd1c6c41211aa1a66c245ff1c98cde1e087f61ad9b620019b3a1469ad6658821a6d3871a409914a3df90060c1833a6bb9b7617fa03e6ac825208d9461337c7821c990f60bf87f61ad8cde4018f7e45295826d34cdf0019b3a1468cde6b550f743d80066ce851a6b58cde55750f70019b3a1469ad665799620c1833a6bb9b7630c82f6008807201b853e2e68d323208c7e43ccad22a150077f99b4d337c57e16095fe6ae47831469ad66d880066ce880a58196111c9db620019b3a83787260bf9b4e1fea1767f98f7645a8f8e1e0964a1afa1666c2478383782fe85d9fe63df914a4098cde6c286be1e04cdf13f83d51c9d0066d880066ce851a6b5826e33783060ce965e6bb9b766c2a03e6ac844a0319b4e1fea1761af936a0ef86423ea916e40b8725180cd3218090f20bd4cdf6d88cde6c29b4e85d86be5584cdf0019b3a859a07a401a0de001851a6b58f9245b90f64d19fca052a0da1509b822eb8d2234d8d322f783da480851a6b5826e658846a11c84766bb9b7e26c8c1e5628eb22e38cde56650078379b626d3a17640195666c2a1b6597c0066ce851a8679ad5559e1760019b3a1fe851a6b5826e65799621af95620c1833a6bb9b7630ca03e6ac844a03183be3ea916e40b956616a8725559d56258c82f6191802201c806e59785462b68d322a150075599b4e85d80066ce9b621fe81be83782fe13f9fe63dd8f7a45a916e3e38fa6401866e86385aa16d9b0a6bb86be7f095f66df844a30d9ab286ec06a0be55676d3a1760019b3a6d887fa837964a1af9b0a55982fe86ddfe63dd916a3e3a18d559c0066ce87fa85d964a1af9b0a1469ad6559a19f0c1a19e6bb6177146a1766b561b32f9a1af30c836a31f619f11a83d5863c0066cea16700583d5837c0066ce851a6b5857e160a0dd850c5f630c836a11e82ed354cdb635447233278721846db7e6aca05b327845203183c580fc47e30c836a58a5fe71469ad609b9fe5451c052110826e80f82c22dd8b820a3a18e451603f09b8f8e3e4916a45b8f763ea828e2de91457f9c28e853828a2f59b828589b79581c5726d355ff8499b8151bc14a14d53633098d0d451c0c611083c51e0c0066ce881a1469ad615c87191c8c446307a1191c7cad231d8e151bbc0720bc415309b830611582bd005c51a6b5846a11b9aee6d8830645140071bb99621c785d205485da00580067f688466e1867a1fd9b4e1759aee6d885aa1ada05a1c89b0a4d8a1a63ea916e40b87821e1823639f9ab21239b7d4d8d362517825a2db95fd1c8c71e1759aee1749b6281686ee658815217680160019fda2119b8617786f23a9946e08d9ab211ca1865818cbe1c8546f517948e11d872339f9b7d1bbc01600188466d381521469ad610383f66de9b0a32c86f2335816b2fd8e69001db4e1c785d66bb85d26d8815214c85de17685aa005851a6b5826e0019aba80f803a51b9b0a05a86ee103a05a6de8cb20f7847611c9b7e6ac8c1e33580522f982ca6dd8f8e0c3916a3dd82951bbc51a80f9b4e1ad86ee1c8416b1469ad665799622f78bce05a47231469ad66ae803a80f826e65799621c8546f1469ad66ae803a80f9b4e09b995e65883f67f9916a3dd87230a687222f7816b6dd816a6e0400751b9b4e1469ad68599b6a86b9b0a0fd99626578016054946e8599b6a86b9b0a1c785d66bb85d26d8a05a6d385aa1ad851a6b5826e7f9916a3dd800686787222f79b766e0839685040071469ad609b80060ef8faa45b902e3d261af2fea1ab32c8cd5867db4e1469ad609b995e658829a0a4872216382fe6dd9b82850cdf2850616751b9b4e1c785d66bb85d26d8815214c85aa1469ad609b88762f880428599b0a0fda19e3dd916a7f9cf8e3e99fe5867db4e1469ad609b829a0a48722) (ReplayFast.packedGroup 6 0x6e0856a2f78d2600586b61b19b0a11c846a11d9ab26bb9b7e01485ba30782ca3e38f9245a916e3dd8fd2149800a85a8299005c0066cb800e6e08d261469ad62f7856a0ef9b62104826e65799620059b0a0549aee120847e00e9b7e6ac80c60f38fae4528f7e3f590fa148852a16a85ae002801a6ce829a2e383fa3048c166de81726dda1b201c806e3798e062a141530059b0a0019b2e0039b82349851a6b5856a0ef9b62104826e16e85223f691363e68fb20549ab21239b7e3278c1e0f24153031805286883cd005c0066cb800e6e08d261469ad615a83be6d8841209b847211a84766ac9aee6df85ba0148c1e148a0660b2400f1469ad6054800e2ef8bd66dea1aa054800e0ef9b6210480066cb851a6b59b0a1b180166ac847e6bb816a16e8fae452828505ac3be6d880066cb86c610481690a1cb7e2dd826e3e58fd60af828614840170ef9b620019b2e6c286c61279b7e1469ad6054800e2f39b762f59b7a104826e03280c613383ce86c8fae3ea8df237a914a45b9b3a6e18f9640b8e7e005449f054800e2dd83be6d884120019b2e1469ad609b8476120848e6c29aee6ac86c616e805203182ca82d83cd054c3be6d884120019b2e1469ad609b8b8200e9aee16e81526df84761239b0a6ac86c601482ca3e4916e3ea816b8699b4d054c0066cb83be6d8841a104851a6b5826e00e9aee2e080066cb83be6d885ba3279b0a11c9ab201482ca3e4916e3f48b8a05a852100ec46a120a1026c2400f0ef9b620019b2e0038c1205485ba16b9aee6ce84820d89b7e3059b762fa8039054cc120ef9b6210480066cb851a6b5826e1279b7e11d84821239b0a6bb9ab21b18c1a01480c66dd83ce2fa8fae4528f960ae82fe0c18151127cb8630483be6d884120019b2e1469ad609b8c1e3059aee6dd846a11f836a2fa9b0a6ac86c603183ce3eb914a3f5852215381536ce803b37c8c7d003c3be6d884120019b2e1469ad609b849e6de81526df800e44090363e88fba00e9b0a11c846a6ac9aee01485ba0b241530ef9b6210480066cb851a6b5826e11d84821239b0a6bb9ab200e85ba0148fae3c182c9003c49e6de83be6d884120019b2e1469ad6003916e3de8faa3f4803a6c28152106c6ba6d341531469ad63c080066cb83be6d8846a6bb85ba1469ad605a826e147800a0a6403b09b86c60fea0d1005c3be6d884120019b2e16b80162039b0a1b18785003c3be6d8841244c800e3399b85003cf920ef9b621469ad60039b762fa8dea00e9b3a054a1ae6bb403b37a8bea1279b7a0ef9b6210480066cb851a6b5826e0e58c7e30c9aee16e82ca00080526ac84726c283fa1069b4d003d10a1469ad609b871a6d386de003804200e8b8e6da9aba3488c022878d6d1c6c51a6b58da637b8c4e0ce9b391b7c3be6d880066cb851a6b5826e156841a0fd9b0a11c846a6ac9aee01485ba0c389368608295127e1620ef9b6210480066cb851a6b5826e6d386ba10683f66c2847211a9ab26bb805216e82ca1e08f95106c0066cb851a6b5855a0ef9b621ae841209b829a3dd916a3e38fa60f0871a6c29aee11c85ba8529ab10f2c2ca00483cd0efc51a6b583be6c2a17a0f243bf0ef851a6b5846e1249b1a0c09aed0f2c3be1469ad609b841a4528fae0f29b1a0c09aee12b84aa846441b0ef82fe10480066cb851a6b5826e3df8f9643e841a1b7847a121848a6bb9ab26df83060c380523278c1e6ce9b760b2883a16a849e1c89b81127c26e15a8d2612782991c8cdf21a846df1068fd63df83be1469ad609b9b1a0ca83026ce9aee12b84aa6df9ab28168fba40d912e85780066cb851a6b5826e1c89b8215a8d260a6800a1b747231469ad609ba16284a8299106cfd60ef80066cb851a6b5826e2df82861069aba04f86df8358529106c51a6b58bde6e08be28069b690efc0066cb851a6b5826e1069aee11e849212b84aa6c69b0a6df9ab20faa05a3eb914a3df83bd106c41a6d345ff09b8f7e3e5829200082b9106c41a6c280066cb851a6b5855a0fd841a6c2851a6b590064518f766ac916a12d87226df449f0038b8d106c0066cb851a6b5846e1289b1a6df8c1e83c8f8e45a8f7685680066cb851a6b583bf401816b1569b4d001c51a6b5826e0019b3a05a9b1a0ca83be83785fe1b78f7645a8f8e1ca9aee1c9841a6d888066c2849e83b9ab1201c41a6d887261ca9aee0efa0de17f86de3dd916a0019b3a1469ad605a9b1a0ca8722451a10d1c9c0066ce851a6b5816a6c6832a1ca83a21c9a0360efa0de55b472b0efa0de17f86de3e091364508f7645a8fa605a9b1a0019b3a1469ad609b841a6d885f685b880683a872a0f99ab26c280c681683c66df8b7a2e28c360be82ee00883b2151a06a34b9b863549b81201c41a6d883be83785fe1b78f7645a8fa61469ad609b849212b84aa8469b091cac06a1b883b20ba45ff05aa0e66c6441b0019b3a05a9b1a20183be837851a6b5832a09b841a10485fe6c28f4e6de8bd610184ea16d828d))) (q (q (ReplayFast.packedGroup 6 0x45e900d40dd03644e50cf40d9115417d0364174f3f4368f3d3cbd0da3cb500b44d90093bed16a3be502b45a90293cdd16a3cd4ca34468ca12e3d0fe2e34b034358b01432d0ce2c050c34348b0142fd0ca2c04a4b4308a4942ed0ba29250b742f8a493d0d0b629241433d0814185bcc1a0b1c2720b1614734ba14582dc21206682453a3cb3e3a3552335e95211bbcb4e1bb604f2b6a04d816cad682d46df1a286dd127c9f2127512f2d3912d450cb46450460330e8601809c2768164d532d48d517fdcb528095ad72d39ff5224c86a224415727f81552dbcb462db4b672d18b65289c9f2289494f21c894d222c86a222488f21a888d26bcb4a26b4b732d18b71230c86e23049b32d289b126acb4a26a49b72d289b526ecb4a26e4eb32d38eb13a8cb4e3a84eab2d38ea9146c51a6b55fef0689fed093cb5209342432d48241091cb520914ea72d38ea53abcb4e3ab5b8338c9b816c6c7a66c6616b00b8b7a06581f52dacb462b18b69859ceb643a42532d482517f4cb527f4616322c8a85857cb52354810e00b81a6809615b22b89da24c61530088181852c0ee08887c2092cb5209261435598dc984ccb4e06c87d67f4488727c8d6a22146ef36686ed84bc22a84ac17a00b611b2a081f9843cb4a22b8a85842c1fa07c8a8201e8e1631088f9840c5861659cf183cc9062a1472b2279ffe23c872a41e60ef1e088ed83ad96237360e724a89262fa8c2e31f50c72c0906645e90c5837ca7e24c50631918d7a37240170058dd122ad06222a4f173c58835835c51e20d60d338e8e362ee506f456906d82dc19a02d81f5823c9c25a2606b374914e45dd17a2cf91763a1606738a8b3e1d88d7e3a1604f363868a3864fd32d488ae2768fd180dcd7a37442872d487d60a14a0f27a8a0d80bcb462da5fe73298d917f6cc4659d4a2b2af8a293c3cd86384401f00790da3c342cb2d382c97f3c34e6b85fcb07d81a21a85fc329f81f542ad0ee42a5eab2d18ace2da508745e90856e1c7766ce4a2b27c8a29288ca5e2a08e11221c8862885b832d38ece3618ea528acd6628a5b7f13796016dacb527f65b633fc90dd6cec2b61724fbf44f8fbd6cbd962372461334e8e69183c60e2a086116c6cd9e3df5aef05f81a22b081f93dfcb4e3b58f7d1c8cb521c85abb03981350b2c7be0b25ab302da005658cc5e4544ef33bc8229657c0a200b565f195964b3528dc9047cb520848242354811e2de81f5584c20e57f560727ca08d57fc5c61b48ff6404d1724044ff345e8ff1566c87a7b84f4b0848b520668ace7f4a0262da883e3d28229562ccf236455838428ff13bccef207c55672e2914d558c89e42cd17a42c8a49364cd923668bb9557cca6510cbf6335504741290454d1d186424d13e424520335e86327f351471e68855450ceee2da51332d487ca7f6512f3b48b69440c78e2124f030848f0143ec0a22de50f738d8e6943acb462b28b69428cd8e384509f2d487967f64f6f4128f6d41ac58e73b50331718ffb4568ff93d6d15a3d6502f38f8e69409ca4a3d4917a42c451f1479175408cb4e1ec8ea62c88245401cb4e1ec9fd1400ce463908bb93f6c4527aa4fd72d38e4a1f28eb13f4c0f226b4fbb27c8a293ecc9f22884faf43b90e93eacca600645272d385253e9cc263e6cbe63204f971459ef93e3ccf233f8bb93dfce323a94f6b2b681f93d7c62e1714f4b080805a2de4f032d487a206c82453bcc0a280246df2b686dd354c1ae80b4d234129001201cb462b28805339d0de2e2d17a45d4b872cf8d7e1d28e852e0c17e08a4b7f2cf8d7e1de8e852dec17600b4a1f2d1852524dc8ae24c480f145859d201cef22da478723e8783427872b45c90691c6cada1a587191c9d15a42847231ee81b27f645272b285251c6c19a07e46ef3098ea11b7c1a207e45ff3568d622ee45bb43b8f69149cee62da452343a90ee458451f45e903913ccb4681342930108291127caba2894473126a055106c0920f2cf8e45a8f210f0cc3e30e8a850efccbe34342cb39282873678ea505ccc3e84c415305485f205aca8630f86ed054c2ee1a88d8a84b400f01782f1001c51a6b5800e6c6a15a0014017458800b43b8f5d001c00e6c683be6d88812005800e6c683be6d884120019b2e1469ad609b800a6ac81526bb84b21259b7e6c28c9e0f08faa45b8fc613c415316e83021398fca452828617f400b0039b1a0ef9b6210480066cb851a6b5826e0029aee16e830201484e682f82b9002c16a6ce81526e18172452a12a00241730039b1a1048fca13c403b2f98c7d002c0160039b1a0019b2e1469ad609b8f7e3f590060cc9b7630c800a37f90060bf803905ac00e6c684120019b2e1469ad6153832a13985b64014153005800e6c683be6d884121469ad60548fc245a8fa640a94426c2849a6df8e7e08d8789002db822f78d260a6800a14a41530039b1a10484f100ecbea31f401b2f98cd5005c3be6d880061069b2d003c3be6d884120019b2e1469ad609b800e) (ReplayFast.packedGroup 6 0x20fa1c58cbcb32258a19e28457b32bba1dd448c9be1a3818208589fe00a8b4a7c187aa1eb841220e883e1cb86768af946e05686920bf8a5622e88ae265a02e2c98e228348bbe89e83aa0ac84924488e5e2fe97b28cb906a8ca981d8cbe2ee5f257b363897ca8c193ae2a397b235f8d7a5f757b32ca91765eaa18e5ec58e341aa32a56696ae61f992614587123529ef5566d88264a96b263898fe1458712566632b8c5a32750ca32309695518c6d55a09694398c5ceba606d4360969555448c83a20f872e18887f639d8d3a8bda3168c68aa28c0981a6df8eba62391225af581b2a8981a3ae9935606cd7a372914e3fc8b8a1708e86606631b8c6a31f53c825a4f3631b7bc988a448c5161c491217bcd48a096937d448dcde77e9e767bc9eee0fa8c9e448631760796ae61f87121459cde79d84067bb62f75f2a3068c48aa28bd63134eea30b09694d58c1e2fe5f5627b2faa2798b9ceba8b65f0720e883e1a386768af8692060802200aa2e638d8e3a38c87f28c2a06e7f7a30509dc2760fa829175ac3f61009df141add6a7c1906a7be5f07158856a7495d6b75a9f067e3581b606851661e517745d8b5d8c3d82a87694318c1cbba2e48be68c1630b39d8d6e2e48c062faa3070bea15e0ea62e71a3818219da2be8b963034f2825a53b62ff5f28eba5f662fb09693b58b9c9fe20fa2e58bde2ee35ea2da4ebd3ae8bcc25a53262ef4e6a2eb09694b18b9c216871a2e32d48b4e1fc62df8a68dca4538b8a8b6942681993c58b6cb2a87762d750698128b4c18e48062cf2c9a2cb277894d8afc68e0868182052a2be20f879267162c72a5a2c33528b3287762bf1a38182052821a8aece3e1bf62b72cc8d4a35ea1dd8acc87a28362af096942554fd42264a825a54f61438508e858aad3c609694e58a9cd7635e98198a8c25a53d629f37285231488b5d8a6cd7635e93d16a2cd7635e9825693cd327ef5a471bf8e521bd59c738f87063378e6d666d99a6a299a615a9a45666d9c6693858e66659c7158855a671629735b8e657c1c55a7c1629309181a606050ab348918d3fad0aa3fa628f1d892018a2cb2208a50338198d7e1d8903246060b382c8fc58a1c0be1a081a28016253086a25145dd176437628330c82f989fc79e21350a319f90a189ecbe639d627738a876a3a1627315486d189be2623b58e3239b8bf62d3821a1e69ad63df8ca6299a0ba364626b2338dcd899c87a7d14c7335d8dc931acc6a31c8bb97f9e26238c8ed639b8bf63df9fe63aa62633b58e3239a625f2fd8d6d896cca62ee4f0f3b78f0d895c4fe213625339286fd893cc763864cfb4178f8933bccfa33b8bb9892cbfa223624735e863237348c32308a85890ca0a867896988fc632372623b3928eb188dcc2e7f8623322b89a988bc1a2080622b02d81f1889cea22968a8207d6223300889144ec89e44e618f2ca8a8e273887a863621f03a802d886c0fa00b62178028229884c69a883c0b207c620b3548b79881cece38ca2033618ea187fc0b20804c6f31b8bb9302cc0a83861fb0669ff587dca8208061f3066820187bc19e85a411f066811d87accfe33c85fd879cca633561e31f58245256c876256478721e8b321e18a0d877db2e28461db063862e07661d72cf818e35f90b64628e81874c0fe7fd61cf34e8a093f3cd9e1f58eb1007c01e3f361cb0868e3e871ce6e39a8b262fd8cae33561c329e8e1986fcaf63a061bb2df956654848fb3c4918d1e0c8fa1e08a0986de00e268894d80dc64a80d61af22b89ad869e0d239a511b06d9119800e00228261a302e8ad231da1594d1d346260619f42090a56dfcb2a3529b7d865c2b20ea618f2838c5e4388b5d85fcd5285f60ef2cca0ed430ce2a430916183bc87a83b8a0d860d0c2462617f045a17b7fda177069802d85cc24208887e1855ca5e7fd6103300888d658d96228245b77ee85b613e602b2f39fb96e1c21a08a5b7f2d7a002284554b069815545ece323aa4b8f0078b8d45cce2a3a1514b3b4914945bcd9e3a9516b2fb888d456c2ce1874f4734e95213becefa3d1515732f83e1452cd9e451ce323a9513f38c8ea144ec93e26040630188a8544dcbf62fe8e0a29e8921446c1aa00b49572558982421907523dcaae23d511735f9b8543fc62655250ef164a101436c4e26df50d73b591450a4cbe20a450732f0a155412c31680a452b0c990710aec2720ae427b09e85290b0c2720b042bf09c82bd0f1c2760f143cf09d83cd21fc86221f48832188881285c9ea285428f09b828d0a6c26e0a649872ce8985284c9ea2844a0b27a8a092d7cb362d74e872cf8e8508ecb4208e4e8b2cf8e893a0cb3e3a04e932cf8e91264cb3a264498f2ce898d260cb3a260498b2ce89890a5c26e0a5428b09b8289407d04a4074fef4128fed430d0ee43050b743b90b53cad14a3ca505345b90513ded16e3de508344f908142ed15a42e50d345691553f9d15a3f950bf45c90bd050d172050507b45c90793f8d1723f8500f)) (q (ReplayFast.packedGroup 6 0x1a4867618886da28b8ade23e8d025f28d4a5d3992e1d6a06642a8d211b6c6768af815a1a386222a892ea4b99166203a2de8a88aa235d825a1b6480f5fc8d7620351672a88d7a8b6916629252eb4ec93ae8bb92ea4e7825a52d52eb35d8b2a2a88e2a819876245d917e46089be31790d22838dd221d8c4223694d209693a602e89294b9caa21888d4a8a98a4a45993c61b65167459a2f64f551678198762460a2fe3fe932e064a28d292e2ae55048fb0568ade23e992e35297d123ecd020568a2e6a2940e38a8a4a460918a4348ffa16e8dd2310876234894ce23e8192083807a172823a0ac80ca12e83aa3d4dfc60f84d23352a2d5340d81235297752b7ca2e6a2940e372914e2e28ade38a8a492b7d8265f4959a1d7954d292ce86819876e1b64a2f6a2940e5fa93da61b9786540988635297b286e49ef2a8940d234c9ea234909a42b8c5e42c8f1245481da2358dcd233d886096950d1b6d4b253a94e61b694f5203d76e5fa97e65fc86db352a2e5050c0f604d40838c79821007df061ea87ae104883a20f872e1a386768af815a1a486221fd8d022b791422a28ac6007808260a8d7e6524083233982a638808255697de624993a64898ee2d0851627a880d020d8e664c97d627a8b3e27b953661a92ea4b9820e1458e2a1718ff63ff8ffa5ea9012050800a16e90b64608d4e35086da876823a22888a63a48c9e03180822e349ef2cf889e2928d22171851662248cf50893ba50e93ce4f894164ff89ea2cf98e2145880f227880e171401f509801e50793ca50d89ea4fe8b3e4ed93de4cd9412064889e480880f3488a49007c15a509946e0bf880e007981501fce8e5598dd1007d93663697be2cf818e4bd953a61c92f2644820e145920238a889e3fd8ffe42d901200285ba27b9a1e1b681da08e84f6031807e020801d203c15a509a1d606388ce2038a2e35297d928bc18e5ea97da480988d234c9ea28b8a1623481da3d48f1242c916689a48d323488e261e57ab27a8ff63ff8c5e0028a2e28581da23490b5203d7aa6158d4a4808ff63f8880e59f48cf2db815a2cf818e27aa30e233914e3fc90b222797b64809865233cb3e06389ea83b97b66198d4a4808dce3fd8ffe31790b62338a1583bc9be227a302373a0ee35297ad8c3c18e5e8985235292023fd8c5e4fd98cd8c0cb3e27a889e3d08a4a42e8c5e3c4918207688e22858a0e36c8aee3a161d727a982e2cf977a60094ee6038d4a227818a3d08a4a42d8c5e3c4916228581da2388dcd61ed0b24538dcd509cd7a3d5cd7660b4adf3409f061ea87ae20e883e1cb868e8af815a1a486761888f562b7a1d68c0a30e509a2a94f1c25a4f154278c3a31661ea2fe509932e81981924608ffa48062ff063825a48095423fe9182819587b8c3987a8bf93d58c3caa2352a33d8bfe3162a8a2fe4608e863888e6a0968d3a8cf94fd8bfcaa24348dca352a2f709694fd875e31e61d98897bcce8e3398b5d61dd8e2145a31a35f8e2a61d85c5638c192063933961dcffa460a32a3a14adf64f815a1888ade34e9876607959a38a987d61dd40e6a2981e5668b3e649942a551987e64589ea063820e4808ffe3fe85ba42d91825eec23a25f8e91566d54e62181924808ff63f8880e5ad540f2a58ab250653f72cc8a1131ac91a2408a852b7d46e0568e7639aa332060802a051981e2b79fde8348bfa63880ba4fd83a92b7ce3a38d8b062c4a27a31aa0d22b78c2f30b8c2a2a153f739d8cca0dc82d68348bfa638892a26f959a503941a5008d4a2a593f5566cab264998fa6458d4a4fdc93e8cb4f573d597c94efe1961724f571a39f06340883e19d8692056872e1eb87aa188a2f634e8e7639a8e2238ea3323d5883a8c193ae2a38b2a8bba31235e8cd689e83aa12a813626f91764ecd3be409c25a5364f578af8f4e1eb883a0db810e7f78d0a1304d037c1883e1a4a33234090263d58e7639a8e222c6862219d868e056a2be1cb87aa1a4946e20f87ae20e93f601e88fa8bb8f4e0db812a03d959a130889a33693ae27a8a8e8c197da87593b523ed7ce53397d25ee97764eca2fe6a281922a58e8623e81d94fdc0ba4fd559b8cd89ad4fdd06a8ca981e22298e13d5c68e20f8d024099f061ea87ae056869219d862234e8f568bd502704a8b6d3d5cd3a340807a1a3818208589fe2d29f061ea87ae20f86768af946e0568692188812a03d80ba806a1c62db8b1a26b889a4fd9026566a31e7bc98763d5a30d61dcfe2317880e61da33b2ca8a11203c712203559b566981d409d3f68ce90268a6942a8cfe3168b650274fd89ea8cf981e6a29942876818e2cf90258cfe3168b6a30335ea3018ced41e649825a54e53f78cfa33a2a88ab22aa93f58cfca8e2a68a924fd633b5088aa664a633712d89a9340c69220fa3327c180f6340633381b8e6e39d8e36448cc0635b4d0320e81361a3818208589fe00a8b4a7c1883a20f9122340899a12b8b260eaa27a83451231a3818244889ba2c682162d289fe) (ReplayFast.packedGroup 6 0x35d9171506cb2e2d753e72cb89ce2d753e3084931d03fc0fe00b53d32ea8bb234453c32e58d114d1d3465f2868e8be5347002933f2ad91413a0cdca5598e814c7cd5284b52f332b894d4bacaba24c50d72e88c79409cce2227893e4d18e91400e0d239b4f7f6be81ca7044f132d38e328714f0b81b8be60ea4e27802a12d364cd923ab4d23039802d308dfd214d8adf06b802d292c21627bc0a600b497340088cf3a9958a3aa48cb03c88ab8578135219c0ba04d401f4338f89002c68e002801e4ed45a338a9175007c00a4bc801e5f2427b8a28e69020c79608886fd015c222092401f1a4801e00280564e7a309015c00a01597e68bc4057002801e19d88ce0158d3a002801e0208eba096939e89894d9020cd7a0158d3a2ca8aa6002801e8988f12096939e09e808208a91d638a8b1e45d8a4a80289be22f80ea26b40836e1939e52d405727b800a00780560208ed6096827b6e1939e536876252d408322a8d21015c8aa1a485a227b8082057800a4bc801e1a486228c1818e35e8b2a27a8aa62cd952245391524588ff22e290b23178fae17285c62828b5e3088056232825a09e939e536427b219a0663a38e8625c8e2609e48ab27b818e35e80820578b2a27a8aa62cd800a188872e2b78f7e3ae952245391524588ff22e290b23178fae17285c68198e8e3a188662828b5e308805625c8e26232827b22a8f0a09e4f7f002801e3c4d39e4094adf20e883e020800a00786921ec8e3243587ae09681ca52d91d6524822a39ba3323d3a00a51880a60ee9afa6c084026b04a4b53089c653149ef002801e19d88cf4e7a2e9020caa62ca8a1242b8f124268ff2188825a40c800a007869219d939e55694da52c81da3b585a235e807a8cc872e20e93da1728c42865400b2b7800a29286220208676007868e4bc89ee2338f7e3ad8d213dfcd4a2ca81662848c5e4549032548a2da35c825a3df92e92b7c00a2928082352868e4bc89ee007867618897aa2b78eb63b593de4cf93c24f4939e1db931d2b7cd22233d7aa20e883e1cb800a2928082352868e4bc89ee007867618888ce2b7a29a4f093d6372933e45393e63d98ff22e28e8e3a18cda2bf8e224e78e6e1fc93223d3819208e85ca03282b213053d73ae94354cfe29a3528dca4538ff22e29166819939e4cf53c38a693d24f08eba38aa1412b7c69220f8add4efcbae35b53b31c49ef94cec7127b948cf1cb825a23387b209694ee3528b2a0598a124268ff2063920254148cf352816640c8b2a284909a3fc92ea06392024e788cd4bad39e53d503335da2e5292c68e4bc8082002801e1a4867640c883e27b8a4a2b7e26238c92e9292cade4e78a492b7e2a63ae883e1889b864e7822a2c88e6a34e8dca8aa914e2b78ff24cb91664f55033020800a00786921a386766e1939e168a2aa2928eba2b7932e4f58fff064880d2b7ceba096818e53f880f81990aa8a345a33b5880d020c692020868e00792f24e7953d14dc21e0698245020c01e6e1800a4bc801e1a4868e19d808219d801e08a821614d8b221a4868e4f393e24e7933a1d78516142937e1c49e767b7883e39ba3323d39cde0fa9df9020c5a24e78081168d39e08a93b205985a270c825a285c51654245a3096950a1c49489002d2f200786921a38676002982250b992a0599b86620851608a821614d96b21c49c31002d2f219d800a4bb868e506801e6e1986e40c822a085853600b96a6029871270c81ca6ca400b0079b8635297d205997e619d92f21a389ee4ef801e1a4822a2c8821614d85a239b8f4e002963e1c4a3326fe9c1e0fa850a70a400b05985160029c15168c6223ad8ed62b7400b1888d7a0598d4a063851666088d270c82fe1af920250e8ff63ff8ff27098fe2317800a45385a24fd8a16876a2462f3803209d981333e887d4efc68e4bc89ee1a4867618895025fa8b420628d7a14288d2613985a02e8b324fd93da877909a3108eb63fc88568cc872e4ef57e7007939d552c21e55257df77e83ea79d57d31a392f250a57b31d78192459820e3ff85ba08e57ab0079b855e1c1a642757773148092566cf2e444556324f8989556c18e06294b1550c1ae85d553703b8249539c9de2db543b0de883a6ff9c521569c354fcca962aa93f1408cee240854171ea80ee093502380b8a5a2979021503cb3a55853db2a5a0ea284516706491654f1c2164eec94e2c953b308585354ebceee2db53a70339bc14e7c21208a52f300786923bb92f14bdcb3221ea2414bcc22a2c88e6a4bace6e4b9cbf6225c89635b51671d792013faca123fa859d40cd86e145981134ace6e39d8e3635b48fb0fa84061009e311b6c3f60fe9ea5007c68e00788fa1b68eee348c50a2154d035b7978a0ee962523ec2128a446db14286d9203e26238c8f7e39b8d2a89746db007868e8af869219d86222158eb63b586da203a3128c788fa28bd3e2096950923ee31a1d89875203d7ce6089882651851663890311b6c68e00788563b58eb68af815a)))) (q (q (q (ReplayFast.packedGroup 6 0x64ea3958e6cb4a4b463974c1886a64b8bb62e78d6e39ca28a05693128e4caa24be92de49d9b7e86389be8af92cd8e3cd76168638b03d8d0e26a638734389b934acdf68e1886a64b8b9e64e8d298ddc1ea8dd638737d8bb62e7993a39da38252d8d6d8e0d1c609693058dfcbb22e7a28a3358e6d6c7cb2239b5af32868a85412d53e6c7904a71e832e6bc637b21a886e2b5892d377c9f621b8ddd37dceea21a9c2627d802a21b802608ba37a217867e1a581ba060822a2c28b2239a8ddf37d8dde2a1637b3ba886a709802a08b993a39b8b062c88e3e38c822a06086968cf885214187f18ddc9f621b867a0778da22a163731e7885567ad2964c29272484865a00a802648ca3421c482827239cf273786c60ee86aa67a9d098dbda3a215636b38f8e6d8d9c69221752d321c89f64b1c21a38f8b254b0d2c227189ce4b152c34b489ca4b0592f2b0992d8d8ce322d3a35f21c89f60848b258afc86a21b80b62b58925899c9c28995b1f54f9b1e731830a76160b32b68696363a0b21e381a28139fee836861a0dda2bd8cfcada27d886e36381a22a1633709691c986ec6963da60b319f8e11698c2262c95a2b1bf99f368e870567ac79e49259df2a38b5d674c0c204983a51b3c2ce1ed861d1b2c6ce2bf86c931bcc6631b59972b3912d65bd996698842e108843a67499ea82c996d665d99665b841e10a99ea86e99d1665e122674841667a84a732f84a5339cce6819598f66599de67c840266359df0fba33d665da2a66583f66775a3b33787923d359bf8cd99be100840e68e59bf665840a66f635b2fea0e18d5c7ea0b386198bfe2fe4785a0766c9a060fd9a6d65ec23665e63535d9975a8d3ceba5d858ab33898a98cbc0ce33899798cae32a8cb452b12b83ad09cc27214a634b0b480758d1c01e31363430f88bb200b633f0fa99a568fe33e208882668f633f68a88326a463376a09a2a10199a58cbda662029a558cac8022069a598c7c2624c65a5f697931a0989481697c256097937566dcc320bb438f2fc838e0a9599f0dd99b5656d94e667995a0cf9a5d8c6cf2e3e16317320a3132e88cd58c3c4ba30d8d098c2c05e8c0cc360bd62ff09691b1890cc320bd551b5468822890551b68a882a6955513546887a54462d72d38b528b5a2fe8aba2a78a995258bfe2d62d38b5253897fe673c76e5f84f773dda08680959b730c8c9b01782f50f1cc9a0f1598730d82ed659c06a0ba59571df9849334cc96334594f653834e0cd99b5653d9660ce994d170c5c266199ce68883060cd9955661c5c20bf999666783120d099868bd994d673c2fe0c0832a0cb99d28bd9959655c2fe17099ce8bd99558bec05e0ba62f7017a2f330c82f18bbcb4a2d395ea8bad57a33895d98b9c04a02462d72d4a2d68b7c7561d2873e53762d72d38b528b597f21ce94f58b5cb4e2d487321d1950d8afc2f20098bb98abc77a1d894f982cc49682c62ab013a1d58a9c75e61262a330d82f18a6c47a18662933f184ed8a3cc16314626b014845a875625f2719175890c81a688543f55c957e1db943d876c1d602261d730782c1773c0c677361bb2d28b4e32f8c3634761973ca8fc9861c2c2850cc5283bd0ce3e860eb30d962982ccb4a2d4806a04245c31709a5e68883326675a332b68e19291c57615f9d21170c5c268c833a66545c30ca834666d45bf1708a4616f5fe72b48ada0305fdb12583dd7c1c3ea79ec0327ee5e6332ca185773cc9e10884ee82c83c5758c05275844a712983dd758cc1a10a84ee82f82c1739c09272ed05e3cc5c2f72e9c2e1629cd972ec55e1569bf5729c7aa54d4e8b3388e89721c89e2728985714c5062125c4b2a08ea23a98c3612b86060be45fb17e9c4a73d85667b55c3770d98ce27298f117ec5fa70e857e73845fb1538552700414f05385fa14f5c3727189ce6345c272af8d663ec52f72a492f5705cbe62fd8e09704ca9e2728b5d6ffc1b21e8824d6b9d18646290923eb898228c8b5d6afc17e6a2cac22898fba300888e02d9a1f87b81f5245cbee245888d606d81a6504e8335d8e81660ced638c998239b447711d83dd660dfe664ecbb22e78cd564bc17e289592b2318c79648cbfa3008e7563bc8da633553f54f83320c6834a6af553f54f833e0c39ae554fd53e6b158e36389e2e74583ea7a858e363883ee1009c9d638dcc60fd9de1624d56a7f696b961ec11204b89ad61dde620fd9d5961bc30e0c69cb561ace3239b58574d6825a51558277769cba0fd9e955f9d7e66099d2e1029d09609c4021019f395f9dcba7ad840e7a557d34c192ce27392dd5eae27a31f563f00286a9562d3461aa45a742b8fee169550b0ee9509556dca675883f2734553f0c99c69542c4d672054ff0df829d285d4d628594f1536d7ce62085166084ff708391661d78ff5531d4c65369e7a0fa9ce5536c3f20fe9cad531ddfe77384067214ff73fd90121b254b72ada02d50ecc2a36853474d194d249d9439524d0062978fb150ed3e20025173) (ReplayFast.packedGroup 6 0x2d790e643490de2e28da66c6955635d81625418e2a89d8e8652a872e141884a18886763238dd1058db1a5558d762ac8da6534865e3749a96323415f2838162057809e42e8a0a250894622988a23518d3e2e340176538016258825a06297ca61f981e20391666508ff2898914e3d1496350a93fa4ed93de4f28b2e2a889ce4599b622d74017653997a0868e3e89b981a6e18d76056896209698de5f299ea64989f205e80161429fc21bf87061e499c6081975a20f996e6885fc37efa192483cb9a2eb920d258d3fa4ed9fc227c896165ed97a192865e5de597b4ed86324f2594f6c6994e8fe8d2a6068d768fd8ab209698de5f2987e67a876e38a99263a1918238990d23748c42311997a57863fb606a3f6096865e5f263f735d942a4fe93de2cb8aa2273876e168594f6c68da61e39b860868e3e1c086fe056852e06089f2653981a35d9a9600598de09693f9005caaa258825a06295e20218c4600581d96a5c6761429101258caaa50aa3f22cb89ce2588b5d65ec67614280a60b683ad258d0e2439907a43489623728cca34e8e71653c78e188910211d850a14181260448c8a0a78206653a2ee65e9a957f0d4367f0941d8fcc93a24f8b262d294118b7e1ee08057f31d1873a5fc54f78b794f65435eff1f4914977fd9ea18c97f5451ced24515de72d98a5626d5bbb06082296eadcca1b69de51b1dbda6ea83f66ee46bf1af9e427bf86c27ce46bf1af9e321ae9dfd1afc6c61af9eed8fbde1236e9e698fac86e27d8a854f1c9fe4f159632a599618c4c03a2f9a3118f9c48211e8eb187bca5e87b63e303982e28f563df27089ce64353ef2968a8236793ed556d55a8f784060fa9e698f7deca0fe9ded169c5a64fd63db06581557afde9a72f840e7af611b296a1198d2c19e01d622b03988b68d25fcb2b580b67f2a2297e8d20a2b580b685a5f9781b83b10a8e0c60a88c063995d3321e8c467e85b676d99f960cf9d317f0cd7667a5e932959fc17a0de82206882a7ac5e837a488227c8480b7a0881a202882a7a55e838f69e822089f098f6c8122009e7d8f5c8b601d520b02d920a8de54f71ce94f58f4c9322498bee83863cf2b08d6902fcad607d81fa02f86a1592ca965924dd72b5992e05f890e07d46d384e8e2a1c2851608cd17e40486d1027c9ea2cc90bd026cd7642182322bc400302680020274dc73718a3637559636588dd58f2d8ea60b993635e99e98f1c1a202c8682080515b1f48d9e068868245640af06780ae07d4d6b64ba3c235a888d67acaaa2cc887a35299e98f0c17e3ee5b6b1f09b694efcb964ef63bf03da3bb276a1ad8edcb4224f889e23b906642190b208cc23226149d72b189d62d963b32ac81668b063af06c87ce7f44af32cf8b8a42c8af282c63ab2778b662958a5e26b8b1e09063a32cca2b106bc1ae051802d53dc7321cf94f5758c31a75850332a890313fdc5163fd5b7f2a89b7d1e1ca921e151372f991358abc74a8ab5f070698241291c32e7c145871618a451b6c3ea1b660372aca03584ecebe84e57d32d397d1677cb2a67761e33098039712c06e712447732f84754fccab24fc429306ca1e109bc26e0a4637f066909d8ddcab628961b72b39141221caba221613b38a873e82ccd763a15fb326d88be00b5b2f27ca13967adb2e28259d386d8b25255c93e255593b24f9c855f4c9f621b8ada3618a8554dc21254d52070849ca517ec9ba279449f82c8f122ed802a2e7993a8ea82ae150849e17ea37e39d885e39b81821428e32359892267a93125f492067da9fb2753840e48d52073ae931517ec49e2eda0b200aa3aa1508b9e0ab993a3c48eea8eb89225f4920634aa376084822617e91d5248c86a21b8baa2e78aba24852072128eea2e782ae82c993a3c48baa0098c7a34a91f23c087aa0be83a66749205127cb9e8ea82ae82c8bb264e8f1221c886e2ea812a04b8116217884a3ba8ed68eb849e27689ba31e8d0e0ec879e481449f21a887227d89e62ae849e3ec82263958b2666f8b528e863af2ed802a2e7818235ba28a39c63ab3bb8b6e04b885d8ddc842044824a47c60b30868e3e64e8e6e82c8bb214188420f7870182cc21a2ec8bb600a884a440879214f83de1c14f1321a8bb62e7992e3c48e3e64e8e7239b8eea35b4f1321a992e2ec8bb627d8baa2e7a37635b8ada3baa37e2178852141a0b208981263c4820206687f18ddcbb22e7a3768a2920f3358e71482cbaa2e78c7d481c0262ea82f62e782ae2ed802a1508bb20f8904a55a9206482a3aa48363a702c8c818dde3a68dd92758e9d93a39d63772e792360ab8bb600a854234a999a8988bb20f8886a64b8baa3baa3768e98506714879e1ea993a47791da8eac51653163a72ec83e24a692fa4c4924e0ee87123529e398e8cd2a474639f2af8fb18e5cab63ec638b21c8bb221b8baa277a38a26b638321a886e2ea8b9e2b189e2248c92224980ba31f4f0f1a58d863b79a3137dc6962b68f0d34acd2a3bba38234a8eee3ad8df6)) (q (ReplayFast.packedGroup 6 0x639786203987165bcd3a3c0981605e8add40cc92234e8aa22cb8f020848a02352977a8988d7a6ee97da14d9786069872e5e29ff638a80f245d89c65ed4adf2a88b2e3c0928a898982e35d8dc21cb87965fb8e2a45d89c62b74dc306b9fd1248caa23c08da6370997a4e7903235e8dca4588fae50689be2718d5265b8922389596f4be991206b98bb03c9ff540ccf024a28fff4f89815370caa22cb8f020848a024e7815a2848c5e454997a6ee8dca40c853635e87b260b4adf3c0928a60380f22b79ff5226d28a00b401700598b63ff889a62e8d3a65b801662d8ffe2268dc262ecaa22cb989607690638f398ad226cffe00598b6547889a36999aa00598b65478ffe22698ae2b58da68a1979602d9fca0569b7e26f89c68f488ae629489b5fd889a625906234e98ba65bc96262b58bb5fd889a438d89635e9dfe5e550632a88b2e65b489b2b5889a34ea3c262b8dc33529795226c19235e8aa2226817e5e58632372914e3fc91666e19841226cad62a88b2e2cd98ae226941a26f89c662980b622ba3d1226c9ea2b58d7a43790e243990b231790d22268a0a4188dc221d98b966ac17e8a19fc965bc9ce2d790e64348d7a372994f18c979562ed5c231098b93ffc0163bcd8b6547825a4fa4ce735e8aa23ff98da18ca2c1250cd7a88f453335d8885076c9ce21ea0022d740173698016076867a0689b1a6bb8942551955654e8b2e53485325418e2a33989ce6ac9529339cd4a35d8aa2068867a3698b5e6df9176439815a1cb90d284681f207e884a1878dc22b58366323494319e9aee6c68da625099426498d762a585325f2987e352820e1db8e2a3a1917e460901231790d24fd964a15da271250cd2a19e9aee6c681a23698b2e2a885323bc815a2509ab23ff994e64d987233998d9653caa22cb8d4a8638a1261498ea5cc909a35d8b8a89d4fff5efa18e5e84ce71db8d7638a88872739175076c88647c954653b8aa235e94d218c8ce654181da50689be27389c654a95322b580b634f88ae05fa3d134fc0b62b580ae85a41db35e90de4398b8a434a0660768dc9339c21a6e18b82056a2c654e488734a8ce660797ca35e819218c888661f91662038ff2650914e592992605f8d3d339cd2a3698ce63b5a26238c8e6e2fd8d3e05f889534fce323b58e6e8988bf608a8cd60858ca6657a225339cd3e2a8996e188868e339815a05d817e07a81e66538ffe60b99368ad97d93ffcaa22cb8d7666aa2c26058ffe61c59ab5e2977a00b875e38a88b645d89be8f44ce76a28da666a99c23398f59670e3ca5f64ce72a88b2e35d8f4627399ea2d7978a339977966acad602b9fa165bcef2056817e351994f65398ea8639935653cf468638f5b60598723ff97bd3d1d8026148ffe5e84d476ac80b687b4d3f369821a38f9b862e081767f087061bf9a3a1e48e724ef83dd2e3c6328b1453319e9aee0868e3e1e387021bf85327148cde0f78e722e58d6d258cac28f048870869b862e0852f056a2c664941633528a11005c016058933647c95462ac8b2e14b9b1a5558d76534865e8ec953a27c88862ae8e2606d88b602aa3e252a89625418e2a89d876a460917643489be3748c4224c496352a94d26c695560868e3e1e39a9652182ae1c094560a0a05608199c22d289473389531250c79e714452f058933600594ee063852e54194d2203981a898998234e872e54888a75609201228c7ae660452f53b864a35e821a38f9b8652194d28ec852e54e486722da3d1076cd3a8989555058c162219942a4f28aa235e88a24f788a66068ed68988d3a0768dca4538ff245993b5076c62219181da21748a7064880e4ed48a305888664f28d7a005821a38f9b86056937a65e93b68b1852e50748670588016062825a6078d7a19288a261f820e1d788a6650a2626608d3a1eb95225d6914e3d98ff208e85ca03280ce0ad991657889da1428865229c80e5f248a30588016096981e1928d7a0868e3e6e196ae5f2a3b2649852f27c888605e82ae7f087061bf879268e8206671884266f41632d080166c6816214b8ab20628d2a096981a61f8d76083876e38a8e8645f918246290d216e823a03288a202799262ae8e265f281b602a865e8f88dd25d68c42033a15a64548a324e893e8ee991514bc1626c6801650a94364f78b2e2a88d76083876e38a8e8645d917e46089be2719012434941222b93b6228852e1e793964de87120ee86d5228d1c6374964a310941e2ae8e2602a893114bc622196884a076c50a4d641636c680161e3821a38f87021bf852e0768d2a096981a6eea12e6a580aa5f289f222181b65ab82ae578a3e20a081625d641db38f821a1e386fe14b87026c6801647193b650d9bba84b9a9627c80aa06d937a0a7935a8f882824e58163081877e66a40170059336551952a2ac8b2e2738b5e43790e24398b8a41e90d23d6816253b818e192952280d8d3a8989556819950638f9b8639c815a33281da2388969058c0164cd8ab25518b2e54a89ce) (ReplayFast.packedGroup 6 0x260c0023ca8f71259c6ee2ee495724e90bd026d0ca90892b22598099057cb42083a181026c15e80c809a38c8ed244b94b62db8a5a2a289be3a88cda4fe9412507893e2278b3221e8982255908a3328c5e8738e65026c15e80c93fa50494362aa893e270889e1d5809a80c93fa2aa909a420941e2cc887a4fd5083419914e40e8d7680c93fa22789c22aa89f22ad84f24ed86563728dd234e8c42311a3963ee935a21da09e23c888e01e8b9642093de38f9f29420c6561d58d76270820e38a870a1b4902620d93ca4e584d20b383a9283c15a8ac496705789de2d98a5629394e63b4a03291093f24fe941e50d8b3221e8d761d5a0424f7821a38f9b864de888a8fc815a283909a4298b8a4208e8e2598cda33289b639c80f6044a0724e584da7af604380c93fa910941e21e8b325398ed250d93f284e917e31793f72828d4a4ed52b3432a42205793e94abc702393ccc62534c7b41b88ed2b9cb9234449a721b89a5057c25680c92ae2b992ae5e5815e0868e3e2d192d23699b866318d768ec98ae27c84f28f08b267ca812a04b8b962e88bae3318e4e31e87027ef85f6810a37e41295c1057c256610815e4abc65e5e5415f0578ae738c8ed2539a02e52d8b6e29689be3a88cda5e598ae4fd98a5256c3961ac415f80c818a2ac8b424ab92b262598c60578d7638a876e62ba0b22ad84f245f918246289be277907a43498a6372893e2278d3a42d8fb22b98959057c87a2cc89ea083818a2ac8b4235d815d912cd9e3a864474468d9e8e4644327784f190fc3ea749643b35e863e37264372f98c795fac73a5fa64335d684da5ab641f907802d90bc2d20ea642b03982d21408f4e13064272769ff9860ce2a860a139908e41a005641f44682da02980ea22f80754fdc93e2aca3b2352816628f93f626098bf42490a5621d8be60f875662158bf1ce876e62f57eb1d197e9906c25650a64177c7858a7405c2f70b9cf27b4856671150cb432a1b688964130f082f5903cbaa2ed8da28fa640330b8c798ffc3a21b883b18e1cbaa21b8bb221ca3858f2d92e2b0817e2e08d6a21a80ae8024d972a5a1dd183c61e1838d9615050cb8f290ca8895d33002850a90250cb4328eee66ac12e2db50cb36990ca4508eee9028ac6002889250793fa4d68c8a74c50cb902800a1888da680c8eee90088928ff99aa90350bb42e90c966acd763698c8a2aca4129059d3266a641761c98da311a069904d5928ec95dd903cda632295ea63a9d3264d48936488891057ce2a1dba0b245f9182317815d902ceee217606b35d8e2a1dba069901c6ee5ea64036e1a00258f63ff6c6963d8fecb962e88c7d800ce3e086878e8009bb98fdc9da05063ef38e83e18f2d33e88963c381ca09e8e5490f243888d8eece3e1c186fe68e883e39b639322d9b2d8e3c402759637f17d8e2602983a125aced639b495f2578aea25a62cf03982d213062b73b5986988fc3b20e88c327f862271fd801585ed56682c605b242916980dc78e7ef600305286fd7e8c21a3928701267c99e2c951732978a5a45c86197cacb46089a2cd6cfdf2a73f833e6cf41ab183861e06a854177fcc028385b633678ead6a5ca522c95a8b2a58aaa6355a2324f89c63389ae63a359c722d893165bc9c6506571765b876e1df971565bd8861d9975d658de3e77c840272a578722f89b9524e28a39b52033118b3221e996145cc2da00b4103040802d418c79a6b54f572a88b2e35281d92e3c3ba78f49230a09d251eee3ee79745231db9171005c0161488b8e62d92b68828aa22cba0b60668da63d58b5e43990d21ee97f635e979602f863259290611eec7ba2484f57273a05a6254b8f3d58d7a4e7815a05f92025f28b8e649520305f815a8e4a2093d5c19a401a37e3c0a0b61cb981e4a297ee60b8b2e2a88d7638a91762739802339e20a8164523005852262d92b63d598963548ce6056a18e5e14ce700585224fa98b63d5989633997f62a88b2e2738b5e06390de3fc92b65e58c226e1872e4809841248c9226104f57005852262d93ea4ad8f565fd8d7a192949235497968ec978784a98ad524c64a35e8aa24ad97968ec98ae5818d3a54891623eb941a27198a6354931f03ca1793d5c01614898b6339c1b22cb87227f49ff661080f22488adf27198a5248caa21cb87d68e398c5148cf02248996e1488d3a3398ade2d48f564c7886a47192764b4929a524818e20393154c7cce62b7852234e93e23d5e2625e145233c08ce62b78d7a2a88212148997a37291623eb941a27392ce4c745232a88b2e1484adf4e78ce62a88b2e3c0928a605980205e89ce65e8b5e43990d22b78d3a3708dca1ec8f55148d41e63695222738521339cf02280939e056a18e339980166ae3b25e849233c0892265bd30650a981e063939e5f2996e34ea2626508dc2203879661f596f5f28f02607818e4c195224538ff2370872e1e59033480987d248c92234e90324e7996e89897862ae8fb221a93e15e1c21250797be6ee9936))) (q (q (ReplayFast.packedGroup 6 0x4095dcb2a5a2d91e0ca921e0472b27087296ddcabe3ba8d664285b3b295a1c16cdc67e89f5abb05f8a296a9c02a0605aa381ca06e39c5a2f0818701445c6424455a2355d80ce56f55d357498953eecabe3ee41632a88161673c7665f859c327da0b9653e00a2c9590f7e09e3a0fc9ead635c1a21a08d6962fcb9e2ed8d6d1b3c6821b349433528941058cb2a0584cf712e84c60b98cf62ee58671f188cd618c79e19da255613cd9e1e98ead5fcdb76750830a77257eb1409ab95d3c2e28d246d71b5917d5cbc19e00b46fb1be82395bacb2e68853ab296a1f5430c1524ea815243046d740486d5574c9ca62953ab005989d430cb5643046d300c8bd60a543d31bba4367f88e65054c25e02681525748da608b86d20f498f91b4d5d205496ea5cb825e02693aa63e990a6178ace08386d28f198095cbc25e57499964fc56eb097809a5eb56a72b3a3c50f4cace8f183d1574c25e095809a501551b0b680754fdc14a7f053574e584da4de4af31d18af14d4caee85e964940dc2061c14fa340d8fa1054c152097809a5754f5b02695d1054c25e5a993f62318da63229356311935208b951a0268f5a0a796ea3bd8b462b383d24b48b66068a16a04b820268b904a0b881515badaa26a9a1c95a9d35609786664fd8c462aa809a5a9a06a61756a7097809a64253ab1ce875602698614d5d352097809a665825e63e53534d58b5609593aa02693514eac2564fd88c636993563228b56311866602686b20a793aa4db828273e53f74fda0322d5809a633551b6e181e643e812654692d14fdc25e4fcc09a63e53a71d597f1451d12e29691454e6c3168aa535b13895e14d5c25e0268256500534384a96054b2d34203393554acc0aa06da3e145cd922838515b1788ea523cc89e27088f144ec06a0bd50e306487726ce50cb2fe8bf63ec50c3026989d42bc7665cb4fef61489ca619405b016802d3d6c4e25a34f4700c829535ae3561854af31d396e9169c87a1698a0f2709139282c21a2e049d77aa86a5243d8ce31195d5229cace2d9452f2a8a29d057c63e195866a4e6409b026852e2b38b66057992e05f8fba21a8c022439a1d057d0ca229815e62b48a7057809a14b8ace4328da608b89d666588a635a83d23d699350f4d9962b38b662d1821a6e18e3e4b481767f090fa045a16a1c186fe87b82021fb86a20b483d201d8a627ca49d7026852e2b3a3c6026852e229a3ce0578da62b38b6632297be57798da31196aa0a7812e138828273148a780c852d1efc77a673415f05790ca2298a0a432815e22987be27548a7057809a14b8ace43288a68f1979619695c1229c15e026852e2b38b6643288a635d89de283815a6e18f45283ca9628349d7432852e05788a62758af23d1cd762cc89ea2d097966299842592893e08390c12bcd0ca05788a635d8a966e1815a283e2c25e548a722990ca05798c5169d8be169415f057863e195977a026852e2b3815e19986568f19591057c09a14b8ace2d98fee27889de42b8f46352875635d8b322a589ea5e8977a5ed819224f889e0578af25e2909a2839b853d1c09a14b88a62b38b662788fee3d150af026852e2298ace2d989e23fb8a026704f472cc8a9628099c2509a1de372815a4549b863178f4640cc87a1694fef229809a14b8ace2d989be27889de8f18fee3528a965e897da5ed959221e8d762278c4623ba03a3744fef026852e2298ace2d989e28f18b322a58fee35da1de372815a45391526e18b8a317a13a169887a6144fef63a920257a4a0b43897f5229c52e66580991efd94e5fd45a72a58b32282452f14b97ca02688a64328da63fb920a16986a235145a70268da643288a63fb9fca056920a4d6865602d8ad638c81a236790322a58b323528a12317915237185a661f821a1efa16a88e87028f8a055169cb3228490ae411873a1c285a620d8332578503302688a636990ca3fb91727f24fef4d6865602688a68a1a3ca3fb815a05d90322a5915940cc0b62b590a64bb990e85a96a6269a1ee1c5a3d288a812e045974e90c93a53fbc09a4d688a68a1a3ca19580b62b59b8607d99265fa81863fb8d7a592914e3fc90313fbcad602da28602b928685a48a75f28fee4d686564fc809a229917305f99253fbd35a195809a229817e6a2815a3fb9926456e2c235e981d3fbc09a02c935a19588a605f888a6a28176056915a8f186824fd8b323528a1242b8c5e3fb915237192b24b2917259c85121c5859d4acc87a6cd88e64c192b27c953f74bb98d65d3874e5a98716136883640e9086907990e8f7893e22780ce26148a75f2809a6e1935a195a3ce229908264993f335295e248098dd229c6565fa99266078d7a06499ea59288a6613535b43298b54ace41e279452f14b97c9429c8ae276a3d114bc016195809a8f290a66508d7614b80b62b580ae4c1a16942fc8b685a50a7026a3ca195994235d90a6635964a8b1914e0568b8a6e1a13a61350a7026a3ca6508d7619599ea64950831a0a20d) (ReplayFast.packedGroup 6 0x4a29eaa6658a1e3ad982e60a931e53b821282d819a7fd889a1f880fb03e8b7a08a489b82d872e06682121e097f61959b6a6e18b825bf815a05d9816226a406365a1d24538aee6038b8a3a2531f1e097f6287982a7aa8eb60544dab09594ed32ed3ca1e082625fd496b32e894d1e0c96a4f2902253b8782096981d1e0d02253b896a4f28b56201a03260a98022ac8eee52d94e62db980a6059d3260389be2cc809a21e89ea5698c46021a3b636a8781408d0224a28c21408c7aa5bf87965fb9022607928a4c783d6590977a85f83ba1c48b5a78a531f354928a408981e1e587aa1ec982e60297ee38a96fe1cb94264c7980d509cb2e271a2c1408d80a4a282128c6a0321ea96fe1cb902260b928a91997ee38a880660a94266009026713980d919c2121e5a31925ad28a25aa1c253b496b602896a4a28696918cada8b780a26578b7a0658f6925ac96a6079eaa2018eb60269829917ceb67aa496b09693ca097a3ca5fd8b5660a980a0058eba60b8e3289892e625a55bb09797f5516c76a3388e2a3a454472b489311dfc77e1d9876a516477f511877e56e645b3ae95e1915c22239287ca1c0439b29b8a5629f8a6230b839a2418c8183bde2e76d84426f55c7783b9c760c997f183bc27e0cf97f10b0c2c283b8c4d792cebe35d8e8d6c2de4a2389b09914c8e274d407f1d48ce23af8d7601f644f1f29b81365c65635d8ebe3528d95874c19e87454cb352865e36554bf52f887a53241fb07d839207e6423478809a4a854df534950614594ed525c7da82d4af32bca422537873652564231cc874252640630678061907c90e6414af31ce8af1905cbde3d156ef5c2949e1d796ed5cbc1965cb49472519555901cd76592499f08f899d0b2c2ca0f68d1a3a850f33208c7e36390f18fcc11209046db8fc88fa1b69dd58fcdcb674683f272363e32af8c2968ada2a6e163df7c89d260c19dc17ddc7961e8854536de3de36f8db67dd63df7e38dba7de63c30cd831e71c5bf738ca40543bdbf643ba415736c58e73663b315899f115ac56a1558582737456b73c856a7b463ab0529fbe1e385418e8de622118e758dfe03a2fa8df58d7c37289063578d59d462f49d358d5cbe22f59f998cec67e36386158c6cdc208a62f70688615800e0026e162db19e91018b1ceea2145a2b0868eea38fa36a40b8d5a7ef9a29172c4161724233145823281959d345f918246390123fe90461b299d216f62c3338893e6b98e89674c41620d512f0848b4644b8ed22938a5a29799d27fd62b326290dd8a7c1b27f44c2b39a8e0e3848c2a834451f147a06589fdf8674983fa78f4ff71c48ff5895c622217623b2f98e0d880c1b209161730f787920f84eaf3618ead21fc952237887d2dccace2dc611b25e991d274c97a2744c6b31a8c8983cca5e17b9ce9647d8a66458ec2647603780da1197bdc91e83c5ceb05c82f601b8a8570fe1721fb4b9b73a8b9a7bd858e1569c3d73ae20273a9d2215b9cdd73ac55e1649ce9880dbf26fe85627015ef72e69c3215a9c5d2e6c59616285667bd45eb17a8de60e786a20e785ea3798c2a1eb943a2e68c7d87dc5f266761cf0798229246ce062468c897c7c0367c780913edc0d63cf8fb5763cbce0a55cef0c1829557fcd7e064820e1c48e2a14595fd038c19e0388241674ce326748ea1710c30a0cb9d8d702e1ce7109c0a1579ced710c58a1569c41873dd2671885667be61c76d788e27d5619732a8e69252c94a26e611b630993e3b0994980de0366318eba62d60373af8ec66505fc386580017c7e31a09b5257495a21a5b15edb5648c465e85d032f08c1a2398c5167cd9f273a9ef615c9ed967cd9f2748854e7c759f3152855a740533b1459339053ceb61a588522178ada053a26240b8e123838d8a4eaa27a02d9fc1053ceb61a588522b68d5a67c814e07ea03683659f38738e5e3ad869621499f287d8ba22ec8ca632ba11a1a58ada02d820229a8a76067994d846ce5e880869621788523589fc280e8a6629ca11a089a1c57f0cada1a58c8213f839a87c9fc187de1ce7f7a1f567cc21a67c61f78738e5e17fa1f688acb528d761f734a91f1873ceb61a5885e39ba36a38ca1ce06681127fd61cf3ad8696214a1ce21761df1c485160a09cdd873c5067f0dfc21fc61c3882939d262d0862e28989372cab219a8dc986fcaca2dc61832b68e1185ec05210a82c182ec05e0d680c181adcb273e831a71b4efb08482490f0c3c22304cc338c8ed239a415f1fd815e5fe43db33083d905bcefa05b604335f8ec245d50e335e8646438558b56286a5762cd9e3ac498b263898a28fa1bd713c0f28ea5c4719e9ab1703c58a163855a7039d8a8499d796fddc46713858e6fd603b1a59a317f0c6962b681a27fb86de363a04e428a0da0e6a2f61864cc733183dd68bce3e68b563f1ec998153dd63e1a953a74e994f544dcad244d5f2b2a3a3396a2caa26a25f272a4a3a102bcad602b5f070879f057afccc60f948d32ab88d1409c9c2)) (q (ReplayFast.packedGroup 6 0x1e1d6ba2ac92624528f026c689d655a86223ad8b6e26f92663528786523947235d8c4602188f63734787275956a2d0967e31180861e196952d0c18a2d08d4a1888d762349675499ceb652d96a9498d14a6c68eb62da9605452c9d61ac96ba5998ec63ad9eaa5ab49d7275926649a86761a19666498914a4f28ebe8a7948d4f2e29e5225263275926649a86761a08686599926245282564e052635998ebe498526b49aa45e499526b49aa166499474735f81921d1870a38a931f145961149ad2663ad94b653d52675ab92662758eb638c8ea63679b824f296663b186a682d9269499d3ca59992661a6931e4de53cb27586926609605275ceb64f289d61a3925a56e96075ae96ae3ae96bd56ed37a58f95a75ab94ef0969485275d4ee4f28eb627596664f286825ae8ebe4de966609596be1f594854dfd2564df54ef4f296665ab8ec65ae53cb1a6937a1a48a1e4f2544705988994f2d6664c7c2625ab528b4a289ca823528b59c89c659a526f098938149ac25e522526749996c23b196b5499cebe3b096b1498c2564df525b52d8009495c256522517701288e2024959a316508b110805281280d23cf8f9d3ffd7265d68ec63b0976288197653edcdba239834e31643cf031845225e8fb60f34f6b120a2a13a2d0ce3154d570c38c1a014a185349c4820bc4c4b2d18b4e3bd4a072fb888e581a0e10b0cc1a0b0456f2f18db2312413f281803e04f8d2615b8d55262c0b22624dd7354802d1b3c1a21b34cfb2b48d8e1a1a24d2bdcbe22208cfa09b4aeb84a8a29226c89a7c9498f3638ada813a136384498b2b6898d03ec0fa184e1c28d886123ff47c38ac99dd184c6124e787c2498a2091f0c7c239e8ad64e7819a2d49ab202da20a8de8bb6497a3ea3c0869650e47c32ba86121f089be375a2be87047c33b08aea184939e05d819a7fd80ca82d8af667790de2628ce21f0923e33996d12bdd39e05f926e88247c33b099de4378b8a8eb87c2495a21a81992592baccba5ed46134e78cba184926a882498f1a68201184d39e05d819a7fd80ca82d872e2ba8f6a3b08dca184898e497a21a5b3498f82d87aa05396e1184caea3da8af63ad89ca227939e056819a7fd80ca3388e8a2638e224228c5e1849f293dacf6a3ffd1764e74e8b2bd8aea272889e4e7815a0669ff6032a0b61cb8ec23728ce2263908a4248c5e4619f2a3a48d3a35c8d7e3a2979a3c0977d3a2ceb6053a1821a297712bdcaea3da939e05f819a7fd80ca82d872e5f18ec2372978e05397c12bacf6a272939e05f81760669ff6032a0b61cb8af670499de2bb8aea5f1926e721a21a42496da4618e892bdcf6a4e7819a7fd80ca82d872e43790862e29c862bd8ffe3a2917749ea2093ffe0b60669ff64e781763da8ffe03290de4219c862ba8af62728a9e1cb96de8eba21a495a04249e4fff03290de4219c862bd89ca2e28a9e1cb8ffe45d87aa497a21945dcaea2bd96ce5b98f0245d8d7e5b14fff3a297d93dae3628704dd7271979d372ceba2a889ca3729c86421909243791862d78aee82c4dcb2a88d762bd8aea45d4dab8f6a1164f140fb03e97c932ec19a62e40fb03e99965f6411f0848b8103eccba03ea3ce49b811d32ec0fa229819a37597bd03ee03228797d603e8daa45f8c5e047926632e926103ed7b682d9eaa3ad8a1e5f58dca461909222989be0669ff6032821249d97a2227898e33880fa5b74dcb35d872e82c8e8e38a8ce25e287c25b7411f2298ace0474dab87499962d4a1b64e7817600b92d249e925e84e925932ec2127c9815a08a499f02a802d226d09a4218a0d21dcc76511478387aa205121c48632e999660781fa36a94ed07ec1fa1218d861e08cba4a2a20a4fb44871e097f6121981e21d8486607889a5de448760b87825fd825e53b8486602471f3b087525ba44871e097f63b081fa35c8a827fd9fd203c80ee1cb980e5ba96fd07ec7825fd899e6078ffe37294ee5de899e60787825fd81fa60a8ec64a28ce66af980a6008f5660541fb37294ee1e097f64a28cba0669ff607e871e12195a61a6a20a3da448713780ee5bf41fb0669ff682d8782121850e0668ada4a2a20a07e471f1c78cba6ae98162b68dca53b819a7fd899e607928a339811e03c980a70da1024c7471f32e9aba6058ada37294ee0669ff6267981e1e097f64a2871e5698ce604780f203b980a70d888a436850e4c7d80221e9eb91c7ccba6ae981637294ee066899e607869a1c7a1823da98023ad815a863980932ec99e32e981d3ffc2624f24dcb267981e36ac78256e499f1e097f65de889a21dd3ca36a977a21d912e60b4877287982a22693ca2d187825fd928a39e8ebe35d8ffe5fb8e3e6e1815a370872e1f096fe21da0b27928aee33894ca603981627c84f2267954270f4877287982a35d87825fd8ebe22693ca194917e460907a4348dca9018d3a605a3967fc84f221d8cca26f895e6024fff287982a1e097f63af889a4f286524a2a13a46090d29018ffd226c782) (ReplayFast.packedGroup 6 0x24f89c62cb815e55889863388a3228f85a257d471f01f88861c796b6591923a5a58aa206c8f023f49ff662e966643780ca5a8908664e967e0988ce64e0471f20b807e35d91465959632593a3ae06c8f0257d98ba599871e5945147451872e1da9fd254d81b257c514701f96ae0578e2a82c918a3eb8aa23f4963648a81b23c09ff662e96660329682372826259a8ce64db4fd3057941a27189ce3f4963a48b966e3c08ce659982624dc4fd335498ba06c81a6487802d221cd7a01f815e20b9236221914621c923288a9222489922a3f48aa238887622cba25e48b514716a914548dc5aa48e91478709145221caaa20b8d7a01f8886870807e35e882e2aa9236221c15e48ca22a488922a38887622cb888548dc5aa451c82e354821201f815e08a8e266ee8dc20519ff603b87e21fd88d3005968d20bcd520848b5238f92d26e1a14a00b83d327f814a40d407f057807e0f488d220b8a1e44b91465ae9236354a1c25a3962665e99ea38996a9495d1864248a0d451cd7e35e96c1234c07e59046673598e690f4d4862878b56199428738c83d101fc07e5af8ed238c82866c69666234815e0549485234d14684c88d1451c8d26c699965998a1e4df48d328796c101fc07e234937a451825659985063bba371199c15e199472b2cc8729451e3ae52148d38eb9486287a1b62344b230c19e85234c15e43096b9199d6ba026968d01fc8d2451807e599a1b64de407f5808da680c882e2aa937a5a988a655a9892277866601f969d234c8d2287958249587f6560815e4309485234d58258096663bb81be28794b680096ba52d88d235d815e518947e51a865e901956689d48d335d94b6287882e2cf8b56057818a0268b22056961a23496852c8c15e08aa3322c8821639aa08a56edc0a58648d3352865e234558356096021c88a1e20b875259696ba38a8d76713969e409968d560cf0259950ab42a8f5f06385163d7514728796b9373c19a091824231ac0ee1f84ae70669b6920be03259d47db1f6953514dc48e1228ef9057c5360578eb62da9675057c15e5af882e3af96663ad853680b8a5e2968a4e2db94b67aa88c620b8da62d196aa74c889231a9892373482f20b96b91e1cca62b9a1e5057c536057966638c8eb680ba2622968e6e557913d057ce3214d882e2d187863ad87f67aaa02e80c8a4e2969146872913e44b95827bf848a33f84ae0579606399a43687995ba2ff83a5581c7867f895ba81c83a556ec78662488327a155831f7a02e2968a5e5398a4e52d8b4625a8b265608d122e58bae329a295560cba630d915e186482f85985350f0e0760f0463320b9e7d14dc53656096ae18c878605396663b0923a91855a7836861949bc79e003459f3f8859d14dc5365ab47773fc9fd514dc53659986323b0926d183c7761d895f514dc53616a86321e18eb6217885256096ae4de860e589862e569965a1fc85164e7946e2d6812e7b555a716a9a29183d37a1ea95a514dc48656e948618c87863ad87a206c908e14d885a093860e80f96068cea08a38356cf150861556ed5ba5ab558318c9605423c78e21446335ab908e5b396ba599a26e596963e52188a25809b1a1218e321e18eb68988e6e5898e1e3c697b218c851656056cf599814e58f96b352195bb0969379423d6ae2d387863ad8ec65ae8d866e0a20642394861f5a44e56ea182584c2624de55bb596964248d8ec65ae87863ad8e1e58985161899a42084a00e17f82623099a324de508f09796ad31ed08e36c8c79560c8a277d841e1109e72764850a366526b009802a06ea3e9499dd9e0cc9d7d436e3c26ba509f7609bc21109dd51cac87a1ca4cf3588926a4d949d727f89f22c59bb91e1c78642789d655a8eb66e08e3288192661a5868a0a894f633c850e59990da589960259082b671a9c0e7604cf31e192663ad909e2b6a20638c8d8633f8cf25608e0a3ea8e65560d23617f54f712b9985499ceb61e1909e2878e32499867e0a19a5e59952673ad89d61e1909e1a7a20638ca26235892654f2c5e2661526b0969461499e1e639b509f3ad909e43a8785427d09e59996ae3b096bd498c1e6806892d452c262599509f1e186964de95a61e1869648196be4de878619f96423ad89d64278785445c86a70990e36a9939d427c18e35f867e55a960248d96260ad8776445909e3fe965a4608d52308939e0f58e2a14582ea20e946e75c8e921089d79427ce3e1e582221c086fe4278056215a1468e84787498960645290e23108786275956a3ad88a2660963e366883a624926a4de80b623d9049438c78627590e21a841df07a81de2a150e349890e25ab4d9b0bb9986366913d438d262581a26234e89d6499878658f960255a96ba2a8848652196264389582891526b49895a5499d2622289605498ceb61e189d67aa86a9373d56a4de968e021887a2d0c12a6db4787452867a4de96263ad914a6c68786056822a2c88e6e39a96062fd94b622547874529b1a1e1960523de0c68298e75))))) (q (q (ReplayFast.packedGroup 5 0x12182665b74a3f28f87aa4e541af28f87aa06b938646887964e28dca1e887b23d2939e07e946e85f938e4ce88ca271939106bcdca1e587aa1ec8aa63dc81ae5b996ca8198f4a46296d63eb8e8650641af1ec87aa1e58dca1e8862e3f492525c885164e781ae35481fa51b8e261c4800a7b44fd31ea87963728f721cb8d7e09992463548f4a4e781ae389815a00297122178b2a5328eea5c74f733ad8dca1ea87b23dc885e3f490aa421a34d42ac7aa1ec976a421c69206b4fd33ae97653dccdca3d2c50a06b4e8726f89c649388ca5d14dcb1e8848528fc19a28f869686e8f128824a3f06687a21ea87b21cb8a3e5c197024909ff662e8ce63d280ca5bd96f237296f928fca3e1a381ad28fcf12882a20e06b46435da8a1e5d742eb6b3831671c41af06b87aa1c78b9e47f82a61ea8796491802a2ed9f76877923d06be1c228f8d7e16a87aa35482ea08487961c78b5206b938a55c86424e783d684b829e5b29bba275815a51b970e5c4a15e0518b328fc904a54f8e8683280193a1c6da53185624f6955a5c78dea37c885d06bd39e084829e16a87aa1e5871e51b81ae0f596de1c485167379dfa0faa3f279d4a3f1e587aa1ec871e16a957e5c8939e5b9946e1c485160a0829e7374a33691a13e0f7482f2d480ee8529ca6505850620b8b162978a8273a8ba230d83e2131482f03ba14a14184ba45584c91c7d63e07e460f0e8a2820ec45cf1d8826735f90aa81941fb5af871e07e8e86183807e0578d7e1d8a0664608ffa09992328708fd1099c15e08b882e18485ce099922a870936d173d22e8709371099cb2e145a0664628fae46190924608ffa1d88d7e271893e65b9ae628e8a327f585c61738986099862a89a8f063dc4613184936520bc15e819918a3eb91823fe876235f8aa63d7961e65b9619183c82e01f965648896625939652870936a28f872e54d860d28fcd7e05796ea28f95f53a1c1fa20b8d5262e80f20698efa1cb90863a1922200b508762e81a6354923a00b4e8762e819a01f815e35fa0664608ffa3a18fd34dd8f5e5884e873a18b2e5a34e8762e81a60668a7e03c8d523a1919e00b4e87057a0664628fae2a98b5e26f89ae221c87200b41fb22181f928fd206452488701f96be5ab81b27fd80ca3c0966662ea3ae354807e05788865a4922a57e96822ba8ce25a187c24a28ce6098936d221c1b27f4872e7fd80ca62ea3ae20b969e05789c6221908642490de461941a28d96ea3a18e2a57d4887) (ReplayFast.packedGroup 2 0x2ad8b3a5cd975623b9741099c1ae1ea82665d64aa7389800923bc9c222789ea2cc887a3d0907a7ff42670998eb62da94b67138b3e28f87a21ea8a1e4508a8a2db89be12197625d197525cc973e0638d7e27a889e21e8f4242c8c5e419903236c88ed099c7961ea971a28f87a21ea872e)) (ReplayFast.packedGroup 1 0x1af28f81ae1e887aa1ec82665c186425d7818e35e8ab271391425d28ac6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(1,14317174956040),(2,28504847017),(3,15828877659785),(5,15410374416960),(6,62248169),(7,185125),(14,17074301029544),(21,25550470798),(22,26076585609),(24,4439367835569164935),(31,115244),(32,17205822317727),(38,8812358572575),(39,7516303142908367898),(43,27017947271),(47,4474656107748732052),(56,21381067399),(62,41759284),(63,14251011679375),(64,14251015873679),(71,55918233),(79,8053618664981),(80,14321480457864),(83,33470886529),(84,13211351155231),(85,12252775786643),(87,66092),(88,11971014608316948),(90,2272956331814239162006),(91,397288140450902393228292),(92,26757124263),(106,4440069733091471014),(107,25954172462),(118,1182684710162629171785),(119,4439367421650088597),(124,24736245896),(126,66666028),(127,7084723748284552),(129,29851475115),(140,605636477998175472085530),(142,10066995192540174),(144,21381065870),(145,25543128214),(146,25543128206),(147,25543126158),(148,13078081645710),(155,20075359784997),(156,20217631100425),(157,10278584881795109),(158,67233940),(161,17626476696264),(162,10277415978813956),(163,10280715588489253),(164,34273574554),(165,10280715587439108),(166,10280715588487684),(168,34425360549),(174,10347922430381574),(175,10351222040580135),(176,2165429058339360262),(177,10351222039006726),(178,9024755786931371),(186,2996169743511343652),(227,61164169),(230,16042291978889),(239,17486885510315),(240,2272956331818542517910),(241,10492439491008010),(242,151305),(243,2003333352067440134),(244,4511423431910697619),(246,33737497771),(262,10384342939601924),(269,1921456566119264700936),(284,62740135),(285,62743211),(289,93238),(295,51217080),(297,62740111),(316,59091664),(326,14311925762056),(327,22076165223991),(328,13449243308357151),(329,66974433),(330,2208571990145612206728),(331,1182775522677467684920),(332,310085877799219447712748094),(333,32124526239),(346,6486178573613109),(347,12675254495530056),(353,16789579000341),(359,7516089696315008020),(360,605636407174237379394619),(361,2183831177381321289),(365,1803695023932328452),(366,219935),(367,10911423485731878),(368,7858783027546153),(370,1465023086456757464880662),(371,4512334934207001),(378,8706577228193417),(382,4295322534139759758),(383,17144094510274),(384,16998722261159),(387,1700385279739406913670),(388,10939429574680),(396,6486036423407664),(409,34425402069),(431,8316592448919611),(433,4257390680574286350),(434,11052161512006698),(435,8668230683808409),(436,10281334062729737),(437,6903811391202546714),(438,8315629300906029),(439,33468265108),(440,16036111404687),(441,4511425016226477739),(443,17626477220583),(445,25550480554),(446,13479879285156878),(454,17137095488148),(455,50675244),(456,49114783),(457,215893),(458,3102076522762760),(465,2290119656869751327),(477,7444102815021820438),(479,4582213080711978536),(480,17556951106735),(481,32140270766),(494,2254762350482360162346),(495,3465321331036290591),(496,1182883326286264049166),(502,66936479),(513,65389249),(514,25549692993),(515,2310319747458951702),(523,6803664987312287),(537,7614420870303879),(541,8775229331034760),(543,5840507096467247620),(544,11406619797654020),(545,53290118),(546,55677125),(547,59871429),(548,34415415493),(549,17075375818964),(550,3876132708717076),(552,66945711),(553,59089049),(554,14319735619214),(560,1163827537165161588665478),(562,14321485176991),(563,4620675243831819439),(564,15410374410284),(572,5911824375046506504),(573,67195045),(574,16240626391589),(579,13766475698764),(581,61180553),(582,16040818209448),(584,4617465059609958953),(586,15970888681608),(589,8177645703238280),(592,6777925766082752053),(593,8951007958294046),(594,16386830994574),(595,61447371),(597,7519155002404807706),(598,8741761734501016),(599,22829382801988),(600,64072345),(601,2365785725809344235714),(602,62758091),(604,4620673869442284719),(608,19869602951177),(609,11757088458443790),(610,33464595094),(611,2365676932837903519897),(612,11759150042745870),(615,27028694153),(617,52792978),(618,16383207118022),(619,14321487285390),(620,16383207117966),(621,16383207115918),(622,16383071587470),(628,11829587775361039),(629,108184),(635,26082616457),(641,32810306196),(642,55932569),(643,22967089928777),(644,11970670340647444),(645,4474127651742705182),(647,127713),(648,17625670316183),(649,29046966420),(650,65383060),(651,4474126001669980730),(652,3429327724725744786),(657,10280715185572361),(658,26082621065),(681,13357531091590),(695,7261187830225472),(696,8741143252119672),(697,25144671897),(698,33476150406),(700,6556823548625471),(701,1515747497146862084),(704,7786519121491432474),(712,2143143161478819106341),(720,8177163029219336),(727,12393708111573072),(729,59093200),(730,67224265),(731,67224272),(732,34418827417),(734,26078423686),(735,13449243308617247),(736,55915673),(737,13449243308622391),(738,211839),(739,4617676165844065837),(742,16791486146613),(770,55675557),(776,50953375),(778,4620463725288195256),(779,8213862748890262),(786,34559082176),(790,24755145314344),(791,213845),(794,4582425771281825423),(795,8777570231616681),(796,6777926182836940856),(798,1583184770618934664924228),(801,15283958404762),(802,33347178664),(803,8739490763428382),(806,15829951401609),(808,7786520223157097514),(814,54345369),(816,66971873),(817,53304491),(820,12814753958238252),(823,62217387),(825,27028700825),(827,8988677133934274),(828,15414409062444),(829,586198708991077369474012302),(830,17625659043497),(832,25010137131),(837,34154060974),(838,32126885035),(840,26084189327),(841,8424894209543814),(842,51216927),(847,27028697748),(849,27028713625),(852,81543),(853,1895035234691074575),(858,615297792763613276417637526),(868,4620674420012319934),(869,2292092253344393748),(870,9024747194634407),(874,1182642926832506879944851),(877,9023997977327673),(880,26088128149),(881,13238136269230136),(883,4582425427141538969),(885,50937490),(887,8777774769468054),(893,17556950844057),(899,17625670340792),(903,32932195507),(905,55936134),(915,54105771),(916,65887403),(928,1182883750152165175352),(930,7336089547271344168),(931,13449243307596862),(932,13449173917031486),(936,17626477227246),(937,17626477227198),(938,17626477223102),(939,17626476960958),(940,17557085609150),(956,15418974089280),(958,49888910),(959,20553712293928),(960,50687647),(961,203559),(962,8354456611933320),(963,17556947698329),(964,26223145113),(965,6795936312805322800),(966,31858449579),(967,20280848440360),(970,203529),(971,207625),(973,199439),(975,207631),(977,10280715587439113),(979,62223531),(980,48846501),(981,2310106995454415413),(982,4041145052993441823),(983,5588619562386745881),(984,8283611403474586),(985,211743),(986,16447755603590),(987,221983),(989,20149716407823),(990,201509),(991,3176525669672703001),(995,8988677133927599),(997,4617957640820780597),(998,16317849112744),(1000,188199),(1001,16455825723560),(1002,62773993),(1003,220001),(1004,32805857988),(1005,12674428244881929),(1006,33484286612),(1007,217903),(1011,17557083483807),(1013,17556546614943),(1014,4293623424367744527),(1016,213813),(1017,215861),(1018,548644650502140644844564),(1019,7261749535613498),(1020,211767),(1021,2181821884297139231),(1022,215863),(1023,8389299535413806),(1024,17623921838274),(1025,34276195990),(1026,204601),(1027,211771),(1028,213819),(1031,222011),(1032,25951813174),(1033,1173570162493812407343),(1034,199487),(1035,67233979),(1037,4511425014209797274),(1041,222017),(1042,8174891275718697),(1044,201541),(1045,203589),(1046,207685),(1047,208709),(1048,17626474054331),(1050,9023990740877365),(1051,215881),(1052,25028816327212),(1056,24606225044),(1058,1838984329988414986),(1059,17618139181239),(1060,217935),(1063,3176526907431739439),(1064,9024343210295991),(1065,14871915500168),(1067,2346201392622937601567),(1068,7444104811786046486),(1069,7732335187937758230),(1070,295536007888346133676176406),(1071,7613663746273928),(1072,25803420191),(1073,5931036075014788122),(1074,31869743317),(1075,208745),(1076,215929),(1077,17074032593096),(1078,2996169743513440806),(1080,28505357976),(1082,67236577),(1083,8597653223927861),(1084,1102436881185352412123286),(1085,67234035),(1086,26078423689),(1087,5552520602782034452),(1088,13288006053552),(1091,185137),(1093,33471413912),(1094,50949783),(1096,17075377121445),(1099,66962079),(1100,34274623126),(1101,9024342274187465),(1102,15829951401615),(1103,34426711278),(1104,59093185),(1110,4620675246245375655),(1111,63530651),(1113,10915478337514015),(1114,61182149),(1115,17626477198519),(1116,67217605),(1117,2165426927223706116),(1118,34426707134),(1152,1182775450175730380841),(1153,50683551),(1154,17069459198105),(1155,65661171),(1173,26334344288841),(1174,17622435721897),(1176,2263913103147229590165),(1177,2143143165740500405285),(1178,4439367833563511960),(1179,4150115391020027529),(1186,15420027608620),(1195,8810276530517658),(1196,27025825415),(1200,14183106921041),(1201,29851489467),(1202,1903155066357981917199),(1204,58295995),(1209,33350343380),(1210,8177439543233672),(1212,62233803),(1213,4088820295309897),(1223,295535712162958065968365078),(1231,59091649),(1232,16796193490054),(1233,25952604724),(1234,6415121025106489),(1236,605636461956373033807925),(1237,11977607111192),(1238,7892857121956397),(1240,17486886589102),(1254,10351839844781577),(1255,81556),(1257,8949636802314815),(1258,33200091784),(1259,59089089),(1260,4617957640684987437),(1262,8812203231255706),(1263,33350342356),(1264,16454885153966),(1265,17211334433939),(1266,8422215225266343),(1268,32132138670),(1269,8947293216883224),(1272,55936159),(1273,12393708110518857),(1275,8989090515071636),(1276,15410374426655),(1277,33602234005),(1283,7444104398663094806),(1286,12393708110520397),(1289,1182883748497923013679),(1294,8953906156130998),(1295,2346093309130715192360),(1296,64346858),(1297,1984579946863159833),(1302,13449173369910831),(1307,25012299413),(1316,67229844),(1317,34271477401),(1325,67224277),(1327,3826100226458150942),(1329,4257672983957496877),(1330,1182775521026579378708),(1334,4475464935981236275),(1335,12806291744286),(1337,67224271),(1339,21231851545),(1341,16449638322343),(1343,46484105),(1346,1626381700530844226084),(1348,1958964517782580133918),(1350,3573301278731210887),(1352,13238136269205017),(1357,49897119),(1360,50937495),(1362,23932512403),(1366,4403828865614538797),(1367,64347885),(1378,17067308298292),(1382,185097),(1385,2273369605663295614101),(1390,4617960126551201836),(1396,7261750340919872),(1407,1172487221121784240671),(1412,20426555948),(1418,15828877659791),(1423,66945695),(1426,6777925770109284405),(1431,3470297994296363876917),(1452,21246296620),(1459,2273315703342833151122),(1467,1774244524733012934190),(1477,4583551325958077983),(1483,50934423),(1491,3573301691450724487),(1501,970295055908100901892),(1505,16383071558791),(1514,17625533238440),(1518,473585201443758029317548553238),(1524,17556937978518),(1527,3212767074552666661),(1529,8316592178887725),(1530,14317183635591),(1532,2143575159334322085929),(1534,8738942885097529),(1540,10315903189158404),(1542,17484853358718),(1545,3428939870628241453),(1555,17626474054327),(1557,11566118388264),(1560,17618138128041),(1561,4620675243831817903),(1562,67239660),(1563,6203733590430247),(1565,2365368574519478876717),(1566,27836124337),(1569,4583551739885551135),(1578,2291113995375887548463),(1582,54345366),(1583,33350330563),(1589,1201753501491362787572889),(1592,8174891812573229),(1595,13758009481285),(1603,4403828865601927213),(1607,8952251372601934),(1608,67226309),(1610,17073763371081),(1611,55937177),(1619,8811376984818822),(1621,2346201810574659575327),(1622,8178123507044393),(1623,26078422153),(1624,4617890172271352362),(1625,12530342776463),(1627,12393708110519885),(1630,24467534393),(1632,66945726),(1633,16448428265639),(1635,15348110280749),(1637,66962073),(1638,16797529622581),(1639,31320526473),(1642,67224241),(1645,16036111405223),(1647,16247773284397),(1648,33612727962),(1649,8177645701632135),(1651,1774244517161117179423),(1652,926642241372803489865688111),(1655,24206461151824),(1658,1182775520544474558517),(1660,8597655107201077),(1665,7860431487017005),(1671,14869485398152),(1672,1903479537740120342031),(1674,33470903990),(1675,7825387244313754),(1676,9024343482921113),(1678,31860293291),(1679,34418286657),(1683,33199580821),(1688,17209720673429),(1698,15421669438041),(1701,17209049584794),(1704,128165),(1705,28505354389),(1708,27026076310),(1710,65383065),(1717,17626474052795),(1723,28636704409),(1724,2273370874297187904661),(1730,1921998196476869644842),(1734,66945719),(1735,67229851),(1739,8670639898856598),(1741,9024336356532399),(1742,17625667178168),(1743,2180901626364667392041),(1752,17626474052791),(1753,2365369278208000687145),(1757,33476149943),(1759,2310106995455191572),(1760,66974398),(1761,95892),(1770,4257602202076471341),(1774,28494606482),(1789,17626476696232),(1791,25952075406),(1797,9024343484254936),(1801,65383108),(1803,6486178581737525),(1805,27701330513),(1808,4617889892538796553),(1809,13838566896278),(1810,17626477186711),(1811,59088543),(1812,25953923247),(1821,2143575159334315774473),(1838,166665),(1846,1700312796001369877042),(1849,11439874102266884),(1850,2273100658525699920039),(1851,5263726725977360900),(1856,6489025786398395913),(1868,30254662313),(1880,7222133280271),(1882,4617890167421950501),(1890,17557083487415),(1891,10281059184822788),(1906,1182775522677465837588),(1907,3908838473093135),(1913,16385489084046),(1919,64334021),(1944,31856088719),(1950,10280714513697289),(1952,17616928309313),(1956,26749511816),(1962,67224217),(1967,27295046827),(1974,13766475698740),(1980,605636407631978352910398),(1981,4439755275991592073),(1983,34284596911),(1985,41756302),(1991,1299467443392221702),(1993,23376050819604),(2021,8354663845941896),(2024,34275423914),(2028,8388202042303630),(2030,10280714513697284),(2031,32528492181),(2032,20969114578953),(2033,120485),(2034,8739562706776724),(2035,2364142396675182580260),(2036,49888918),(2037,5588619768545176086),(2038,31451860623),(2039,121575),(2040,17075374771400),(2041,17140319064710),(2042,25028545501227),(2043,33468265096),(2044,64084155),(2045,41757838),(2046,16383207117454),(2047,11687544483519044),(2048,14594482204312),(2049,13837351070856),(2050,50935430),(2052,9059459267657919),(2053,101029),(2054,64326293),(2055,124653),(2056,22860613667),(2057,20493313791503),(2058,10281058111080964),(2059,67224280),(2060,115401),(2061,17488091906177),(2062,9024343482925721),(2063,31319215759),(2065,17073763356869),(2066,10351220562611727),(2067,17625667169945),(2068,25012299429),(2069,62741675),(2070,61186757),(2071,7155734524663464994),(2072,32529540757),(2073,26268053304887),(2074,2143143165754999853604),(2075,121509),(2076,125605),(2077,4439367835572841607),(2078,53310635),(2079,203557),(2080,51728549),(2081,199467),(2082,32932193938),(2084,4186813861750706311),(2085,61165733),(2086,9059458193916095),(2087,52529829),(2088,61170341),(2089,64311461),(2090,33604335282),(2091,60644523),(2092,13449243308651070),(2093,49888921),(2094,13766353039497),(2095,156455),(2096,32812947635),(2097,62214309),(2098,16318115456154),(2099,199463),(2100,33749059778),(2101,6904022703862214704),(2102,32932193941),(2103,8177645701639816),(2104,59877573),(2105,2291817406919859064968),(2106,16447352950415),(2107,4185333223974271023),(2108,2273100658110023945879),(2109,119461),(2110,17487424769198),(2111,4313690218268815022),(2112,64327877),(2113,25145463962),(2114,406647532196763038366969139780),(2115,8670227180917398),(2116,6486041818647176),(2118,2346778983819370078735),(2119,25684173479),(2120,32125832847),(2121,32931145365),(2122,28639308422),(2124,66940575),(2125,16867604926632),(2126,26267917517371),(2128,10386619027722280),(2130,49110687),(2131,10281885027553317),(2132,28494080647),(2133,56966798),(2134,15971963998856),(2136,4439684908055106198),(2138,14869485392006),(2139,10351428197436934),(2140,31457640107),(2141,26079997574),(2142,10351221367918095),(2143,54887583),(2144,9024343486066841),(2146,33736451730),(2147,4510276845343252),(2148,32931145362),(2149,34423823083),(2150,49903274),(2151,174925),(2152,33474581161),(2153,17624995580098),(2154,62245035),(2155,14321487286926),(2156,17074301002407),(2157,59081369),(2159,34425127632),(2160,50937497),(2161,4618591518413066812),(2162,34418042043),(2163,24870728329),(2165,10351839440555526),(2166,9292596612697092),(2167,3212337233555380777),(2168,17074570515112),(2169,62773988),(2171,26078424712),(2172,14868144796296),(2173,17005032066697),(2174,41759374),(2175,14868147417750),(2176,25549422234),(2177,66974446),(2178,26079998613),(2179,24740442772),(2180,33464595092),(2181,50931846),(2182,13355108344975),(2183,27834000527),(2184,32939020485),(2185,15419100426829),(2186,65635999),(2187,14868151087752),(2188,16383207118025),(2189,17075374756039),(2190,9024343215819448),(2191,2291816842317275678856),(2192,16036109831814),(2194,62230725),(2196,34275423922),(2197,34410422329),(2198,8531073870448834),(2200,66971841),(2201,3753896878680609340),(2202,20218434833935),(2203,66945723),(2204,1483949446017396906406933),(2205,13449243307570735),(2206,67228389),(2207,4620001234596689965),(2209,27025822361),(2210,128660),(2211,12674015933009960),(2212,26944623630376),(2214,2272396757705651740310),(2217,2346201817042747686455),(2218,10351839440555529),(2219,6768202503454263),(2221,66967745),(2222,25550480538),(2223,27970078361),(2225,33470905528),(2226,31466037963),(2227,8385998717801095),(2228,5588725115503012377),(2229,15350261967935),(2230,13288005787801),(2231,14869493527176),(2232,15350127750318),(2233,9293627406422532),(2234,7259960421178920),(2235,15347841293864),(2236,16035036089990),(2237,8668436978558105),(2238,12530342776457),(2239,6874167943152192),(2240,16448426692230),(2241,17488091873844),(2242,16448426692233),(2243,1201689695196010413642894),(2244,33348244136),(2245,16317848588456),(2247,5569589186680862),(2248,17063668138521),(2249,17063676538977),(2250,29980454977),(2251,4295282735464603167),(2252,34424858789),(2253,8739145008595487),(2254,8774197058561174),(2255,17140997254809),(2256,25009398918),(2257,10317281478887464),(2258,6977933679333511),(2260,8953903051244078),(2261,8317831813843536),(2262,62236869),(2263,16036516155014),(2264,66946719),(2265,17625656942761),(2266,67229883),(2267,17624046330027),(2269,30254925972),(2270,15969947562632),(2271,4620675177537438361),(2272,33345082051),(2273,17482581367950),(2274,34150391491),(2275,2365440418530687476269),(2276,8670639898832007),(2277,32808217284),(2278,54363835),(2279,33484286660),(2281,8213794830496393),(2282,16656067552917),(2283,48062111),(2284,4401999414872533555),(2285,285798432680011038290380831),(2286,13288006313114),(2287,27836125871),(2288,5851883828957705),(2289,29039088281),(2290,109209),(2292,7614420870335624),(2293,7083486392946823),(2294,12252776573075),(2295,4618171372370163753),(2296,4620463725287408824),(2297,8989227815886503),(2298,16934844335766),(2299,65893547),(2300,23798297750),(2301,14251955674760),(2302,33347719848),(2303,1700385279739406917256),(2304,2291601657314299973782),(2305,6777926182828798005),(2306,30249676976),(2307,4584398230452530326),(2308,2051487103507484191878),(2309,10281883818543625),(2310,15413589082655),(2311,17069317870156),(2312,3519573983679004736),(2313,31998186126),(2314,8390192083587719),(2315,4185544952321740935),(2316,15416541872689),(2317,17074301029576),(2318,6777925769841639991),(2319,4617465059608910379),(2320,59091663),(2321,4601497214798884487),(2322,17626477223095),(2324,1921997983236976035849),(2325,34274628767),(2326,7892861567431208),(2327,59060865),(2328,33471164569),(2329,26088928927)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31288,get4 s31288 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31288 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c8e2220520b5f2828257851cf2a0a0f1472ce4a61950e32bc96ed2f6c75e57f4bd301090e104fcbda04f474718987452bdc0422bd42cb36782c921fcbd221f51bf361a37d076cb2e07643c70fc83c523bc33623b44672cb846546ec4ae4f251af8e180cd468e38a033519f125962a2e89fd92a5c9c28ed49432a58941466c0a65fa47bf1d587bd465e2e20be806e81d514b30c837649b999d451cd8a30c9a31438cbe2604826d3dac05e3da50678d692ea892502712ca0e90f1c41e03183c52c8c2826b29cfa0c99c6d0c8d0262c8a06a0c48322731502740992660ca833a761502771b9c6a0d19c792c8c3020c38b213f5cbd679e4fd338895e513ac1ce19b42bf13aa0be0af47971e580f20154f4b1a58ada87c4f4391790c1042c09a4b640cf3d280ce0428da63d087f644590c13d0cf420334f4b4198fd13d0cd2a4ad4223296913d033c0ce4a6822247c4d1f33887523a349873f58a8244c47b740991e11b3c26247841bb1a3a1fd042d14a3d280ce4a5810a3d0930d042cf4a04292aa43881b9042ce7a3d290e247b80ce4a593124b88bb22ea80261d586ce45192d20428a0226146cf4a19272189802a2ed853e08687f639e8b9e48c82ae1c58e3e4b486fe1c19a5666687ee11b8dee68f410b1b3924a0428d1e8cb46cf36387b68cf86ce1a29a5a484864e49c514b2879311438c0ce4c48f4a28782224a5508709891ad3d2cfd2088931247c825e4ad825a3d291c540cc79271450270989195401c67e1e3a2c53f4c0ce4a64f433928b4e4214f1309792b9261c21a00a9bb9033c98634a80cd374cbb62e78d6e8984a1b78a9dde1009c991ecceee4508b6e2979031033d1f21eca3622618f020338a1a1aa8dd1388e45a57a4dd31278985286c986286886a4388fb288a8e5e1ad802a2e78026142849e8d093460ab81fa1c486d9286c98603386b63748a1a002849d286c50a29790062ec9fd21ea83e600a8bb63c085462e7a22a8a2849e28681fa4d18cd60ab94c655685621b64dd33c086aa12747b31ad802a2ed89863c085462d480ce21a8b9e64ba0b606687b23c4a40e00281ea0aa8d6e2e69025261c0ce2618dd28e09305374cfd23888aa24ad8ec626192e24308dd23d0996e4b74f434378b8a84e82624084dd32a88ec621a992e02d8f428de8c42409865645290e64348dc63748d4a35e9281452d41a67792d5409c0fa4754fd338892b63b1898603392e2098825e3f49196408a3ae38a873e468942646e5023465a3624734fd32b5a3c64824e5780b8e5688a49874ad80ce2619026452930a3f49021452d02621a992e4ad89864c192e203391162a8914a65b826246e514b4378b8a84e8262473825e8d89195445d1164c4502726192b63889026445cec64c150272618e224b393064be92de3d59275388c0ce4c44aab09891c5261d2b6445914a88a8e2203392e22ce886a4b393124c5889e2aa8ebe1cfa13a35d9182461918a43490924b7893e2709026261924e032a3ae7fd8486061a43a42d8d3a27aa3964be514b4458b564ad80ce47c93124c58ebe02692dd445d2b68d89996471825647c502309891c93dcde3e7ac83f27e14ddf03ba1f931ac25e47a4abf81ca395272cf0240841db2a381d91f0cf02173928506ecd2a47b40cf1f080ce06e849e1ad8bb600a8b9e19f8692151928e48582aa49ea1de48e41bb48b8b4e00a80266c6a262127a36206e8ddd1f0c0ce45292be45287c24a7922e46c92e221a92a2709a2064a9925e33694451f0d22e2b48d862d39b82881a3624f487d249a40cf45280ce4ad461f31a9fd1033c0ce34a91f2481924d119cb3245140cf39e922e28792e22ec8baa1048ce2347911647080ce2d4923e032846619f81b23dc861e2af8ad23ad91be46d89ca1f04467338876a1ad8bb600a854646a8d7e51691863ef919e2ec86b610483e61199e020ad85b2145919a4d19e1548fcbb21ad84120f98bb600a9bfe15191aa4679e0214591a5033cbaa2ec841234786b60f9922e4b88026465810a0339bbe467c3ba467511739e8baa2ec841234786b64b88ce21da922e0099116042923e2ec84120f98baa00982fa1fc9be67718442791523f3388bb21ad84120f9867e48f81ce6f29e16110841e768885a7a3523f33891162ec86b610483e648f9c226e483ba03391d148fdb766a9523767c9236736856948dd9f215e856948bd14a3d292b5452d14a48aca1e4c1514b452921f09791f1452e36245291c62d487f61ada33e47fc19a82d8c6b31a9ff5455c19a5f4514b28782624c1514721a9c264bb50ab1f59b81421c21a670422338f82212afcabe363a3e941ec21a1f94a272b08a25088cb5208899c1419cb464b450330459ff5216cbaa009850640c461f2ea802636381b21e8a3ae187885a40cc50a0bc4fd321a992d3dccd8e2d481b28fa4f4b1a58f113d0c9be8af92c13a1ccb27f64dcb1ce988d2cfc47e58a4ac72fa90f128fcd8e3678ef523bc58290546438018ad683742670e1a0a5) (ReplayFast.packedGroup 6 0xd88e23159106444a0ce3cb82c6025862e5e9460f010829e662458f01094fe66244eb306a1790a2cbce0c382890ddc4fa09880010a2cc1a314425310b9399091cc260dd40430108252293812e2d9412327c9245010c4ea654803204880422f78d3a0948b1227c99ee39c858e8d6829667f8f8604b81123cb9a0265a88de8b9412318382fe0a2824609481226798b122998dfe3bd850e8f999ca0c28126654460f682833e65484eb04982510a3c5e28be428b0108d3a2c48e69091c04234e825204899e62c4884639a4043094804209181226799a160a29a0a27c8bf627e8d6e369a35a67f8112049996a654833e45d404348f80410a2c9fa27c8bea37c8d6d010da160948122679815e686884637b9a0e2f589fa27c8d6e2fa8c0201f9a0a0a299fe0109a0a0948122679815e68688465998a62293956a7ee83920d88f86654892e6728f2e238804e59c8262025428b04899e62c582fe0cf86b28739951094d9da0949a0a0cc99ee10089f204899e655a800a2089665094d9ee100815e686812267989fa27c8dfe09499ca0c0956a0e7800a654966600c87fe67d828a684842e4e68f923de9fba8538bbe35b9a150a2ce9e01f8ef5094d9ee10081226798b162c4837255a832e654999e17885d667d8702678855a1ae960d048c4ea672923667b81226768816100832a094828a3e08f7a4028fc613984120a3996a10c99f6599956a4529952075860d0ddc9fa27d8be6896428f30c99ee67688161b8962a16a837619b81d6654428b04899da0ca99ee10092360a2828e0918bd6683425304899da0ca923667b84026828bce0a38f7a3f1881613e424727c80428d699fd048c1222c38a6261e412313a99ca0489a1230d82522c482461b4ce6e3298d11091c4ea67281226848f6a654833600c8c3609499ee48d8b162c489fa27f8d163448e9e32999f61c08fa21fe828a3e0900a3b586d215185aa091412313a99ca3d1812280f8b3e6828c120ce811a31341233d1881e0488cda09499ee13a99ca2c38a6265a89ba39f9a0a30c800e65483362514e7f2988b0e33689ba65a8f46207812209499ee0ce89472069a21207c81e0488cda094923613a99ca2c58b12299884267d8eb21c0823665aa03e682833a142822e1df956d207c122336825213a99ca1888b0e2988a6a2939a1a2518e7e67d881e3f3836a80f914a65a89ba65482020cd81d64b24fcf2939a1a251881e1888a666828e1a0ce8dbe14295e5251c94613a99ca0da9109251ccda2c48a663a89a1a1888a4e6828e1a36f9949048c1223d1924e654833657a924e65483363d18cda09484ea6728b122519a0a66d8fce515494749399520cd8945493c1223d1910a336825267b84ea6728b12299800e8be8c32682833a57a8eb23f388422069449442ccda09484ea67286222c48a662939a1a3a8910a0038c326828e1a0ce8dbe57b510b3368b122998ea2654833657a4f4713a99ca0da9a0a0bf8366251cc163134247075866d048ccda2c38a62048824609499ee13a99ca2519a0a0ce8c163d1910a0d9881a55d510b0ce8c4f2f3923627c8c4d3d1c9466828c160ce8bce48d84ea67289f23388f460d98c4f65480327638f8a4338c4e3148dba23188e2685a22267f4f470ce95d9251c25213a99ca30c836a00399520cda2e9207c25267b84ea672881e2518f4630c836a00399520cd957633895bd3d1ceb61888a662939a0a3868dbe62a9729251ccda2c38a62048c9ba04889a9091ccda48d84ea67286222c38a622998a4e09199f62109a1a25189ba80f9a0a3868bce0ce8dbe3058c4e579910a0d98f7a3d19951251c24667d884268684ea67286222c58a6629a8a4e251824206ba03e3389a0a3868dbe646494739e825225194a9091c2522c58b1229a872e1c08246541876a52a425314199ee13a99ca11e99f61fe8b1629a847e094996a492c23654746d367d87fa1888a6629a99e218586ba16b97e119cca6a2938126080460f6548032676832a48d862209f83b219c9a0e1b484063e1860e3cb8046022467313a99ca30c803248d89f28d68be667f8be20a58f823e1900a3cb86720008da664a460f0ca862209f828a3e08f7a4028fc619b84e616a8412183524723188e222299fd490da0a1888a662939a163858dba5654613098825e184946113ac4ea48dc57267b44eb13a85b267889fa16a923513ad9ee4908f82402830627c89fe20684ea19b997e06f818113ac81a13a52430c189f249089f22f88bd667fa35a683524373b828e01099fe8d6923f3e899ed48dc9fe14f405b27d89fe0164fa310383f66834ceb2939a95274c9522744c1f307a26a3e88ce948cc3ca022522f25ea26a3e78f3e03546eb1baa01143bcb922e58d0d425c9f22c945871f7a44a1fa45832e6857a17486a115ed0ee15e85866fe8582717456b425856a67c50978ec923515ed0ee161857215e9c051bacd8e36187ed1b9c6ea1b94f6b0d98f69274c87e237905642589d1485ccee88152132389b79)) (q (ReplayFast.packedGroup 6 0x274c03627448832f2888120bc7aa20b51cf29a91cd4bbc32674052eb4cf9d31088ced2088497300c897121fc03621f51bf3b791bd1d7c75e4c7475b1d699d14b8cd668f852df0869a2d498c1ea49852d721a8d4508cc76208c52d336193ed20be3ae20b508b0319089355cbce35552cf01e9c754b2c16653241531fd8151495c9a624c4c1f25e845a3074abf8058abd347cce24958d1d16bc19a16b48cf21b887249947fb1fe88cd4b0df1a78184526f152bb06d82da1864a232a08a220dc8e090adc4865d682b65784d2326b80cd03fc0ce34840630668b5203f806200b52a7316959a00052a3363a2f5403c16a186419f06780a20804a3752f94c1018ca3601847cf1f3a201384ce1284d8e1928ecff24038a393f6cbfa24a48c36f08fda775419700881962304fdf2e992a13e3cd060338f8d28ec5be10586c928dcb16090477714590fe3fa8fde28e8a361dd4fef3fb987d4a8cbae344529f21e952909ce0ce09c529b0c09d11429cad602d90a54a3c9ce636528b64d991233897514a0cb1a2c786fd39fcb1a39a46fb0838e2a1db86f9390c1a219e8ada7fb8d8e1b78eea80e8e128368e7e390527b1a28d8e860527702da3a5385ceea6cd49f713689f5301cbf23018e1549bccde26a52534949935164c5761648c71499c9ba03352533b098ad2f7c0b62f7460b12a9629181ce4e1b943c3181860a0f0524f6d79d260cf9f79491c5fe39d5243612983e3ae98453e8c3ea78e4f936fb85927344a1b2868fa20fd8f913e8cfa2744523f1a3a20d219c0b62b5a16a8f2886548de06e45de07239d510701291064448f363cb80d2096808d13ac31a10a8f1e13a516f00c914b0138c1a5dd51236c583f66be510b43885665f750e370a83ea70750a378d843a6ed500b00d91753f3d10e13d4fa328683ee7304f9378a83ea7a749ab65889aa90f9eb126add6a0fb9cd523ec86e21c89aa03346db1b688fa3e483ee1029ca13e4dcca0ff9c8123ec6da23e840e6ea4f833d3a3ee39b4f6b0e1885d3d1cf1a0f68e6d3bfcefe73c9e060fa9e7d3bfcefe77484027224eff0fd83ee72c4d5f38d8d5e39a4eb34a2969a5a089ce59b4e937199c6a0fb9c71327cc9e75d83ea7604c9f10083f675b43cf32783cd388ce225c594a61da954d3a0c42a75d4e7f4528619390cada42881a21b7a0da8ce4e235c5950137bccea45041cf37b81ca0739afd37bdab60759c191b5ce2a0ee876a1b5a275364cca64d84c574ef83e1313cc320038c4d088c22280b4c4f0689fee8018c89304cba683e46f71bda18a1c041ab06a916d1dfc77e50f4beb57999823884bdf2b5a1591bec9aa26b8cda03286fa3a44bbf14e8e1e34ca1812cfcaee3a04af338c8ece39b49f7138957918bc62e56347732bc90e227d875a1dc94f927dd9ce538466327d934a1984b0f7869e1e36c9e0d198c66218d93cd27ec88e8e549f727d934e4d2935d27dc9f6567864a57149f718e934a56a43cb02283ca8aa49732f3833e7ee49475d697263b19761207cad224948170338d1225c8d090f1c3f21078efe0f147ff1b6815d1fece423918f8e36441ab3908e4a36781aa6138c360bc802206d96cd1d9c57a81885691b8c75e1d996c513bc4ee6ba40e3038802d1aecc8a7c4466f0689c4518bd5a214595b1183c5164f344ef13b9db516bd95e07d4543110845276f44ef0cf9c710d0e39a033431302c85020ec42c727781410afc5167b441d310e84ed060d9a20ca9a51048c31a13a409717884aa659405b0d6800d010d9ee2c58b1227e89fe04887021c1853e16a85f6174878e672809667699e62058312010998a81b9a0e10281820e3805a682996a306842a0af418302599da679881627c89fe6548266060997e07485764e8426729a8a4e080412367b809667689fa27f8a6629a854267882c667d87fe1ae826604899e6185854a16b976d048d952010998a02599da27c858e682866e0d2812256b800a60c42c727e89fe15082c667899ee010998a2998a6a09999520d099e6186854a1fe85630d7a0950d0c042662a06e68385aa02599da16385e268299ca0d28bc2048804e306a14285b42c727e89fe15099e267b804266289f20d0854a15785620b199e665f862e685434327e89fe15099e20999952010998a0d099e61b8858f0e2a0950d0c266654804266280966768342163a096183458f67b80966768266010998a81b9a0e10287fa0d799ca16c858d1fed952010998a1b8da0a04897a219bc9f22988a4e302892d099c09667699ee010998a81b9a0e102838e0169a0a65a866e09999e620583461b8835a6728c1a10a85b20af46e302599da6828346010998a8299241099c0426628b120998e7119bc042662854a0b18386679462f060869a448460f682807a010998a2988a4e82099fe24b88e2561458f15296090b1c04266285628299a15025c042662a07216380426628a662939a1618382fe0d4837a0e099ca6799a0a3858bc636ea0166828c1a654804e2988a4e67f892e) (ReplayFast.packedGroup 6 0x74e09e7d5895263b401f7ac80027e19a8e6a49d26101801e0bf832a0cc83027c89f7a7708916017999e87d9f5617585ee04a9f6a2549ef603081e656e401f7e19eb27498406000813204a956a7da80ba59d89ce5a34003000801e07485b30bf829d074e0a26d79f86074812e0f1c92a21a8c0a2ae99c638941d304b81127da9be201281d1007c0026d781327ac801e0bf834a8259f79007c01e3dc829b8da8f81074e09e0e49f5600d9ce621f401f6d79f8600781d27da829a24a8c0a2ae89360ddd68e271969d074df867de8bc27ac837623181166f89d620f19dc278f84727e2a28e44381d10dddf7a827a1c659d429b82783927d5895259a401f163885e7a09665000db5e7e18132749801e7ac829a00c84060cb8fd63e18f2e2318bd60dd80010a6db5e0078299155c1d6000429b04c9d267ac832e7e184063f58f863cb8f7a3f1829a7ac84060cb8fd63e18f2e2f5803204c81166f8804a022837709885b50a6deb27da83920dd401f7499b5e7e19a8e6a4801e0fe9e3e0a6830a155429b7e19d2600783fa78f9b5e0a688c60fe9e3e11d9f8a00c9a8e6a481126f8804a0248f22833a26a155ddc211a82050a6c29a11d89be0e488fa1559f56223888a2e583de573919a38945570e49f8625498cd007c01e0a6c12e7da401f7499b5e6a489be0a69f5600782fe493830a0cd916a2fb891223f9dc27c8a3d230c91ce6cb8de631f401f2f59b5e00c8fd63e18f8a3cb90ce1558b922fb8c027de9f8e23992ee3148fb60249dc23059f220119f8a0078d25155db5e22388c6024804a0449be10a6dd262f59b5e00c9a8e6a488de254887e2f4905a0bf924e0c2833644a8f867709f22334829a30c9f8a473848266d82f217580722b19069151d0ce14de28e7e2439323988de7de916a7d542933358cb226a426b3799ce904cc13207fda8e6a4a1c9069c9527d5413304c8212069a02e2db8a5e0458241069c132084855606980ce354829209a81fe85d861d07fdf6a084829203387da62d98fa64589c263781fe044a4327ac41ff1f6822e7fda1fa22a8a7e07f812621d850d0a4c7ce0a485b109ac1a604c80ce85f41ff23181fe0bf80ba6d7826a075854509ac98209a41a704c8d5262e80f229f81a622189ae4c1a17d0a2c53626e401f0bf83960e4837a0d89f7a6d79d267708bce79e801e0a245b364599423459f8a3389759155d63e15589ca61f99421b59429155c5b23c0871a3d2869651b80fa7c8885e7be854e1559d267e3837e82945cb005993d16cd8fa889993d07fc6621ab9f2104cc1fe04c85b21b486ee09585c91bbd0c24e146d352d8b6a2249f5654b929e54e45cb4308ac916cd54650a825662d45471a99f2104cc5b228785b215181fe04c86d22daa02e2ad888a7d594e64ba8d163229f8a7de928a907809a21e98e504ccb6a80b8ab62229f564eb85ca7c8a40a4c981d604c9b5d1b4c506902937e7ac45cb80b8b6a496891a4e345b315181fe16c85ca1b4942a650987e12186d717397c91b4c79e19f8851172d75a3d19e3e61f83ba5ab45b316c85ca14188561e793f250b9946620982217397cd172d332540954e17294ea6189452533892252045cb17394cd16cd54664f809a640985a5ce8d7608386d65a245471518cc28ad8bf68798221151c1fe898a2b62fd85b2151a1e688145478988d3a8ad99826c688a24cb940263f973a60185463c69e3d16ce2b62288b8d151c18e1cb864a5488d7a7c8914e20e8ff21729eb107fdeaa15185b23889a8e6a486d22b695466219f421f981a28cf8d8e49ea04e1a28a863568d6230b85fe8348e6e832915e635861a32082e22418b7a07f46d355190c264f454766585462b6862f8818d8638c8e6e705a1e5151c5b238c9a8e6a48e6e39a8bf68078cd6879a0ca91282161519efa1b490c253645b316c86ee1a5a1b6390885221787f213f847a2ef88f67bea3de18b46ef4e293291b4d4ce54094ea14e8f9516ce1b66a3998238c88a26c6932a4e28d8646fa20637d8d5a2b68f0e1a58e1e1bb9f227be919677085b24a192161b4538b86d98fa4cbc09a64f532b86d95452e3d4a654094823c68b8d4c9d32a4cb887a4c94acb2da94b680b888a2b29f564ff940a21e94214e1cb6a52da02e2228aca7d5989a628887a62c4dcb4e2938637298c54e3cc8e7de538b54795561cf95054e1c7561db98414e0c25650c537f4cf800a2daa02e2018b6e2469f7a323a41e02695e60d283320c69b5e749a0ba7704f637af8f61388c7ea3889f414ddd51254553737fc8e728fb86d94d8cbfa4d851470c59c7d170c3b290d86d905ac5c205a498f451898d4dbdd1a1539eed4d9d89621e989d4d8e0ca335492323d89214d7d8a633897254d3d6de33897b54d2c2da0ea533b6c59e9e2379e9931ec0ce03c91ad283cdba7a845a71698c7a2834a3b28e914d4c7c7521cf94993c5c63e3c5a4393ecced255549fb2ad8fb227ea09e2fb83a908cce2a08c52fb23e9fb1288ca5e28846631fd8661))) (q (q (ReplayFast.packedGroup 6 0xb0850e0bf836a0d8836621d8e0e8408112057829a2728bee291900a2f542b730d82b50b0c0021b480c204c848211e846a11f88fa3aba36a39d8e6e3598d622c69dfe40089b230c82e612384860b09f5e23da3567d1891204989210b0dc363fb8c2262d97ca551874665042b761a8e6e32d8d0d030c1320498132030850a04b80020578bd20b0829a23288f62d682b6578867e3184c037819f160fe9cf12f4c13214180c12b2cc026d342c304c812e04ca36a39b8e3a0f8986a03080020448126141850a057a35223d88ca2f58bd22d6830a57840c304c812e04c80c214382fe0008aca1b48da60448126057829a0b088f5111ddb278a84467d84acb04c80c21438aca319811261a8e6e38e91ae49140c304c812e0304c6331890da7664c63318830a8f09cf1318dace0c19b312b2c6d2000495376f9d1e0c29b59030c1321408132000829a25480c2123d86a39da0363599dfe0498929030c29a254800204c986a39b8e3a80d8b1a31880c2123a1ae34240c3000986a80d8c6223e80c1254c00204c815e23288f60498bd62d689522fba10239d495323798ca57289522b248776ce887530ecdb65fe4c1f6e7830a6ec4c03744830a76c44ef74783fa78d445f13b9f726f5845e7cd49234479126821a07e2488c027239e2e0cf826d300cc0225c9d1e8099b9d300df728099bd5248c9226d649132449fea78d4bef23f9f4d110c4427d288e66d2444323688de6d442c32328a462fb89ca11082c12fbcbc22f39d19291ca467db444323289ca83b8bd21108bce6c088e645b4be37d69d120cf9b4d2f5dace6d583fa6c045531539cde1549bf9153c54e15f9c312f4dc8e71c84426e748f723d9f5d2efcbbe7459ace0d39cf12efcbbe0cd833a6d44bbf7c4833e6cc4b8f7dc9e2e1149bd52b2c30a7464ac77889d0a0fe9f3913bc4ee0cf9b5a6ab845e6d144ef7479b9e1179d09113c44e13b4a6782b82ed0f6dad60f68ea9232c8ca76e4a4774583fa78b444f113830e0c99acd272dbda260db9e0fe9bb524dcbce0cfa34625c49236c0a0266ab491736385e238644576c09b5a1149aad113dd166d4830a76d443f115844e76f843e78d44577889f3e1119da9113c4561139d75244cc9633390722f59d15241cb5a5d645431509dbe75d84526ec454324185421119bdd241de361169bb523fdd0e0fe9e2523dde2a0fe9d11232dc720fe9d750b0c0520b048b361b82c1224c30a6c5452b0d6835614a45671599c29221c8860c0831a745488771c833276d484f2739f45205d5427fd47d38b59a65105c7d26ed84166ec452b14a884d1ffc4b621547d31078e811d7c8e28b9471b4ad93163b093051bbcb6a32246d72998b123a846d361aa035198c1921d745f31f49b6116ddbf680d413348d8131151cc96307426b30c8e0609a442342884221079bdd14dc4067db43930e49ace0d29d150e4c3320cb9b510bac2ea0cb83026ba437776b8c1e6f3432b3a88c3a0be429321b926504cc1320004157238815509dc8c6237916a7d341d330c80c104cc29a1ff40c389e900102ac4f63f28f2a876408f0759bc5011c1e6885401f12b8815000c1320008046049801d011e06e7ac801e749812a0439be201188c602e808e3ea9f7a0cc80c226a9569023c0ba0439be27da9d267ac9f8a7fe897a0239f7a0cc95d9023c8fa02a9d267ac9a8e6a4890624781d20ca83027c89dc287da35e4468a85011c01e0439be204a9f6a7499eb28929f560238faa7de833223680c278f89aa1078045030ccde11c84123559dc1023c10e6f89d267ac9a8e6a49f8a0309f7a0cc808e8728f4d030c8fa7499eb207482fe0ca83027c89dc2017999e00b80c280285d6079a3d9074cbe67e2810e6f8a1aa023deb278f89aa773404709d8f7a8a4401f81b801e6d79d2600c81d27da80467de924e2398bce0449be201280923c98f323de905243382960239f562fea1e614d408f23988823148c5a3058d4a7e2955e7e340470749f6a6d79d2600c801e6a39a922f9a1e6006a1aa7e288fa32ba0ca78f82160899c62072811200b9be226c804625e84520319c3603588c63ce8f2a02341d304b801f81b801d055c0362f281238b9959a8a3401f6a39a920078292048892a21aa35a2fe906629f88b222d89a6802a12a4d0a0ca0558d2e2ee41230a49f7a6d79d2600c801e7da88e67ac832e2f3914a770a24a7d581220749be23a189a90a4c01e2f983920a48be67da8cd68798cae88c83750e4c01e7499b5e6a39a9245a9f5607489aa3378f4e0868e3e2c9814239341d32f89f6a0e49eb20cb80322d592263ac88ca16d825e51c401f6d79eb2749832e00c81166f8801e7de8bce0488bfa89288c68b9a1e61518f31048dd262f39b5e0129eb20cb80327d5a1c68b99f1e3c88f3226aa0ce43381228a39dc211c9f89007dd267ac8be68168cd68799f5632c9f8a2f89e3e26a8f762914003000812600741a717c8a85007c00200785b27e1812a7da838e7de81d202ea08206995d5) (ReplayFast.packedGroup 6 0x1149e250e6db020fa9acd0dbdd0e1599e9909be07e415848e09b8972743824f00d888106ec24e0e786d62338b4e00180c28818e3244f917a2968a7a05781ba12d82d2124839a0dc83560db849a2fe8bf624b8e7e26e89e61058a1912dc94633784210e6c1ba0308006093839e233815e38ca44a45ea2061b58b4e0b484920e6849b3358cae653439b2ffa27a2fd839906ec0c2001824e0e7913e2968e327129062228963e06e8f1a108975a52a825a4e5401f30d8d06007439f030839e093439b0c48c3a3bf424f030800609391ae0b58cde1088ffe8d9a3510b5cca630d90ee3048bb9093c00603082d2057824e233a06e0b58cb232b8caa663890665342d703080060b5824e0e6a03623382ce17f8a2240b861e3d387e6131439b001824e23382d22a9885d093c00612b88561c680060b580c23298d0a12b849a0e6885680da1a2046815e66389060b385fe31b8a2239fa24a1139c26188824e4b184b620c98c6610951e5e58bda12144b76f09e967a693a608d9375113c5fe383439b0d78bfe0b58ca614a839a80d441770d98de63e89c264540a70858b25001c00602983a7030839f38c955e39a40a7030844e10584b622c80a61ff84fe043839d029c44e10584b603087fe04380a622c80c2113841612d83a61a6891e1a187fe0e184121c68da622188aa27584e687287e612e491f04a80c211384b610587fd0e9c4b6105844e0e980c122cc416029a36611344b710580a6113a366030800632980a612d844d13fd7665d68ec25c944b704684b50e9e06e0e9441700180c2329841622c439b1c6839912dc71a31b4417140844d029c4b680d844e13f8f6a029439f3378415029e03611384b60e783a613f8006030800a8798b9e0298e250e7c4fe12da0360e7844d13fc4b6113800603084fe1ffe06e0ea44ff3298d923098d0a8fda43512dc006113a03613f80c211fcca622c444f030a0c62a0891e11389ca00180c21ff847e21788561a584b634580f22924bef7d69b4e2389f451ffc7fe3644a83247844e00180c281b8aca329847e3648c2603d8d09247c91e2b289ca11380c221788561a59a3a10581ae292d856578491f2a0844e29280c1113c0c20018ca62478a82030a0c61138ac92a0c0c23ea8005272c0c2001a1e23f489ca292e0c611f49cb80d8ca6247c50622cdfde343426f745826e7d2488767599a669c99760148bce22c46330849079159c3ea789454321b8872348400700180c2139cf4e111ccb23358bf640b443f20c86310bada8669ba11a65d429344592b5019e06e0304007030a06e03080060a480668d9888604383aa0e88f0a02fcdf224780c1019c0060a4843e04383aa04580be019885e4d1800a0ba984e4188e3244f8d5e2968a7a14e8e6a0a18926806815e1598a1a4428b5a71c9d1e10b975910fc00602f8292019885e00286d62d380c2233913e2968a8229e90ca335a0ca3898a4a01d406700180be0a4843e217867604383aa0028d5e50e80c204588fa0579fde389998e90d80668e4443f10584c28d440bf0a48006030888680d81160438b4e1b58e3244f83aa0e88f0a9128a5a2a08a7a900892639a86a680680bd0bac7ae12f4293001850a140843e3ff411b35690f5001c11a150800655e841604582ea1114007150811a0a487f610484c2045810e2728bee1398fca3c182ea0019db20949f612fbc2ea7a749cb0ba8a19241d9a268983ea01045eb2fda239150c11a0a4850655e843f04485410bacb5a578411b04682ea04a810e17a84161308905046c292141811a24189c9046c54210f811a20e8c612f8d3d650c495317f8c29247e19633542930a48aca8818bb50a4c292221810e0ba488710584c23ff45eb7a7929a76c447f2219d8261b9ea10bac47e0ba9d810e6c5fe869429304485423ff80c21338bd225499766ec99726e78c1e0c1830e6ab9bc66f585ea2f9839a0a48c8a00ea0362478c2e17c81e21ab429365c99763818a8607882912f4caca0b08bb757095e23b195e52b2d5c25788ec257a4953254844f049844d254c0c224881262548aca25e89c92b2caca64749cb04b89c92b2c2c26fd49cb0498ac9248cbe6909a315244cbf20adc2b666d428f3f488c20e4885621784920a348c330c97a9126cc3612683bd108c42223043930e49cb66c5833e7a8418312b885505ac16a0609a25224d00a6f442b730ca2f201c82b5216cd9e36646d32d68be1179c42e3c782510e7c39e217448f1239acd159de761599cb5123c26e6d24417105909d11fc2ea2249cb5117d90a6278ec263e42c3881848a6e042b701b90f10a4c5e61a741ab1e981a9074cd2e457822904ccbb621c8f8e0a440c303081328288002074837a14286d281c8e0d074c29e030c13204b82c2030813214182b603082c204c800214181122168126142845e0578e7639b8d66358829a0748b1a83888f62f58a4626c892a70d88e6637445f000813261aa3520748fd20b9c45e20e8bbd0b0c13204b80021b48da60308132)) (q (ReplayFast.packedGroup 6 0x49e40ff03d80fd14ece1e43d8539113dc2e11385761529bf112ac4aa55146232c48b0630ba0d1187d00639045f34019a2917bc21a1c045eb7699af60cd9c7d16dc5b6196862a53c45b752c864653543e73d883e5126cad212643070c19ae116bdd5a7cb83366e342032958a7e08045a72cb8b2a63d4573005952d14ac01661743bf26b89b222e83bd13fc52a13f9c42451454f1e68ee2215452b13f9ae20c09af513fdb267109cd513ec01657544e7005940512ddeda5f5413303380f604c44b3311985112ad5563ae955104ccb9e04c44a72b58c89087cbaa2ec8d0e23e419716b819a2d4821e552824214e80f22e98d32065449b362a161125cb568c1448f3e089a9117db762f8445728c86f5015c7ca261805691542eb29482e90b9c9c20b941bb19781b90d7c35e244426b0dc8269114c54222a40a727f80a5113c57215341570d2815506dc1b654644431a292a110fca76473442304a810e15088150f6c70a1dd419727f81950c9c32645243cf8af88650eccc4e66d43a73278e910e7c106033a2190e6d88e3ae9889001c0067ac42d73ad80050b2c2ca1f782d5060c4e2060436f35d8d1d0bcc25e0bc416b1cf81690cac25e55542f309893210baca4e08142e721e8a9222785a50b5cd1a0f642932a4872902fe23e02f428f0f084c1025d3a6025426f8c384c5091c7564c741bb2ac8d764b28d4a2cf418318d883505ac76e1da949d046cb9643540c303b8815025c0968a997fd025c7be0254057129805502fe3960ec83a22428c3281140978ab94e101cc15a36540678558b65007df9e74e83fa793400f01283cd000c002001c00e0448182001801e003807201aa2f20199026030845683183922b24073001800e007902612a806605a80c2007a0c60198006003902601c85f22b283922f980ee7fb80be10f8ef101cc0c2007a0c6001800e12a806601a913a8908b922ea83921fe8ac9019c006003801e2178096215401f003810e046801e80d8072001800e01a8e3201981ba848832906ecd9e4564067001811a007a03638c8b4e0038072030806601a83b28ff8c329128ca634482462688292653401f003811601c80c233780660bf800601a87f6217837219d800a0be8a0230f906624a81ba286801e2d698dd06ec26e3f284fa72d933a2bd9e99069c4422fb411b0468183043800d046c00601c800e01a811a1a182fa7f780c1046c0c201983b20468faa881411b01c800e019a3fe33e83b221780c236480c217a800e04588fa10f98b662592e2494a35a11793662134073001800e12a84b201c810e046816b45ea035046c11a001800e03d80ce125806a03083720d58116389815e8d68a1a24a8415046c00600384aa12c8eae01c80c27e580ee03d82ce12a8c76045880a12198b6631951e574877a7cc407312a885501bc5ee069401f00798e2238836d007c39a6c5400f030800606e800e04b8126150801e01ba0c6143845212680723f482e68d44073030800606e800e007850e04b8126150806e83180728139bfe19f848d01cdfde0bb406f30c8be68bc99b6320a1b201c850e207867e4b8a359007c00e04b854204980c206ea0c6001848211e850645e8bd200786d265098b620595461d59f366d1833e742401f030800e1418006120847a45ea036046812e150812606e8c322f98c82248a0d22ee82ea32b801e0b89fee275994d007cad205c84fe20789f28d6400f06e8006007806e115806e00780c206ea0c60018ca630d8d1200382f2009816a0e481822ed83662fa41833298c3611391ba6e0416b3298be60e7406f030801e33781ba831800646b82d61088ffe55ea35201b83928be867e217406f30c8be68bc99b6320806e19f8d8e2b48169007c0c206ea0c60608b4e00188a238c9c4a00786d617ca20644f8bb616d8a5a0e4805e904401f38c88a200180c232984ae0079b823a9a27a2ed8d9e8c28391060c15e03081ba831800612d81820e9a0363f4828e0e484c6017879e14a43a700181ba05784b606080c283183a62b283927f7805e1399fe60bd891613143a7030a36e00181ba05784b60608e16121882e030a0c613187920e98392159c05e14adfde0bd43a757a95b6515959235f8e2a8958661060c00612b83a60018c360308ca634284ae11c81ba05784b6831811a0608aca0e4805e04aa3027f985423639c1633d44b7030a0c630c8be632088c22b4811a12d88ce2eea0d232c8cae241998e13f82e265344ff30c9cea376a19512dcbe630c8ca60e78d090e9c85680d439f2d28c368788fa60e991ce0e7449b1418455123cbbe2924457216913d114cc3632984823439b1a66143a72768ad215089510e7c03a3e982463798e06843436730d94f612ba0fd06ec00606e836a04b83a614080c2337850a3ff8b8e0d892c236f85420d99fde0e7a0362d386d645e8e328728816161439f2e3845615082fe03085ea6ce8876113888e252839e10588910e7c39e7d443a706e850200180c23298c360e98d0d0e7dbce) (ReplayFast.packedGroup 6 0x8780ce0a283c211982628d8821231e98ba1f39022469818620391a90a2c10621a992e0d0908504cc1324c4424b4cf8105042cdba7b241070d080ce21c8bb200a886e2e78026041807e127a342335800a0a9987a1b641070d081060ac821e033824a429828a7aa810a11985a604182b2087813247d91e247791fa47a91e66a28e2a1cf85310a2c1324688ef5092c1060ac821e46891c604284661b341070ac821e04c80ce21c802a21b8b9e00983420849c4e03c8c7a26e824a481810601fa342879a09a13f4107033887221b81060a242c38cc865d0acc2c20ac821e8d8810a47c846704c90c23c443c30f090c21ed43c304ca33647d410b04c930a04291ed0b0c13262f8cc10acc132374421f08793063ad94e6033421f3ad81322ec8b9e4c48eba335986a4c5413308792b60ac86624c18132455921d04cc13231e921e48a413308786620338b4a21c802a21ba3be04c80fe26e854233689be0ac81be8cf83c20b084664c3928647b8746168446719886fa119862e3b0825e19b91da2a78d7e1d29ef11bec66231a92d919bc0ce4798cba46d4667199882220a9f15199dea62069e890acc21e19892b62aa9305087cbb22e7807e335821e3ad8666215a1720ac4667033887221b9879087c0ce21c886e61e8bb22e78cd601f86660f784fe3b791ae045821d199c02600a86668d08bb22e78cd60ac807d199d2060338b4a40c87921a5867e2158e023789269198c0ce27791a23b6a1bd18bc25e47e45bb2a793e5168c3424a545231039cd513fc6623dc9df20ff9ecd12fc8260b543c300a839e87e42c349c925e09791d50acc2ae1b641fb60e983221e9835076c236422415f057949a5c887565c2415f057874e655415f543875253e40f71ce873652b4063066a0b61b79fee1a2817681880620f08619038c626145870a352894228e8f1501fc07e03896b207e80e201f963e5849665038c07e168966609784be076817603d821203840f701f85a2599825e03d948e057948a05fcada3b3862d057c15e01f81da05f96aa05685226df89be35285a2599825e0f382b1076c1da6e1807e1689666097852203d815e34e89625aa8d4a4e7948e52292d238c8ada1b7a2126e0a2063b38e66382956a0a887de33f94f670592760b084fd076e3ca5aa807e168966609784be4e781da34f9471076d39e01f85a2599825e05781da51d45a303d85ba16896bd16ecd2a12f45a38ada3ca8988bf61648895148c0f601f8b5658b852259985ba168852259980f658ba2628ad86138f292e516fcb4e91145a303d807e2d5962e148966616885bb58f8cf1168c0f658b8522599921a164d1be3c38df63b78af238ca2063568ca62594523184807d12fc0f648ea36247444bb392821a2d3a2521c187c608143b738c8ece199423b3599c260848b5227c93627fc40f739e81fa01f94ee4de80f68f296a903dce7a07e80f6164823a599a31e01f42b351d81da51c40f703d859208e966601f8b2a1ef91d26e1815a5188d9652282b21ef859203d9b8608e8e7a4748e3e5cb8176056821a01f815e43e802e11594761ca80fe863a1061bf9472124a3d503dc7be08e96660ed80f6164807e2a3815e522a13a46090d214894610edc5921ef946903dc59208e966639e807e09880f651a92224da91fe88286dd03dc23a599807e098859239e80f607e931903dc5921ef91d251880f651982b31a2a46103dc23a599870a1cf8e2a1648e7a05785aa2e18d7e189851608c87e645f9182461918e1d68afa4048ffa424904651786ca7f585be20d83b629082b213484ba12f80ca03d8cda2649479164c23a599825e01f452335d965d08ec23a1dd967508ec23a19b85a24de416335d8a8e38a820e1db852245f91824048c5e4348162592859289c45a31e7823a3c0948508ec5a216e90de1218e7a07e94862e28f6635f807e2a389ea2cd815e064877a2df90b23a38afe336823a032897e909969d168c5ba43990d212185a21dd815e17c967a250961516ec07e1be825a1688a8e01f815e521968e1e585b91bec7764de807e2a38a020579676429968e16ed96e5a745a3121807e2a38b2a27a8e7a2cd815e35f86fa596a0661d8918a16885ba07e94851bec07e2a38b2a05786fa2d790de2e2a06659646fb1dd807e2ca89ea2cd815e26f9676596969e81988ae45f871e38a8d7e1be45bb16e8192083823a25d90b51bec19208389561be445303c84511efce7a07e471f1c794851ddc776057807e056a18e5a347771dd96ba01f8a8e2ca815e5a389ce21e81da2d78d3a439906e4e794861e7937a2b68696842479f096807d1ddc7f601f8b5605788d101fc07e5ab476b71380ee03388151cace3e4fd44571fb84551c6c86a3ba99224b846d310283f278b9e3a36e9e05198cf720fb840a79b465f89f865e75983fe72a465f0fd840e79b43c3403a2860f044374b397f210d8519196c3fe6e546477ab9d220f58fa118dc3d61b6457719b94a1139c4e650c454b36381a226395a6)))) (q (q (q (ReplayFast.packedGroup 6 0x44812e0a781ea21188424ea81f28f283ce05da1ee2dea2de3228a5600f80760b08616818a08a34d920d0b0c2ee2e48ba635b827f1d9824907acb7200041e70bf829e008812e0f38026008811207a81e605b82fe01f84b60a08712205827e323803e20e88466d982366eb403f008816e141803e19c995a21092dd09fc4b262241eb0bf8c8a008812e0f341e700885060bf807e07981ea0a79d5907ac27e10398763379fb5079c16e00885060bf807e211829e07983f610381ea0cd9b3e3379e0d07adb8a3379b0d079c026008884205b884630882fe0a7995a04b864219c81121419ada73e9d2a6e99d4208d85b688b8ac2222820674e9c9e237844a15d416f0498021011c2fe0c183b200fc5ae00f833a0cf9b4100fdfce74140230bf83221a5803e8fe802219e82c20f8403f0bf829e009832200f80a2011413b05b9d1614d9ea100fc03e01f839204e816f05b84021039ec505bdd521029cc504ec07e00f8022412832219e82fe29984925f9882e467869604e84b6323828208d9b9a0d29aa904ec0260c8904a19e82fe05c807e00f8d3e498937100fc0220c8867a0b08f4d008c3221a5867a0bf807e0a7998e0e8a31200f817205b839204ea01e7f7801e10f82ee0bd828222880226648da214f8a8672b81ea1579bed05bc67a0bf856504ed8e20d283320e481070fb9ac100fc07e0bf83220a786960e8a31263883a60c682fe0c8829e01f83a680883a21a5867a06f98e2412830e61b80b607981060439c828929bee13f9b9a72f855e00f8bf601480c62189cae8648d2e04e8d6e280816d0c8c2fe0a78321147ce9e43b432321282fe14783a285c8b962e8828a31f832212482ee1e3831d147c01e2178e62212856a15ea01e8ea44ff3e49cb50c7c63601f416b05a90ae549430717a84fe0c7830513fdb420c29d05127d9ae66c8b25126c5725544497009849a17f44673af870a195a0d684e4067044812e019444f11385510e8c6da01f434318a8b210bedd467528e62753406b00982fa01a8815092c02609294d24f880260ac97ca09294d24e7815a0b997da5ef881680c9c4e03b97a25eb97b64d388990bae17e4eb424b0ac82ea09293b50bac34200793b60b997da0ac97ca20197d635d8ab24cfa0325ef97a25eb89ea026887a3ad94e65ed92ea12d8a950b9c2b25f282e644b94d10b9c3a25f582ea0b990c10bad9820ac97ca3b88b6a5e8933e5ef97ae21e83a25f5879a1eb87a6340999680b888a562997a0ba9e090e8c2b214997c90b9ceb60ac97ca80c94b653982225e897ae5ef97b633682e50d0c2565e543132e493c10acc3125e582b20c4979603e825e534431300793b60e880260d08eb601f920608483120f5954285f92365eb98ba8fc97b62718a190ebc02630843434ed83420e8c25a5344343009963e5f69206308a4665b7872e5e295425eb8e2a62e94265ed43132d5a26e17ca3050b7c0261a6a4610acc2624ed40eb22f80ea8d2410702d80b20a784b632298e1007c07e09282b2007868e19e829e0b0810614188a2125848e0b78f4e0f8a3ca4ef9371041c0fa0ac801e19e868e0a782c209283d604182de0c48b5604b83ce8f283a10c4c8561fc861289842df009824a0ac801e01f868e0a781062118e62258a35a8c498e212d8ad602d90be24b410701fa2b612581050b0db860868e3e4fda3b9007c02601f82b203e824a8f283120eb82c23b58342007850a48f80b22128b7a8b780ce0998a520b682de08187f217083c381c9ff1007c24a0aca3ca0c483ae0b0834200783d60f793be7fc401f009807e0a7824a0aca3ca0c483ae0b0834232284b622280fa1b6801e2108672049812e0448a3607c93aa87ba2de05d8b7a2948a564b7a34a0f0861666192fa70d978a1b89f910f0e0da830a0610b0c07e2d5885e14283c28daa2b63d184960b043c333783a10ebc02635143a381b807e32284b60e8a3064b9a2610e8d8767de43430d083123b58e5a0098672049812e0449fde07ca2de0898a522958cea832894e34389b50d0c02601f8312337a06e0ac9fde5cb9ab290d98e212d80b217043130ac831240c85068f2807e0d0829e1b68c564dc4343009850648f80b22de82d20334313009807e71485060aca06e68e9fde5cb9ab290d98e20c484b50acc02603e8eea1a5861e17c8852217850616487f10a2c02691841831c3851e060424b5f28a1e86d80fa5348f425f5421f0098ace2d9812a68741333b18151033c3ae83d83a100ac71208c40272e780ce0ab802600a83428d0807e0878bb21278cd6041c6da211865d033c0ce04c828a041886a64ba2fd033c28a041886a64b834208780ce8d8824a4a491b249792be173927e06c98b9092e3624818c7904cc28a041886a64b834208781328d884664c391c24a592721f092a904cc28a04c91ee34a92a904cc28a04c821e092a4210a2c2b20a282560f09306119c10621a8ab6395a3950f0c106033a44247b42b3041886a64b91c50a2c7f6041886a64b8132) (ReplayFast.packedGroup 6 0x90c8026095942a068868a26295e2143920a0a7864e72c414312181421129429050d8b606f818e059992608e98b65d6871661f83ba14586ca4058ffa7f58d7e0ed9941009d54662d987e06c90aa650a3ae5d6a4320ee83d6010802650a865262e99163458ce27859dea1a1850d009cd8e2d481422b6927a35680250a2d02e8da8bf687986d687241675d6874250a865205982122d492fe4c0828a61f870a14583d601fa4320ee80421b29016404901e3f98ffa40f90fe8b48f5e20d8d3a3538d4235c8d7e3608eb63b2994244f8e324648cda3998b268178cca24e8e2e328428b6e18a020848b5238f83d26ee40cf8498cde841402b3ba8ece631824a134822e3ad820e05d85b2121802a610821a38f80ce115828a4fd9aa20b78dfe841a2ba570846e1249049083db861b79842121802b01f820e00a44d3112819b050951e0668eee551419b050951e3ad8b563ba8499050c03e2d38e32050a0b606691321f583db066821235498ba07a8daa00b414300f8ece6658eb655195528f2953a05095066e182e6056952e6df8f560c8c9be0f39529050c03e66595468f2953a2ca8ece5548aa23ad82e6195870a352814205683da3fa8a126df9dca121851231789be35c91523718c4203380228248c8e1a092b9050c70a55486565518aa21fd8b2a352832242080b2121873235e80e23c5852e52a84d226f81420f384150c8d55235294567f2952a480952d065c322065403f00f844a555403f1fd8e7a00f8ef60b787f63ad8e7a00f8ef61378dde01c824a515864e056807e0a784e21c5828214a859a3f8903e20d874a121868a73c452b144818253781a228f868a110a29a72c4183086a1068ae846e72d407339e87f66e186de3729506121a21201f8182515403f1378dde092a3ca54e8e7a1fd80721cb8dca1d2821a121822a056803e0868eb6554a2ba195a406352807e14491521c5859d00fc68a00f40733b98eb65548656901914e2e2a13a82c95062bb80726e144df14a84de16cc68a0a244df14a824a11294aa1d48eb65548d7619584de0869b862e0815a54e935236544df19594aa1d48e7a1fd95061fa870a1199f0a1378682515452b1128e7a1fd87ee52a8eb614a85af0869b8638f87028ae8cde8499ff114ac486092862635f9506537a2761c28759109c25654a438b010838a0fb83ea668438b68983f666442733988c560e8424f0de838a0e183561fd868e1a4800a4d18676805a0522808abe48d8eb620f85b209383ae09c94da28585ae096860d09cc4861458529093de767b79ee26ca9d967ba824e109827241345b31a38692002934648d883e2af871216b87123ad8abe1fd852916bd8820eb8a2d168c086539878608845937c58dba7db457b0ff9dd9011c04615e83fe6438a0e79f457b77b9dd236e9de115dc4e615d80168c8993d15dd52e09698f915cc2d67e140637d79d121019e9d009c026018456700985bd154c02634f45430098dd514dc0264f845330098621040c02604041970098195030c02603044ff009881513ec02649144b300989ed112c026870443f009a21d0ecc02626743a700995410e6c0262ba434300993410cec02647243230098ce50c3c02644642eb0098dc10b6c02687b42a70098e25099c02685f41eb009a20906ac0261e0418b0098ced05bc02683440cf00990f9027c026802402f009802d021c7b280c88064cf8b462d5801e0338b3a021952a63698ea4fe98e6633809a06289ea2a68d762cc893e3ada02e293a1ca614876e38a820e2c0809e42e8f6e45f97b9021c0ce2ce87b24cf88062d1801e05b994a50c990655499322ab8b3224f887a27a91423bb92ea29395e6872808662288f238a820e431416f2d18eee4508a4e872a03220192ea32293ae26f933e01f812e3e0829e12386da6388cca311890e36c92f657740cf00980ce05b82ea54c416f201816e03398f24cf991221e991a007941280c888a2d5809a3ad8b6e4ba8c8a57680863118b4105be0322d598d263998ce71394e654a8eb602640cf27793ad007c01e1a380b2142923e033816e06a82d200841ab009801e1a3850a2178ed621280b2099923e88287f28b78e3e0868a52067d3f640d416f007868e14280b248f80ce0b680230098b79007c01e1a58289007c01e00895e5007c01e86d8026067802205ba1c2514419f008816e369807e86d8f5a3f482d689b871256c416f369802201f8b5605b8fd289b82d61c495b505bc7f613e410b0fb87b9011dec60429e8900fc0262b38b66067812a85a402305b803e1a58ada00885060bf93aa06a8eea053804506acc060a9403f00781ea16c803e3ad816e00885060bf807e86d80021c4830e19e81aa42382c10c3c07e3ad80021c485060c38cde0b0821a6e1872a841430f01f8eb600087120bfa26e6609bf636697ee20e834107ac03e3ad807e07a8002007871261a83073ada36a0b0c39a61f41eb917803d079c1e675483f679741e710383fe727403f00981e605b802214182fe)) (q (ReplayFast.packedGroup 6 0x1c8249068d4321fd8ebe430416339e803e507824a0588e7a00f81ea06880724cd41eb39e8ec211793e9068ce7a00f8f0208481b24fa87ce7f48d521c893561cb839a4f7846650c416339e81c101cc03e01c825a09793e901cc03e0688072058825a4f7416308b8b5600f981a01f871208b8b5600f825a50781628c98eea00040731fd803e6dd8b5601c41a31fd8b5600fa0026dd807309684e500fc01e033821e00f81a243098c200a8071068c0ce087803e1348072005403f00f80cf2d581c100fc0ce00f8153097802504cdeaa00040cf7aa800201c821e0098016033902e8da8152092828619581a204c9555068caa20a18d3a35d825e31c952e4588b2e3eb852e16e8321054c0ce40ba36a0a1825e55440cf033815262240cf033815261740cf2cb80ce047939e0ac815a1c2988e3659871033c25e0549505005d89e00598c1026c7161c4984101cc0ce00982b2087809a068848601c9842145807e14e93b101cc026033809a068807209791fe541407300982b208780ce02681a2121820e1c2851608c825e0828dce37287e67c0946e01c41a32b6927a068a04e358853239b409b03380266ae821e02681fe056829209c9936642820e86381a21a2a04e363861a11098ea07a8c7682587ea01f847a123427307f802608780ce026827209781ea541427303381fe0a4815a009821e0269aba0ac873e1c2825e07a953a54ba18e54a82721f994de7c042731a28cfa515864e7c8420f09791fe55541ff009821e033809a4e7832a033939e009821e026825e01c409b6ae85a60ac98c6026939e083951d026daba62b98c60ac815a0a4809a34ea06e41a409b2a39842284909a2e2a0660268485033c0260ac821e086902e8da8e3e07f98c616c80ce547820e4fd827107fc0260ac807e1c581fd0a1c722033421f087828612f98c50a4d46e83692790a1ceb6009807e05382d60a182b21c483060b092e640b428701f8a0a0ac82831c482c1087ceb6007a036087821a40b85b26e1a12609cc18e84140cf0868ae6033939d087c0260078ec261082d65e5871201f41c3060802602f81c23ad90ea06595525478ebe55541c33ad81c26319eaa0959435070ceb67aa90ea80ba03252d94e62a2821e63093ea627989662998ae35d81c1087cebe4e040bf0098a1e02f41bb10f92f902fc02606080be63081ba554990680c98e608799328f29381087cb3221e825650c88a608789be277815a6469f268679ffd06ed90680c98e6713853601f8266646824a64c888a1c5a26502fd0c20a084d202f9c4e1da8536092827263198ae4d781ba4fa42731da807e01982124e79c4e80c8b4609289d614d85421c58206052a1060a18d4a09c864681b990d09ce07209c428764d98da63d97520db991102fd0c2134a0324cd8fb254a951e54b866a35d828654ea4420a984f2092953234794aa039812e04a807e2af87160a482d202f83aa27e86a688d81b50a4c6b232386b90a1cd7619a952e80c828654a41c3270887a2cc89ea0a49ffe41d907e50387260709f250a0d0c280c9eaa06582824cd952a547952e555866a35d828767a82490a0d4b654e81970998b6d060c086009c07e06082d6009987e1c48249009c026065823b0638e3e086902e84185ee1e3a1266e1418300998fa1fd801664f85f2060819763e80261fd8eb63ba85c9063cf82111a369060d87e05fc07e092871200041670fc83ea7cea06e7424027009807d054c70a092409b2b681a21a286de8f18099030c1ea065409b6ac8549009c24a009954662da41a62d87160b58026551809a054993e0b7868a578920a0a7864e73c409b0269546009c0c2009409b62da41a63e98b6059993e12f8099059c24a12198b600982de578935a1c58282059987e38f9b860a793f6060416762d874605f9941009d8b600981431c58249009c24a62d80260639545009c02609287220504027092816655198b65d6987e1cda432009814264fa1321199941064c3d6775418f0b58152009993d059d8b6092802664f81663ad8151059d8b6092987e90c975a1cd802664f8466650822e0b298b6095942a059850e62d987e5d683ba02c824a009814264f86828a19aee1959afe0a198de7838b0e238a222782416708b81660b28eb64308ece64f416708b98b661f975a1cd83ba90c9dda1f78e32095824a009942a64f81521958eb67748682578920a0a89509050c02664f98b690c975a1c5848635e8742050987e0ee85161198ff61b2994255190162d38e323fe8f5e0f69429050d8b65d684861d0802664f865690c87160b5883641090d2250992627c81425518b5204792de1a987ca3bd9f21050c48662d87160b5802664f865690c975a1d0883641090d2250992627c903a3fc8d7a08b819205985c6650851212e4027050802605999422d39b823b3828a1f74167551848662d8e7a1fb874616b987d050d75a62d818e650875205080270598025063db8242a872e050416762d85b250a82561c89545009d8b6) (ReplayFast.packedGroup 6 0x2b4841509cc01a37ca19505bc2ee093841624c91364958a6e05b80a5093c43629241cf0b087128c141b36b683f66c34163049815b81b807e056822607381622159a3a663838a26a82f22c98e3201f812a02181b228641cf058824e00e81ce4d1815a089a06e01f88560009a3a041998e0e289aa8329fde3358be62fd8bfa6389592412834a0cf836618285e20bb9c8272f9b9a7349cce104803623880c6305856e4418025093e06e09341cf81b81ce093ceee0a841cf056822600ea06e01f801e2758162215800268e871201f998e83289aa00781ce7f782f23358b262f98bf62fe8e320b0867e1a4a39e85482f641295b5073c07e663a1c9058c15a00e883e0ba831d041c2721008105056c15a6e18f4d056c1622fd815a81b807e398810e04a822a4eb8a1a0bca1e608589b20ec8415058d39e0c78279056c15a0078071056c07e81b8143058815a05081ca041c1066b1416305881ce07290e1073d1220fa9b01058dbfa0729acd056c4020fd8f7d050dbee0fb9be900ee06e00e814268e807e663838a2178e5a0c782122c9826611492f100ec14200e884240ba01e7f78e6a05b8bfe09f414321282ca214403b398885e2fd8cd62e8815a08a82162c78e622149a3a2fd807e8798d3a3328506142812604b811200785a20a7800226c803a3e6a24a10581620fd81ce05041630be9ba2750851a73d9d3636f834e402403b2e8803a2ae8ad28d6a3fa24a403b26992568f4824e00e415b0568e622149a3a01f8e5e089a072806944232ba0ca37b8cea298816201083f6049812e61e892610599ad056ce622fd8b0a08aa01a3358b4a29b8a722d38b462d48a522e8850a049812e00789261058e126a7815a12a431f0ed801e3ad87f63ba85750b2ceea0c783b6142801e0ee85062108846049812e04482ca3318e5211d83d60f78cde0efa3fa7fc85ae6e18226800a01a33a9096839995a105a2ee6a642cb210a19a3ad884621083ba0ed81120c8832a0b2a01e09f42cb01f87f60b2432b0c8811221083b60ee8eb601f87f639882cb0b2832a08d84990c8c1120c843db0568c8d0f4db8a6d483fe6c343bb142829d0edcee2021439f750840e7ea424329a8a6227f82410e6ca5629780750b2c2ca2b1432b1b1898210383290dbc8f60db83fe1039c990dbde5a0fd9d450cedac20ff9add0cac65a1b143232108ef90c7c84266042a302182a221587ae168831d0c1de667df83f675742f332b944239f42e733186e60f542df0758071079c1e629142d3059840272442cb0b283fe0fd9d2d0b2dc921039e410afcf1a0c742b339392f20e84193136870e0ee8191094c38a81b825106ace323b381aa39a41670fb8165093c71a70940cb00d80c903ac24e01f40a302880e90a8c54e02142931779a4d027c0a2027802208a42870278b2509cd1226b1425301082520fb83fe68d425368983f269e424301d802d08cc8da2399b060fd9ad108bcc0208b9c8a1039e1108bc3f60ff9cfd087c21e66499ba10299a1087c21e100840e68d421f69e8406689420f0839ec1082c21e08b820a6b1422f101840a6b3421f6c89ade1009b55083c40e730420b1039b1507fc04e106825107ac99a25a41b32d6802506bc0262b7989d067c15a067951d056c0260968159068c2f2540419f4cd826255140b702d8ada27688ae2f7892637f92d5061c1860679eb60fb9e41067c40a15e41877ce9e220fc9e95060c26201c417f01f824e21741630b59a8d032cbca238832501cc07e056933601c943644b807250d815a4cd805601c9436009815a4cd963e4fa81424f781624e593560ee873684c84860b9862614586ca40690123ef903e20d8ec650ca206336846203284fd058c07250d815a1f69335050c07e056933601c943658f81424fa415b01c94360b98162121815a4fa807e89b88a23b593de4e583ba3fd9432287817d056c162121807250d82e638c87f6189825e0098ed23308e6e2fd815a1a981824e5833a4f7853a1c282bd060c15a01c943638c825e0098ed239b8cc22fd84120608221058c07250d9b1a4fa816250c81864e59efe0098ec6430418701c94366c6816250c81863ad90c1061c41201c94360589b1a4fa8e329128e6a39b8bf60978026060d4b635b94e63f7416301c94366c693ea056ca1e054407339e80ce01c93ea05681524cd415b05693de85287220848b5238f9b86275819d056c0724fa815a3b08212058824206181b21218d7e81991823fe9fd60924163501815a01c93ea3b0873e38a80f2504942603b9395056d40601c93ea1ad8e7a4e7815a0ba81821f881622cc81a250c8d9609241a32878025060c0264e7815a50180724fa84fe0e7817a507824a2cc8d96287943101cce7a01f81822d581a24f781ea50c8be201c8486819876245f91824048ffa0928712203916614586ca06193360ee81ae7f4407339e81822d581a207a8f0201c933507aceea05fc17e4f741a339e85f20608b561fd8be2139407339e81a24fa81822f88182))) (q (q (ReplayFast.packedGroup 6 0x11c9e326d5804604d82923458c363448e460d29bda01280c6107803623880923c88f3603482367ce8e9e09485710a4c34a0119bda01280c6107896e27680d68278f3a7d38f2a00d875d02fc05276e84720e8405302f9ea601483160c09b56058c38e746405302f9ea60119bda0149b560e383a205883e2815812a85284a20a081ff7ce80df002807b2049249014c0be30980466f6805269e9a8201e81368169f4e00d80de8b9808a23181d60729f16716858e0e8816281581ea0768d0a0b185720028dfe0af41db0ee9a61037c0be0118c266f69ea610a80523c88f3640aa0f60e881620f8a0561ad84a27ce881208d878a0378e7a25b8d0902fc0466f69ea67db81fe78c831a30683a20769f3a02f812a032c0ca6d540bf7a980466f6828213a8eb60aa8e9e02f41ff7a980466f69f6e32f81fe6d5812a0a084ea3ad82aa20480be7cea0561f183e107fc07a011813607a8cbe69e9a824b183e1011c11601140e70c5804e10b83c902dc31607f40470a4804680c84f222240470a481120a0800a02d8ef638c8e728409dfe80683ce01f82a614d9b862b880e615983d61a9804502dc2820029f5e02d80260aa9896273989d02dc2820029f5e00982aa02d42bf3098ef67f88e9639c42930a09f5e0a4a0320028eb600982aa00580b706b80f202d819d0aac25e09884d201c42937d382820029f5e0a4802610580f206784d2097989e4d9a3ca4a342930a08eb62d58ed202f42832db857109cdf7e0bf9f5e7db88e63058bce0c98c5276e91120d88f2e1559f15095c38619940cb7db80ca8059f4d094ce6a55782f1085c00a21741fb095953105bcbf6059c0da33541430b49825036c1fa089821a0858212010801e3298cb22eb812e045802e81b915e05084c690a80da1f981aa1a8816d050ccb2329807e007804207e8212085821a089812e04a811600ba06e0508b0a2c58caa2e88b9605987ea1f7858688181b63988582092416709481b61dc98260b481667884253094827260941430509e9201c42731dc83220c390f2057877e05a88020e4425327d972613595c107ec04201f8cb22e5812e07ea0ca0ab998d07ec04204b807e32c8251010c0423298b5608881c104fc1120498399010c07e0108b960ab8cb20f3813e08582260ec81fa050807107ec0422e582ae04f821608983b209c8bae45781fa0e5816d07eccae0108b960ab813e08582260ec827232a82920078cb2143a3fa0a08a2a45c881d04fc07e32b80422e582ae0f389d632a82920078cb233a822a8328b4e663812609c89268068e6a0d98282143404381b8ca632a8cae2e5807e32c82aa02981ba8928bae01082d67da9f4669a8e628329a627d9915e715813e7b9404332a8cae2e58cb201f82aa0298ca62eb82be07e80428329a62457832a09241fb0078b962eb8caa329807e32b8cb20aa80a60afa24a33283f612781fa0848226289a37606742bf06e84f22d58a1e35b8e6a3308eb602f41bb06e841507ec3f61279d3608682264579c0273886c204f81fa20982f90aacb462d289e610582ae68142831408e6232ba01e0078126044812e09ca3fa37f8dfa0a489268f48a0627c83420de822669892b229d853e01d856a0a0847a8b5a32a1f49a4a67e86c25e0429329b80a626941d300d887e72ea1d9063c3c23d440ab20a80a905ec00a215410f049807e0e383a20a6937237a802601f838e04999be08783a2081812a043a0327f8811a30c8c260f884ca7798605042c3860aa40eb10c8236204949d036c0e60b884c1021c18e0214083278888d01ae45214640130368012037400b0b2831e002806a07492060af8e52020406b0a7806a00783c203a406b00282ca2129fc685c400b04282ca002884a0c787a21ea801e0e8806a844829d01ac3a201a8b920ab410b108831d011c3a281ca0f6011400b0b2801e0e8800a08680ea0a7400b0b2801e0e8883e08a82260a7800a19d80ea05e86f5011c0460a486d204285910a4d90e10283ee79a41d30fc83b634b82ca01f8e6266f821e45781d2052a0da849a3aa1bca2da44085da00b83060ef829222f9af1074c1d20ed43f30b283eb00783a10edc01e0ed43db3968b250efd15e08a814a6ee43bb392a3ed0edc2ca4dc807d0dec17a3ee42db12c934907dc2da07d41a306894f90d9cc763bd434f0b28dfe256433b09880250cac32a70e858a738432b157855a700416f05b82490c8c72e76287710c1d2ae2c942f7665803d083c35a3264063018820e10284027514103040978600b42f33b498690bbc7c67e842eb17485d613342c338fa3ed0a8cbd60ce840e0fd9b110a0e2ba11ba10509fc4ee0c1427b2f28bc62f09fa5093c37a0e58c0d063c01e8ad416f1139c2d058ccbe32983a1056c25601c403b0b59f8d007c15a04b811200e807e21182f2141883a660847e26c81621688002063a19a3be801e142a06e05b867e8c4824e09cc92a8d6906622d82a5093c4160f6824a0a09fad05bc2f27f782ee1aa8272093816e) (ReplayFast.packedGroup 6 0x54a40b301b815201b809a63a999601c80561094067019819201f40ab054806d026c06e02682f601c8e7a01b8262070409b0098e7a00f8181022ca1a63888e604181a5021cada07d40833b38081014c00a3568d2e3bd87c64a0401f01482d63ad801e09240838818e3261a8e6a2fd8d5a062406f0029895014c07e014824a002809a0b540530028eb680d902e8da8d6205940470028099007c07e0028b4e0a28099002c00a021823a007400749b800601480467494053020a38d001c0060209ecd011c406003401f007806e00783ea3d3808a0fa401f0b2923600780460b29491011c2ca01f801e8ad8e7639b9b1e2c48b062c68e3a0f8865e01184fa359814e6ee8146125812e0db8052105403b1c482d600e9d2641a85968189c61022c00a0a64083102852101ec16e15a406f0a7800a05f405f7d69e560fd9d41016c05a79483f674f405b10383fe725405322e9879011c1ce0b5403338c8ed20948221004c23e1b983e5003c0520119bda049812e6d59f5e012800e8289f6e239a07280582ae0a79f8209e9f4e09382fe0d4859200d9f168769dba3cc8c1a3a2400f0119bda01481266d5804a74680320039f160cda1da3c98f7a23b9f82004805e4db857e0168d2e71682027ef814a06d802d017c012014800e7c581266d59d1a00c80466f6804a0cda1da3c98f7a3c8a0ce76382967db8b760da9dba89aa04a7df847678c405b01481266d5800e0b79f15004c06e014800e7c581266d59d1a00c812e7d780466f6804a0cda1da3c88f36104801278c80c603580d225e82367df848a7ce4013014800e7c581266d59d1a00c80466f6804a0cda1da3c8a0ce11d846a7dfa26a76e400f0149d1a04b9f5e0119bda016807a10480820039dba0179e3211d846e7df9f3a25ea26a08d8f9e3cf8011017c0520499b5601680820039dba104805e0119bda012812e7d780c60229f3a122922e7df408b031803201282360348f3a3c18f2a0ae808a16a81be1a7400f01480466f681266d5812e7d7846a847848278c9f3a7df823625e800e1af82ea05c89b654d944d020c052016805e04b9f5e0499b560119bda69e9a820c2833e76e9f6e11aa11e1208c3278c9f7e00386b61af82ea180826a73a84a61ab407b746805a01bc05e1438051017c0520b299aa15c405b01481266d580320119bda012812e7d782fe140839609c83628159f6e76e9e3230688e6106a049014c0460168052017806e02a83a9017c05a0bf80520209db9014c05a01e8356085805a01e835601780466f69ea60149f7e10e86665c9407b01b9b5601682fe01780466f69ea60149f7e74683a200c807a7db81562f39f4e04888c62238b960f7407b01b805a01180a901bc0b2016c05e0119bda7a980527df843a01b9f6e55e83320c6834a0d19d1a76e9b567c5805a2e4810901bdea601b9dba01e9b5602d830205840b701780466f69ea60149f7e10e957901ec0466f6805e7a980527df843a0c5957901bc05e69e9a820ad835e2e583de0e8405f017804601b80b201e80ab04d9d1a02c9b5600c80466f6804a0bf83a27a980527df843a69e9a8202a9f160dc9dba17980e609881ca00981c271689de0ac81d901ec05e01b80b20e89ea60119bda0eaa42e1249f3a00b9f0605e807902cc0527df80466f680b204a84b201c9f5e0a09f0625e800a0679de607e98a501bc05e74680527df9ea60119bda01b9f6e0cc80b67d7897a576a42626d95ce29595d62738b6600940b77468bce7a983320149f7e30580466f69a7669f89be04a9b5601280320559f4e575895e41d812223188ea235a1027e080b602281c642c8dae4dc893502dc3323c98f7a4dca02901bc05e74680466f69ea60149f7e10e9a7a6a080ba02f9b56012803203280aa7c5891a0378c8a23189e224080b615c9dba002806e1a840df37f90ea15c40cb7df80466f69f5e25e95da909827657340bf04a828200295c20aa810d02ec05e0e89d1a7a980466f683020cb9dba6d58492667812a7cea3ae0378281017dea60179dba02083160c69b560e39f6d020c0466f680527dfa26a8338fc27a9843a13d829e09580ca1638665017c0527df9ea60119bda1589f6e02082fe0d283466d59f1604a9f5e0a0897a002805e82ea42662984e201f405f01780466f69a7a6a084d207b81e208da4121789f39020c0521589f6e0119bda7a99f7e02080ba6d581568279f4d02ec12a0d69f5e573a0822369f4d020c0521589f6e7df9ea60119bda909808282095da7d3897a0559f5e04a9b55020c8c60149f6e0119bda7a99f7e10e80ba0d582ce6d59f16121808218f864a7f084f5020d2a6316863a3f340530149dba02f85627db80be0149dba30d9ea60119bda020812a083805a0a0a3ae12b81fd020c05276e84720119bda78c80c67a9841e6d5804a0d2808212b9f3a20482360348f363f084f5020dea602f805276e847278c9b5601181360a49bda34583120af9f4e02085720028e9e7ce8efa03a42bf7a980be0149dba)) (q (ReplayFast.packedGroup 6 0x81b9fde0068e5a004838a663802a029828669880ae2798d06040402b06a82ee045a06e00480da3358be6638838a6638bf68078b1e4bc81ea265822a27684c60088e9a8b381de00a402f036a06e7f780123358bfa2f9806e003801a0018039006c116004838a663a03200c8b62277815e09b8d0a0a380f9003e06e00480da3358bfa2f9806e000838a663800600380328b292c6018400f0018046396a06e00480da3358bfa2f9806e000838a6638bf68078006003831207a851e0a19a624b1814202881f203988021758b9a041400f0458002003822a1549e922c785f9003c012638838a66380060899a620088176057899627680a20068062003808205080de02681de0b6802b1d984b5006e19a01385f67ef40171c4870e02a401300582c20048126000801a0a68e7204ba07200a8dea3599dfe012402b0448016049802a0f5846a090850281e83e20b0801a39ca07204b829a0008012034a3fa0298286012813e495a10100ac12e00582c20068e7281c801200181260009b86806804a01e83ce80c8121006c12604b80163d382c2337846e82a846a32c9e6211d821a0909b86052802e4be93ba29d8a6e01d4017004812e0498016036801a05980422ff8055005c12604b80120db801600d8029015c002017892a0159b0a0fd806900dc08e015a09e00d800100ade567ea83fe7d64017828836d004c07226f80120058cb211d82c20f783e211a846e6e1a0aa052802e06e813e2d94017005801201c805600a8be62fe8126000805a02288de74e83f6793408b06c8001016c232000402b0598011005e06e004c072015802a016a09e005a0960498011016c05605180020a888de23981e645a8059005c3820df801300080120f4801623783fe793402b06380720158126044847600082c239ca10200a807b0b08e6e37a8c8a046808901cc9be0498072036807901cc9be049808e000811280c801e02480720f388ae7fe89ae11d8b1a2c782a239c822a0b7a01a08b834e24a40930a6865d023e0a20f1407b335801a3f640730928716047400f04a800d018c00e02d8141013c21a1c140376c283fe00d404b24a80560e78036103806900dd2127e6402b00a88e62369ad21039b7100ac0161039d3a7559ada2749ba5005db8a2379f9d004c8e62369b720ff9b05003c00e0438109003c24603d8109000c02a01880028288011000c06200a80160008012120836a031400300a801611d80ee3ea80f200a801611d80ee3ea82a2018800e23f8036232804e237887e4178f3226f80920bf8001005c06200a801200a811204b807a00082fe140836a337800e02f807a00a812e00085020f78c92337836a0bf8112018804a00583767d1401700d800e044812e0e5836a01c9db26f4804e116801501cc8de274805602383ce01c404b00a811204b80627d49f626f7804a00082fe14083963379f1a074800d01ec0c201e401776c9f0e87581d648c40030058162000407b03a802a09f812e00383fa00a80620a89e2a044807903ac06200a9ace7439d1e03080ea03cc12e0db40eb00389d203a40ef018801200a40c3018802a030801304b801103ac1126e7408b14083dd018c08a0188889022c0ea00a80ee015a1028058e720b0812e45a808903be03214da3ca04840eb2fe816500ac02a005800100ac02a0598bf605340c32f9816500ac06203a802a827a0f6004406300580c100ac056082806200a88e645a813903ac0ea005813100ac20a003802a4ce40eb0998045030cb6a00040bf6ba9b5a6d385466ab40ab02f80c209680a902ec0ba38c8e7101ede262749bb500ac06210188de74340173ad800601182f600982aa00a8015011c1222d5803207040432fe8042335403b00f8121004c92a0698055001c07e2d48d52084816a0a984fe0eb8266150842203c80ee04489fe08a82e6052a106001801283d8c0a24a8056069804609240070848542052a10627f842209983a62d4807e81b80428d6816e057806e4f18196001a27a0928e3614c84be01e803a38180e9004c9fe2d482b200483a105ac4fe04480f21508b5238c80a64f19fc60ac416386f86ed057c3a20ac83d9056d9be0e8821e081415781c8e71054cf4e0f893be39c414f33080cd051c1260e8400b00281a104ac00a0c84123002819d047c00a06b40170028015043c00a05a410b002815d041c00a5e540fb002863103ac00a49040e70028771038c00a35a40df00286e9035c00a28f40d30028c49032c00a43040c7002850d030c00a5e440bf00293a102ec00a3bd40b700287e902cc00a2b840ab00294b9026c00a1f7409700298c1022c2a20db88e6079406f022892a015406700280961f98185015c0aa026805601b985254a80b663980b212187320198072665811e52584be6369a8a5cc80e203e406701b805661480aa54a809a1f69732019833902dc06e0268526009818202a952a02c80562b680c102cc09a02aa13254a40ab01b80aa0bd8159026c09a63a405702698ea02c8056) (ReplayFast.packedGroup 3 0x45d8012000800a0e883c2003a07239c8e3238da06203383a200180660c3a0720a780ba0358686038400f000801200283a28a28155002c00a0018045002c0020b08e7239b80120bd809e8f2800a089a0720088176056821e66f80fe2c98c8604d8e4e26580a25d38052124853e82a400b0b09b860218151000c0da3358bf60008f4e40b8cde3ad800601182f6066803e00980ca09781aa02540030368cd62fda06e001800a000809e011400b00489aa39a801e38c80cd000e06e00480da3358bfa2f9806e0009fde0018eb6003801a00b82ee06a802a02c80ca005800900ac0da))))) (ReplayFast.packedGroup 0 0x7e000801200283a2))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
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
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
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
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3285:=zl 63 0 [62,61,59,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3471:=zb 15 2 (by decide)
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
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  intro h16 h56 h70 h72 h78 h81 h90 h94 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31288 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1106,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1106,Z1106⟩,⟨(R u16 Z1628 16),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.1.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z345,(zb 48 5 (by decide)),Z345,Z345⟩,⟨(R u72 Z1233 72),(zp true [14,28,47] [] 0 0 (by decide)),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1869,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),Z1869,Z1869⟩,⟨Z2832,(zp false [17,27,57] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1401,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1401,Z1401⟩,⟨Z2155,(zp false [20,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z3097,(zp false [20,24,54] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨Z990,(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨(R Z1516 u94 94),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,(zp false [24,30,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 31 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1160,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1160,Z1160⟩,⟨Z1660,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1660,Z1660⟩,⟨Z2628,(zp false [9,24,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z429,(zb 57 3 (by decide)),Z429,Z429⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [14,41,62] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2956,(zp false [17,39,51] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨(R Z772 u80 80),(zp true [22,26] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1421,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1421,Z1421⟩,⟨bk43.1.2.1.2.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1006,(zp true [11,19,22] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1577,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,27,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3403,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z156,(zb 37 3 (by decide)),Z156,Z156⟩,⟨Z1181,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1181,Z1181⟩,⟨Z1755,(zp true [28,47,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2677 u120 120),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zb 62 2 (by decide)),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1322,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1322,Z1322⟩,⟨Z2017,(zp false [9,24] [46] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z894,(zp true [26,41] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1447,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1447,Z1447⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3232,(zp false [23,27,30] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1028,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z1028,Z1028⟩,⟨Z1593,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1593,Z1593⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3493,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(zb 42 5 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1197,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1197,Z1197⟩,⟨Z1833,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z567,(zp true [11,47] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1382,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1382,Z1382⟩,⟨Z2050,(zp false [17,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z3073,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨Z959,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z959,Z959⟩,⟨Z1471,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z1471,Z1471⟩,⟨bk107.2.1.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3274,(zp false [23,39,53] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z1064,(zp true [11,26,28] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1612,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1612,Z1612⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 28 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1148,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1148,Z1148⟩,⟨(R u16 Z1633 16),(zp true [26,41,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2575,(zp false [9,20,23] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zb 51 4 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1254,(zp true [14,31,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1877,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨(R Z2836 u120 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [19,47] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1408,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90),Z1408,Z1408⟩,⟨Z2178,(zp false [20,54] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z3101,(zp false [20,27,53] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z994,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z994,Z994⟩,⟨Z1524,(zp true [22,28,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3326,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1164,(zp true [14,19,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R Z2651 u56 56),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 59 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1310,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1310,Z1310⟩,⟨Z1955,(zp false [3,20] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2968 u62 62),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z776,(zp true [22,62] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1425,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1425,Z1425⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [20,33,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1016,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1016,Z1016⟩,⟨Z1581,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3432,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 38 3 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1185,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1185,Z1185⟩,⟨(R Z1781 u66 66),(zp true [28,59,62] [] 0 0 (by decide)),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2681,(zp false [17,20,30] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 63 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1326,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1326,Z1326⟩,⟨Z2022,(zp false [17,23] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨bk107.2.2.2.1.1,(zp false [18,24,27] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z906,(zp true [28,31] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1457,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),Z1457,Z1457⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3237,(zp false [23,27,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1032,(zp true [11,22,38] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1600,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1600,Z1600⟩,⟨bk113.1.1.1.2.1,(zp false [6,9,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3500,(zp false [30,39,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(zb 44 4 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1201,Z1201⟩,⟨Z1841,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1841,Z1841⟩,⟨(R Z2757 u56 56),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z579,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),Z579,Z579⟩,⟨Z1387,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1387,Z1387⟩,⟨(R (R Z2072 u8 8) u56 56),(zp false [18,27] [46] 0 1 (by decide)),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z3077,(zp false [20,23,27] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z968,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z968,Z968⟩,⟨Z1489,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u126 Z3293 126),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1083,(zp true [11,26,62] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1616,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1616,Z1616⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 29 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1152,(zp true [11,41,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u16 Z1639 16),(zp true [26,47,59] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.2.1.1.1.1,(zp false [9,20,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u72 Z389 72),(zb 53 1 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1276,(zp true [14,31,59] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z1884,(zp true [38,59,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2893,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1413,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),Z1413,Z1413⟩,⟨(R Z2202 u110 110),(zp false [23,27] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3105,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z998,(zp true [11,14,28] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [22,28,62] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk109.2.1.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3351,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 34 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1172,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1172,Z1172⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2662,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z474,(zb 59 4 (by decide)),Z474,Z474⟩,⟨Z1314,(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),Z1314,Z1314⟩,⟨(R Z1967 u6 6),(zp false [3,39] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2983 126),(zp false [17,53,57] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1430,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1430,Z1430⟩,⟨bk107.1.2.2.1.2.1,(zp false [27,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z3195 126),(zp false [20,51,63] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1020,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z1020,Z1020⟩,⟨Z1585,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨Z2478,(zp false [3,30,39] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3439,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 41 2 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1189,(zp true [14,22,35] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2705,(zp false [17,20,53] [] 0 0 (by decide)),Z2705,Z2705⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1331,(zp true [19,26,47] [] 0 0 (by decide)),Z1331,Z1331⟩,⟨Z2038,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨Z3047,(zp false [18,27,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨(R Z1461 u90 90),(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [51,63] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3258,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1036,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1036,Z1036⟩,⟨Z1604,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,17,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3506,(zp false [33,51,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(zb 47 1 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1212,(zp true [14,26,31] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1853,(zp true [35,47,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2807,(zp false [17,24,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z599,(zp true [14,31] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1391,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1391,Z1391⟩,⟨(R u72 Z2093 72),(zp false [20,24] [40] 1 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z3085,(zp false [20,23,51] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨Z979,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z979,Z979⟩,⟨Z1505,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z1505,Z1505⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3300,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u86 86),(zp true [11,28,59] [] 0 0 (by decide)),(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨Z1620,(zp true [26,28,31] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 30 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1156,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1156,Z1156⟩,⟨(R u16 Z1645 16),(zp true [28,31,35] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u72 Z398 72),(zb 54 1 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1293,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1293,Z1293⟩,⟨Z1888,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1888,Z1888⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,30,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1417,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1417,Z1417⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z1002,(zp true [11,14,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1573,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1573,Z1573⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3359,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1177,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1177,Z1177⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2670,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z484 u14 14),(m.conC 7 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1318,(zp true [19,22,28] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2002,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2002,Z2002⟩,⟨Z2999,(zp false [18,20,24] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1439,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1439,Z1439⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [23,24,27] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1024,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1024,Z1024⟩,⟨Z1589,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1589,Z1589⟩,⟨(R Z2486 u80 80),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3471,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(zb 42 0 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1193,Z1193⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1362,(zp true [19,28,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2046,(zp false [17,39] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z3063,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z936,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Z936,Z936⟩,⟨(R Z1465 u90 90),(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨bk43.2.2.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3263,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z1041,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1041,Z1041⟩,⟨Z1608,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u102 102),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3522,(zp false [39,53,63] [] 0 0 (by decide)),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),(zb 48 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(zp true [14,26,59] [] 0 0 (by decide)),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1859,(R (R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1859,Z1859⟩,⟨Z2828,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1395,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1395,Z1395⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3093,(zp false [20,23,63] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [41,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1510,(zp true [22,26,35] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3309,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩,⟨⟨Z1099,(zp true [11,35,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1624,(zp true [26,28,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 27 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1108,(R (R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1108,Z1108⟩,⟨Z1630,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z346,(zb 51 0 (by decide)),Z346,Z346⟩,⟨(R u72 Z1235 72),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1873,(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1873,Z1873⟩,⟨Z2833,(zp false [17,27,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1403,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1403,Z1403⟩,⟨Z2175,(zp false [20,39] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z3098,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z991,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z991,Z991⟩,⟨(R Z1517 u94 94),(zp true [22,26,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3322,(zp false [24,57,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,(zb 31 5 (by decide)),Z88,Z88⟩,⟨Z1161,(zp true [14,19,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1669,(zp true [28,31,59] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨Z2648,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 57 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1306 u81 81),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨bk45.1.1.2.2.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2960,(zp false [17,39,53] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R Z773 u80 80),(zp true [22,28] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1422,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1422,Z1422⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,30,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1007,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1007,Z1007⟩,⟨Z1578,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3412,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,(zb 38 0 (by decide)),Z161,Z161⟩,⟨Z1182,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1182,Z1182⟩,⟨Z1771,(zp true [28,47,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2678,(zp false [17,20,24] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z512,(zb 62 3 (by decide)),Z512,Z512⟩,⟨Z1323,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨Z2018,(zp false [17,18] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z898,(zp true [26,47] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1448,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1448,Z1448⟩,⟨(R u107 Z2241 107),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3234,(zp false [23,27,51] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1029,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1029,Z1029⟩,⟨Z1594,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1594,Z1594⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3495,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 44 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1198,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1198,Z1198⟩,⟨Z1837,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z570 16),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,(zp true [19,31,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2051,(zp false [17,57] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z3074,(zp false [18,30,54] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z960,(zp true [35,38] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1477,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3283,(zp false [23,51,53] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z1065,(zp true [11,26,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1613,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1613,Z1613⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 28 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1149,(zp true [11,38,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1636,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1636,Z1636⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(zb 51 5 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1255,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1255,Z1255⟩,⟨Z1879,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1879,Z1879⟩,⟨(R Z2837 u120 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [19,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1409,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z1409,Z1409⟩,⟨Z2179,(zp false [20,57] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z3102,(zp false [20,27,54] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨Z995,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨Z1530,(zp true [22,28,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3335,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 33 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1166,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1166,Z1166⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2652,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z455,(zb 59 2 (by decide)),Z455,Z455⟩,⟨Z1311,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1311,Z1311⟩,⟨Z1964,(zp false [3,23] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2971 u62 62),(zp false [17,51,54] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1426,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1426,Z1426⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 Z3185 126),(zp false [20,39,51] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1017,(zp true [11,19,38] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1582,(zp true [22,41,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨Z2435,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨Z3433,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,(zb 39 2 (by decide)),Z165,Z165⟩,⟨Z1186,(zp true [14,22,26] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1327,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨Z2023,(zp false [17,23] [46] 0 1 (by decide)),Z2023,Z2023⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z907,(zp true [28,47] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1458,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),Z1458,Z1458⟩,⟨bk43.2.1.2.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3239,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z1033,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1033,Z1033⟩,⟨Z1601,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1601,Z1601⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3501,(zp false [30,51,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(zb 44 5 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1202,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1202,Z1202⟩,⟨Z1847,(zp true [35,41,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(zp false [17,23,63] [] 0 0 (by decide)),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,(R (R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1388,Z1388⟩,⟨Z2080,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2080,Z2080⟩,⟨Z3078,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨Z969,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z969,Z969⟩,⟨Z1490,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1490,Z1490⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u126 Z3294 126),(zp false [24,27,39] [] 0 0 (by decide)),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u81 81) u86 86),(zp true [11,28,41] [] 0 0 (by decide)),(R (R (R Z1089 u69 69) u81 81) u86 86),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨Z1617,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1617,Z1617⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 29 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1153,(zp true [11,41,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u16 Z1641 16),(zp true [26,47,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zb 53 2 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1278,(zp true [14,31,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1885,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1885,Z1885⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1414,(R (R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u90 90) u120 120),Z1414,Z1414⟩,⟨(R Z2203 u110 110),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z999,(zp true [11,14,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R (R Z1544 u14 14) u62 62),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [3,23,63] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3352,(zp false [27,33,39] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1174,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1174,Z1174⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2663,(zp false [17,18,20] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z475,(zb 59 5 (by decide)),Z475,Z475⟩,⟨Z1315,(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),Z1315,Z1315⟩,⟨(R Z1968 u6 6),(zp false [3,51] [46] 0 1 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u126 Z2984 126),(zp false [17,53,63] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R (zp true [25,37] [32] 0 1 (by decide)) u90 90) u102 102),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1431,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1431,Z1431⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 (R Z3205 u110 110) 126),(zp false [20,53,54] [] 0 0 (by decide)),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1021,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1021,Z1021⟩,⟨Z1586,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1586,Z1586⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [3,30,63] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3460,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zb 41 3 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1190,(zp true [14,22,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1333,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1333,Z1333⟩,⟨Z2041,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2041,Z2041⟩,⟨Z3052,(zp false [18,27,63] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),(zp true [31,41] [32] 0 1 (by decide)),(R (R (R Z932 u66 66) u81 81) u86 86),(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨(R Z1462 u90 90),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [51,63] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3260,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z1037,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1037,Z1037⟩,⟨Z1605,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(zp false [6,17,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3517,(zp false [33,53,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(zb 47 2 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1222 u8 8),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1856,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2809 u56 56),(zp false [17,24,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z605,(zp true [14,35] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1392,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1392,Z1392⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z3087,(zp false [20,23,53] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z980,(zp true [38,59] [16] 0 0 (by decide)),Z980,Z980⟩,⟨Z1506,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1506,Z1506⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u126 Z3302 126),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(zp true [11,28,62] [] 0 0 (by decide)),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1621,(zp true [26,28,41] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.1.2.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1157,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1157,Z1157⟩,⟨Z1647,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1647,Z1647⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(m.conC 3 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [14,38,59] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1889,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1889,Z1889⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1418,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1418,Z1418⟩,⟨bk43.2.1.1.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z1003,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1003,Z1003⟩,⟨Z1574,(zp true [22,35,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,27,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3382,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,(zb 37 0 (by decide)),Z139,Z139⟩,⟨Z1178,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1178,Z1178⟩,⟨Z1731,(zp true [28,41,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2674,(zp false [17,18,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z486 78),(zb 62 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1319,(zp true [19,22,31] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2003,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2003,Z2003⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1444,(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1444,Z1444⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1025,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1025,Z1025⟩,⟨Z1590,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3488,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zb 42 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1194,Z1194⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1365,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1365,Z1365⟩,⟨Z2047,(zp false [17,51] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z3065,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩,⟨⟨Z941,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z941,Z941⟩,⟨Z1466,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,9,20] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3264,(zp false [23,30,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z1042,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1042,Z1042⟩,⟨Z1609,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1609,Z1609⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3524,(zp false [51,53,63] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),(zb 48 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(zp true [14,26,62] [] 0 0 (by decide)),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1862,(R (R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1862,Z1862⟩,⟨Z2829,(zp false [17,27,39] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R Z613 u80 80),(zp true [14,59] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1397,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3094,(zp false [20,24,27] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨(R Z986 u81 81),(R (R (zp true [41,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1513 u94 94),(zp true [22,26,38] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3315 u120 120),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1100,(zp true [11,35,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1625,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1625,Z1625⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 27 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1110,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1110,Z1110⟩,⟨(R u16 Z1631 16),(R (R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z352 u69 69),(zb 51 1 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u72 Z1244 72),(zp true [14,28,59] [] 0 0 (by decide)),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1875,(R (R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1875,Z1875⟩,⟨(R Z2834 u120 120),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z618,(zp true [19,26] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1404,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1404,Z1404⟩,⟨Z2176,(zp false [20,51] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3099,(zp false [20,27,33] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z992,(zp true [47,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1520,(zp true [22,28,31] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.2.1.1.1.2,(zp false [3,20,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3324,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 11 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1162,(zp true [14,19,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [28,31,62] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R Z2649 u56 56),(zp false [9,27,39] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1308,(zp true [14,47,59] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2962,(zp false [17,39,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z774 u80 80),(zp true [22,47] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1423,(R (zp true [21,28,31] [] 0 0 (by decide)) u86 86),Z1423,Z1423⟩,⟨(R u43 Z2225 43),(zp false [24,30] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1008,(zp true [11,19,26] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1579,(zp true [22,38,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3417,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 38 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1183,Z1183⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R Z2679 u120 120),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 4 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1324,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨Z2020,(zp false [17,20] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,23,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z904,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z904,Z904⟩,⟨Z1449,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1449,Z1449⟩,⟨Z2242,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2242,Z2242⟩,⟨Z3235,(zp false [23,27,53] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1030,(zp true [11,22,28] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1596,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1596,Z1596⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3496,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z300,(zb 44 1 (by decide)),Z300,Z300⟩,⟨Z1199,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1199,Z1199⟩,⟨Z1838,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1838,Z1838⟩,⟨Z2734,(zp false [17,23,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,59] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1385,(zp true [19,35,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2054,(zp false [18,20] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z3075,(zp false [18,39,51] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z962,(zp true [35,47] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1487,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1487,Z1487⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R (R Z3285 u56 56) u62 62),(zp false [23,53,57] [] 0 0 (by decide)),(R (R Z3285 u56 56) u62 62),(R (R Z3285 u56 56) u62 62)⟩⟩,⟨⟨Z1067,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1067,Z1067⟩,⟨Z1614,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 28 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1150,(zp true [11,41,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u16 Z1637 16),(zp true [26,41,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u72 Z385 72),(zb 52 5 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1261,(zp true [14,31,41] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨Z1880,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1880,Z1880⟩,⟨(R Z2838 u120 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1410,(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90) u102 102),Z1410,Z1410⟩,⟨Z2197,(zp false [20,63] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z3103,(zp false [20,27,57] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨Z996,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z996,Z996⟩,⟨(R Z1540 u14 14),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk109.1.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3337,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1167,(zp true [14,19,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z1676 u80 80),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2653 u56 56),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z459,(m.conC 8 (by decide)),Z459,Z459⟩,⟨Z1312,(zp true [14,59,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R Z1965 u6 6),(zp false [3,27] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2973 126),(zp false [17,51,63] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1428,(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1428,Z1428⟩,⟨bk107.2.1.1.1.1,(zp false [27,30] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z3186 126),(zp false [20,39,53] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1018,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨Z1583,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1583,Z1583⟩,⟨(R u16 Z2455 16),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3434,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 41 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1187,(zp true [14,22,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1784,(zp true [31,35,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,19] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1328,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1328,Z1328⟩,⟨Z2025,(zp false [17,24] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z908,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z908,Z908⟩,⟨Z1459,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1459,Z1459⟩,⟨bk43.2.1.2.1.1,(zp false [39,54] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3244,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩,⟨⟨Z1034,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1034,Z1034⟩,⟨Z1602,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1602,Z1602⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3503,(zp false [33,39,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),(m.conC 4 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1203,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1203,Z1203⟩,⟨Z1849,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨Z2787,(zp false [17,24,27] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z589,(zp true [14,26] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1389,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1389,Z1389⟩,⟨(R u72 Z2082 72),(zp false [20,23] [40] 1 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z3080,(zp false [20,23,30] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z970,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z970,Z970⟩,⟨Z1492,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1492,Z1492⟩,⟨bk107.2.2.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3296,(zp false [24,27,57] [] 0 0 (by decide)),Z3296,Z3296⟩⟩,⟨⟨(R (R Z1090 u81 81) u86 86),(zp true [11,28,47] [] 0 0 (by decide)),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1618,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1618,Z1618⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 30 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1154,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1154,Z1154⟩,⟨(R u16 Z1642 16),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zb 53 4 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1279,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1279,Z1279⟩,⟨Z1886,(zp true [41,47,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1415,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90),Z1415,Z1415⟩,⟨(R Z2204 u110 110),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1000,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1000,Z1000⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [22,31,59] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3353,(zp false [27,51,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1175,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1175,Z1175⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2664,(zp false [17,18,23] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R Z480 u14 14),(m.conC 0 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1316,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1316,Z1316⟩,⟨(R Z1969 u6 6),(zp false [6,20] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u126 Z2989 126),(zp false [17,57,63] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1432,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1432,Z1432⟩,⟨bk107.1.2.2.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(zp false [20,53,57] [] 0 0 (by decide)),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1022,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1022,Z1022⟩,⟨Z1587,(zp true [22,59,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [3,33,39] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3465,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(zb 41 4 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1191,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1191,Z1191⟩,⟨Z1807,(zp true [31,38,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1360,(zp true [19,26,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2043,(zp false [17,30] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z3053,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3053,Z3053⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),(zp true [31,47] [32] 0 1 (by decide)),(R (R (R Z933 u66 66) u81 81) u90 90),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨(R Z1463 u90 90),(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3261,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3261,Z3261⟩⟩,⟨⟨Z1038,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1038,Z1038⟩,⟨Z1606,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1606,Z1606⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3519,(zp false [39,51,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),(zb 47 4 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1223 u56 56),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1857,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2810 u56 56),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z607,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z607,Z607⟩,⟨Z1393,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1393,Z1393⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,27] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3089,(zp false [20,23,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R Z983 u81 81),(zp true [38,59] [32] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1507,(zp true [22,26,28] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u126 Z3303 126),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z1096,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1096,Z1096⟩,⟨Z1622,(zp true [26,28,47] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 31 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1158,(zp true [11,59,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1656,(zp true [28,31,41] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z406,(zb 54 5 (by decide)),Z406,Z406⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1890,(zp true [41,59,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2946,(zp false [17,33,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z750,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z750,Z750⟩,⟨Z1419,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1419,Z1419⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z1004,(zp true [11,14,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1575,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,27,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3385,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,(zb 37 1 (by decide)),Z141,Z141⟩,⟨Z1179,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1179,Z1179⟩,⟨Z1742,(zp true [28,41,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2675 u120 120),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 6 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1320,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1320,Z1320⟩,⟨Z2006,(zp false [6,54] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1445,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1445,Z1445⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3211,(zp false [23,24,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1026,Z1026⟩,⟨Z1591,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1591,Z1591⟩,⟨bk49.1.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3489,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(zb 42 2 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1195,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1195,Z1195⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z559,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z559,Z559⟩,⟨Z1371,(zp true [19,28,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2048,(zp false [17,53] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z3067,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z957,(zp true [31,59] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1467,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3270,(zp false [23,33,39] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z1044,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1044,Z1044⟩,⟨Z1610,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1610,Z1610⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [6,20,53] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z343,(zb 48 2 (by decide)),Z343,Z343⟩,⟨(R (R Z1227 u8 8) u56 56),(zp true [14,28,31] [] 0 0 (by decide)),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1863,(R (R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1863,Z1863⟩,⟨Z2830,(zp false [17,27,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z614 u80 80),(zp true [14,62] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1398,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),Z1398,Z1398⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3095,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1514 u94 94),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3317,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1102,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z1626,(zp true [26,31,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 28 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1113,(zp true [11,38,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1632,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1632,Z1632⟩,⟨Z2574,(zp false [9,18,23] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(zb 51 2 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1249 u86 86) u120 120),(zp true [14,28,62] [] 0 0 (by decide)),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1876,(zp true [38,41,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2835 u120 120),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,28] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1407,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1407,Z1407⟩,⟨Z2177,(zp false [20,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z3100,(zp false [20,27,51] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨Z993,(zp true [47,62] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1521,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1521,Z1521⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3325,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1163,(zp true [14,19,38] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R Z1673 u94 94),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2650 u56 56),(zp false [9,27,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 59 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1309,(zp true [14,47,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R (R Z1939 u69 69) u102 102),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2966,(zp false [17,39,63] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1424,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),Z1424,Z1424⟩,⟨bk107.1.2.2.2.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1009,(zp true [11,19,31] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1580,(zp true [22,41,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3418,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 38 2 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1184,Z1184⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R Z2680 u120 120),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 5 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1325,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1325,Z1325⟩,⟨Z2021,(zp false [17,20] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z905,(zp true [26,62] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1456,(R (R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u102 102) u120 120),Z1456,Z1456⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3236,(zp false [23,27,54] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z1031,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1031,Z1031⟩,⟨Z1599,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1599,Z1599⟩,⟨(R u49 Z2505 49),(zp false [3,51,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z320,(zb 44 2 (by decide)),Z320,Z320⟩,⟨Z1200,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1200,Z1200⟩,⟨Z1840,(R (R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1840,Z1840⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [17,23,54] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,62] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1386,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1386,Z1386⟩,⟨Z2060,(zp false [18,23] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z3076,(zp false [20,23,24] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z967,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z967,Z967⟩,⟨Z1488,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1488,Z1488⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u126 Z3291 126),(zp false [23,53,63] [] 0 0 (by decide)),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1068,(zp true [11,26,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1615,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1615,Z1615⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 28 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1151,Z1151⟩,⟨Z1638,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1638,Z1638⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u72 Z386 72),(zb 53 0 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1275,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1275,Z1275⟩,⟨Z1883,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1883,Z1883⟩,⟨Z2839,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1411,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),Z1411,Z1411⟩,⟨Z2201,(zp false [23,24] [40] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3104,(zp false [20,27,63] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z997,(zp true [11,14,26] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R Z1541 u62 62),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk109.1.2.1.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3339,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1168,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1168,Z1168⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2654 u56 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z463,(zb 59 3 (by decide)),Z463,Z463⟩,⟨Z1313,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1313,Z1313⟩,⟨(R Z1966 u6 6),(zp false [3,39] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u126 Z2978 126),(zp false [17,53,54] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1429,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1429,Z1429⟩,⟨bk107.1.2.2.2.1.1,(zp false [27,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3189 126),(zp false [20,51,53] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1019,(zp true [11,19,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1584,(zp true [22,47,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2456,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩,⟨Z3437,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 41 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1188,(zp true [14,22,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1330,(zp true [19,26,31] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2026,(zp false [17,27] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(zp true [31,35] [32] 0 1 (by decide)),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨(R Z1460 u90 90),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [39,63] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3246,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3246,Z3246⟩⟩,⟨⟨Z1035,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1035,Z1035⟩,⟨Z1603,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u90 90) u102 102),Z1603,Z1603⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3505,(zp false [33,51,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(zb 47 0 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1206,(zp true [14,26,28] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1850,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1850,Z1850⟩,⟨Z2801,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z594,(zp true [14,28] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1390,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1390,Z1390⟩,⟨(R u72 Z2084 72),(zp false [20,23] [46] 0 1 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z3082,(zp false [20,23,39] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨Z972,(R (R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u102 102) u120 120),Z972,Z972⟩,⟨Z1503,(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1503,Z1503⟩,⟨Z2294,(zp false [3,17,53] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨Z3297,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨Z1619,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z1619,Z1619⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(zb 30 1 (by decide)),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1155,(zp true [11,47,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u16 Z1644 16),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zb 53 5 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1292,(R (R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1292,Z1292⟩,⟨Z1887,(zp true [41,47,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),Z724,Z724⟩,⟨Z1416,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),Z1416,Z1416⟩,⟨bk43.1.2.2.2.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z1001,(zp true [11,14,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1572,(zp true [22,31,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3357,(zp false [27,51,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1176,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1176,Z1176⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2669,(zp false [17,18,27] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R Z481 u14 14),(m.conC 1 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1317,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨Z1996,(zp false [6,27] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R Z2996 u90 90),(zp false [18,20,23] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1434,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1434,Z1434⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(zp false [20,53,63] [] 0 0 (by decide)),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1023,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1023,Z1023⟩,⟨Z1588,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [3,33,51] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3467,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z176,(zb 41 5 (by decide)),Z176,Z176⟩,⟨Z1192,(zp true [14,22,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1361,(zp true [19,28,35] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2044,(zp false [17,39] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z3054,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3054,Z3054⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1464,(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1464,Z1464⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3262,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1040,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1040,Z1040⟩,⟨Z1607,(R (R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90) u102 102) u120 120),Z1607,Z1607⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3521,(zp false [39,51,63] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),(m.conC 10 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1858,(zp true [35,59,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2827,(zp false [17,24,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z611,(zp true [14,47] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1394,(zp true [19,59,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3091,(zp false [20,23,57] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨(R Z984 u81 81),(zp true [41,47] [32] 0 1 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1509,(zp true [22,26,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.1.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u126 Z3306 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1097,(zp true [11,31,59] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1623,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1623,Z1623⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zb 31 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1159,(zp true [14,19,22] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1658,(zp true [28,31,47] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 9 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [14,41,59] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2949,(zp false [17,33,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z764,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z764,Z764⟩,⟨Z1420,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1420,Z1420⟩,⟨bk43.1.2.1.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z1005,(zp true [11,14,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1576,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u102 102) u120 120),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,27,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3388,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z150,(zb 37 2 (by decide)),Z150,Z150⟩,⟨Z1180,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1180,Z1180⟩,⟨Z1754,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2676 u120 120),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1321,(zp true [19,22,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2015,(zp false [9,20] [40] 1 0 (by decide)),Z2015,Z2015⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z883,(zp true [26,31] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1446,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1446,Z1446⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3220,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1027,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z1027,Z1027⟩,⟨Z1592,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3491,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z187,(zb 42 4 (by decide)),Z187,Z187⟩,⟨Z1196,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1196,Z1196⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z565,(zp true [11,41] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1381,(zp true [19,31,38] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2049,(zp false [17,53] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z3070,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨Z958,(zp true [31,62] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1468,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1468,Z1468⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3271,(zp false [23,33,53] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z1063,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1063,Z1063⟩,⟨Z1611,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1611,Z1611⟩,⟨Z2522,(zp false [6,20,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z344,(zb 48 4 (by decide)),Z344,Z344⟩,⟨Z1232,(zp true [14,28,41] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z1866,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1866,Z1866⟩,⟨Z2831,(zp false [17,27,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z615,(zp true [19,22] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1400,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1400,Z1400⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3096,(zp false [20,24,53] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z989,(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨(R Z1515 u94 94),(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3318,(zp false [24,30,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1104,(zp true [11,35,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1627,(zp true [26,31,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 26 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
