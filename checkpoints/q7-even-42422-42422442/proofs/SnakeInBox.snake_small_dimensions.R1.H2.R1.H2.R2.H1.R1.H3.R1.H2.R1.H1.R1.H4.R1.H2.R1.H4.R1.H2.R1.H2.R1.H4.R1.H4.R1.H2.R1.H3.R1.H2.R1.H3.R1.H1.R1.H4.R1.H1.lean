import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s28770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648916504592) (lf 8781695110963702595632) (lf 57349)) (node (lf 97318390292645) (lf 1117005965339246616) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1080980466318344244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 9002812823478508863496) (lf 1974385) (lf 1974385))) (node (node (lf 109960357789828) (lf 1080971125167358006) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538661720085) (lf 1144030862041055262) (lf 33538661720085) (lf 33538661720085)) (node (lf 729111) (lf 9372062984415078187066) (lf 729111) (lf 729111)) (node (lf 8523800631) (lf 9002803818478277361676) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 837764092583575568) (lf 14295408773) (lf 14295408773)) (node (lf 33539064504365) (lf 136347764326440) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 950362884595482632) (lf 843877) (lf 843877)) (node (lf 1729450434685173856) (lf 8707664924895688933396) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 10846928731713944436742) (lf 1144050653250650128) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535120437257) (lf 17046683700) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 1044957720908464176) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 7010528451209908797478) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 10939072542) (lf 8781496956978144444472) (lf 1597579)) (node (lf 130304812884133) (lf 139646433460248) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 837769594571014198) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161841) (lf 9002866866674037407752) (lf 7584161841) (lf 7584161841))) (node (node (lf 1155085) (lf 1117005968225271886) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 12214255656) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 9372026963314640552008) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 8707718963693170966540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959676955) (lf 1015824) (lf 3959676955) (lf 3959676955)) (node (lf 1432213954964701238) (lf 900814488306352172) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1990891) (lf 1004406080392364044) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 7674593222366639472676) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128487) (lf 8321826840) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013001) (lf 13422559304) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 6272523563778688778248) (lf 16040960235) (lf 16040960235)) (node (lf 3424599) (lf 9002857875967457067046) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 10939531304) (lf 8781695117560772362300) (lf 13221568645)) (node (lf 1369155862660481040) (lf 12214255646) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 62128917192721) (lf 9150666024534118629430) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367650955440) (lf 9002677717688710758412) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 113259295359110) (lf 1144050657881211000) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136297) (lf 8321925160) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 9371900865823608832078) (lf 614427) (lf 614427)) (node (lf 8523833403) (lf 9002776797980024717326) (lf 8523833403) (lf 8523833403))) (node (node (lf 1810621) (lf 102261024309264) (lf 1810621) (lf 1810621)) (node (lf 104466222612656) (lf 837764095133827116) (lf 104466222612656) (lf 104466222612656)) (node (lf 7852564517) (lf 1004399484933111844) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 6936768495413189017636) (lf 3227941) (lf 3227941))) (node (node (lf 10994736881380184383522) (lf 16107044888) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8634004080183119200394) (lf 131955623329876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630956) (lf 7674512142180183867400) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178861) (lf 8707691958588081111082) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 13826023502) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286643) (lf 1080963973643681822) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728659) (lf 927843784262795322) (lf 1728659) (lf 1728659)) (node (lf 66528305913909) (lf 6494019602851450667020) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389090457605734408) (lf 102258473943056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105016045559987) (lf 1080976068271767592) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321749) (lf 1117009264142909524) (lf 6510321749) (lf 6510321749)) (node (lf 140204578824383) (lf 6567779561946705330196) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 1144026463994478608) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 950356289807319082) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 7010609514903689986084) (lf 3162419) (lf 3162419))) (node (node (lf 33538124898341) (lf 1144014369366392856) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301325) (lf 918836583665713204) (lf 121510062301325) (lf 121510062301325)) (node (lf 110621361578709332567834702) (lf 8560036922513145774088) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3219847) (lf 8707664940288851722288) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 107213926793240) (lf 7674674294856513683506) (lf 155655)) (node (lf 103915460059301) (lf 1080980466318344216) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 136347495694388) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946225) (lf 8560117987306438590472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1138699) (lf 918841538850160698) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 139646433230878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777875) (lf 8855355999663247949896) (lf 1777875) (lf 1777875)) (node (lf 16712130743) (lf 6936804511016068513804) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 94566321848336) (lf 3691192343) (lf 3691192343)) (node (lf 1423171021246464044) (lf 100067101294636) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 876647) (lf 936823495659749384) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 9002839851673342902292) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192639614982) (lf 102258473943064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877768) (lf 131953610063926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 1044951124375568440) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 7674638259462424887334) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 13087014942) (lf 9003074058645175894072) (lf 872488965)) (node (lf 8707709976289488486564) (lf 8321826846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 9371864823832450269238) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 8781587002582412951560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887797121270128132100) (lf 1144030864524427348) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642841255) (lf 13825065000) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 8855365009061525962828) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238713) (lf 6272559595874242691086) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 6442876944) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 1080958476085526572) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 950362884998135822) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 6567806592340562624548) (lf 3375385) (lf 3375385))) (node (node (lf 31339370061861) (lf 900814488306286616) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 113263388508236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 7674476113383164837896) (lf 16846282987) (lf 16846282987)) (node (lf 3375457) (lf 6936768498711723900970) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 13087244328) (lf 11074183301) (lf 11074183301)) (node (lf 16107577516) (lf 1015838) (lf 16107577516) (lf 16107577516)) (node (lf 132505178595529) (lf 9372062982216054931510) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 6567779557548658819084) (lf 7852679219) (lf 7852679219))) (node (node (lf 113259295359110) (lf 196624) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279021593) (lf 100063880069160) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810635) (lf 1080977168588996686) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 6936777490517815869454) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832607373) (lf 1144016568389681168) (lf 14832607373) (lf 14832607373)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1004403882979688484) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 8707655926492527198244) (lf 3162407) (lf 3162407))) (node (node (lf 102815948431499) (lf 100059182432280) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 16643981408) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 6493992579054663139336) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342701) (lf 8560136020396645777450) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 102261024309278) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632852) (lf 954865382027067450) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187076642734132) (lf 7010528436916257636364) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 109955994943504) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 1080977167783411752) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369941) (lf 131949717749856) (lf 8389369941) (lf 8389369941)) (node (lf 1148553160883421374) (lf 9002749779680795328532) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29140078370853) (lf 1144027563506122768) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 1144008871808598060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 950362886877184042) (lf 15638257831) (lf 15638257831)) (node (lf 3408183) (lf 8707709969688055742500) (lf 3408183) (lf 3408183))) (node (node (lf 59927477723179) (lf 1080966172666970136) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629901) (lf 109959484866612) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541540430) (lf 7010528434717234380808) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3383707) (lf 8560118009296671146032) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 109964249595928) (lf 9002857882564526833714) (lf 1335429)) (node (lf 130303739125901) (lf 136347495694360) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 131949717749812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211025) (lf 7231970428395444469768) (lf 7584211025) (lf 7584211025))) (node (node (lf 9597722763) (lf 1144021520219095098) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 136347764326430) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 8855365006862502707272) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 9002839847275296391180) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 12482723856) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548475) (lf 116559775957036) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 950349690724188172) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 8321744920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 113262180548666) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 1044951124644003900) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424585) (lf 8560118003799113007142) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 13087244318) (lf 8560172059089269456956) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 900814488306286622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 9371873831031705026614) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 6936615359831718608908) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988677) (lf 10939760736) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 16643981352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 9150666036628746534988) (lf 5973286937) (lf 5973286937)) (node (lf 1121531563521933496) (lf 6936714440123032567822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094669) (lf 139646432870416) (lf 10403094669) (lf 10403094669)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 950352989795991572) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 7231889378995314442276) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999397) (lf 1080958476085461016) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 13691224140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 6493893499862860808200) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 9002803834970951778346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 107213927219244) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 112155286732830) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080978823360118984) (lf 900822186498523194) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16577880243) (lf 7674584201973245181964) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 6442647568) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 1080966172666970152) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 1144027563506499662) (lf 1728715) (lf 1728715)) (node (lf 8389566525) (lf 7231970431693979353102) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960982613777399822) (lf 1080973869248479248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1062965521542905892) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 8707664933691781955620) (lf 3326247) (lf 3326247))) (node (node (lf 1053936882281627786) (lf 136347495333912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323595) (lf 16107143280) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 8560027915313891016712) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342703) (lf 8707746001783609655338) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926082057) (lf 17046986878) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 918844280247222302) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1080966172667281466) (lf 134704470204565) (lf 134704470204565)) (node (lf 136355885498596) (lf 8707628891700623392780) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7748434236364146507923) (lf 6442778640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528610987) (lf 1144030862041055272) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 139646433460320) (lf 794719) (lf 794719)) (node (lf 8523849825) (lf 8707628896098669903892) (lf 8523849825) (lf 8523849825))) (node (node (lf 88255274414891845003001860) (lf 131948912312336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 12214255668) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 950373881993625642) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 8707718976887310499876) (lf 3326265) (lf 3326265))) (node (node (lf 59926672416805) (lf 927851479636181016) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 1080976068271767604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058063) (lf 6789194527430081380360) (lf 132507192058063) (lf 132507192058063)) (node (lf 13086556176) (lf 7231970450385677025328) (lf 13086556176) (lf 13086556176))))) (node (node (node (node (lf 1335431) (lf 10939760664) (lf 7231970454783723536440) (lf 1335431)) (node (lf 103915728511117) (lf 131949717749784) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 139646433460276) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 8781496930589865377800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 1144024267454660680) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 94561490010152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 954873080487510088) (lf 2023647) (lf 2023647)) (node (lf 8121131113) (lf 8560136003903971360780) (lf 8121131113) (lf 8121131113))) (node (node (lf 10330573028832560988180) (lf 14227767312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576148511) (lf 11543740460) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 950356287794053132) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 112155286634520) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 12483264570) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1071972722408276028) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 7674692302657953431590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 1597480) (lf 8707800054874742849596) (lf 4630814725)) (node (lf 62125695639569) (lf 1080958476085461022) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 1080963973644025910) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 6567707499954620760076) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 1144046259834699888) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 112155286732840) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885001) (lf 9372062994310682837068) (lf 16711885001) (lf 16711885001)) (node (lf 1121530463204868280) (lf 6936741461720796839950) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1548437) (lf 100063880069136) (lf 1548437) (lf 1548437)) (node (lf 12685090993) (lf 9371765739143089799212) (lf 12685090993) (lf 12685090993)) (node (lf 7852630117) (lf 1004393987374891044) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 8781415881189735350308) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128457) (lf 12482723864) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 136353267253326) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 8559928836122088685576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178857) (lf 6936804527508742930474) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376620322978) (lf 8321925150) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 8855355991966666555450) (lf 696403) (lf 696403)) (node (lf 68727329415221) (lf 9002749775282748817420) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361882121) (lf 2684600336) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638710399019) (lf 1080973869248479272) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 1144030862041153620) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 8781496933888400261134) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 112156629106704) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 927836087681400876) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 1004403883113906214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 7674674287159932289060) (lf 3178801) (lf 3178801))) (node (node (lf 26941055131685) (lf 900819985864507416) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 17046683772) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218401956012) (lf 6789149491433807593480) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3309941) (lf 9003074050948594499626) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79791760605869320014209030) (lf 13087244340) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325524332597) (lf 1144026463994478622) (lf 64325524332597) (lf 64325524332597)) (node (lf 9002984002601856041108) (lf 9150666026733141884986) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136355885383892) (lf 6789194529629104635916) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 83418980840614172431630340) (lf 139646432772112) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 139646433230888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1144050653250683000) (lf 1827023) (lf 1827023)) (node (lf 8389599345) (lf 8707655917696434176020) (lf 8389599345) (lf 8389599345))) (node (node (lf 1026915284114751620) (lf 1117024657037197328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 786484) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820840) (lf 1098994318964588586) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244349) (lf 8781713118765142343716) (lf 3244349) (lf 3244349))) (node (node (lf 33538124849165) (lf 112156629106712) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139655) (lf 1117005965339246644) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796814) (lf 8560081958509419560968) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 107214866432016) (lf 8781496952580097933360) (lf 107214866432016) (lf 107214866432016)))))) (node (node (node (node (node (lf 90117) (lf 139651063988240) (lf 8781713125362212110384) (lf 90117)) (node (lf 103915728511147) (lf 113258019799064) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929432590) (lf 1117009263874179124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 6936804508817045258248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 109960357789828) (lf 1116999922186387510) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524299813) (lf 131948912312350) (lf 64325524299813) (lf 64325524299813)) (node (lf 581655) (lf 1144016568390221882) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 6789203536828359393292) (lf 16712130803) (lf 16712130803))) (node (node (lf 116558232961156) (lf 900814488306286608) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860085) (lf 1144050653250650152) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 1004406080123928584) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 9002812830075578630164) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192706764834) (lf 139646433460240) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 102266795671606) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 1062965522348212272) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 8707628905994274553894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 94568939094046) (lf 9002857885863061717048) (lf 1597587)) (node (lf 130303739076749) (lf 327710) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 900819989354315830) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 7674728314962298044424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217707533) (lf 113260637421646) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091751) (lf 12482723880) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1117002667073142856) (lf 6510288981) (lf 6510288981)) (node (lf 136905775554745) (lf 8707908114877520871436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 17046683664) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 918828887084269612) (lf 12819325111) (lf 12819325111)) (node (lf 1925315) (lf 1062965519932293132) (lf 1925315) (lf 1925315)) (node (lf 3227925) (lf 8560036937906308562980) (lf 3227925) (lf 3227925))) (node (node (lf 31338833174537) (lf 139646432772120) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 131954818023496) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 6789032397843495747592) (lf 16846266603) (lf 16846266603)) (node (lf 3391835) (lf 8707718977986822127654) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 13087014952) (lf 9003056046445689634876) (lf 10000375941)) (node (lf 1369155862660448272) (lf 12482723870) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901283135817486237712) (lf 1080963974449463350) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085497268139327664) (lf 6125057699778824273932) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 113259295359110) (lf 139648916504700) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136281) (lf 139646432870440) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 1080977167783559246) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 6936768483318561112078) (lf 17114816755) (lf 17114816755))) (node (node (lf 12684796045) (lf 1080966172666970128) (lf 12684796045) (lf 12684796045)) (node (lf 565315) (lf 8855274919476792344620) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 950357388916310052) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 7010555471708161441828) (lf 3260709) (lf 3260709))) (node (node (lf 10994736873683535806474) (lf 16643981336) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 14228095060) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 8707529810309797806088) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195245) (lf 7010609518202224869418) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355835527) (lf 1335392) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 100063880069150) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 8855364999165921312826) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 6567806579146423091212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 8321744912) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 1117004865827602472) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321741) (lf 9372062998708729348180) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678942) (lf 6789140490831622602772) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400995) (lf 1080977167783411728) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1080958476085887020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1004399485335765034) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 7231970443788607258660) (lf 3227955) (lf 3227955))) (node (node (lf 24741897609229) (lf 900822184887795736) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 102261024309300) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541573222) (lf 8707610875103090622472) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3391869) (lf 9002812845468741419056) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 1597464) (lf 8707691962986127622194) (lf 1106053)) (node (lf 95119232770189) (lf 1117009263874179096) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 8322285620) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211049) (lf 8707691939896383438856) (lf 7584211049) (lf 7584211049))) (node (node (lf 1006739467) (lf 107214866743354) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1117024657037197342) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 9150503904843137646664) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 7231952416195958210572) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691241495) (lf 1144008871808172048) (lf 3691241495) (lf 3691241495)) (node (lf 11658900734477227950124) (lf 102266124582956) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 942183) (lf 1004417075240370184) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 7010609506107596963860) (lf 3350935) (lf 3350935))) (node (node (lf 100066766635142) (lf 6442696728) (lf 100066766635142) (lf 100066766635142)) (node (lf 99135754527527676485861384) (lf 12214829110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 1062972119954849848) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 8560081975002093977638) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 131954482479134) (lf 8707718990081450033212) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 11543085086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412305) (lf 927841585239539766) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107185) (lf 9002947931467330224136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9887797121270329483268) (lf 1144030866671910996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 100617327796375) (lf 14227767336) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 927853681746493516) (lf 6510288969) (lf 6510288969)) (node (lf 136905641107641) (lf 6493920524759159963662) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269909) (lf 131948911951888) (lf 1269909) (lf 1269909)) (node (lf 139650796044470) (lf 1116987273641361452) (lf 139650796044470) (lf 139650796044470)) (node (lf 1597603) (lf 1004406080526581774) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 6789167521225479897124) (lf 3408153) (lf 3408153))) (node (node (lf 26940786647049) (lf 927836086473162776) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 116561923440716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 7674638261661448142890) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 139648916504616) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 17046683678) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1144014369366966326) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846332147) (lf 6789140486433576091660) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 102258473893904) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511025036863824265240) (lf 1144014369366392872) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056413) (lf 9372026966613175435342) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 6936804512115580141582) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282450497676) (lf 918844280247222288) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1613893) (lf 7600959372857044434988) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 950362886474530852) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 9002803831672416895012) (lf 3211559) (lf 3211559))) (node (node (lf 129205167038635) (lf 109955995041816) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 1015904) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 6567779555349635563528) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162479) (lf 8707709972986590625834) (lf 3162479) (lf 3162479)))) (node (node (node (lf 22541666230281) (lf 16644595832) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834773) (lf 1116994970222805022) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771141) (lf 8855392020763685584954) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641320661) (lf 7231889365801174908940) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 112155286634512) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 113258019799080) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832804045) (lf 1144046255204073568) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 6936723450620822208532) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88253503491431971867082756) (lf 1117009263874179088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1080958476891324460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1004406082405629994) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 8781496945983028166692) (lf 3424567) (lf 3424567))) (node (node (lf 59926403964941) (lf 1116994970222805016) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 1144024264971190324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 7674611221371986198536) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506559) (lf 8707691961886615994416) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 13087014936) (lf 7674701316454277955634) (lf 1597573)) (node (lf 103915728511141) (lf 8322285592) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 1144046255204073524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210993) (lf 7674692286165279014920) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403029131) (lf 109964249792584) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 1144050653250650142) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 9150512912042392404040) (lf 1728711) (lf 1728711)) (node (lf 9372063017957968363702) (lf 7010609501709550452748) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 31337759285257) (lf 13422362640) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107373) (lf 11543511084) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 1004392886252634124) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 8707709960891962720276) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981061849222) (lf 139646432690200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 12483035194) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 1044957721713770556) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359055) (lf 8707691956389057855526) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 139648916504606) (lf 8707746011679214305340) (lf 4630618117)) (node (lf 1450033) (lf 927836086473162782) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 954863183003811894) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856721) (lf 6051198665889813790732) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472325) (lf 13087244384) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 1015848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 1080976069077368908) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521802424) (lf 8707601871202370748430) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12684845205) (lf 837769590141796368) (lf 12684845205) (lf 12684845205)) (node (lf 12819308721) (lf 819749696624312364) (lf 12819308721) (lf 12819308721)) (node (lf 7852597349) (lf 1004403881905946644) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 7674611236765148987428) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 94566321848344) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 6789041405042750504968) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539297) (lf 6789203553321033809962) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 94568939749420) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 6442876958) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131955422773452) (lf 900822188377571386) (lf 131955422773452) (lf 131955422773452)) (node (lf 16846315699) (lf 8560027917512914272268) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898505) (lf 131948911722512) (lf 44531361898505) (lf 44531361898505)) (node (lf 16644513974) (lf 102262903357480) (lf 16644513974) (lf 16644513974)) (node (lf 2056403) (lf 1080980466318442580) (lf 2056403) (lf 2056403)) (node (lf 8389500989) (lf 7674692289463813898254) (lf 8389500989) (lf 8389500989))) (node (node (lf 10551960982613777367054) (lf 109959484866576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 900814491796176940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1062972118612672548) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 9002812838871671652388) (lf 3162411) (lf 3162411))) (node (node (lf 8633913990596238000266) (lf 8321925144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 139654083887216) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152652) (lf 8707601867903835865096) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3482023) (lf 8707800044979138199594) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 17047249022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64324987412501) (lf 109959484866590) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 1116994970223116346) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136355885498580) (lf 8781415867995595816972) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1220629) (lf 131948911853584) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 131948912312360) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1117024657305698416) (lf 778319) (lf 778319)) (node (lf 8523817073) (lf 6567833605142233874452) (lf 8523817073) (lf 8523817073))) (node (node (lf 88255274414894044026257412) (lf 136347495694352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 12482723892) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 1044951123436044330) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 8707800041680603316260) (lf 3391803) (lf 3391803))) (node (node (lf 33538393350157) (lf 954873077803057176) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 112158508154932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 6936768480020026228744) (lf 140203907735759) (lf 140203907735759)) (node (lf 1335312) (lf 7674692308155511570480) (lf 1335312) (lf 1335312))))) (node (node (node (node (lf 1597575) (lf 13087244312) (lf 7674692312553558081592) (lf 1597575)) (node (lf 130304812916909) (lf 1144046255204073496) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523156041) (lf 7379535399074901999670) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194641) (lf 9002857859474782650376) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624270987) (lf 1117004868713644108) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091763) (lf 837764092583575592) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023623) (lf 9371900862525073948744) (lf 2023623) (lf 2023623)) (node (lf 8121131065) (lf 8707709956493916209164) (lf 8121131065) (lf 8121131065))) (node (node (lf 10330573028832560988168) (lf 786448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705591) (lf 139649520484396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990887) (lf 1004399483322499084) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241189) (lf 116553870016536) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 139650460008506) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 1071979319478042684) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 8560136018197622521894) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 102265520603176) (lf 8781587031169715273788) (lf 9463472261)) (node (lf 1369121227708629008) (lf 94566321848350) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 62128917192777) (lf 1116992771199860790) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587536) (lf 6789068428839538032652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 43432789811215) (lf 136350381604984) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772813337) (lf 116553870114856) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1144026463994871884) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 7231889366900686536718) (lf 2056315) (lf 2056315))) (node (node (lf 1810581) (lf 1144014369366392848) (lf 1810581) (lf 1810581)) (node (lf 1548473) (lf 7379535393577343860780) (lf 1548473) (lf 1548473)) (node (lf 7315693637) (lf 950352990869733412) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 9002776810074652622884) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999369) (lf 13422362648) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 13825441870) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 6567707497755597504520) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211625) (lf 7010591503803715354666) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177395601554) (lf 139646432870430) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 9150503897146556252218) (lf 1745107) (lf 1745107)) (node (lf 64329148440629) (lf 6272640659568023879692) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 44533509398541) (lf 94560953024528) (lf 44533509398541) (lf 44533509398541)) (node (lf 33539064487979) (lf 109959484866600) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 9150666041026793046100) (lf 2056347) (lf 2056347)) (node (lf 2089087) (lf 9002857862773317533710) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 1080976068271767568) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 954857685445673004) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 950362886608748582) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 8560118002699601379364) (lf 3211569) (lf 3211569))) (node (node (lf 33538393350187) (lf 100062001020952) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323589) (lf 100062001020980) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 6936723444023752441864) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3252619) (lf 6789203556619568693296) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209028) (lf 139648916504628) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339638464533) (lf 1080977167783411742) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1080966173472718906) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 6936768482219049484300) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 11543085072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150619963546) (lf 1117024657037197352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089183) (lf 1004392885984198664) (lf 2089183) (lf 2089183)) (node (lf 8389599329) (lf 9002803822876323872788) (lf 8389599329) (lf 8389599329))) (node (node (lf 125355399856260) (lf 131949717749776) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 16107044916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 1004403883784994864) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277117) (lf 9003074047650059616292) (lf 3277117) (lf 3277117))) (node (node (lf 59927477723173) (lf 1080976068271767576) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 113258019799092) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374734) (lf 8707655911099364409352) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 136352529055760) (lf 9002857881465015205936) (lf 136352529055760) (lf 136352529055760)))))) (node (node (node (node (node (lf 548869) (lf 13086556184) (lf 9003074054247129382960) (lf 548869)) (node (lf 97318390292621) (lf 1144027563506122776) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967755) (lf 116556554731572) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211053) (lf 7010591485112017682440) (lf 7584211053) (lf 7584211053))) (node (node (lf 13422895238) (lf 100066497888310) (lf 13422895238) (lf 13422895238)) (node (lf 64325524299797) (lf 136347495694366) (lf 64325524299797) (lf 64325524299797)) (node (lf 974871) (lf 7600977402648716738632) (lf 974871) (lf 974871)) (node (lf 17114800375) (lf 8707664920497642422284) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 954857684640038928) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 139646433460264) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 936823494854443016) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 6936804515414115024916) (lf 3219847) (lf 3219847))) (node (node (lf 10847144904496058220550) (lf 94560953024536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 113261912113206) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 1062972119417978928) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 6789194543922755797030) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 107213926793246) (lf 8707746009480191049784) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 3489988638) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 8855355989767643299894) (lf 62127843434569) (lf 62127843434569)) (node (lf 7583965233) (lf 8560226073697495678984) (lf 7583965233) (lf 7583965233))) (node (node (lf 9887797105876965343236) (lf 113262784905294) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107859607) (lf 13422362664) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456441) (lf 9003056020057410568204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 102258474123280) (lf 1269899) (lf 1269899)) (node (lf 17114325179) (lf 927836086473228332) (lf 17114325179) (lf 17114325179)) (node (lf 1925283) (lf 1062972117002059788) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 8707610890496253411364) (lf 3277077) (lf 3277077))) (node (node (lf 57728185999399) (lf 819749693805658136) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 13422788680) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 6936606350433440595976) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 6567833617236861780010) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 136352529055784) (lf 8781713131959281877052) (lf 11074117765)) (node (lf 11216124826914660876304) (lf 786462) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858317001) (lf 9372026953419035902006) (lf 114912858317001) (lf 114912858317001)) (node (lf 1990771) (lf 6272631652368769122316) (lf 1990771) (lf 1990771))) (node (node (lf 13825597578) (lf 139651063988348) (lf 13825597578) (lf 13825597578)) (node (lf 31339638497305) (lf 100062001020968) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608356753915930) (lf 1144027563506270286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 7231916388498450808846) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832279693) (lf 1116994970222805008) (lf 14832279693) (lf 14832279693)) (node (lf 1614019) (lf 837764097012875308) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1004400584444756004) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 7674638258362913259556) (lf 3309861) (lf 3309861))) (node (node (lf 90068884532266470469812234) (lf 1015832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 139652204838996) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 6125057697579801018376) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3244397) (lf 7231970447087142141994) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 1597536) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 1144014369366392862) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 927843786141843514) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389300) (lf 6789167508031340363788) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 139646432690192) (lf 1543675923) (lf 1543675923)) (node (lf 138001528627387) (lf 112158508154920) (lf 138001528627387) (lf 138001528627387)) (node (lf 8389402717) (lf 1144030862041382996) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443547838) (lf 6936714443421567451156) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1466531) (lf 1117005965339246608) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1116987273641721900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 950357389318963242) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 7674692301558441803812) (lf 3506485) (lf 3506485))) (node (node (lf 59926403964965) (lf 954865381221548056) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629957) (lf 1144016568389681204) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995278) (lf 6789167505832317108232) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3416479) (lf 6936804530807277813808) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 102265520603160) (lf 9002839868166017318962) (lf 1138821)) (node (lf 130303739125925) (lf 116556554731544) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 139646433230900) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 8781478916191355863048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885787659) (lf 102265521143866) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 131949717749790) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777863) (lf 918844283468480584) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 426000) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064065580) (lf 112161729380396) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 106994141370981130044981282) (lf 1044957718224109576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 7231970434992514236436) (lf 3547567) (lf 3547567))) (node (node (lf 126456052375714) (lf 131948911771672) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147973) (lf 139650191573046) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 950373883201585212) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293509) (lf 6936804525309719674918) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 136352529055774) (lf 9002866895261339729980) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 94561490010142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434513) (lf 8855364996966898057270) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 6051171644292049518604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988683) (lf 131954482479200) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 786472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 1080976068271931468) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 6936642382528994508814) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269901) (lf 136347495333904) (lf 1269901) (lf 1269901)) (node (lf 12819341497) (lf 94566321913900) (lf 12819341497) (lf 12819341497)) (node (lf 8929278100447367282850) (lf 950349691261059092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 6936741473815424745508) (lf 3424537) (lf 3424537))) (node (node (lf 57727649128485) (lf 954857684640038936) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 13690994764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 6051171642093026263048) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 8560081977201117233194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 11544059948) (lf 13221798021) (lf 13221798021)) (node (lf 32439284441139) (lf 100059182432286) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080978823360118984) (lf 7600959380553625829434) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443662515) (lf 6936714439023520940044) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854093) (lf 112155286503440) (lf 26939175854093) (lf 26939175854093)) (node (lf 11511308765289750364200) (lf 900822184887795752) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810587) (lf 1117005965608026190) (lf 1810587) (lf 1810587)) (node (lf 1144052310303654074) (lf 7674674275065304383502) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10551960965571011592206) (lf 927851479636181008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 7822320301741961707564) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1004406082002976804) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 6789203550022498926628) (lf 3227943) (lf 3227943))) (node (node (lf 837764100167843978) (lf 6442876952) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458639373) (lf 17046683744) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057823917) (lf 6936714436824497684488) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211631) (lf 8781496949281563050026) (lf 3211631) (lf 3211631)))) (node (node (node (lf 40133852274697) (lf 1335420) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 102262903357470) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771093) (lf 954865383906115642) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641205973) (lf 7674611223571009454092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 113254932480016) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1144027563506122792) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 136347764326496) (lf 1810645) (lf 1810645)) (node (lf 8523849849) (lf 6494019607249497178132) (lf 8523849849) (lf 8523849849))) (node (node (lf 88255274414894044227608610) (lf 116556554731536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302198343) (lf 9372026947921477763116) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 950363986388828202) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 9002857874867945439268) (lf 3506487) (lf 3506487))) (node (node (lf 33538393350181) (lf 102262903357464) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 954875276826345524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090831) (lf 8707628889501600137224) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539327) (lf 9002839867066505691184) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 131954482479128) (lf 9003074055346641010738) (lf 1138823)) (node (lf 97318390243469) (lf 139646433230872) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 136347764326452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 8560136001704948105224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476770955) (lf 109962102538312) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 139646433460254) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 927851482723237960) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 7231970430594467725324) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 13690830864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548461) (lf 131952938975276) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 950352989259120652) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 9002857866071852417044) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663461) (lf 327704) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 131953878499386) (lf 119311039013061) (lf 119311039013061)) (node (lf 1117024664621465800) (lf 1062965523153518652) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440975) (lf 7010609516003201613862) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483200005) (lf 139651063988254) (lf 8781532987974186729532) (lf 2483200005)) (node (lf 26941055115281) (lf 954857684640038942) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192781) (lf 8855392018564662329398) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 6272559594774731063308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758734477) (lf 139651063988320) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 17046683688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 9372026965513663807564) (lf 14564368585) (lf 14564368585)) (node (lf 9187586568371679461560) (lf 6936723447322287325198) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12684845197) (lf 100062001020944) (lf 12684845197) (lf 12684845197)) (node (lf 1564857) (lf 8855256905078282829868) (lf 1564857) (lf 1564857)) (node (lf 7047258181) (lf 1004406080929234964) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 8560054952304818077732) (lf 3440927) (lf 3440927))) (node (node (lf 31339370061833) (lf 1144008871808172056) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 116562057658446) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6936615357632695353352) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 7010564482205951082538) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617368583) (lf 1335348) (lf 2617368583) (lf 2617368583)) (node (lf 133603213631667) (lf 131948911951902) (lf 133603213631667) (lf 133603213631667)) (node (lf 131955422773448) (lf 9371846811632964010042) (lf 131955422773448) (lf 131955422773448)) (node (lf 9224480056519836713138) (lf 8707601870102859120652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 8321695760) (lf 44533509398543) (lf 44533509398543)) (node (lf 1531963) (lf 954873077803057192) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 1117009263874277460) (lf 1728667) (lf 1728667)) (node (lf 8389369917) (lf 8560136005003482988558) (lf 8389369917) (lf 8389369917))) (node (node (lf 86441664369572064459407374) (lf 1144024264971190288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 918828888426643500) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 950352991003951142) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 6936804524210208047140) (lf 3195179) (lf 3195179))) (node (node (lf 1053944578863022218) (lf 139646432870424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 16644014200) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152620) (lf 9002749773083725561864) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3228021) (lf 8707908131370195288106) (lf 3228021) (lf 3228021)))) (node (node (node (lf 79791760605864921497911300) (lf 100066497314868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538930286629) (lf 1144024264971190302) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 102262903668794) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117027414004498644) (lf 9002776796880513089548) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46732801155093) (lf 136347495235600) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010609527555859234970) (lf 136347495694376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1040479) (lf 9372063014101892137072) (lf 1040479) (lf 1040479)) (node (lf 8523817057) (lf 6789194534027151147028) (lf 8523817057) (lf 8523817057))) (node (node (lf 94569074278532) (lf 8322285584) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 13690830900) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1062965521945559082) (lf 1908841) (lf 1908841)) (node (lf 3178813) (lf 8707908128071660404772) (lf 3178813) (lf 3178813))) (node (node (lf 59927477755949) (lf 109959484866584) (lf 59927477755949) (lf 59927477755949)) (node (lf 8707854109071898083468) (lf 1144026463994478644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452495) (lf 7010555456314998652936) (lf 140203773452495) (lf 140203773452495)) (node (lf 1597456) (lf 8560136023695180660784) (lf 1597456) (lf 1597456))))) (node (node (node (node (lf 1204363) (lf 139648916504600) (lf 8560136028093227171896) (lf 1204363)) (node (lf 130304007577741) (lf 136347764326424) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 837769592691966006) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194609) (lf 7674701293364533772296) (lf 7584194609) (lf 7584194609))) (node (node (lf 11476885643) (lf 1117004870861127756) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 1080958476085461032) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 109959485063240) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 8781496932788888633356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560971784) (lf 16107044880) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216705567) (lf 819749693805723692) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 1004403881369075724) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 6789149506826970382372) (lf 3375377) (lf 3375377))) (node (node (lf 31339370061863) (lf 6442778648) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1099005866588143720) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 8707709970787567370278) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 109964249595944) (lf 9002947960054632546364) (lf 10000343173)) (node (lf 1369155862660481064) (lf 1144008871808172062) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 53331750363153) (lf 100063880413238) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367919587504) (lf 6936642381429482881036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9961593089371192508422) (lf 136352529088632) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524279136309) (lf 6442876968) (lf 66524279136309) (lf 66524279136309)) (node (lf 761883) (lf 9150539936938691559502) (lf 761883) (lf 761883)) (node (lf 8523849851) (lf 7674611224670521081870) (lf 8523849851) (lf 8523849851))) (node (node (lf 1548429) (lf 900822184887795728) (lf 1548429) (lf 1548429)) (node (lf 1548465) (lf 7600896322462261133356) (lf 1548465) (lf 1548465)) (node (lf 7315693605) (lf 1004396186398179364) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 6567833613938326896676) (lf 3178789) (lf 3178789))) (node (node (lf 1400875) (lf 13825064984) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 139651802185806) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 6936642379230459625480) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309929) (lf 7231952432688632627242) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376418857106) (lf 837769590141796382) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 918836586887086138) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 6789149493632830849036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 245776) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638576115755) (lf 1144024264971190312) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956932425629850) (lf 1080980467123880020) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523735103) (lf 6272631656766815633428) (lf 8523735103) (lf 8523735103))) (node (node (lf 417827) (lf 1117004865827602448) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 8855392013067104190508) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1004406082137194534) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 8707691955289546227748) (lf 3244337) (lf 3244337))) (node (node (lf 26941055131661) (lf 1080963973643681816) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1080963973643681844) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 7010510420318724866056) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3449251) (lf 6936777509209513541680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9195012228) (lf 107214598307894) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864357) (lf 1144027563506122782) (lf 64325255864357) (lf 64325255864357)) (node (lf 729159) (lf 9372026955618059157562) (lf 729159) (lf 729159)) (node (lf 8523817079) (lf 8560081960708442816524) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645284720644) (lf 94561490010128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224218816401005428890) (lf 131949717749800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321745) (lf 950352988990685192) (lf 6510321745) (lf 6510321745)) (node (lf 8389533793) (lf 6789203541226405904404) (lf 8389533793) (lf 8389533793))) (node (node (lf 1026915284114751620) (lf 1144046255204073488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 16643981364) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 950362887279837232) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162431) (lf 6789167522324991524902) (lf 3162431) (lf 3162431))) (node (node (lf 59926403915789) (lf 112158508154904) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 1144027563506122804) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788341966) (lf 6936777487219280986120) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 10939760656) (lf 8707718983484380266544) (lf 10939760656) (lf 10939760656)))))) (node (node (node (node (node (lf 90119) (lf 94568939094040) (lf 6936804531906789441586) (lf 90119)) (node (lf 130304007577771) (lf 116554675683352) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 131948912312372) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946257) (lf 7674674271766769500168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13422895236) (lf 900822190994817082) (lf 13422895236) (lf 13422895236)) (node (lf 64324987297813) (lf 8322285598) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 918844281589432392) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 9002812825677532119052) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080579607) (lf 94564442800144) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810925) (lf 11543150636) (lf 68723570810925) (lf 68723570810925)) (node (lf 827427) (lf 950373879711924232) (lf 827427) (lf 827427)) (node (lf 3252619) (lf 8707691946493453205524) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 3489906712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 12214599734) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 950362887816708152) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 6936768496512700645414) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 107214866432030) (lf 8707908139066776682552) (lf 1089541)) (node (lf 6936768500368374268044) (lf 6442778654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523123217) (lf 918834387863830582) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 8707800026287440527368) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000834017446539126980612) (lf 116561319788628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 13690830888) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1144024264971616328) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 9003074034455920082956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1532059) (lf 113254932578320) (lf 1532059) (lf 1532059)) (node (lf 17114325175) (lf 94564442865708) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 950352989393338382) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 6494019616045590200356) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241161) (lf 837764092583575576) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 139651399532616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 7010393326728413020168) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 6789194546121779052586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 10939760680) (lf 9003074060844199149628) (lf 13221601413)) (node (lf 16174686381) (lf 16643981342) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 1116992771468492854) (lf 132505178595533) (lf 132505178595533)) (node (lf 8255348851) (lf 6493992581253686394892) (lf 8255348851) (lf 8255348851))) (node (node (lf 13825597574) (lf 94560952975376) (lf 13825597574) (lf 13825597574)) (node (lf 66524279119897) (lf 1080963973643681832) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810643) (lf 9150666037728258162766) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 9002803819577788989454) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832607381) (lf 102262903357456) (lf 14832607381) (lf 14832607381)) (node (lf 1630403) (lf 9371783753541599313964) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 950360687451242532) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 8560081973902582349860) (lf 3326245) (lf 3326245))) (node (node (lf 10994736881380117200906) (lf 17046683672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 16107044960) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 6272631650169745866760) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309933) (lf 7674692304856976687146) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 918836583665713182) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 9371873833230728282170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 6936741460621285212172) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1812111379) (lf 327696) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 1144026463994478632) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820749) (lf 1117024657037197408) (lf 6241820749) (lf 6241820749)) (node (lf 1148555359906676926) (lf 8707601874500905631764) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351717) (lf 113258019799056) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 94566322274348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 950360687853895722) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 8560136017098110894116) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898317) (lf 102261024309272) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886822541) (lf 109957605818420) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541573198) (lf 6936741458422261956616) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3359103) (lf 7674674293757002055728) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 107214866432024) (lf 7010609522600271380530) (lf 1204357)) (node (lf 130304812884139) (lf 131948912312344) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 1117024657037197364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 7010609499510527197192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885804043) (lf 107214866972730) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 1144046255204073502) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 9371864833728054919240) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 8707691942095406694412) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159239) (lf 12214255632) (lf 12282159239) (lf 12282159239)) (node (lf 12685107373) (lf 113261241024556) (lf 12685107373) (lf 12685107373)) (node (lf 1892581) (lf 1004384090159480844) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449))) (node (node (lf 126455045701766) (lf 136347495153688) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035271) (lf 109963645616186) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465828) (lf 1004417078730031164) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 7674674288259443916838) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 10939760670) (lf 7674728343549600366652) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 819749693805658142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 927841587118587958) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 6272532573176966791180) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13758472331) (lf 136352529055840) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 16107044904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 112158508318796) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933528) (lf 6272631653468280750094) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1548443) (lf 8321925136) (lf 1548443) (lf 1548443)) (node (lf 12819341489) (lf 7379517379178834346028) (lf 12819341489) (lf 12819341489)) (node (lf 1876069) (lf 1004392886789505044) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 7010528450110397169700) (lf 3522841) (lf 3522841))) (node (node (lf 31338833158153) (lf 94564442800152) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 131955086458956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 6124958618387998687240) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 8707655929791062081578) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 94568939520044) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 109955995041822) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912791199944) (lf 7822320309438543102010) (lf 114912791199944) (lf 114912791199944)) (node (lf 16846348531) (lf 7010501415318493364236) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898509) (lf 116553869885456) (lf 44531361898509) (lf 44531361898509)) (node (lf 94300641405253634983526424) (lf 102261024309288) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827019) (lf 9372062995410194464846) (lf 1827019) (lf 1827019)) (node (lf 8389566573) (lf 7010609502809062080526) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399830) (lf 954873077803057168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 900814489917128748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1044957720103157796) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 6936777502612443775012) (lf 3309863) (lf 3309863))) (node (node (lf 1053944578930204834) (lf 131948911951896) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551661581) (lf 136355548954736) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 7674584199774221926408) (lf 132507057627309) (lf 132507057627309)) (node (lf 3285391) (lf 9002857878166480322602) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 1597564) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 1144016568389681182) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 9371900854828492554298) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 8560054939110678544396) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013756563) (lf 116553870016528) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 116556554731560) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810637) (lf 1144050653250650208) (lf 1810637) (lf 1810637)) (node (lf 8523849841) (lf 7010528441314304147476) (lf 8523849841) (lf 8523849841))) (node (node (lf 88255274378863047984037892) (lf 1144030862041055248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 1116987273910353964) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 950367284923760682) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 8560145024297365651492) (lf 3277113) (lf 3277113))) (node (node (lf 26941055082509) (lf 1144016568389681176) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 112156629106740) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 6567833598545164107784) (lf 140203907735783) (lf 140203907735783)) (node (lf 3211649) (lf 7010609521500759752752) (lf 3211649) (lf 3211649))))) (node (node (node (node (lf 1204359) (lf 136352529055768) (lf 7010609525898806263864) (lf 1204359)) (node (lf 130304007577765) (lf 1117024657037197336) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 1144050653250650164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 8707709954294892953608) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624254603) (lf 109964250021960) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 11543085096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728663) (lf 9371873840927309676616) (lf 1728663) (lf 1728663)) (node (lf 8121147449) (lf 7674692288364302270476) (lf 8121147449) (lf 8121147449))) (node (node (lf 10330573011789929414664) (lf 13825064976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 136350985551916) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1004396184787566604) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 9003074038853966594068) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174565) (lf 3489988632) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 136351925076026) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449416) (lf 1062972120223285308) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457359) (lf 7231970444888118886438) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 1335336) (lf 8560226102284798001212) (lf 4630683653)) (node (lf 62125695672337) (lf 94564442800158) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395921) (lf 954863184882860086) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 6493920523659648335884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828891447050372) (lf 131954482577520) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 109955995041832) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 1117004866096398412) (lf 16711885013) (lf 16711885013)) (node (lf 1121531562716496056) (lf 6789167509130851991566) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220749) (lf 1080963973643681808) (lf 1220749) (lf 1220749)) (node (lf 1564849) (lf 819749698503360556) (lf 1564849) (lf 1564849)) (node (lf 7047258149) (lf 1004417076045676564) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 8707628904894762926116) (lf 3473695) (lf 3473695))) (node (node (lf 57728186064937) (lf 426008) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893214411) (lf 13825212494) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930637) (lf 7674485120582419595272) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195235) (lf 8707664936990316838954) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 837769598262853778) (lf 136347495333918) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131955422757064) (lf 7600977394952135344186) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 8781388846397831544844) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 139646432641040) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638710399027) (lf 109957605818408) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 116556554829908) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 8707709957593427836942) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 927853678659469328) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 7822347323339725979692) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1004399485067329574) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 7010591500505180471332) (lf 3244331) (lf 3244331))) (node (node (lf 1417261) (lf 837769590141796376) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 139654620758136) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 6494001586253917896712) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3277173) (lf 8781713122063677227050) (lf 3277173) (lf 3277173)))) (node (node (node (lf 79791760605869319544422404) (lf 13087014964) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538930286613) (lf 112158508154910) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406036) (lf 1144016568389992506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 6567833600744187363340) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10182836929063844724740) (lf 8321826832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 8322285608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 1144046255204171888) (lf 778271) (lf 778271)) (node (lf 8523751521) (lf 6936768486617095995412) (lf 8523751521) (lf 8523751521))) (node (node (lf 125355869642914) (lf 139646433230864) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893165191) (lf 13825065012) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 1071972721200316458) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195197) (lf 9003056033251550101540) (lf 3195197) (lf 3195197))) (node (node (lf 59926672416781) (lf 1144024264971190296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 113256140750900) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374758) (lf 7674638242969750470664) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 102265520603152) (lf 8707709976285125509168) (lf 102265520603152) (lf 102265520603152))))) (node (node (node (node (lf 1335435) (lf 139651063988248) (lf 8707709980683172020280) (lf 1335435)) (node (lf 103915460010125) (lf 1144050653250650136) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 8855274924974350483510) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 8707718961494147710984) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624500363) (lf 112163273277516) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 426024) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002143725928598) (lf 1080973870054113352) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121032761) (lf 9002857861673805905932) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 16643981328) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 837764092583641132) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892515) (lf 950362884863918092) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 6936723459416915230756) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663433) (lf 131948911853592) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 113263120072776) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 6051162634893771505672) (lf 7449960491) (lf 7449960491)) (node (lf 3490133) (lf 8781496947082539794470) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 112163272884264) (lf 8707908141265799938108) (lf 11074084997)) (node (lf 11216124826914660876304) (lf 426014) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843385361) (lf 1144014369366736950) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367919390896) (lf 8707529812508821061644) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9597698182) (lf 1144050655733727352) (lf 9597698182) (lf 9597698182)) (node (lf 31339772715033) (lf 131948911951912) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 954876379022393422) (lf 680011) (lf 680011)) (node (lf 8389615675) (lf 8707628892800135020558) (lf 8389615675) (lf 8389615675))) (node (node (lf 1810573) (lf 918836583665713168) (lf 1810573) (lf 1810573)) (node (lf 1515697) (lf 7822257251347178405932) (lf 1515697) (lf 1515697)) (node (lf 7852564549) (lf 950356289404665892) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 6789194542823244169252) (lf 3195173) (lf 3195173))) (node (node (lf 10994520700901422022666) (lf 786456) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893197963) (lf 14227865684) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630988) (lf 7010429355525432049672) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342697) (lf 8560118005998136262698) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (node (lf 8929061901273685835922) (lf 100062001020958) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 9371864826031473524794) (lf 1990867) (lf 1990867)) (node (lf 68727597867061) (lf 6936723446222775697420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389073414974177288) (lf 3489906704) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558541550665754) (lf 954875276826345512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 9372026969911710318676) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 6493992585651732906004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 112158508154896) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 954857687324721196) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1044957720237375526) (lf 7047274535) (lf 7047274535)) (node (lf 3326257) (lf 9002839860469435924516) (lf 3326257) (lf 3326257))) (node (node (lf 59926672416811) (lf 100063880069144) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960662733) (lf 900822184887795764) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 7010564485504485965872) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109960357789828) (lf 1080963977066709046) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 116556554731550) (lf 64325255864341) (lf 64325255864341)) (node (lf 974937) (lf 1116994970491748410) (lf 974937) (lf 974937)) (node (lf 8121147447) (lf 8707655913298387664908) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 819749693805658128) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 1144046255204073512) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1004399483054063624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8121098337) (lf 6936777493816350752788) (lf 8121098337) (lf 8121098337))) (node (node (lf 1368103) (lf 136347764326416) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1015860) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 1004406082808283184) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326271) (lf 6936741474914936373286) (lf 3326271) (lf 3326271))) (node (node (lf 59927477723149) (lf 1080977167783411736) (lf 59927477723149) (lf 59927477723149)) (node (lf 100948774286038799349235726) (lf 116554675683380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 7674647250169005228040) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 13087244304) (lf 8707908134668730171440) (lf 13087244304) (lf 13087244304)))))))
set_option maxRecDepth 524288 in
private def p28770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc0bd8209043e088401380491bd636a47138dc102b602342ce83cf08ca070c1a987530fbe1e1216dc2db0bba08341058da91c4e10b48538e2307de0f3c5ba496b8fc21d6a38bc18b031a005428c81d48e1315a471245dd8aaa42d216dc55502be05dc2aa907702be0b6c38b8deb05b6389c2ce90770e12056c10f90a71b52388c04683cf0a7617740e14717845a01140bd42db9bd615540af82211c261c5c16a82db1bfe4244007817a8e2f088c6d482211c2637ac0ad90b9085b057c586896b05aa423c0eb871702f6003c84a8e2b085a424410682211bfe37ac16d8e12a12b057c38b817b009237040228da9004e423c0eb90a71c462c341428e13041208846f58e2721a202341e7909503851c5e84781d7161a25ac0af85510aaa1c5c7158deb218a36a410f8e1305b609e46ff90c31c0d431684781d70aa21c5c6f590771bee152c7128e270c32434429790a71c46428e019808d079e428c2e1507982be41e22ecc15f0bb1430e16a82d91c3a0a6c12c82570c9a03ac71582851b811f2607590908e171c2c3e4509b8fbe1d22586c15b1bd6057c58687170aa208340bb4b0d82ba37fc0ad8deb02be075c86281748e2f10b458687171c5525ae83b8df702be25ac0eb817702ea15440228e2703ee36a24b5d0a71c4641dc6fb815f213615440bb817b0442088c106800f0026009c0248e131b5237ac6e0808d050a09dc1358e2b1c0e37fc326825b05160a748618ddf0ea61d5438187050e9625ac33881a10d52389284dd0a71c46057c713842d1c56434458687171bd643540bd8027008a36a404683cf213543562168e2b161a1c5c6f590d11c4e14e48538e2320ee37dc2a58e250c3243546d4821f1c261b5c82987c10e061d4c86150d5811a0f3c2ee81c4a14f057c02690a6a1a714e41a18033079e0d4c33185c4961b389c0af908902ea388c0228da907de0f3c58650d1885a38ac713815f0b3216746f5871702ea00340e847179c4e41dc6fb815f0412082c7098da904f209b41428e071bfe3704024817b0a26152c2ab904b1c4a388c1f7829d079e1c5c6ef442d9c4e41dc6fb815f0aaa05dc0bd800f0026009c022804d009236a471183ef1b820f3c384842d0b32166c2ce8e291bd60824709827704d6381c6ff864d04b614b414e85631bbe389438bc1a1154d1c268688e26885b389c29d83cf0686155483b85c30f8a1f1c38387090f121c5c1a9846301ea02a40468deb0412384c13b826b1c0e37fc21686a90c8627ea868c61d1bed1d36383874ca0f741ec6f550cf8b3a0702866c5a30b4a1372861c1d720ee430c6fb50cb828e1372864c23d218f1d243ef8758a18b01146d4800d20ee37dc0af81f303ee384c71390ad85ce42b2861d0c1038236a42ce82231c4d430604681dd037d25ae0c1855b0ac225ac2968e29079e168471350bf8fc21d5285ec00b001a063c28c81d082fb057c006817ca177049c17c50b9811a079c18481bf21261dd285bc15f02f942d60af81768e27424c38950b3868a01342ab8366a16314842ea50af868a01342ab8368a15b169c0e950ab8e121c9a854c15f0a9605da849c7df0ea541de83b908e87eb124415a43ef87ea13241f7507782be085c10982150402389c7098da91bd6424c83b8e23214f155c0bd50a5a0ca052a851c0a90f8e42863d38716a13f12d484ec4ed08ed426e0e29095a12a1d4a84cc715212f1f6c3c45077842a36a401982171c4e0f3c29d83430426384c1008deb212602342ce815b03ae057c0bd85130aaa38ac36b85c50f821f1438187070ea61e240e2835305aa0b6c2328dff20ee370284ac70312d5424e046859d02b6075c0af800f004e01340248e231b820d0c29d83cf01521c4c38a87030e0e1d4c3c481c506a60b5416d84651bfe38ac848c64d04b9423e0af908da112388c8458177009237040228da9004e00341a1815f0a2214bc2a885551c4e38ac1e7846506a61e24383871503a237ac04681eb0151422e0af8174a113057c026855702f1421e3e290858fb61d02841c061031d420629e803502e541fe2d8809f03a541f6075864d05ce097283dc2e71c2541e62aa864d04ba003c0be507781d6097283ac3391c0d25ae38980a8929b16b40e845dd8b861d4c3ef87c08bb3095c12c800f0a2605f221fc2250863176428885dc818f1fa439840c5818a0054063442d8c9a19d2212cdcf1c260a046e0441f883e10fc21284310836258a20fc42d084a254420f894c885b10b46448421192110b621c842d1909048e0b28123024e09724abc92d12d6198c4bf443f887e10cc2138ca8884b255c4ad8425129541c634c9070a0e7014c2af8184a0e3185c3678cf2a0df027c26e45978132169c0ea45958b2e143c2ca4dd1834206546e8505f89f2417a836c39b071a127a835c5ad0bf11a4e2d781d08c9f127c26e864f0a5a1b1434943b18d961b2429643ab876212341d55069868a11c42a9836aa0cf16ac2d484dca0cb048c0928024a0c71f943ce506189f20dbc1db84450821417e1b78414a0bb1b1c373505b876e0faa82ccdd71be206946fc45fd8b5a07522fdc5fd0a3217ea82bc11b20ab1cc43f4872885ef07340e881270b5e16c426e42f585ee136c17a50538b3a1702828c24d0531025e085814e8127024c04b84dca09f01240be504d82b60b640e0504b81d6096a824c15702dd) (ReplayFast.packedGroup 6 0x1df43a9874902ca03946e781570516094c14d81810ab6140428485611c3a000400380551c5236dc1b5816f03861cfc6f587e10b5a02643ad81d505aa08f419086010db617da1b5c16501ca373c0eb81ef03da07646d48e131bd6025417381cc81db377c6fb816501ca373c076825704b61934715850501ca373c2a082d502ae0ce46f582e71c260a0c0b687410fb61de439143398ea61d240e081bf0a12001c0c240ed8ea637dc0b280e51b9e055c00e800f0046038c07780ed01d6370401a8339071a096428985210c8a194c328864d1c56150414381710e821d0c3ed87cf0f8a1c943eb8705079a074c29c8e13041e389c1b586cf0ccd0dae0728dcf0a82341c685846308ca388c1b4836b20da0f0c71286190b8514e60728dcf050e15043838e270dae14e42e2470781ca373c14380351a0e342c07d846308ca388c07e836a879b03946e7803502ae0a1c2a081710e861f3c39287531bee37ac0e1808d1b522c1c3838229079a03ea383c0e51b9e00d40ab82870a8205c43a087db0f8a0894713861d0d9e414a382c0e51b9e075c0ec81d31bd50e360728dcf071a14160f681d920f50e3616a80e51b9e370401a8157038237ac1738e13084a0e6c0b5433981ca373c0758dc1006a1d4c3a48ddf1bee055c2818509030a001c19c82d5071a37ac1738e13084a07b40b8839b8e821f6c3bc8308871b055c0ec81be867303946e780eb1b82059412c864d1c560a1c54f425381ca373c0ab828b053a377c0ca8182849f02340728dcf006238740ab873d049e070c0df85030b3a0b5416c82dd2092389c7098dff043605946fb81ad035206547128e071bbe15a414e8191002e095a127c73d01ca373c0188e1d02ae341c68587570e0e1d8c1298ddf067205cc0b585050a5e14f42a085370a8606540cb8e271c5638947118df71c0e1aa431a821b0b2a163c709838d0736146c28f856505b2127c14f8dff0526093a14fc29f01da096a19cc7570e0e1d8c1298ddf0eaa1c143a5873d037a03946e780310142387419c8e27045608bc29e9049032e41d219cc0e51b9e055c19c8e2b0a9a2c3482485010a6e060c7128293052237fc703864d1a131aa43384b0d8a9a03946e78d071a1606540cb819b1bee381c712863504361aa470984250b1e1654134851b0a3e159c2b28dff209619d414f86b9896a127a19cc0e51b9e150414190491c26065410d8df684a71e1439e80e51b9e00c470e8161067238942b482531bfe0aac68490490d72388c5868e27211a38ac13e8283050e381c7098dc1053a03ac1878256a11b151471180e51b9e193484686351bee19c40d486a91c0d42362a283430b220df41a884630ced2c361a180e51b9e00c43e087850b3a2c341e790d30c020d3c715837d20ef151c2c846b98ad205840728dcf0d7238ac13e8e07053a0632827c6270b211ae62a480e50d72373a684c0e51b9e14bc2a085431c56388c35cc64d0ce219dc35484711c0e09ec6e042ab8ad205840728dcf02ae341c68581730a5e14f42a085431c4e38ac711864d068a14b42e4858f0b221a8483682ab00ca0642129c3391c4a15a40b0873d01ca373c018815705ba1ae40b985050a5e14f42a08543049e094c7138e2b1c460a2c14680e90322381c6e0800b0d5241a42e7858e8d730ce471285690f0a03946e7826304de09c47038dc11c561aa42a3859306fa1ae47118d0588e219e235cc0e51b9e00c41a1854306a2118c33c43398e7a03946e7803102ae14dc8248173035a06c46fb8e0706721ae23eac06703211e9602590688d7305840728dcf1c26109413482831bfe38ac14e864d20951ac6358848f0d711d86310823c8e071d4c381877506111cbe29085f68e471b44185470d8b4e1752323c64d1c55141e2a885d4885b19dc71543e58fb61f121ead0c704850f3623184651c460f161a282db87ce0daa0bcc3430a7e11941a9417782be413a07ec3e507aa1372072c15f01ca075c84640e582ee384c16d8e2b02f2141c01380451b52013471180491b821b4407240e78fbe1d82072c42d1a12341418684650a7e0d0c3bc87070e461e243ea80fb01fa0d441a9866701ca039c25883cd078a191c26287a502361c3439747d98cce03ec85587d88cd3057c2a8817a8a73199c1e190d08a0f41dc0af817b0a961544712864305b638ac0bb8e131c4e1b5c83b8df70c3210b4608417982ee0b6c71581791b5214e433485030a0e14fc7119089041a37ac04681c30ea61c0c3ba8e131c5610b4368830c8cd305dc70982db1c561b4433450d188c61194862c36b1c45018e031849e8cd314e42a8815f0cd205ea861c34506d519a60bb8e1305b638ac216804d0092388c6e08465061a1de438387d50d3619a254ec067093d14e685381771c260b6c7158e27153a05e46d4842d02be388c29c8dc1009205ea85cc5630b21428e2b1858ea12b1f3c3eb4539879e00cc1a186d70a7211941868353212e1de20bcc15f008a05e41118a9d02f5423e383877906192dd62e0823d12d61f0a54ece27085a41dc6fb854b1c4a18640db8643157d05e683b8df702be05e42a585511c4a389c30c81b70c862a720bbc2db1c5610b483b8df7214e388c29f81770a9615447128e270c3205d46d483ef079e2c8c1048b0d1bd505d60af8045043e05d2586c59d214505de16d8e2b214e388c29f834302be)) (q (ReplayFast.packedGroup 6 0x55c0ec80fd1c26086c39e87df0ea60ce40df8ddf0112023c6db81c180c202fa07ec0e31bee03946e781d901da381c16a81a902ae341c68582eb05d203f416d873d0e7e1f7c3f087530eb64304867823d1b52389c3008727087d03f60718df701ca373c0ec80ed1c0e06a40ab8d071a1609ec13e8dc11c560e3407e816f0e7a1f7c3a990c1219e07046d48e270b321c9c112832f8a9a176a07ec0e51b9e341c68580fc85b703b470380e51b9e038c6fb81a905b5086e0768e0701ca373c0718df7035209d410d409d813a1372150c5a7039d038e19b82a1065e2c346d480e51b9e04f470981e11bd60a841978b0d1b52038c0b280e51b9e0b9c04a8e1303f6389c1b5c5a703a10cbe0768e0701ca373c197827507990cbe0718b0681fb150c29e8e231c4e012c07e906885b703946e78157043605ac1c68e1285433874071816506d60b6c6f582a11c260cbc16c8b0a854303b470380e51b9e06c471280e31a0e342c1508e270c6a15142ea84310a4216942d184ef024613721b5ce1d01c605941b58deb079a0cbc16c8a9a86d705941b58539079b0cf4709436b8432038c54c42db81c603b4703816501ca373c0cb81b11bbe38942b482da865f03943228dce855318d42a285690b1d0a860728dcf0a7a086407180ed1c0e05940ab81971bbe15a41278db705520b6c6f5859d011e070c3ab87db0e8205cc84082a085b7073400a818e855303946e781e503fa37ac6d48253812a073210cc0ed1c0e03946e7827b04fa3704715820382ca1f2207dc16504ad038e0eb82031bd6094c6ef80e300c2086470980fb01da381c0728dcf04ea086c39e87df0ea605940c7818b0ada0aa41b5424f8ad2420a07dc0ed1c0e05940728dcf03621c240c740e39b6e080c6f5808f04a6377c0eb80ed1c0e03946e781570432384c13a80e301f6086c39e87df0ea6070c2cf8e290ada0f3210dc0e51b9e055c10d40fb83ae03946e781571c3a0b640df87570ea61f6c3ef8741049e05b46d4853d043a389a071c0ed1c0e03946e782191c2609d41298ddf01c6080c6f581d702ca055c0d88e250ad20f3470e82d9037e1d5c3a987db0fbe1d043ba824f01f60c2c6d48039043a388c71383450a921b5c323852c8433080c6f5832f0431094e1018deb01da381c19b8252838b01540ab82db030a1404284816d20a6071216dc1570e921d2c3ef87e10e7a1d540b685030389094e0728dcf032e075c0ab8e1d05220864709827520ea1f7c39e821b82da094c0b5853d1c560b6c713421983ae03946e781570436086471387071b51156e3e7877a885b23cc47886fd11ed0aae2b185f6838b023c0e140e383ae080c6f581c51bbe038c6d4821d1c4e08640728dcf02ae03b47038e130a7a09d40cb816d0e7a1f7c3a4875305560cdc70e42ab8522156a0e2c0ed1c0e03946e780e31b5208647098275043a389c29e85990a32080c6f581d702ae0aac0b98003079a387416c870303890f360b282a903190aae10c8e130b32075c0728dcf02ae1cf43ef8753079a071416a82aa879b1d043ed877901da381c0728dcf0432384c13a821d1c4e14640eb8165011e36dc03081930552387416c86d306150aae2cc80e51b9e055c0e282d905563872071c599040637ac0eb80ed1c0e03946e78157006202340718e270436384c13a80fb0e0a1cf2155c2a9079903ee0eb80ed1c0e03946e7815702e605ac29b81971c4a0aac6ef40e381ca028410185b5045e373c29e80310a42075c0768e0702ca055c21684630626097407180eb1b8209ec39180fa885b03941018dcf0a7a37ac04680310b32148c290851103ae03b4703816502ae10b41e7908d1c46003c0258dc104f605cc39e87df0ea6071416a825c885b03946e7853d00621484288815701521c543ed874102e609f4216508d87860f3c8624203840a36a41018e1303ae081c71386d301ca373c0ab853d006203b47038e1304ea05cc8478740a0f702640e840ed867e03b283ac7490ea6156a829d0930e7941360b2864d04b534260b2865304b51e363d3878c961b03946e781e303f241ea3ebd09b0e791df60b2851304b51d8e28985210bb51c9e1ec83e909b91c8e39381730f4e1d12383c59d011a093c382d0930385199e1eb84dc8a7303946e781f903f614e46d4464583f207840fd8da91bd614e671380950b4e14e22adc2d9038206fc2848007031114e610281d2884b0dcc0124191868611941a840ed9bee03946e780ed032a377c14e8165035a38942b4819100ca019c00b8d071a16096c328849f0d5a0b4a076c0ed053a0594212818b053a14160b2801704b5109614e81650a3606321e6c1650a3214840c9801704bd0dae7148e1d0b3e413214fc73f12d608f2076cdf701ca373c0ab80ed0fbe1cf414f8e13084a0f341b5816e879b03946e785411c5619341e6442582ca03946e781d703de07640f88da91bd6389c04a90ac879b03946e7852f0a6e3424712438d81ca373c1b5c035054300c46e081431b510a7e0728dcf02ae0bfc0f682531c560a7c713853d02da05bc2128027007203ac711847102050a7e0b2864d053e03946e781571a0e342c2a682db02d605bc21285430a6e412c7118e2505420d14025847120da0da216dc54d01ca373c0138039006a00c47118dc11b520d1423882da84a7055c2a0828302d903b66ef8df701da) (ReplayFast.packedGroup 6 0x11c1b351218ca6412a88fc1070176045c3cac72d0f2944762249104a2370db405d911b0f291cae3958468a2371e441c4511981ea1cac88bc4e901ea198c23450f1a1a61e521adc4b50cda0d6c54c4771a1e21dc288ac0bb09e5444e36386e4a2231b9437183170bbe054c200910f8f2e1cda043c05f010d443607a8748a21741cc1d65109812602da1dec3bd0bda103a883c0af22011e5639a879509e5102e833840b078144161b78410a207042415d811aa2030eec1f650ff82120b0c08d50fd80820d9287dc54d0ba91f2e08787caa1e31e9c2bc4dff9bfe098c6e74679876e103a339c6790a2619ca876d049037e091286fc4c107fd42f634886e4a10315241b3472b8e56045a839c49b0d6d388e02583669ba30dbc1d347e5857e43b23f0c10f0fbf017424f47dd86be2a623e8c54d0a9e1abc3e7c49b074d1f2e08680248e2b19ac38a44f389e643c217bc16305ed03b62ae80ec8f870a1486f479388921e4a3dfc4f11c4505be2a1816e8e2f058c38b4253840a094a150c16305411ede0cf8dd08dbf069c839425182c642f20e1c1572101054627b8150830305640c0415d82ba09420c2c159030906260ac8188830705640c1415b82b6070a0e3c15b038d0d3e1a1834e86a30d0c1a8435386860d4a0b6c15702d905ce0ab817287ff13cc1ff446988b211a2233c45908cd055627b8154829b13dc0a6415389ee054a27ac4f50dbd100e2798402880313cc200417182ae05c20b5c15702d51e863f087a08f0f1f843c347778fc21dda39fc7e10e7d1ed63f087c2890f1f7424344c58fca13123c0c7810fa11e9e3c087be8f1f1e043c7470f8f4e1c3a3b7c7cf0edd1c963e787248a1b1f7c28647a38fbe1f2a38dc7df0e3514363da850c8f431edc28644c58f461312243c7a1090d43e62af818782b2061a87bc10b029f13dc0a750f5895e13fe27884fea1e7007412e4473896a13ac239425782ca095a382c45b0e0905e601b8178a0f7058c83d508382c2420a323c1630c8d165e0b18596a1230594848469382c61a4a82ec4fb20b917f60b185fc82f7057c0bd4363868a0d8a1b4c34506d1195622f865481e31184078419382c2064a0e6c1630399063e0b0818e831b05840c6418b82c2062a23dc45b08f511d622d847488f3116c23c43c186920f021b2c34506c90d9e1a28366882313e4208437b868e0dea0eac16303a9073e0b181ce83a7058c0e941d182c60742209c4f90825103e27c840e882b13e420a441789f2105a375c4fb0dd51b8e27d86e28dcf13ec3734dcf81ca373a6ffc0e31bfd09760b2825c84bf059412f425b82ca096a12cc16504b1412e0b2904a8dcb13ec37246e989f61ba2586c68b1619086e0b1821a849f0584127507f82c641fa878c14d09820ffa877c017020543b60848707895e13c408d8da90e0d43ae2c586aea1d300ec03e50e78aca164a872c4f906de127a871cda51cbe069c74c50e18aea0e2a86fc27f050e3d5286ec6b30d6e19ac39143938726127a86dc2bf02121d223c4c5c307cb0f943c450d98aea1ada86bc54b0b21435627b8107029d434e396811a8f231f743c8490380e2240a683c36d07111fa634286b28f63041c08c479f80d6046a04bc4f7063e025a194c4fb06511e4e1b78d068f071ec43cf471f8f061c7a1b5c7e90f2504760b1836a822b0474240811496af24142158b5688e7116c239470388b61c0a868c491093a1aca867c6870afe1aba862c4fb0d0a1b9282ccf8b03764162860c44920bd0abe1db84dc855b0ab424e82aea15b041c3a450ab8996133417c509f8812031284ec45b213d423e14c908d85be1da43b9c7e50ee541d622c834d08cd41a601d80b68ecf1fa43b350538d161a3c29647d388b642723cbc7d30f2d4146036811a857b19fc15e9050a09f09fc08b4e2b88be1372714c6890d65389603681169c4712ac21e84fe9c3b015c040473b8f061cea6e0c73505321dae3ee876a9b531eb4396c7dd0e59342e34386830a59341e2f9840e8fab042418c8d068e631f543984d07895e13c4090896b029d341636286c30a592c3622f86c30ca911de22d84eb08ed11ce1aa8472953715142ea4a9988b611ca12bc0eb04ad25ae82a8118810f0dcc24f4085810a002c04347238b0a1c8a4a6c5630a8a413a3f3c6b70a8e19da3f1c5eb0bde14b23edc2bb05311f563f487a88e9312a422c87488f931a243cec4b90b161ada3bdc7e90fcd1de62c586428eeb046c13b81168a0701f41d643298652140a3abc1210d7e13dc085824d06320b7c3b987e50e66053a3aac36f075d1d4e3f287e285130934144474988d20464395c79d0fca1caa3a0c6c70d0a1ce627d83250dc91c8e34284fb0afe14b436285eb0dc51c5622d866d20ce14b2386c7b10e711c2625b86b28e0f12bc27f416f807205ba382c4b509da11d2381c4eb06aa11d2323c095129919162b8856f093d14e62d685f68a071b1c34886e4887f14cc34c8578879b05842b887d48737148429280ef04b90e362a285da8673154c68242eb8a8a163a16dc6a9044b151c2c74219840e1c3207ec1d70ba903b636e860b0bc5038e0768e0701ca373c0718df7035203f410c8a9e8437169c04a821103a506fe4b5873e81fb03b470380e51b9e038c6fb82d501fa37ac1738e1304ea07b41cd821a81fb03b470380e31bee0b540728dcf0352))) (q (q (ReplayFast.packedGroup 6 0x155485b4a4194820c745c1431b86360c7c5214b47801a00740814b4589c242b2253c4ad094d2d0605a8230967f041c4b590d4967b11243204a0780da1c1a253c4a70966281a59dc39f071e127a2b2c5670aca127a505ca0b095e335259ccc0d180e1bcc6044b378aa2088c85b4b33986e29fc18f8ce496631984497467d8cfa19fc61f4b2785f21a4c17a4b1f801a07424d7c4e9135d1e0e108811c8ecb1e0c3b2428986060a2258ed0bf0eb52c6e1b78449075d2c5e093915a86bb0d7408087048f930b443e44b118e6245ba08ac06b0229240e0358902947b12e42c583a6935f042433189ae94770d5c2e583ea946f41548964a3584aa19da519c00d00fd28c61688e28945f10448354a2d86460d02283c5a70a0d26ce8878402935f0aec3a4490b823236a48b749098e5a045a483c1170eea046c482c26505bd2406164879e91fb02540e848db888e104a427c05b21d11f9e31a86b08e57412c12d814b003a003c05b43fd87fa13c65898b1908cf1bec58b43fda29e213c1fe89ad135e26cc46389b1130a119c37889b488cf13843428741134e048435f846722da45944d284b9064e26a4374843d0f7e177c2f987a913560dac1b680bb0805119e27d84e109e2116439980c7098a1ea41d9916f0f7e10ac4d4879313550ff68a787e707fa1cac233810711b628b43f5cb190de22c6a1fec7e7109e0ff416886890f3a2d8c34482d10f3a23f21fec7e707fa1cae51b8a3b0de228f21fec7e707fa119e5af8b5b0de22d821fec10709ee12e43f3914f109e116446d890516c62d9c5998b690b1613a435e8681063e1cac4808b410f3a1ac489281210936195c39987350e1a418c26284870fd6119c27a834b07fa0e9c2248b588e572d9c2748107229e1cac2248b590176054c3999063222e2c9a482c1070972213c27088fd0b16241420c872b12021e74358849b0cae0e9c1a584670f36031c4849125225a2ce2395c58b09720c4409389070f3a1ac424a849909361a1c32b83a7075e0d142a9804100d2430c39584ef01e6052c1eb84dd12160ec2483c58b09720cd419f86410c8616843e885db120e1abc867849b0d060e9c1d7834506b214b4485c01900f9241e33b864b0c9a0be2482c58b09c212e45b2916f0f3a1ac43d5849b0cae418c233834b075a01a4482890692132d1c3788b44920f2cdc3788b38920b1f9454b48fd96da1bc45b548db920e2424378890a8fcf453c42788db064e1f9c5158b11020e1a14374874111f628b447e843d0856241247ec8fd22dd28b65b38b4f00da45c247ec1070dd21ea43d587ad018e418c3968b5311fa04840a680bb165217cc592490596a217cc5a548fd86d6031c59d8b43222a17cc59e47e78d0a0c9c37286c309721f9a46dd14f109e28cc47e8a351476236c5178a31021201b488c8a2c91fb1d0447e8b5f16b624145a68b31167e139458f912c91fb041c47e8b57166e2cbc036911916392d5e083874116ae436c89687330e6a418c3968b53164e10f45904b57820e2d5c89687330e6a031c831872d0f522d4c593916f89c213fa8b4c5f3081d436e59d843d1681434e27087be96af2cec5a28b4109d21efc3d480c722d12c7e06387a90f7d24060838b1f22dd23f63a0890911fe2404896873320c6445c47e4a338d0a453c86d8b5721a628dc51c84e10f3a2d9419a842b0dd217cc5194b578d0a2d7c5ad8b5d09ca1e745b2833516ae45ce2f986e8a1a7041c869916f966e2c7454b806b2231434e08387410d0a2c7c3ce8b43225a2a5c39a806b057e434a58fc107056e2a5c035811b0e52031c8968b4522322c7a86dd0db152d213e427914f22de26bc5ad8b67120e2d3c0368a37020e45c688c8b268fcf0b4434887e70fd145be37e8b18a2db1bc489689b50e82269a8b5c34d205d45a6584912d1615459e2b18d04a2cb202440386850e82269c89689a5064e458e16886e50dd21fa435b86c50d86158c2a3852c96a703d488b811700da2d4a8abc6c30ced2dbe68286e296cb0adc8ab8a96909f213c25c8b6f16ce1be45b24b6f909e12e437f8b6e812f1ca425e80c7012d458602290b6a29b1534428c5a10a59213e8a7914d16321bf437c86ef10a226bc427890716ca2da43428741146e1adc5a081070b0616240908a9722a201ac5998319057e415c87b515f80d60b24383515d8d2217d48a850a5801a42928adc6c705f1429627780af214944ae05d912b08014566090814c81bf037c0a680a1023e052a8abc06b0e0e1f940838a2ea2ab02ec0a6515389de13728a8c3271a0a1b92892c1212249453e8a789ad095e2d6a8a7c4a9094626ba8a6d14d0dfe1be45b3514da29a2d945b7c6fd16dd45368a782b705a22a5c8a690daa29f2d7c37e8b5aa29b453459b89b316ce042403584e108821c1a8a6c6fd09d22ccc59389af0212198c07a806b0e55452e03587e4a1b7436c48251498f1e1d1a8a3c06b09ca1f9286dc8c7120e242447f88fd09c203d433190daa28b0dec24f512fa25e05328a1c64b0ce11bae36386eaa283448c0a5513f86de103a89ec5f30dc50d960238364a277154c1b451398176054288ac36d2229416e223905aa26f1a1435b51358d0a1b8a899c55721851ebe3cb87aea26311a483187ab09fd44be24183fea25b0c6409090f6a25713040a6512986de114a893c49b082d449618e90d4a247) (ReplayFast.packedGroup 6 0x1d0445a86ef1165492e37f86f9116549268e585d30b461b8a6e8c4491ba1491e2388368961f158c2d4852c91f72c3c05d88faa48b026491cc5ad03a135ae92292391ad607b469e523983b648e2922cd7f1a8207846b152378016005405b4d85a46e49140f681fb1b0949166a081f51aa50f16023854f078921b6436886f0a59490e05d8bb6a44715a42a590b71a4b002c0c74d21a446348468981fb1a4948169028b04a483339c679923f8de233d23c1c0950f0548f60fd8d8a9dfb05940b182fc998b13e427d8969198a10f464b46558caa14b22d9c5b30a591b7e02a8efc82b3056436f4cff80b601f267dccfb19fd48ee28c81d0a47307646a652379b2e35fc0f88d4ca46b02540e652338a9645826bdcd7b03ee362a918c2a3245f15a40c6522da45a346c69081ed1a2548b69168d4103e63532916c1ef03f235fa915c12121a948a62a59227807e42da911d22303fa07e46cb52258e8a1c3c03952239a9a07fc6a94b49879e2d226a7c3fb12c5343668181ab1a9933ee67d8d0d0356353a67dc1ad19f548862b681929b031bc44f74d598746020267fcd4119fe06cc6c04d578ad2064a69ccd391af635040cb8d569a73488469c81a91ab148860ce81951a91487e2ce815a99f706e467d521d8ada063290dc6f517a94866359858ea42f01840c5521597a61bc43778bc6a427166c2e152119a9a35fc0ca8d5ca41f016c0c7520d9a9a1b4c6a9520b80b6062a904c569031d357e904920b1a7206b46af520b834206546a752099a8236040cd8d56a40b481437892078dda2bd2902cb010dea2bda901caf50de22c0a900c5410c9219928ffc18f003614b28fec05323d947ee02d91f98ada063a8fbc053030d42b62cf815a8c1f14dc307855d215a05b28fac60f23e715742bd51f180aa47b28f7caa3156a0c7451151ed8ac206128f5c6f519d147a627c84fb0b5a158c2ff51e7813217f2574c42b08822ba28f2c7a922df128c8b751e389f2288c05d8aa8a3c323e447886f111ed477e0c291dd8af6476e3d38750883b107447551d98ada420a8ebc03102d5032603080c8852f09dc13d8f6c852b0a5c2428294a3ab00cc1a790990149474e0169048a3a3169c103907aa39f421c2e151cd8b4215b431484090bf1431e02a855f1dfb08fc86381849953140428485c28e231e3c3884c8999123bf41408f4c991309ac1348ee2990b47346448423195110ee13d82651e7910d621a827b04ca3d4221acf5d04de402a214c435085210ec64251cd883a10bc64851cb8b42174a8e4c5f106ea103a8e3c4eb076e111c2e5835f07d547161ce854900820da28e1c5450a9a1aba8e0c47d090613fc398814ea37f13bc05a814aa37b39ec7a081fd1fed46ee0e781d5012a08c278dc0410a920e741b34dd7841a46526e2cdd7035a06840dc8dc49baf3c6c0d9819b1bad3c6e78d8dc8a3733d2c0fc8e809f5b3eb47e48f6703b23fd27d6cfad03b607b479a4fad9e8e07847d64e7d9cfa3d9c74c81ef1fe939f68dc8e7d03da394a8dcc1f903e63d1a8dbc5f3089e190a8dac4110bf139467288f6503c63a5a728c1e703c239428d9cfc71cda07e479951a5a366469473381e51c9946960f591a4a3673a6c7b481e31f9546c68d881e703f23cda8d8ce7103c239528d7c19b03423d028d6c62705d53d0e7a191ad1ee207d47b051ad83da07c48154f439e863ff40fd8feea357154485b5131894644c28d4c69f1d11469e070871f0f652c462518b10a34b07f479651a3808a422a8d0c319147d467e72c8f7b03ee3d2a8cec5ad039d3c6e0d38f1a9e533ca48ce8fe103b23d428cec1df03ca3cf2794cfb71f4a07c4794519ba33646747a9827f1dc1467613e827b1e05466e8068efd050e3d328ccd1991c92076473b519983c6077479e51979cc63e940f78f28a32b154485a5193a32610dc22089faa327234c21a88cca3231bec52c518f880212ee25d84fea31b03cc381518b8dce1ba43478d04a313113c8c3c643081218f28c2c04908f5460e024804d08e946062768a98965b0c5c2ef905c96472cb42dc85b716452cb65f985bb1659305e60b86f1182912fe39b87970e6a13dc05d836d090e12fc1ff517f8c9a45f62a68670a2f71be4603465184b2194c32886e4a2f3096c58b51778ce2154c23a51758996133417d51718dda30328b6c3bf00491c0e25a8702a2cb07442d685a70c7d453e37c8c0aa293010c0238474a2430bec89082f4a22b414c3744b37808a2cda877c0910185281e21e8a06a1b711242f98640a17f1b1c39c50ad8af642363d3874693af0c0c4eb4e298dea1bec510475786061d5a5b6d149069d26ce09083030d7e26ca5b5c1ef03fa3be25b4c9df049a27b25b3c57b00ea2d9638787bc96c333643768cd696bf1024229470d94261bfc50c42bd857a1c34896474981ea1d225adc4d70dcd26ce1268319211a0af24d7c06907510af608582bc8edb03d44d7470d8e1a1db20aac9b302a90af618c82bc8e9313a43a4496b821625ac87b47659d02078c7d842898eca0a225accb5919061bd463a4b598dda1bec63b4b5196a22d6c5ac8fa903f239825adc1d903de07b47334b5983c2078c73d4b5196a23d0472381e71e4d2d465a88e4503e63cb25abc1d903e207b47e54b5383c207947fb4b5183ba076c7264b4f83b207bc73a4b4d801643ba5a5c0491487)) (q (ReplayFast.packedGroup 6 0xfe637d93071d961aec262849b22d213dc33f86fb095a13f41fc8486898b1bec34a84c509ee1166223845889ef4c9c16184f7128e31b4270925315a513de090912d06322c4439a896d0e5a240457744c58d7619fc37d84ad0d2a106427e83f908b2121e9928a0288b3135c2f991c90f261ba419b863f0c82172c2c943f989ee10ac4a3896d024244b422c87330e6a121c1fc84c49d971bec983869505a64ca4765849b22d24cac2159279251d3b2e994867f095a44f437283170662031499182c3265610ac05d8ecd02a64444765844b097e13046e08be8a6572fec15e8c64a65324bc15e8946a64f27b418c9322a2d30edc2239168a4f30b0c256927912da31b405d8121261601ac5775279a2de1ea43d680c70e5a44b493c532592ce319489687350e5a2404575532393da23545068a03024210ac5885321876e1e4a5a2c0f516894c7e0388706961b2c343f146b98d721b928d9c54f2185012e02591b2a63b1e043a8531b8092422a3e6c7b50f991cc6398922aa63307b430751fd833e47f298bc16502c60bd298ac06103254c4e2a7854d15314c4628c85d4a61f429c1f9530d8b6a47fc0f581f71f4d4c2e083905702994c2602b8024a60f041c08589dea60b00b40b85303974a0d345e1530192da254c1a6895e86cb0f741b252ff977602ec49052fd8a2a009297dc35f08f54be60e4899aa5ef048489c409381260f0297ac49309b94b3e1ae92cf24c14bc626b84cb22860d7c97852f38b9e02d41f852f18a9a0faa977c47306aa19c42a383a6a5db031c975c36b22554ba65e385f3176d443e05d83b5221d4b9e105928ca5cb075c88452e38626052a96dc54f06c50b7e13c826705bd443e0a9910f25b54b862d883c0a5bf0ec426e52dda05e0f3c74b52db88420ffa96cc4950dc54b2e7f282051f71197e965865f182110961a38424a5a708dc07050f186da43c2837d06f05ed43de26592d29b83041c4b590f704d6370296bc78d06a14b562fe840b024a1372969c4db02954b46022928aa59f1f2c1b952cda0460a047af4c8999123d54803826f1e094b2e32f866119b94b2628a851d0b1d4b1e28b851f0b1d4b1600580b6a58702444cdc057017d233e4cd806f119d44ce0269132a58301240bd52bf8746165295ec04923554aee04880bea52703ac12e514189da11ec84e929322814ae60c5818d00ca191295bd047200a07b47bd52b58b7608dc0518e7e8817027c0ea437386e6102a959c15f02c6089a958c31f170d4abe18a8430a55b4ab418e8319187d4ab663b831f183942061cb9080a557049c36382faa553169c2e952a78092040a952c64b0d994a8e28885210ce14a8602b807c821b0ab415a810d04b94a7e102928ca53b154c02390c2a2ab041c8aa529b84c63c0294cc6910dd14a5e24584dca52b13ec83f809509ba1b140e9526b8c9a49aa949c54d0a9e11ea948c9cd0606279a947c9ed057a274a946c095016d4a2e2aa817aa5130c0c60e5287979a0c745c95265a13a499251bca3715ed4a1639a872d12014a0e1bb8416946f28dc480528189da137293fc4f906de102a93ec4ed22ef45dc3e9527b864a417293cc94712022b4a93bcc1b00da24ca346c68d0a52146c8a85275848e0d02939c327068149c62e4852ca36f46dc31e526f864a0d02894c3ad22520eaa936c05b010149ae2aa8670a4d3104c20b836f08ad499e27d86c720de0bea600c8f300da2b6232fc65d0cbe3002932d0b308f5241613b890481bf041c079811301bd498e005800d017d498607f81010049497e2dd85bd18f549767a48a411f5d3afe7ec904703c23dea759ced71d66078475f525b868e117424f52599c7e38cc0f88e36856705940b082b2a4af125422f825d056549567f88ffb08ca3bda03dc3af07521524861407980f2000403d5247905e20c401251198d221a2c12d460f835a183a863c1a1218d1d263318748990b12a488c4901896624023e8c5450fa110a62148c84a26300f403e4b5389c244c214bc27f052d29060ec8b529417129c505431b8636290287fc4b321fd46ce2a99246a35b158c8d65117807e422a883c4ef220d41f625491168f2713ec3c9416f82ae05ba129c16304a51e6e0b2907c88d303d425784e108d21e6c06390d4a2db1054209837722d91ae6347868b1a0a1f8c373440b88b61ae204dc4dd0136102a8add01f1d120f3c80c4f47896e4602791c311024e0c948ad4dc5a3363c241318ee88f6f37147a387b71e4606ac6f04e519ca246ca929c06b0e0d49460b391a503f646c2177c2ef09b9493e34f8f34a49b492c7e081f11f4d492e0ec81e51fd545ae8dd8228a2730c7489c441b883645aa8ffce791d1e077c7324f8b86920d1c8b44f479b8a37e47a381991f1528f61a28347147921e692686f70dfa14b492588789b7712dc2768474914f12dc23a48798a5a47fc46288bd09f6117401183470d0a1d0424f825d096e12e4009801b00fe008c08188310ffe21e4453881b112e041c22084e101ea01b48988dbb04ce1c1a8ffc52d0046006c24e8111249e22f416888c50a5a008c889825d23fd493e011801b02220c9c4624b119622053a926c52d249a222c927887d10ee22cc3ab8828a49f14b4011924d04ba492c45782d111661bbc45a832723ff47fc156524d8a5a492c92688ae9a6b049c26e4d339a5e34d413a8d32a49b) (ReplayFast.packedGroup 6 0xec440087bf1131255607984af020e3bf49a981190e521cb406387ad21ea255417c8317066a054c996892292ab412c826852708e61aec69b8955084625a269bc7bf0856325a624c31108b6118c37884e50dfa049c277814b237e1c0c0598cc7189212dc23b88a70cda0d141ee83e707ae100426e8d37247e31149a88ca09a6f4d4c66283b102ca4c5c19a8c88998b15fc34386b7067e190a200d20d080234dc1408d8e88031004662535385760b145654c498de2139497a8ca518924d4621e806d05761c1a9a7c5550ced4d361168669044d4d2e0fb8e4ca69312dc19182d10d1228c41a086b708e218d431c83eea68f0e9c8838424a68b235421e89f4a68703ac95348ef91de01b456a53418a9605da978c47125e14bee2a68676998f290c97d90b692cb331c2208964a09f413c08d533f86460b4498b92e2880310ac211840112dd4cf6230845f04b54cee38a8476962f4cd4375c329217e1a2c1888325162e049c27786eb2096052a99cd33718321bf460953378dee1bc4608533597021bc45bf53338dee1bc450c5331943e1bc450e532f8856257c3d4916f1785257e21580c706d6437c36e895ea65b02ec43892e3177949e693c8ab4a6571bc45eb5329a64e1bf437b8a20a64f28643788a1aa1a7434c37e86f7088245bc67250d3a64a33748698c9ea64b139437887bf1941332666486fd0dee3342664cccb0de2332291fd23f0dfa1bdc4c1523f92f61bc44be4cf999f21bf491f4cf999e61bdc67c5321876e4a0a97ac9810de225fa375c325062213bc05a86ea99c313942708ce0a5cf01ac9734477896e11da978d0fb07e54bbe2ef84c0a5db01c43f252e7857e046a3d7c1070f661c7c3d6872d0f52031c3d7811aa4f302ec21587a9018e041c93c84bd02994b8e27c83b7088e4724365928f095a16142e586b10aa60faa93cc4af020e1ecc38f87ad0e5a1ea4063806b0f5e494a365c6cb0bda49e2947c01b00420d1c05f8410a1bf0dac06380bb02a6054424190dea4fb041c0a9527989f20edc22392f50cf145ce2c39172a31f011497346eb8d8e049c27d82fb20de191c24a86eaa2e71604296515f8be6236a8acc81d0d762812897c3f307de0edc22a512b876e104a888c12725c51e2e59691be8e4b1c943c550ff888210ac61650f1876e111c1f84ecd8172236e1db88da8d77116c27c83b7088e472435d42af89f20aba765c36108e938ae123926e99770edc222867a9957308c6414b2d89de2cb2611d12517b12cb626c812d07e528ee3c387ba92bf10ac89548a5827e1372451d12b0906100a3d7c0df022d1e4e27780b50ba208c42ab83f289830edc222913e89772e548968b8887ff1cdc06387970f5212ec1ff44bf89f247242564487856e1ec2200c70312a90ed637186e50bbe0c5c2628151097a130427f87af08010ece37d8bd085871bec37f8bd10dea1bec16183b513062884083848719a20ecc65d84e3086e12fa1d9c4f90df61bd446288c3024e13bc1db844723921a5c653843d07661cb43d6916f19ca116c35dd1c725bd1a5e22383b7239213e41b783bd095a172c1ab905a895b14b41d88e2a890f10ac08386fb0dea121c25e84be876b0b0c37d84ad065249ec98385df0be624845dd842b01760ed426287a9029a12f427f43b58176031c1b58153165a44aa161c6f50df60b0c27183b51306288421b8107097d0ed627184ad076a1a5a33fc691064e1ba21dac4e30242248421b84ff0f52031c1b5912d0cfe0ed405d912e8d2f251c4f68437020e457c569467f8cfe041c9838a030d220c9c8b9467f829e0c5c5c5869122e62eea161c6f50df60b0c5ec467b89de19ea243c1070dea1bec05d8487029919ee1aa8703026e0fb225fd15f1609121e39a872d0767240458242c38df612b41618691064e1ba42ef85f3090e257c62e8cab017610ac26283b2890f1a4419386e90be6177c37d848717761bec2568921017613141d989ed020e0fe60a6912b097a0dac3d490f4876704843c9814c85870fe437d82c318ba309c15e8bf285871bec34a845905864cac61742c38df61a5422c88a3260e12b435d80bb0766123c24d867b0d1619fc1618c23184212fc8ac42c381760b0c4f68c5300da0db43ca90fe8cff112c97742c3857a274c34a82c30faa03cc93e43b38df64c1c34a845911461aec05d84ad076619fc61189df184201b4090814d26161a5c25f467f8d2a02ec1d986fb095a19fc4f682c318a601b487843b389da0d54381844b08e604dc1f692f10766444233fc67f01761a5422c86fb095a0af48968737018e12fc3cb87a9231e177c3748335018a229416189d2914b3b342258ba49147228c4524459a2d2126c22c48a5895a259c6328a03087a048464a8703185e0c6416180f312d5116622c913c914710ac35dd32912710fe637d84ad07f21a4419386e90bbe17cc35d848712be10ac65546bb97761aec3c9c10713891aee35d894718da45bc97687a88d77048449084fd817613de0a684c58e6e031c3cb87a9231d121e19386910dd217cc2f786e509ae132c20c848712ce2294451843d22a228ec64a448788320c9c34886e90bde1b9426b84cb0856108c3fe87ff12a628ec8a843f98df64c1c1fc895f18ba27f4613912d0e6a1cb44808ae487f31bec98383f91272277c61b84e1090e457c5644487885610f461793211845)))) (q (q (q (ReplayFast.packedGroup 6 0x241c6024469a24a1cd439687330ee632645f482df895e0c74360812101ea11a416f87b086c3031c3d48361087a118c8b78cbe86c3325445c8c98824b449439a872d0de2025c277845b0e3a1e7c1db84472392471c37585ed090e1b341578125025604b445383f1068a0d842e791ab0a5a074c44a8853087a3942243c4b7095e19ac34184770d6603cc24345ed888e0edc27785c70bda0ef41f888db06ee02bc05f479fa24a1cd439687330ee612bc08386f1063a1b04090879f00da118c08d8117120a2fea3cfc71d0e6a1cb425781070de21e7c5f448d78956118a45cc42b22dd22ae37882c317a910961aa835d0e0612d488380f301fe10944d7811688c710f405d84628f5f025c16188b919021ebc62a8c83097227bc37e8c7d0b161c7463788ab22de10ac1ac8c6691571eac831907d17c91ebe04b88b913de1ebc63e86fd19051ebe036843d095e041c04b82c31902320c27287bf0802281c3d58c6720c61ebc4558c6e8f5f13bc3758be50f5e0aec3fec0b90ff90d668308dd116360d6495048b98de2025c5cc48b7888210f465048ab97ca41f464148a98c9a19da44cc4410856318a3cfcadb058a1e7a442c48d20e520066278c5320fa2f7a3fed1c7076e111c8e484b711b617b49478871171a14b43358a308e3b12dc225858b06aa1c0c1d583a700ba44c2375c447076e116c2778139025e04f423b82af07e2171c95246cb80da1dd235dc42b087a313234bc697199e449450046978176048489c814d020e287a279c0bb1771133e2b6853886bf10ac1af91e489871b1c89a446386da0ffa1bac5cf07e50d7e21590de8627177c7664101824e0c4c8df40978dd6025a071d3331441025e04b81011389037e07a8b52812f0c440718101162e049c161923f19f2025c191868905a24c5c06f84b914621adc2c4858306be231467b8b050762110416282f9023228d21afd31701c6040458b81270dee22dc57e83b1058a0be434b8a3481bf0c441919317247e12bc083812709de13cc03680df06be434c2618ce486bf2314036843d05a21a24257810708b612dc51886b70cda19ac2ba911b199213e41db84dd161e0ec41ba8b05082e0b1492980b906bd037e91f84f300da0c441919317095e041c09384ef0dee037c66484f9076e118c8698cdd09871eb407a890888c722dc16886890646116c25b84dd14621adc364866d161e2bf404282c51c0a1b74706409781c648fc257810702022c5c04b84c3189633dc15d8441099e046625781070e0632ec0798cc9023202ec394872d018e1eb4231814c898712bc08386f718860aec340831f0d2e337407a811912d61ca4261877b12be13d49778cc88d2f12bc0838703197603cc664811912be1ca204bc0e3247e040458b84f317b201b425781070dee310c15d9103012e281a279cc9f0dee329a267cce501ea242a231c4bd21e9038e0838101162e049c27782c306222f5407184630d120b443ce933f099e259c4b6895311ee108c27082c5263d133e26782c509e62e92267cb0515b6037c575446381c60b0c277812702020c445ea84630896162c51e84b9099e0edc34b8b1b223a007c4cd44cf92422eec083932f0856339493c916e88c7038c16184ef024e04045ea8b17099e0edc22386cb251e2e9423184f30ffa4b8c25f833f0b0a172c32144f3820e281c2708bc288c70adc15d888525c5038e16184ef024e04041888bd5162e12dc23184f306461a241688a31262e0d0435b933f010a19b42bf8639174a1aec4b387ff11ee108c1d8807101c60be235dc43d00da37fc7034463824e112c381835d0cf603fc26b8efd08c513ce22d84ef024e040458b84cf09f20edc22386cb2392471c26e86c910d9133e18884ef09e6260c6258ca719a20aec26744f3974a2eec49080df86da108c257810700da02ec4af84cf223e0ffc38e80de899f12bc083806d140e02ec1afc4bd2615040637586f1138e040437886fd162e041c1af8cdf0e920f5e1628afe86bf041c08086f1162e049c27782c306220d7c1eb82b726a60c8c344931706821e74042824710010f5e08384e50e9222ac454896f140e326c34b8cc10856494c578435f99c61d241628b0282031bac1af86f109ca1bf458b812709de0b0c50d8a1f103e20748ac831111ae10ac1eb8137020203fc231934913ee2784085840088c712dc225858b06aa4d1a200c42b017612ac3df836d0f520ffc1b584f287af12dc188881d103e116c09384ef029646fc23b88a7136a19b41ee83e707ae0c1c6c78cc525bd0d7e375835f020e1bc427286fd162e049c27782c306220c8c98b8401026e118c91f8cf5117212dc3448a3108e22bfc1629253083210f488383ed1942133c967446386464c5c37884e526924bd44608b030d760b14929842b199d100618886f10dfa049c277814b237e02cc6638bd30e060c8c98b810708b6118c37880851002226425b868905a211dc45386b70cda0d141ee83e707ae15fc20092de91331bc427292f5194a2c0c21e925290030adc16288f916062a5c56e92e3018a4cb4183806d1b690d7e25781070de2139437e8b1705863124079835f247e311415d81190e5a1eb499290f5197610ac665435f85862c5c0838c4901fe04dc0798311095e1bc4272812709de4cac25b895509ae4d4c08c872d0f5a43d420c83ed0cf60d14238835f219e) (ReplayFast.packedGroup 6 0x46425780e1022e0c5c193922b0e6a031c39687a921ea13945d28b8b00da440c5bf4117823204ac1b0868509de1b9437486c30d8a17d408b90f522de13945e1840b10d9045e08c836102561a1437485f50dca0e2c08384af09de1eb43968117023e102c37e8ba517862dfc036904f01bd102e336840a823f1b1436186fd10d9045e34286e90bea1b9426d84fb020e13bc5d18bd110d2219c036811701e64cec5e08c8516f5038608c812b06c20e2c08384af012e13bc0708317064e0cc422c84ff0f521eb43d980c70e5a1c7c86a8b8f0976047c036811701e6052c8df80a125a62c2a22cc4e51731038608c812b06c20e2c34284fb012e13bc37286e909b61b0c36285f501c21394270888d111e31b438a8d05081712dc3ee43f589721f421ebc5b10815048e091872a876b1a448a840e1a1ea041c04b84ef10ba0ed442d852d01c215142a4912f027a02d4124834081c31ecc38f87ab20c613bc35b86b1096e15342a98801225e01b4050813d01c208cc1a043b5856e281c9298acc87171a148b4915f0be644f4246834706ee1ba436180bf066a007c39186b686c3046409584af020e0d841c58735018e1cb43d483d7076a0fd4193845909ca43d457492e721fd116657592e7185d0fd625c8685095e1ba437286c30d8a17e428785830d6e1abc15b87b1231a19da1dac4b9018e1ea434280bb085613141da84ff0bbe1b0c36284e50dd20cd435b85890b0621b21ebc38b018e1ea41b084af07ae0fd427f84e517750f5e06387a90856118c27f84e517490e2e1b0811902561a14083809707160484896922b029a0c5c05d86e90dca1b141eb43f5888210f464843d7970a17e416885630ada0fd435b438b91320e2c63286fd18c50d8608c812b084a0d84215843d173d0d862578119025610941eb80c70f521cd439684ff09ca0d8425b848708b22eea234c06d120d116606387a909fe139434280bb08c6131444a88970bbe1c8c3748335226d0f5e08c812b084a1a14083809707ae0484896922b029a0c5c05d86e5173e2e145dd885f10c21b0c03682d10e462ddc89b8c85096e2ed2212c68509721e74225871d0b160cfc19a86af0c861b942a6915687af1aec5c8838b820e02ec0a68153097a0c5c87a86e90f52177c975412b895e041c08c82c3025604841eb838b1976418422c8ce10172053439980c720c61ea427f844119e6336c83e8c0e871704ac161838b084a12142158964884b0b0c095838b018e1ea439a872d0e66418c1eb84af020e112c23484ff085633344508425197a41f45fc4469895e139467088bb08490e2e083838a87af04ac08c82c307ae11642344485818e1ea487a84e517a911a65e783ff8dfa2f521ebc1070716031c3d483d71926333427287be87af031c3d484af0856118c87a84e519450e2e09084f3029904ae04b82c3172d049689386e882330494095811914361bf45104359858a494a08cc4af020e04ac09287af02420e2c08c83d7029a1ccc06390630f520d642208cf719be41f499c43d7817202ec8308cc88233041c65d9339199202ec215814d0232031c16287a921ea1394582438b858604ac67c84af020e049404b84ef07fe01b41c590d30f5a1cb408b83d719ca03d499c43d7820e1bf466f8c8526710e2e1ff806d116e12bc08384b726720f5c39a80c70f221cb43d481170236440c87a80f3056e13944538c4b06961a2486c838a87af4ce41ff81071956139437e83d7140d0ffe65386fd194104ae092812b138d0abe4f0875713a904ae257812b024a1ebc157844b07fe12e42c587c9147a11a406387a906b210ac24283b7239241842f68b1b1ba2015c4cd8357003a007c296811108be1a0c87244858f9230c4668875717f911a68968b8c87ff04941618bd6855f12bc1578733018e418c3d48359087a329c64d907d17d50d668b784ff09ca3392157c107174e2f14611806d190a2e02095c1250f5e0b0c0958a1f103e207438e84b713ee28844ea84ab087a13943ab87bf13c21eb4168868914621e4435b866b0cda15d42bf89a30a5a01bc2f68d07140904ae09287af058612bc095810708961c7465d88bf0d2e4154212412b820e116c04b84ef05862f5c1ac83b7088e47248e385ed07fe1ccc39a87530e5a121c36682af025604b423b88a707e2195c1a285b50a5a21ec461830309ca1afc36c43ff824244b43fe814c86b312bc1ac80c70f520ffc2728d3709fd0ffe653846319a10d660838121029a02ec64b8cd117fa10f403684e50e0e0b1457642df863a048405d842b05bd0c4e168834085bf44e48e083fe824b22ac37887af063a1b0404b812526660d6450682df0f92277c983912d0d024c8c39d84c10fda177c27a42df89c20c74360812113ea4d1416f87bf1622280c3d48485018e1dec27a831302a10d6637881251032206c99988ab0f5e0c7404b871d096e27d49a289d305be280c1db84472392471c2f6852d0cd61a0c23b8a310d66095c5b4833520250b7e255812108c644e2092c7af024a449439a872d0e661dcc25781070de20c7436086f702424cdc483806b15f904963d788ab024a11a425c858b06b2449439a872d0e661dcc08386f10dd610ac65f82df17f51bae06387a90de245bc9978cbe88d31ebc4558125224a031c3d487350e5a1ccc3b984af020e1bc418e86c1024211a421e806d22de)) (q (ReplayFast.packedGroup 6 0x1eec3de83510e1e01da5c4c55f161d2e1635786890d06096a5c1d0a90d612dde0eb919496b715544b74b3f8aaa2b1e0eb90b494c34a8c2ed49dd8092252e0eb908a8fb30f244a5446b82ee290c33b85ed08d6460a324c465006e03a432482730fb124de25c910a910301348c2440386da109c201487f89a644d2092cb5b02491ebe0fb8e168beb03d459f43c18b560f0227bc937188613dc2fa8c4489ef30e453089dd09ee0c5c1928c1f2456031c3d48725010e309227bcc4314c2277408385f5188a13dc61a89dd158e2f722fac6f1187113de276887f110213ec3d78c41096e1a1447784f70dca17d426d87151a0a2a642a486ae89ef298461680bb13ba041c3a088ef1872307c2ef84af21fe048427b4ac78e920b145634b5d8aaa4b0417a91750c9a429c2f64b538aaa4b02598c16502c20ab258dc6f70dde2bda58bc6dd1569001e2b0859f000d2c3e0c291db0af125ce4c086f112e52c1683f85a7013a074a57dc26320292bc600c801f01852bb622f825c95d742640544ae987064752566c3cf23a92ac60f58f2692af143c988465d92ae197448c4a938a824c1232fc65f19e6303c3318cda85bb0b741498b829483419c20283c08cbb19745984a3d865212148ce86e2946b28d45ab8a411f5128d67a08f6903be3cb2519c62f13b1288603584a920ae48aa50fc6ed1795283637c8bca93ef1a7c4fb4a09835e068c78f4a059f32065c7b247c38dde2f2a1b0c3610f864b32501c2831e99280613686ba93ff27fc133827d1e9d27fe7aa8271200d27de34d904293eb03ac825832304b927ce27d83270d22127c26986e482ab0db421380bb02a927c631689d893df084c88b49e585a21a2415849e38b7a16dc5ae49e180ce063a4ecc7230d8644d24eac5cb0a59270e2a286b0929f08f43ae874d23e123be34286e88b67117422f84d109a616ca467c8cf11de01c4035894e919f233c4f949bd8a920da24dac3c707020d3a4d7c465180925ae29e803512d6070a4b6c54501f9110e30383fb08850a9624882a512d925be10990b492db0f340c98065093d25ae3a2846525ad070e14381c292d3421c0b948a1873a22824b3cab112cb2ab437d8ab2922f03541fd891692bf0054519495592ca25544af828304d23c0a4b2c96512ce3db41398f4e92cf09ac1428f5292cb3b84772826d1dd1257e4aa8eff04e23c524aac287050209bc808490b950a2a1c3768a889213285450986ed1421241e7149330920b241437a86fb130524164bb86ed12e9236e00a800d00f9235e8d291b103fe07a472248c38c12484a07cc465006e03e245fc607242522ee45d803500723c3245dcee5006e3d8a45cc3a5010922de356839f0b2922ae00a818e914714dc0b84711851e1c420adc19702e1001e0c2800702b522862a48592913312c4828472589c610dc87a40f981f21c941a94897853603ea07bc0e901ed225640c912908ad21ee1b883ac90bb008400980b690a7007c00880b6903b154c89148198972115a406c00d1019200640086ff0df62bf2406c0992699200657d86fd16011ff654986f115211f7637c8c708fa34ae40c6856919f51ece3d78c3c8f632e4c5bc89b317951ebe37d86f918711eae37f8a8c8f3f1e7c57d8af50dee2c0a3cfc79f15f21bcc579479f8dea1bfc57f4711a136039c8fb850b02b901e629a838300f21c441a747878df61bb437c8cea8ea719a4116908a8e57057c97e817a8e3f1bd437d8c188e3b362434d8d9c8e0f193412c46eb89de0edc22392f2897714d40ac834f0f0e1d2a1a8c5430e7e1e1c1a88170895702640ea4481897612aa1c4c48109060e2236cc5af03a51aee35d8f53202209d480646bb8d763db413190228d7709841348f5e8d2f0c9c34884b722c519ee2d385a305f50dde207841306ee02fa2f6c677114e19c22dac03f0b63152c0bd458980aa0612262cee304e63d7a25dc4bb098a07b40f78e9a898b12ec73f81f9237912ee0fd81fd03e239ea255c4ab0976391c0ff91bc897707d49a544ab9e9239540f98f68890f19148a244858b5e073a22cc45b08b1118e872927f08b3117c33b444186521a440ea85af0dc5109636386e286a303d41a8438b801e0034173820903a6148412e4029805214c41e78383069d0dae17685fc86c33c1478482831dc505462d881d0825716242c18d04822f045c0438119025610ac21e844102a104ae0438117025626f20a8c9f1084a27fa095c1190d0a047c3d4916f0176021c04b84ef02560d84090815111ae054c2ef86e90dc60c9c19a83370662134c26b86c506d627cc50684250dfa28221b5c68509f613bc25b840b0fd21adc1b584250e0619ec1ae813701fe2cec0bd92f10222089c00a81d486d727d44ec875713950d864f689e509ca1bf43df89e90e3a278a095c685062e1b9437486c30bbe04ac0908153029a120427f84e51389054e39b84c50f2e11f4201412ba2de203c40689ed13ca102c3f186fd13d1047e05d80c706d6437c18b86e90bbe228a08bc0870586270a070c019003e02fa043c11902561a1408384af06c20edc1c580e120c213042228cbb097202e42fa928f010e1b9418b832702a61cd4063872d0f52045c2208b8925ce2aba08bc4af21ea45bc2728aef25ce30da043c4fb09a6021c05f801f220e0d5c68240e1823204ac1b0838b01c210f42208ba281c3) (ReplayFast.packedGroup 6 0x1a1408f87a90e4a203a1fcc4b907590b7e08287f90e822c44401411990d604643ff83f90e821bc4401411987f20b7c04b88350de204621fcc1050ff2045c413431d89d6229a16fc6c709f60d2422e812722a5054e08380bb0856054c1fc410585be041441682df020a205c08282df117a22bc2728861095e0c74441912d018e1ea427f842b0ff50c7608382df020a22bc45e88610de2230433f85df063a1fea1bac10714410b7e43282c3059320a437d8830838b3f1c7d581ed1e65055625a9180829b12cc1648bf8822313bc1a28349016a0dd2082c80b0fea0b7c0a681050d0a2184215815505a204420aac51d0036063c2158c2f022321bc41c914710b104163fa80130036041403f82df10c20534215868505aa148c010851d0a2a12440aa81110d6e100c2c886270c5e18b40ea80c3031e11a46fb8e271c0e03946e78ddf1bd636dc6ff84f103e20712234c06d00d620f2201c86108562044009801b00fe147428a8591100a18bc316806f031e039434641118036008c1688110820b0b7c34284fb0972496c08281558046006c33f8110820b0b7c34284fb0972496c3fa815510c2053429185270a56147428a85df102a041429185270a56147428a882b063b12bc215812109f9053616f87f5029a21820aac4b9068a004c1a3858b173e0eb20a6c8130d0a13ec41481210176041c0a687350e5a05542ef867f10fa261425092e7108505564148813020e048405d814d0e6e1e5c29185270a56147428a81550806224c3e48a9c82ab204c4148107024221f44c283190972055444942df90c21fd440f82df0de221dc40986c10fea218429185270a56147428a8879115a20a4090831d020e1d5c97b887d0e661cd43e487730e5a224c258846885bf22cc43087f5103e206c16f84e3113e046608c8b0685bf12bc00980230042006c16f9246903f207c45a88c50856139487a87a9018e20d40909154902b21e440a44c59472466c133827109892c4637887fe905721e441548d787fa494446b4b0b89321aca501c6bb1616280c4ff4b0b8d7609e44ff4b098266432a583c0130046008400d9246954b3d347ed81d91f652a7643c88ac95370d141a48b089473466c6e2826504de3d7a519c5270a561454291851d10f128ae2cd853d0b82421c8e94a1f81762ef24c0ce4b1cca079474745e986220bd22f3c905130114262f385090bd127c6163910c9377126424a8141025e43324d8ce910d3e3a924d6c5cd24e126ae8668a9a8a6714cc1c180369353155445449a78b62269694586ae932b39e472581d91cc9240e04892c521dd23fe47f899500da2a9247fc06b00de26ea47dc84d179a287c5e448c784ae1c1c3e9484d909a1bc490d484d97ae1bec5ec48258de221ba411cdcd033e3c7a404c4351e0d1f6e193869105a22c943724795821209343ed4427896238921b6c0bb084e0db408387951131201e8c18a42890f2a74243410b821630623f5c6870afe1ada346c4f11fce3e3c0ca8f5889e313c47a2819d1e4113c60cb81a91f110ff61fe87ea856309741584475a10e05ba233c4b721b90ff658c83fd1625100619392990bde0ed21fec46716261bf41fe840108ea208c4128a33147111d634284f108e910061fe8b1308020c9c47786fd0d0a13c458a862f08e910061fe8b130e821bf427284f108021a3435887e90972201c083884d134d201e4048807146626c2200c68509e20c5c4778b150f3a17cc47d89a9118e26ac4d2840091f71a14278879d0be618bc54b921d010a240c06288fb1b7236cc0d28dae8d1b2c4c3a0868d11fe269e9158b0a91ff2c4c346810709ca213458987410dfa1a14278879d1455213606387a90e6a1cb42578a971206046c15f8b2f0f7e23fa346c7410dfa1a1427889a713621a344d281210f3a1adc4d488c7096e10f458889ac87fb1a1427883fd08eb30b435b43fd986221342a386a70d0a13c41938b310dca2ca41a084cb068a0ff409c8474909b2c4c61886a70e821bf434284fb07fa19ac5158985109a1c8a4c2c01b0046044492d468d8a8e1d0437e868509e2202440389b10e4627644f8879d0c9a1a342f98a97160e2612618c68509e230c2144c66301ea41f415d828898631c241fe4c2f864e0ad25a1c4b70d6d2cd625b8676964b1a1425c812b0d6d2c865048dda961313bc1f54b0796122c2c2788b070eae2c942118b20960f2c1c12682b920112ca634288ef22ce1b92515cb29166a2d0c3ab8a3889e313c416884f10fd62c64584874116162c1c3ab8a2a90ff13ec90e887f257130b625b83fc984b00f408147eb8fd62c4a611c4af183f04249734c19849a0484181908e980b063490e856f0dd12ff6224913e934b2694085898497f710dc8a54bf980d6048498548818bba220484542e58a8a189c2ea42e385c60b94393460d8a6a0dfc306834f147615da2ebc5a10c56175a5f4c37701892f961ee9080882310442ff4bdf8a92448a587c55f034a01545874bdd822600ac03b4667808e199c8844bc583ae42a25dcc1d724652ed616a825e8977069c2af8383005e14ec25d81590b7647720c8c045129500de01b8190974f075c844471181d21c425d2c0530abe069c0c34ba383ae445a5cfc05900f92e460cd855f00aa477a549c39900fd19961f285be8afb15041c181b315261d0c3a390950f4e1994285857c971f))) (q (q (ReplayFast.packedGroup 6 0x15342a78d731af235bc34e86d10af903260048d55051e35dc8fd8cfd035e00b40738d6900e6059c447816b0e861dbc28080c902b648ba064c16701ce00246aa828f1aee47ec67e802d035e35a4447807302d614043a190950ab61dbc6ba82cb08be11846b980c91ade060c6bc869d0dae204c1858d648307116c244929d008e0f743aa913a819300246aa828f1aee47ec67e802d00e606bc0738d69111e05ac3a2870f0f1a35d41c18029102a34546b880c91a4e01440c142cb801235541478d770ada039c6b482b3111e0ff424984970912091c90e89f30bf50ace31585a10bf1056e14582cb0226056a147c28f0bbe00246aa82b709a6125424486e30566483c2b48d730d6e06c434f8b028567177c26984950dc633f40d78ab4851f1b7419b8d6c84bf0df41c183851ade0d946b84187805a01cc0d4816b0e8a1c3c0048d550c1e06046bb91d91a4d060602880d100e90576020845b227643f41b48d790786153c34e8d750c3232a42bc40e780e600246aa8161056e059c22e845b08c2125424481391a6200d40738cfd00b60cf46b081a902ba35cc4518745214206046bc86b50d3a300c2328d6f027a010468a802503de022459580a904560f0c8d94181867a35840b3883d1aea07c409e883d02ff08ac1fe415d9ac2116c8e28abb1ade11946bc813d107a08ac43483fc81cf04e46988073035e044c4cb407384ea09ec1728d6880130adc0bf800900e609d4131815d0fea35a41708d6480e700240cb845b01ce1d1438781810a8614f42a085371ade35d46bc8d73078a471468a8cfd0062014c0c3807500e60df4089804b1a610606073800903020a3c6b2845f0516118412f82e11ad20b543a1855b056635840f6830885670cdc004418185fe345407387430ede1cf484d8197059604dc69882b3022633f443a8d2700aa060217fc0090d82222417f80a109aa116c23084c7184a052a444c3311ad11b06004819719fa014c0c388891a6204e405081671ad207e419b850b844e2a5a280c22f07f90b9609c8d30830f035c19b8d6083071b040adc1371a61039e073852f0a8211646bc4009832e05fc15b845b092a125c15a8d6d05220574004874b0e7e056c2a1853d0a6e35bc6ba8d73078a34548eb81d703de358431a84f708620b941ed8d770c2235c20adc0090e961cfc24a82b7092e05fc15a815d01cf056c01a80311a6204dc68a4009892a0adc24b817f056a05746b68291032e116c00480e70e7a060c87c81871ae614040ad8039005a35bc8e28cfc8307065c22d800100a6056c4518cfd0a8635cc8e28d6e82bb098c99e8d64801335b41488197030635b414881970a1622446b2815d00120602448c495056e125c0bf82b5267921d601d845d08c2024498442b3856e125424b816502c20acc6b28d55051e21d2447c1fb03c235d2445c489252d22260cc802d04f6044c912815a9107066443e444381a60f1c221487d8ac247c498e85e490ef076c74d487390e621dc73081e91cf521de0ff81eb1f5121ce73f8faf03ce3fda437d30d23fe07747e0486ba61a3faa434c86903de07dc0ee8f3690d321a472a81d91ce121a60ef81f11c8921960f781f71aa121868598b531531216613e8afa907b153422c48398a1e14442fb482b88b64a02252c01b004202fa1b0c4a520e90a5e1b0882b052e3b9413e8f148d7720e44ff86ba90732804501482d980e453c604482b86c20a5c13a82791dd120a62a291ca8f3305bc295903285df0bc41774443902a0e0484b87990885209e74e8f6b03fa4112412c995104a3cfc0ee8f2a904b07bc0f18fa6903f207c80086172005207e302860b1ffd127624e802306920d1c010801b103e21cc2f980bf082d207e4128864893b28cc434430b859a0c2c1458bb48193024420480c8854b12741524079805e01e21a8c03506a12036048880c8ccb00e433246498132266a29fc53f0c91206e2718bfa902f1a4451e48158a7626d2409c27124011fd623087f48f2f00843cb43538a860d4a174c1df05d1141e106850685cb168417240378a7e00da3bfc3490efd204601f928a813f027c9704151813e0542205c4eb0815203e7c580229017420c28c907a900b0aec6e048038b5a4b523ffd15d0cfd1fee09492668feb125c92b4797803e42923bfd28f00450d4e01c83528e6f112c3bc448189021cda3b9ceed03c638da39bc23107f91b0608980768d1b13bc27690c28ccb150c5b6816e8a5714f482442e9811e487a077c2e901de4242293cf5b0d323d7a291d339167114565e88b7b178227043b684f689ff13ac76544fd95e62c6c57c44f19eba07dc72544b5896a13c482c81b7036a3782278c4b51bb23e140dc8f90896b12d4278819f03423822278c4b51be2069c7f444b5833a06940d18df889670a4c7a644a18b4e0cba234cedf1c663b9c0fb83fc8873464c4688a0f087227e2201ce3b1c82099c71c42df8a7a474a15ec53b0cca0d4a146cabd15821bc4561411f851a272208cc7810efd041615e8a868047047c08c82c3020a0c4408c8527004622cc37688b5064a0ca48bc42c99c7a38dc0f68e32820b0464082888b0df6223a08fc2c90233219408c886b020a218416f840308d2223c41386f1023d11a63a085230a3a17fa201c5230a4e147428a886d0de2100c41384c31069100e08f84c310e5047e21588891122) (ReplayFast.packedGroup 6 0x1c640554029801234ec0088cfd00f635846b981b90142345406b80a703ae08846ba85310c32039c6b7838300520f3c3c687c70f7a32a42bd40e7801234ec268845b08c2131c89990af009a0fc4081844b1a62234c49580f51231029e6b980a1001234ec67e8493091242246b783ad0706039c41e92bd1af2029c69840e79ade345403d8d6109a2131c6ba83f303ee2d22053ccfd001234ec8448d6f070601ec6b081b908b6119456a40a1801234ec0ba801080f333f400880091a76029c6988113014235cc03c8d15008a087c12280e71486272c13f8d7880f302846b98cfd001234ec00880a71a62044c244807b1ac2116c24980d700f244cc8579089075e08842258d750c32234a03cc07b1ac233f406b80a11ae6002469d80a71a62044c24481b5092635bc1d6807907060f3c4e58d7504fe20f46bc40a199fa002469d80a71a62044c03d8d61036a028468a8011001234ec26884c72152429c1108d6f07e635d41e78998814f116c23092a68143002469d854b0022011410f90b680231354269845f08c2004417d82fd0646096a008c45f08c209746b28d69014e117c230825d1aca028468a801119fa002469d804500f635842d88d730372060a122c45b092612241d683af07ba44ca008cd69001234ec59b80a71aea35a40048d3b08b6204400890a71af234c46b786d7135d061e01f87528143028403d80091a76061c024934d2635061e05084d5098e052a0c1cd7300d2002469d84930912429c6b783ad07062ada0aec009214e34ea03dc0091a76057410984d509a6117c230807b0306097412d829b05f5060e0048d3b02ba084c6b48d65014e134c26a82fd00f6085c6ba82151a2a134426390a71ade0fcc1e78be105ae0b2a053c0091a7609ac1368d3116a635e203dc0091a76057410b8d75042635a46b381831af209e436b8ac1001234ec0c18d67014e33f40af84950912068c0dd8d551ae615a42a5807b2431060e0048d3b02ba0854109817389aa131c5a9814a82bb002469d85dd1af20574004931b1a7505760048d3b09aa131c0ae8d730a9648cc4b7814a82bb34c40048d3b211235bc23284930912029c2ba83ad19fa116c46740a7801234ec88b80091a76004426a84c7042a084c0a5403187320fc2008c03f08b61184081400988b611840088009184a34c2004c0091ace0cfc00880a71a4e05cc6bc803502ba35cc01881671ac2061c0d6803b03061cf484d822b19fe3552115c55f0b11029e0b98d79006a05746b980110062059c0538d61035a060c3a387a7030e00ec43a8e1d02c20df46aa86210475061e41e822a82e700c40eb803502ba35cc29b828702e61cf484d81871ade09146aa815d1ae6157c0cd828f0b12349a165c3331ad90a3e008804125410916008804119fd08ee29b819b0abe15ea0c3c03103ae00d40ae8d730a6e0a1c0b987450f1a061c008415d802200c40eb80091ace116c8e28d6f0072150c0ae8d31011235e414381730e8a1e340c3c03706fa02120aec0c90021056e518922e80f718d431785b2802300440538d60802333f4016803103ae06ac0c1873f0eb6056c6b880dd002235dc30a823e802333f40ad8d7101ba00b40d581830e7e1d6c01881d7002235cc3118244802333f40ad8d7101ba00b40d581830e8a1c3c22d856300f605740b080111aaa014c03a837d070226f46b7407b99fa056c6b8802d0356060c3a2878d046600c40b3845b092612246ba822b102a35bc2a4804706d202d403d415b99fa00b40d581830e7e1d6c0ad8d2701a208ea0adccfd0466056c0c38d73051e18b41be840908a90a3e67e823302b6061c6b9837d005a06ac0c1873d213635dc8fe8d550ad2097c14786091ae9056e67e802d0356060c3a2870f046600c40b381811a4e056c68a822b01ae01d40298d55239a35dc309828e82b733f40d5802d03061d1438781811a4e0b2c0ad828f851e33f20adc60116be056a165c03103ae0b2a0c3c03102ce039c0c3822a85970f0c1ee86651add0a3e01681ab03061cfc3ad803103ae08f211dc03103ae08ea12fc5450c6616420c3c45b06fa0e0c6b783db25b5060e01881d70012359c82485410a6e35e40448d7282d7158c0ae40e788b6097a064c45b08c23092018c031014f002419f8d668113117c22d85470d5219d2018cd6107fa07bc68a813d1ad207b41fe4009801235540738d69019235840f681a9011200c439f875b014e08ea0aec45f08ba151442840a79ac2029c1278d2682b7184c6bb40a7819a034406a8d1519fa35c4039c03b00b63562018c0c91ac206a40738d6903da01cc0b5816d006214f46ba4089819235840738d6903da059c044822907f90226044803188b600e40188d6f078a3452044c0091aaa056c67e805b019235840d4807301ce35a40f68d730a6e05b43a387a70e161d14850816108ba116c2308183008205741cc91b3078a00946b883c31a2a022406d80a68307056c67e80c91ac2039c6b481ed1ae6059c6b78183044e0ff20c1c0091aaa016c01d81371a62060c1be807e830703246b081a900e6039c6b481ed0a6e05b43a2878d001235540b0845f08ba4c6401b8d771af215b48a6415b9ae603246b081a901ce35a40f6816708b62a5c0c3822707060f146b740c981ce35a403980091aaa058422f845d051e35dc2b691fb19fa03242d0852d0a8a)) (q (ReplayFast.packedGroup 6 0x11947f84b1580da01bc4d1410b8632042a388c5610bc9132626884c88a03265c8b64443805e110a172c68905c9125e1328710854b125c15244a1879e1402107c20f09412c4e10b9194902b00bc40a4797802a1e5a588c04717c929062f785eb0be6008c29645f5806a2e3a085c6bf021512a625485f489931324520471183461c42235c55508d5298629b8b90948f1534530460f87f621f2094c129077612b2279c4f3148d0d261a38349147911de23b860e93c7278c1fe47e18fc201f2583c42f25d92c0e86685d495f718cc31c848095eb1a1c34189ac93c340dc7b2819b1f31191624f864513c12bb635990770d6d05f60be81d08187015c0614adf841e0a8256ac6150dc508a61148a2104592656114899482ff17140bf460d8aba183217ec34905f9121e59d8486958746ec1104abb9a0a44d255bd0071f1a0a4c80b4ab59f36185c7ce4ab1832a3d9254ec5bb07f92a662e685870c85278e4f185bb19b92a5e8e19248822b0b1408a4a43a4d2114a35cc4d709b20be21d7c3af0d7127562e389d4947b105c0114a39947228f47b381ff1ca528f60fd81fd1d3128e67518f7503f240fa51ac09f05dd21868c1886125164992285cb510a1528ce01f8668944301142d84a0b83720ba2501c19b1f1928060f58e0a93033bd47f682731fb516262c48fc11302078c7ae49af935e28040f681ef1d3d28068dc8ffa935f3db47a581f31cb1266676f82851e9507160e289af03c226624d7c9af1ec9216650089ff03e22162500c26304ce467a4ffce491e7a07dc7a848bda332465a457c8af117927e6029855f16cd272e0f081ed05023bb24decde71f9a47f47bf49b59b4a3a748fe8e5e935f07140ed8f4493333f1c0ec8ff2932f0d1c1a4840f004526561fe898f946a263c4ca81db03ea3cda4cacf4903d23c9a4c7ca3516ae07ec92e487390e60ff2273c6a90b250d86273836092df003494548a78c7e158c3214877a50e2912439c873114e25bc0ee887692df229c7e581f31ce1229e0fa81f703be399a451c8a31dbd1eae45387aa92d300fc8d548699fb63d340f8900a8f571eac79f45c590d21712468c03f2452290c35848c583ee3e92460c267116922f67788eed03ee38d245acfb11cea07dc7ec48b383be3a9a457c8af03ba07ac77c48af9c6e077c71f417782ee144c949486fa35621aa1c5c7f5071642da435c86f10d5201e4038a98892342a434486b10d6e41e424889e4856b1a2486882b48557168431382aa8b8b171445781fd156122be72381e51cc1229e92688a6915b39640ee8f3a914f3cac0ef8f5c91471d540ef8ee6901307c421a929b1011227e0f88e8504c63a3a449cd5303ee3502448c5650b25223e36c84dc887710ec4478ef504de3f6a447c27b04c63bca21dcf3f08763b7a444c27b1a2521462788f3e902707dc7ae47f58a22144c87981d28fc715548b047c7a1a2279207dc25901f6148400e81d28f7b079477c47aba4963e9a3aacef11dda07c476e475387fa08dc497472f8dfa038a38ec51b0e5d1b5e17a8d0905f51b1602492930a2605ea101d0171ec21b1413e827b205a080c78546c5a02e3d84131900e821b043485e46c18de22ad235ac6f715691a763a082d28cab2abc311caad0dfa2aca30ccc01133d13f627e8afd0de22bfa1e2c3c510022bd21e2c801078a2bda0aec15d1541185626b86e1082d183e1b384788b8b21a47a48faf03c639fa1f2c53b0a020f942e245b383a205440e7812909b916264c081eb03fa3caa2bcc5790b123f8c1318f4a8b1309f41338f3c8afb39dc1338e808af33fb479f82711fb5156e25c868521d5150624a90671a15140629d8033069d030e04c80c2894f13ec27c85fa8947116435744938df62dfa1b5c16306d61952244c4b7093d0ea625c83a885d3077c06882e9163a08fa230ca0b094e128c2548a10878b1be457943098dfa0c22185d1a106162932158c9b7153e0afc5b8410f878a2f6a086c6c30d8e1a44086867f0ada063c00b810f0561117670d86cf1c2d0f1637e84f6875f1b0c36287e322290d9637d898e86170c645b843098df6303a17fc6fb22f509ae5a9826a841308246ed42e1896e0b8217ec347004612942f9841685c30b8433686ae82f30aec0bc42e585a209e45184295849a0aec0848319225a1cd419f833b0e5a1dac7ef900f05320a540cf847f0ee90b862a4854715310b5e33f8c3c85971eac548429b98221bfc60a428f80aa2e2213cc5470d6d08261048f9a84d7429c2aa85ec848b089c115cb5107f908861148a3507f9087e6f981a71fe908260d98f1e830711845764179849a401a0bac53d12d2170a0aecab5063e288a073c6090b360f3c2e140c98d9e1702055c1a10455028615b869f0e39022610483fc80f7063c00a85fc80f31e042f1401189a64b62004c0091a7600442da80091a76004401f807b1ac2134422f845b08c2131c6b9815d1ade028468a88111af201e40648d310cd211946ba83f3079e2b7c5f681a104e635546b2829d04b501e603c80091a7600444088d791ae6359c34e807b1ac206dc24484950d6a028468a815d1ade134426385511aea0fcc1e78ae280f3002469d8011005300fc0bd4011801234ec00880791ace33f403d8d610052152c04485b11af205d485490a72582009c68a81d7044235bc69880d71aea0f3c0bc80a78f1e) (ReplayFast.packedGroup 6 0x25417b405387fa36141108481012a014c6a582f680a70ff46c28221090202540f88d9505ed01465a0802d805a01441fe863d044212040298f411ff23fdc29e8ff5251a010c0238ef71fe20e0c30187bb06a227ea029c3fd0442120455380531ece05c475881bd0e863d8a0b8cf691ece14c494680471ec60e0c8fa87b9213647f40b8405387fa120411081f1207e014c76b81bd0e8640ca0dec38316c9014e29b81f1251a010c0238f1320660e0c8fa85f500a605c640581be80a300b40eb80510c7a01d63b78aae80a312047a08ff71ff23fd440f853d14560b7c36787471ff61e9c301837d070620747f8404f890201dc110402d8442120404a804f00a205c41fe8d85005a35f4273402d8902013c028817107fa014c3b78aa723fa1d3c38781bd20723da406e802d00ea0df41c08bdf206506f68fe909b0eb20ff40f88f6501ba090a0b8c0530c7e120411081bd03ae05c47f98f411fee3fe4303802d05be166c29e8a2b0ac21cf43a287470d9e1e8c3c6870f0e163fec40a88bf1fe22f7c3d2837d1dee01d45ee843708424b2c2f086a90dda339a0b8c0530ede05c4822903b1ed6037401682df0e8a1e34387881500ea40d41be8bde82e347f43a5909b0e7e1d6411f80dd1eca0b7c81c40518902013c11081711fe63d047fb8ff91f0e01440eb880b1d861d0c2218ff097830f1c7f84051805a3fcc16f87450f1a1c3c40a8ff117be0df41278ec300a2034c03a41718902013c110817107fa06fc40582db06991d0e023928c82e31dbc240804f0c7e05c416d88f2869b1dbc31f88f285b703740688ed282e31204027822103ae1dbc03b8f1f1f3a3e64016853d01ba43b203bc0950381013e027807702e235f46bf8743044101de0278b1100ee1dbc16d834c954f41140f88f6a85b71dbc588807704420254946800b05b61e661fb80c080f31b7403c4609827e04b426e43d582c60ec436c434d87aa3b5c1a6904487ab0ff40f88f6b1d620d368fe80d107a90b6e1fe822105b641145e0859903a10b6e0f88f6b059f166c5e0417180a62c440eb80771e823fe401687990e7a426c8f6407783ae05c430e807682e341147b491fd005a1f5c3cc407783ae01dc7b590c923f901de0eb802d053e1e62027c04f00ee0ff40b88ff71ff218141678ae082e31dbc03b83fd037e013c57081711ed20b3e2de8afc837f0d3478f4077809e075c30481bf03ae2c442b482cf1e823fdc7fc80770c0a28ac36782db1ff50b3e3b781d711e603441678eb08c13093c6188f870c3a3e720dfcf871f3a3e7c30481be80ef2c441678ec300a22c447f8807706fa115a167c76f184a30bc16748c3826e3ab207bc11301ed1dbe30e86132089013e02783fd0ede3da455385bd15651dbe02783fd1b0a1804110834d0ede05c61fe82211016110458888c302e12ef61fb844e91870254349922f246248d414e90ba8edf35f43a1c09509cf04fc17b4171805a0ff406881f1203e40cc2a182430eba42140b8827b026e3c4a220cec303e23b5a1a6cf8703e23e72027c6011622075c61881bf009e23ac1a68f4101a23ac21a6c02d0f321d1c385834d01a23fc47fb8ff90a86484a1a6ced11d863b6476b8543118506fe7c38f1f1f3a3ad416f81bf17790b3e7688ec303030a7c0b7404f809e3d0475880d111cd013e0eb8601044200b402782cf0a5e151c8e981810e8e1c2c60880c8859f48bc1538569031e019403380950882075c30082cf23c203448f18d7d1676127c3568592859f34ac69481811676139a027cb11184a150c0b787470e16013c2a38181185e03267fb8ff91ff6166c06441819dae30b43678eda809f15a40c7804f162230940b7873f0eb60194033922f186a05bc3a1876f051601dc1be834d0b261a240c08c15123235fc6be848883031a5406891e300da3f946be82cf093e04dc353829680ef05bc3a2870f005a060460c8076986b08f47614c3183ae093c7c38f1f1f3a0a7c16f4c2f81a23052616ced914563b5a612c02d20663fc4768853d182130667f28113026e3bda60ac543005a43b2608c0d121d90806100824898070e741f74c018b5a23f610288fc8e2715a490740a987460212046c08d0e2602a25f6c3a317d92fee0ca81f10a7a22fc3e087c5213642148f680010a552fe61cb90b297db18b45b141858a6e157c11d87b90f76426c39f8185000241225b2c02f0a6a06045b291f497cb1d1c3d386028ccb0f1c3324be1a312115a5e0d1fd263a1c425dec0d1047d180e30191f2976b1a948364ba18aa2085c9134b9184024912575c03315d60d3a053c03303ee0f3c05384a0971f00fc70e4b638ac6435a3ecc3810fb12ba629883cf15d12d5e2a48bdf1c46052a05bc1d7016d2a760358a9c96ab2eb45d0834d177d2b562f98ad4895716bc2554913922601c44734a9d80da2b5a1cdc39b09b92a5e3428819152d228e539834d14fd16de2db8ce9153a32ba389c713215916de5ab8b630b6e2d523dec51321611b362d786cc8eab228c3aa81d90f790ee61dc81d096db3a247aa81e31f712d9e7448b5f9eaa07f480f4b578b7216f465649fd88de4332409c1ef102527ee4fe8a190b7a27ea4fec5b90b7627f25a4c2631ced2ce67b58e9d03c63f32597c30f14592cae6f98ff307023fc258ec0bb25d12c6e6f980cb1d85178e2cf80530ac2061498e85e29633))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e1c0d98ff5035e3f949188fef0dba3fdc3028481005a05a40eb8d7f0ad20a9412792311afa3fdc946805100ae002c0378d57054e4a6459d8bea805b00141108f41000206647c381b31fea06bc7f284811fee3fe43029231049e3fbc36e802d00af3b0c7fc863f1fe6034c1fd897d024a258a016c1371dee3fe49188fef0dba15a47fb860516223fc401680530d5223bc7fd86cf19ed014e2ca822506fa25ac7fd402d9fee3fe4302853d1afa35fc0968137027e3bdc01680c91ff61f1484281c2805b15a4152824f02c6151c3548593073e0e3c59d90c1054e008c04f864e800b000401681d71b0a00140298057037e06546a583e080af150c0024053890201a40eb873d04410016029802d154e08840008003009e1c3c0d581b51eaa48c47a186dd1b0a075c11a876f0902352c277812d000a25f431f83d309de02540968609000a1b64472809712ed014e0168aa704420004001804f0e1e06ac0da8f5524623d0c36e85691ed208d4240805183ae4a340058193253225842de8982805b12041fe80b50ede0004240802d00a63da402b8f1f235e3d9c78d8f6325863ac4054863f00a23d9202bc5430059014e3b78001090206b40ca92c30a863ad47cd8f9d1e363e5c054863f1f32014606a83c712b500b6000802d1ed606ac70c402d8002000c0278569049e34343b78481005a18fc0288d4b1ed23d946e68eb1036a110c7aa8f63054a15245ef8bb50b1d014612781ab035236d47098e0301aa0fec9188e0f0dba14241a68240809f013c6e681b91ecd013e0d681ab1c2900b600080031a1a1dbc240802d00a2013c6a58f691b9a3ac42cd81b9036a03447b38f55162215a415288b724623d8c7b0853b0dba09043ac875b0f461ed428485c107ee1b3c2438f6d0d4a0892027c001000612040d681ab0352013c70a4051805a0004001876f090208840b1863d162201447b48dcd1ec63ac42cd81b50a7603447aa92311ec21b7412087590eb61e8c3da85090b820fdc36780231eda151c35483af0bcd0146240863d0002000c0d581a9009f380c9188e0f0dba48bc94c829d1bfa139c1378b80805b00040278003904606ac0ca8dda800300b40008df30006075c2208035890200ec9468220800700040168df309020ff4001863f1fe602d47fb8ff90c0a3d0424080351fea3c6c7f883c715c100d67fb8ff90c0a14f42ae80531fe200d43dd843f0c063fec1be881c806b3fdc7fc86050a7a1cfc3da852b019200d43d28ef68007120401680011be600ec7fb8ff90c0a166c7a0805100063b0c02b863d1fea01cc02d8f8710fa06141fb837d08a101ce29e8a9300fe3fc41be8be502dd015e58880731fe2181c7c340518a7a0f0c1ee85c308ea3fc2001c02d000237cc02b848100763fdc7fc8f410a7a2a4c7f8816f0e8e1e9c70e837d0746180c7fa40018442000400180751a96014203ac003044200040f88d9500a336140eb8346800b417494a400389020d44000c02d0442120400081d70e790006028863f0ede00b4240822100023da46e6803b1ed6166c7b2809513363ac406a83fb0c1e258c78f905f24d90006028863f0ede000c03a8001207608ec76c400180a2000c03a84810ede150c00090391f3a3b5c2b080d50dbd00062cd800503023c6c2fa829f0a56000401a80bd047e1d743ac874d0f4647b42f283fb1d6906062cd81811f2e183c76840058a7a3e647698055053e05bc295902f006a3c6c0024543909e120211dc0d511e502f606a88c2800b40dc7cc8f0f17121e9434c903c800701443b7802d1c26385c70c80051b6a03541fd823f0eba1d64842871b0a56000400180bc800b00b43b780511c26385c70c8005009e376a0b6c91d086e2f1a029c37f0cc9001629e859b02ae15845fd829f078e14ac0b68e110002001401a91ed1b7a1d2c3d287b50f42386c32c85c080a312040288221012a014c0eb8d850476352c16f423b9b0a075c2408221012a07c46ca82de80ef150c01c834f147608ea029c48106a201463b7802d090201448228f6b154e386401d80531db201dc31e90410e863e7c055874b0e7e17823a1c05b152640d40b7873f0eb61d8203bcb11030240d2029c481005a014470c822100762a9c7b5876f00a63e7c70e837d07460e64820903500ee08ea028c02d04421204028873d87fa4a3401d870f9b9a07c470b40518ede00b424081d7016201446e6870f1d6233fc4a78f1e8e1f01440168dcd00eb01d4110434d8f021d7a028c1d70ede00b42408051069a1c2e31e8aae8bc314ac01a84e70bc20e6422b45f58aba15847cd44e7826e36f21a6cb11069a139c2fa8ed72066181e8f887d702dd17d6588829f0a56178609b88ba89cf06047cb434d962201cc0c08e1080eb120404a899a80a3014403a4077a11a05ba029c077090101463b7802d0c7a12045888221012a01444cd8e1080a3075c0c0402d805a01441a683c31e823fdc7fc8ff30c0e166c02981d7088335f46bf83e184420d1e1a3848086a302d41fe434d80a20d447b280dd06990d46240802d016a0ff40f88d95044236141a3c09505bf13bc17b4171888244ac6a74051890200b41f0805107863d047fb8ff90b3618140b8805283a70d1c51e41bd8a22151c0e98ffb20ba1b3c4c1417183ae35f46bf817080a714f48e782de80a300b424083e100a2014a0b8c2210902) (ReplayFast.packedGroup 6 0x3f941a0844f010a37cc5108e7b03860f3c1c78f87034620fc4758ae513b203e2018c0010c7a0fdc000863d0c7e004c7fb803100de152c9608ef7072e1c147f88a211cf60f3c5d584650ce63fea037c54b25823fe48598ff1144239ec1e983cf010a0cd40db8df31fde1b7458a8c8e8063004c7f280010c7e18f47fb803106fa11241cb83a31fe237cc017806f1cf60f3c25080c50f1e3b0c38c80cb01160292037c07f0c7900c631e854b1fee3fe43028593010a14742b48df300623e1c0db81a300dd00c631e854b02be0ebc36d863f1ff2164c873844f0ace15a414f8ad51f0e3ea45c78df30346178a009c013000213bc2178031214e030459683f7029601249608b5308162d3489784b90d5e126c2814031885e00c43b783dc81830114031c0b52115017e04c80c100be018a018c42f00260004221843f07ee1ac4277876f06be2d4c042814b09b200c459644438ede06a221fc76f016a05bc21f81a883a712940e9444199ba334c3788cde819325f4064897a87670ecc89a443f8fc61ac2217c0130c7a0fdc000441f923e248437d891a87ef16c485390a900921e2a1d9c4ef09ae4c3a0b7c54b016a4582028c6f51529004e000805100260ecc0b743e1a42a2f421d9c03f0c7a070c3b783b310220f748538085254201f425c801700ba2e141d38a43066a1ae41eb43dd82e219fc16943d3a1ee0cd437343b3807e06a411fd28b0d6106fe5a6807c82df004c31e805100021dbc0b7835f05a2429c44a83ab037e08fc1e6921708290d7e03486b115fa2bcc5a986f121ee44d457f416f82e205bc33f8193242e06141a8c80115e50d3e89a86850d860d3a11fc1bf07ee08fa1a7c6b70d6212dc9a742e9891a123c167c57316dd0af63d286ae837f42cc20f8451206e40bc74b903901ca0e0c0df4013800216d400940e781ce044c12040e79e2638f41e78f0c80f312dc27688608027000485380010a96039c960801306fa01443b782e900f20cd415e86a90d5a0b442c5847911a613dc495897b0eda246215ec0010a9601443b7815f057a163c4798569014d0af631f8449036e008c1d740798ede064c06b824f1d3a3a6c72f859b23fa158419a875100f23a4a073c001214e004c1be80510ede0004174834f059e06d4479858b0179004e000854b00a21dbc0af90b306be4b0415e86a90d5a0b4423c85b1001600340098d5701ce0d0c05383b311e5039e0c9879901cd0af6000854b216601440e1815f0b2a164c873863f0a3a159c2b482bd089e0a7c1a880a71b4a385c70883cf12b2257437a8960814f067c72f8f9d1f2e029c1e7807111990af6859876f177a039a112c3cf0066119415e40e7844a369470b8e19037a38446ed859b0a761c443e680e686bf0004859854b00a21dbc1af834f07ba18fc1e9844e87bb1644479856905490f4e000805103860d041a7815f0afe0e3c15287f1076727648f0438f849e48bc0c7832300ce0f5c20b435fa166152c2c98569069e0d4e05e82a5854a380c0ce8dda854b06d4152435191ea23e437a88f0869f064c1a6d2630b610d1e7d08f9708ca3baa1a1ce1108ba4c02174cda51c2e38640de8e110942166c1e7853b0f110b3e744901f014e4062152cf8d22b6067c475429f875e1b8c56a8425095509066d28e17079e384211fd0b308ae08fc4ad895112e210bc74b9039079e40ba11fc2250477369406d80e4844b035c74e8e9b059e397a0c9c1931b4a03346da41c3845a21ca0dfc0d7014d06f63d78da4836f24144b9897e8327034406b8e3080a3064c02880010c7a1dbc02281a900724a2c1688085214e055428a41a9979e0ecc5e3419380a216d4000405782560212028c0570002014403f8185830238540d08dda830306e40cf8f9a80bf017c0604175866a23ba0b8d2410f0e47ac67b416f92f625c437d897880df03e40378b0082af36f422e8e1b1c221194577411780da2b6a07cc0e9153a01b4078c6f115b903a64ce86f1134502f646c88f1058623d2003cde71c32376c11e875d0eb21d34849800680df01bc0368ca70dea3272037c9910586284a02bc057000201143b7806f251601fc31e809f017a2472064c6f112e102f63b780d108ba2f4204fcdb503723b5203fca21000101d676b8ed11d5a3b6c76486cf0a7d01ce76780d11c1d01be022809100c201bc0968137018213e4030817b0e56143c98a82a5053a03c2037c5b100d301a470a81b5203901a60dc81b71c05015e00080518ede28843854039a5a21ac201ac091038100b651188e7155a2aa41af8aaa800b3f2470a903f05d23b52000c481000200147a0802d006a01447c391af1fea02a47f9863f1fee3fe430280b507fa4b0c761912b02e20fec661811714f500d600280571fe618fc016803503ae120401d8ff71ff218142cd8f410a7a055c6be8d7f000201447c391af0ac23fd478d88b9173e3fc42b2834300720f1c0ba85c30f821f14286909706a60d3c32d837d20ee3fea02bc02d000a00040288f87235e02a47fa40518a8600b600080051e8201440b481d7005a0f0c7fc82211be606647c381b31fea06bc7f292311fde1b742b4824f1fee181429e848100ae0f741e98ff103a63fe47f786dd1afa3fdc6bf8095026e182477b86d905e60f547ee8547037a03a47fd806b01f101460168351090100b60028ff904423d040008df30332)) (q (ReplayFast.packedGroup 6 0xf1c7cb4155800a05540d582590386088415f816f008a0a941a0832709ee24744e08aaf178e206c5d742bf808a1a1440c89a6854b0b4494590a71e8e145212cc001000a05540d585ad0d0a1d0456191e703aa0f5c006928b11b616c4853817b0d5e2254287848d145d06ae00281ab000109560eb81ce835706ac11ec037006206a20d5c1a90c3a18940188f69207202a470b81ab078906f606a8eb5032a3ac20aac00500020554080c101038505560028155000105be30e8625207105560aa88390449055611081018a72158c01883e0806f152c85140318c3a188481f4005800200c400284ef02021a1401b84810386429c1f984d70e720f5a080c4ef02aa12040e190f10b5a17fc287817d25821e5c08081d482ab13bc05a80b307fa191c4c790b72112143c288905b0bfd01e6491807392421bc448d4005806200040028481038616b403985ef0e8217f40e791e7002a00340c780a70106064c03c91b6814f4a2c2ad40798be618b42c580a7216601e4152891911d223b420d88ea814f17cc011815f0b0a0ebc2f78d050d5205bc586801d0392225a039c001000a070c2d684810062029c3218073013f11242ff804d89720554026809e80e7190c0e18601089e461c2f881bd05a24874042819300e647820dec085037a064c25a91e081cf039c8ad40a7800a1204018858b0b6a01e42c280010ac6070c1a681bd06c6064c8f082a50d52029c1a141bd8b5a487445582d1145a075204fc4b910f600fc0aa40738302027c0de8ddb218e3852002c031000200142f58741158601cc51091b680e74b442ad400580620004039804504b200040188073008a001422484b902aa06162ff8045047900163168be100e642cc30080790252011409b808502f6155435882d1243a061400291e0813704dc09f84590bda192c304407380e6190c2c28779114e08842d6809502c646ec8b291e9024e02c43bf852d0762117c12a922f027e021404d80130006478212ac3230f9609544f2429f9a9a364c6ae8a611a5501ce110829f089212e43e4862d0b5a17fc84f850f0a361fac867867709da04dc19a85ed0732013c8f0815d00e50a7e31682210b5a113c5f084f9080a46ec05282d1010a013c8f0815d066a01ca052c127068204fc05242598b62190a11ec51102f5055694590ce8253082c32340a585e20bbc44584950d6d00c6000803109de23ec27d85f30bd617bc01180370902070c0af80750896024c0a881d1233a0fcc2ab8128812717cc0118093066a057c1d7879307ae028619482d2812717ac27d84ef068249bc37083d703aa200c1f98793001a116c1b4407582be13bc32183ef07e2152c26b84d90776052c19c816e806f02d41fe86470182263a018c00111f600c401b81c300ea152c2ab8555236e0554049833505a60ca434885fd0dca2d1c87b40938be649bc93980c50bfa1c5c46d819306a501d62f980230bd6057c82990bf0bfa00340bd40378062011484588fb000200c48c782250a2614bc2a585570aaa024c05681d70c8601142f9802309f6057c3008137066a46dc16980c50e0a0df434887cb0dca134c01b83910742127a01bc075053a00da03ac075014a19747e790471c36282c8214093800217ac2f984fb0c020d049379273027e04dc370921d04b2031404980a100e90896022817a83a704fc049416f8be6008c2f785eb20a60dac1d74157802a0742068c5f3004617bc27d8a411a0a0ebc22f8a351005024e04986088143356c6c88d8701422c3a002c00502ae034476b8eb91db614c40ef859d0d9e2dd201bc18502ae08f43ae874d212e05bc0ac9031208600dc788416f9f363e8477585331f2d03e606e80d71d2d029606884e71c2237f422e853f1c3501fe2b1854b0b2501be8f385ad07ae1042018c001044212042d6809511f613ec2f9864722d60f0485f86c7024e1254452401385b6384c06a8db4800301bc0188013000201fc7fc80a511de05bc19a834e814b3fdc30284fd014a0cd407c86dd1fdd029627e8fe5014a0fdc7fa416f82de0eca03fc06f0062004c0008ff71ff218140b8867f09ee0d4403f81d31fea41c47fd8b53251602cc1e941d38a9605bc0bad2c107a501fe7f282c1057e285a037c001002600c4037807e81f3286c67b897d0d9e01ac7fd88111be501be7fb8ff90c0a01bc07c82d109ee05d430284fd066a3fbc06486dd196a286c40d8cea81f33fd47f280a5069e13f2052c1bb034a37cc7c3803f19fd01be7fc86050a9601bc35486ad25823fec3e990a71dee1b3c58c8cdc80df3fe43028fe500de44d426b81d3014901be7fc86051afa35fc27e80c901f21b3c7fd86a70d4208946568a0f00de0afc0358e7b09ee37cc02287e0844b3fe430286f114360b1499c40f9996633a450c806f086e1c9403591a6814b135c0af854b0256341485985671fe2029422b840e814b11347f98429078e32b203fc0310026000403f8ff51fee3fe4302817120e249ec7fd80a516a64a2c02283d2814b3f941a0869f12f20c5c6588ce718f210dc50b8a8b09c61cc487a407f8062004c7fb8ff90c0a000403f8e7b00de32c465686fb196501be1e783cb1fe22fe47f94031800218f41fb863d0062000431f80131fee3fe42cd860517f23fc4037854b0d524b045108ffb1dee39ec367822480df18f42c5863f17f23fc42bf8ff702be) (ReplayFast.packedGroup 6 0x113a152c3fd104e0ff40d68a39054a0cdc15f42a5962e1b740cd8bd9179a0a947b442f1830a0cdc11042db905619da160ced71c6207f475842bf9ec240ac14fc1fd1d2508ee0c5818d002a48ea110d05d090a1b9a0d6c1ad1f39014e0298f9c84073d9c0f28fc883a740fc7b48a611f3902660e9819b034e373201cc0990002088411d803901170cdc4774039a46e43a401c4063a5fe292201cc04d00c60ff4117823b0c020afc19b803906fa0a7c19f84b910a6217435889370f3a1fac02385530d1a125488483b10116074c04f81a5034e380a045d1ef04062a7a01cc33f0d62207409b8dbb011640fc7b48e171f3a00e481942bfa46e062c0c782d10a1e146c3f58b350d61022e0458b55054a4c0c5d842a58b7a1bc45d940e981d2268211dc04d246e018c47d823b21d20a92158c6730ab10a9691b867f0316214c42e927b0cfe0cdc19f81370dd2462c247849b075a154c14b865116e20ac455b423b809a18ec2278337024908be76b82259d62079475c4221848e0002102c44f0102017430a41d39ece38540cc8f9a8357116c244416f879a06343478ad4817f004427d92990dd2123c95c409f9f363c7c0d88f8c81330004026863b012a081494f800f0076011c0a892350132049c91b92bb017e123424d809f0d6e0ccc59340bf882e0fe4227409f891a126c35b86af05a2413204cc001040a48d493d88fa809b01340c28639048e0ff40a880990826027c76b904520723a6c7b480cf07f623b40b48926813f091c0a886390132104c1fe860102de027c917867f11f616142c581aa813f05bc05f809e835b397c0fe8f1e835709441b380a5013d02660a8809917d1061611788d682df3d940fe8e968253397c0678eb4817f02941e58f1b1d3a39346d28e311cbe166c09440a5a5ba0f2c1e38e94809b18e4300804d208a40e47b480a51f96167c123923724123e7405f8ed707f6220c8748e16817f091c03140a5809a3da431c9039208a180404a8205253e48dc01d8e1704a223f47ce8599017e06643078ed6809b18e402680a5048e0ff4037816f066e1b9a0b7c3fd01a22f7c04583c7173a2eb421e8914814b013431c8601012a081494f92370076011c12888fd246a05442cc927b017e0294068c58b11f5029e7cc8ddb01a63ad2052c413014e03440528f63206a384476881298332183a068cd8f1b1a1822053cf991bb63e5c0d58381190e32343788c8e809b18e4026858b0b0e160405389971a0a23ea053c24710a5013631c804d09b6132c5ab84d7048e0ff4031841300de022c052c3c7013f2ea448a842b1759022e7b181e51f8901be7e381e51ec9018e91b92ba80a73c7c0f28f7e809b16bc47e40398706298201bc9e3175500160458aea80030004002803700a63fdc01c80630d0a1d040378ff50c2e027c73d81c323ce17f4761800d134a12e4026409f8d0a011484589a5016a12e415f80851fe624746f9843900d61862037c0630002001401b8053035a0b02031c0370072000400280531fee018c7fa861707c1018e00085630a720b0201cc001000a00dc0298ff700de3fd401c8741014a39ec0e191e70bfa3b0c00680a7009900e601b806f0c8600147fa800100a63fdc01c8e7b038616b484f8ec3013e013685380851fe203046f94039808a018c3218039009a11240c240399fee3fd429886430c022f8401c869505a248740428f87054a024a060c08b01962ba2052c045014e03048db40939d860a3c7c3406f8002001401b80531442162c8538ff10c5a3fcc73d83ef0b6a0d346f98ec301a61f62029c16f0e82014c1108ff70a72158c2b68ff51f0e185c8d784fc80a712041108647016a02c40b78127012a3fdc6bf874100a63fd432184c9014a0b4490e8f87235e057419a8fee80a71d04316858b00a63fcc5d88bad0de2323c21e896080a71614316858b1fe60d9c5e04037800a000403780531fee024c01b8ff520e23fec9358f2312de17f496881c2812720e40b8861721463fd203fc1991be5014e7a0848104423fdc0b7864703ae01fc79190bf065248742b5868b078a3e1c825819903363bdc6f98ff500a622847f8407f8a7205c42b186171fe901d658d8e7a80df000400281d31fee01bc7fa807503864b447fd86990d9e2f5203ac001000a01bc47d85eb1fee3fd4298864303a635f46bf8129213e39ec761808b00ea01fc225809280ff00147fb8ff50a6208ec00091b706fa2b347f88557226613b406840759cf6022c0658df3010a0e641be8ff111b60f3c0e881d715d501be000800503a6152c316806f00ea08940e140758be603147618ff31fee04a473d80750796033c48a406f800a000431681d300fe152c2b181b700de0b0651081c280df3fcc2d6812902fa17fc73d836f01b2033c0378df325f23b0a0e9cd7d1afe0884240816f0b5a191c05a88fb0be61b1c0e942a5834e37ca12cc0d31d85024e27785eb0252024c0e786c70b6508f66438c8b0df6323211dc15f02c608820d6c7410b5a075400685b082df08842d68ac282ab19ac384410181f208ea018c031032a06847b340319e3e06b47cd4005800200140aa816f038616b4240803102021d040e781d507ae1e5c3c992c082df02d4059864721160882018c23d0902070c0d4803102de158c2a5906b088a163211ec0b50c8e08f4110423f807e16d411f41ab9f32))) (q (q (ReplayFast.packedGroup 6 0x136000804d016a00e412440ad838202b216ed339180d0ac66cb86051b350a9e6818d010c1102b681f86052081013602680ac8167407c30b901c815b00e405980ad0ada000416e845309f2115c1b78249243a063c0588065054e206434482e508c628c2153c56d031e019400d921d007247ec0b082b10ada063c0328017243a1c7441c879f0b1e0d3414e82a706e619d429182bf820625520e0c60b0c2e4112056c2bf00020b7401c845309f202cc0b08249015a02c40e08a43069213440c4881925721f2c3448644857f00e405982bf0ada47ec16e845309f2115c1b78161243a063c00d806505e2206416886890fb6439427e8d4b1a0206bc6c342f180ca006c0b0803902e20ac634883b513e60dcc1ca839f05610b76059803905ba0b560298055049e0b540f242dd807202cc15f91fb05ba476490e82d503ca0b441a684fc85bb00e405982bf02e20b562b691d9243a063c193869100ce1b9426b85a923690b066dd8676857f0afc000808b8072022c1f042bf8166213c149c039000205c41a8867f017e48bc199834c816700e4059816d0526115c1d182bf013e188a15fc33f00010a4e000833f0c46074c30d8f691f3a065c80f416d8166000401c8aaf02da115c1d180d082db000401c816d067e074a0b6c16d175d074e502901a816706b40e980b30c450a3e19b88ef04771ad4556422f9bce376c70782dd1bf9074e01c8aaf015e026435481d283cb158c2fd85f7107216ac88290b8816702cc00041d397a224744e0806b08b9071e7dc901f03ca3d520d6c0e5031306241ff8bc883131bfc5064159923e1bfc48d40e5807206a2068c33f013d02ce19f80af815e2c847c640af815e06645048f54815f37340cb8e02811f023c3028f691f3a066470b408f9f3e3dac0cc8e1880ab015481c8617206d015630d861f207d014e029903b0c0a40e2029c6110c36411201cc001007213bc0298055011e091c911833f21120bc41f983ef09b218c40a58b530d620daa047c055007213bc0298001030a091c11d83fd02a2205c69083f107e6023c31c844b009623ec16886b0811f13bc0a5879709aa0bda02ac055007213bc02990f10c020004123833f211203141f786390896021405280e480ab00e4277805321e218040008185048e0ff40a880c5035a0fc416086310c72112c02a8a3906c6023c47d896724f60da40e6408f8d2a2e24042809880a700e405a828f0896014c057808f2466422431d91fb075502be0298039051e02d43239235047649ec3e488fa811f014c0b08039051e112c54d80b507fa02bc037837f0c7615b48fd921d23b20eac19c87c9045e0d5c06983b5036d014e01c80b50166422c01c828f089602d40578053247248d431d927b01a1014e01c828f06fa000405a83fd01660f0c300837f02b24a84117808f051e00e400084ef016a0ff41bf80b308962a6c0ac92a10312071c1aa8357045e4184101805306fa180419b81d314c2018c1d786cf0a5219bc7b641c788960fac26b83370dca123c3e74189800200e405980b507fa0a3c1bf815925420f0c1be8601045e23ec047c7c90406014c2af83630d2a15dc3dd87b50f72424c84d8055066e074c530818906863cb415f82930b3a023c3678f4f038e3db416a870682b300e405a83fd00a60dfc101855f06c60a3c1be80af0c020ce404c857b0f72426c0ac437f80720a3c22580b507fa000405784ef0b1618bc1bf8339073a0fac26b83370dce23ea1bfc039051e000431784c10b16161c22580b507fa01bc54d837f11f60cdc1d7437f95e208bc06987f286d719fc47d42bf9ed23cb42ce85be81e32b5c0788ada851f00e405980b5211600e404280b507fa02bc052833884130a3c15f409f813e082480e81971ecd0ce66818d0105be0d7a11ecf6b03ca3f3210ace131b4a033c6da40e59bb6385c70a8e111b6a380c29d869f161d029647f8913119100e600080390c6218bc10a824707fa42248d180a5206e40e474b902f03d63f1c5c891171da6030407240a5848e18c431791a3067e4224052911721120eac11e828f06d508f619c823c86d740c415fc3851c2102960529033014a0afa147c37f0702385210ac0010072091c14781850b5a074400a91f9051e091c1fe81850b5a07448ce862f035a0da410a874112cd085612383fd030a491416080550c5e28e41b186310c02478410a86951711085610a836b01463a5a1b4c8db01310a3e123923723f2091c1fe8631180218bc3008369071e17cc4818965051d0e3e1fe806f23c20dac34a83fd246e4aec147c05304060d8c147822e86d7085421b8af7240e2be21b4c3fd1802080c19f8208825304a41b480cf1daa066c75843699c9a066c74c43638a6214dc7b44203840640fa1afcdcd1c2e07946f34353869e3d3c1328ee4869f098c13d8efe8413082404f406f80de40e21a6c34d1ece37340dd8f54869b0d340d781b11c290d3680e81b31c050d0e7e18f6103ca40aa104c1a503363d5201cc0010072091c8548208842b2b9c57286ed15c5082600080390412091c10a8001067e23ec19cc5dd0d610bc60c6818b0a1e002c85b4215866e085215fc3c91d350856373931b21ed082601c804d800208548d14039800200e4123804c8133026410442a5898612ac89a404d809a061431d815105e20a94405823b11f60b443e48885082e) (ReplayFast.packedGroup 6 0x56e0e9802700720f8404682e5047201ac6f9408d835a1bdc0ad4027800e0004025855102be009c89a84cb0b461b0c17e852d13b20602013c027038201fc00240278002012c0038b370aa2059c31a86330202478403d92c10d521ab48ca8669214e075c0138479123249541178347033e379c70c8e111b9e0f24046418185d209ac867407f80fe06047c341d38002012c10b90a8830f2cdc0c341bf9ff2182c7fa41bd8c261884820418180fe0602003c00700ad06d66bf8d7d0e4d06060c08dda800f000402582150382001c0da8641007e15440af90b70b9e17240de8e1d03ca436c01141bd86920ebc82981bf0dc60e4410241b58aa2057c3199229132e172482986e30d8645cc042400783a608540e086db0c0208ec10f8201037a06d406b8de703ba001a0dac1c10c02085436d80010096074c11d821f037a090432081b507fa0bf40f2421f843e107a120c075083d08ee0e981c10002012c3198101083d08be71e8e9508ca3a7a0dac2430eba1d344da81dd137901ee03d8ddb1f1a06d47c3421583a607040258215011e06dc0c3821f80fe438c6ed80d71f0d0856000804b0382074c31981b70b6a04060808df31cf603647f942019d3a397c73385e31b4906f60de8f8683cb15440af85cf0b92414c0df86e3080e34141b8844e83a7000459b804a83830004589804a82b3056448e41bfa0a60b3a0decfa91ff2178c6f941b3836618443128ff883673fcc309903a835b260c37e815a83530f840d486f70f8506a65e686fd17b1012e02580050cfe49ec0cecaa315422acc5118757153d064e5628a27159e1d5c55e41898a9a270a0b8cf671d32078c7e441579ec23f0c0f18e92809705c41228003007600c4908815700022e7c025818901ce022c6ad81951a950626018800324224b1c17592bf033a159c03288751a5235f46cc8415122d012e0b88245000600c401d8b9f2422055c00081890326067407386132586012c1f0419d85d616541d2856482e3034419f817082e700f40df417182e6055c0578193066e02a4477817103a61b743088bd283273e7c7b58197204106266ad8d4b032e361a0b9c0d102ae00042a292c72592008419b918a82e3405c7ca81971ec1056e4bb89710dde25d20abc1570062000c0ad816d8b1602120adc157048a000c961800102ae091400180310c6623ec01d8b9f00ca265c2a2841f037a0044018800324223e1c7a08ff91d86019c1fd88b911220cd4860885f075d055e000863501a1039e0188003242235f47c38f410116019a032cff315623e62018c0311f0e46bc7fa400380ca000c7c3406980d23fd47f281bb1be5013e0278f411be606cc7fa40b3802602cc6f940ad815a0852072c50f0a22055c0c74075832601d2059c2591fe502b60568e9701963b4a056c0d901a638c202cc0590fbd02ae86480aa811f481490186fb0dda2be2045c6a50d5a2e7c1c9808480ff087c0d0819f1c2901ee03d819f033a380a03dcdf303463f92033c197032a3f92032c00300fe3d0202bc1890351015646d85fc80a700fc34283551349013685a908b0a222c7a025c349226a219c02b4039847613f2010c1c102e1001655686c11565000600281ad00f6013401c8001030a00842b6921d05aa063c25382d10d12019c03280530972012a029c15b02e6127a000c0050072000404584cf004300e4002807b05aa06b402680ad0562093c904922f00ca1a2401083971676131c26883f31485008622a932108ad001601080390002080401081ad009a00e400080530686000402680210072014c19f807b047609240eb808f00aa2ad4059909f009606941be90a7207e3a6476a90310a760f3c002408f80020134010803900a620e419f85fb00f642e40478bed072e111496082e501ce2ec43778bb2811f20e407281e480a700840d6807b009a00e40008053067e012c04784b906662d4c3f4408f80f602b40298039009a06b4010804b07460e5c2c184b906fa000412481d70476152c0af808f0d661a0c43c859905ca05b4035824108ba385c70883e51b4905b649086ef1245023e056805300960e8c1cb824904762d4c6dd82e5066e26a40738b5d055a08bc035878b1229012e0b68456804301340c28163035a01ec01c8001011e0a3c3a0868506660f5c2fe802105c2015419b88db0dca0af426583f3067e1ac4592804a85c31d042fe80210d0a058c19b813b16520b845a3428f811e01340c2807b0072000429c83390475023e0d6807b00020a3c03d8053015a02a4047408b81160a4a072d26302f5022e2b6921d06ae063a03dc08b009a000403d80e505e20a4c3a08333243a1b145a982d1064e1f1a0adc15b0d610436193810c85270cdc05f407b811601340c2829305e21d0438b867f0ada01ea1b5c6b706ab12e40424293800200e4045835506a20a4c1b18369867e0d321b1d1fb0cfe482a149c08b009a06143899209245e0a4c1abc015065217f21aac03902e10cce342833282db13bc853912e811703940b6804d0072000404582f106871a141998b53067e1fa435884b916c50cce87b83370dc905b6026816d000200e419f8333155d0ce62b180d0857b206415e88948117000404580e48667027c05780850746300a178c03907c1094e600927b04a50b963978a130dde28520e0c1c119f233bc3778cec83831bcc37f86f919e1)) (q (ReplayFast.packedGroup 6 0xe0098007000617cc06280070002000c313862b003200c400980150f0617cc314860111ce2ab4554842b1fe63b4c81b81c501563e6200cc001166e00560098007000617cc000862b004e014c12280c30002001c001862b00a6091431380310c52005400c40538006004c00385f3018a00040038003002618ac314801502be203c2a885a120a617bc1da90bf013100660098007000617cc47688f1000218a4313862b003246743a080bc803318040eb85cf083a0062013c001000e000c315862700fe18a401388e6807f0b4493940199fe63b4c81b90c71f31000e00080030032087412440198006001c0008249042e00641e291ad01a1006600080030492085c00385a10032014c19f803f000e00044a68563056641841db85d100261a1419b86e509960fb41a280e11651014e03285d2803300040018249042e004c0038a9700320cfc01fc09f0ca900662b1894d088a0aca001c01309f6001c000805300ce00fc046807b07ce020415b82d1000643a401d8041003205ac0454003811a000c21680b30126020c1d584f7133e2bcc57e8ad90212139450340938b42158c4a685f9081a0ea2040c5a1031202d42ea407b8002001c029803f011a004c122808100f502368d6808300620d42040c74100a901ee0018027085900fe03380530026001c0008551166e01ec01f91ad010602041a8403fa5821d04168817b214e00fc18e8101011901ee0008b3700a601ec01f823f2542024a03dc07b020210b204cc911121e237448687571241024e00a815880cf014c003800100ce20a404180ce80a7014c02b40678b4215442e940538026000400385a10e82019c04983db07c602642fc84550a1e12e443d808100a6236c2fe850a81330f8c2049061010a01fc03a842c81272a5c000408d9232244448788c912420a2448640678002001c2d085450ac617e4204806704bd01de3ab89e880bb023406440299a6a2c12009c00100ee15440148001000e004c02e82ab02cd01de02e8013000e000415580768107020c312861f1fe9020e7f98621206d01de018803880cf41842e9405d8026000402e8b1301a200e202ec0010556001a00ac015019a019a009c001000e18ac009807700ba17343148627101a02048f0899b004d0206018802900fd01de00080070c4e18ac59b80a880bb000400985cd000e189c315805d044605ec01f807f00ea478202ec0070002189c31580a88047211c42586f11081004e000801312d2001c000862b07fa008c5a881810025008e00080070b4218ac3138629002600c401183e7011e010604290e9097201741d340238bb615342a785130076023c35883f505a20a3404180171e8e096c15f40138002465400080070c56189c03f862901ba001c00086270c5601fc1fe862900460f9c1d5804100020f9c1e180070c4e18ac03f86290c02478400980a71e823fd459580771fe1008e00380010c4e18ac03f808f07fa18a42d085db0a9e0fd40118041a48a3eb40e2820901e1008e00380010c4e18ac03f808f0b42176c0c482d10a5e1a541fe86290c02478404c801301263eb200ac0d51c61001e0008007004649ec2cb8041000e008c00085a724f6073c040820d002a0044067c031155d005602083490102001c00085a7004649ec0e7820d02c6015c89a812b03aa195400a800d0106000a040c0070002169c011804124f6073c10685cd01020a9406789970c6600c442188490df62112040c001000e169c011927b02c601040e785cd06920754006801520a61b8c361820d043619fc0408031033902061a489d922e6020400180750179033e2d3816320a610942cb40679d86033c7f940418046000400385a7040e49ec0e740238002001c01185070082019c01880230071035673d80d51d2d019e0038001040e008c2d380210baa019619f8188804700040038dd700ce000403285cf07fa010432083e302b648b4223802307be0f4422580310b96001c2d38163011e4784685808500ea073c09384ad0ae6123402f4067800e000403285cf0302019a032c04100ca02a601880048133169c2ed854d0a2604dc09f812312aa0a32032c001000e169c10385db23a218dc020806507ea0214033c0070002474431b80410b4e02648f088fd01590196047809913c203e409481b68083001c0208dd70001012e3778c0c80830004003804b02da061c3c1819f007205d40548039004206cc03280c901b6019c07388b90d5200f402084ff24aa11020cfc001000e05b42a292a8830f05b400085450432001a066c0db019a3b4a0b6c04b0002061c00382110c6618d40b6819e80cf3e1c0338f40833f023c0db817500ca033c06d86491d85061e000804b000e060646d811c82eb39ec72f81951c9903e604a90688097012c07c80030071056e6a58d7d03de347a025c0f90006000400386330096084406ec02723c1012e02580f90006001c0008633132e15fc2a285a702c60e348f08027039e0f641d880dc81f300042a280070b4e18d410385d48097012c0104027804e056c7f980f91c25056e06c80db1be5012e00086350006023a013ce7b01f23692008c1bd037d001e0258001000e2e840c340078002012c003815b004e154400884fb226a132c26d8b0304462c4c32a817500f5056e013815b0382059e03f803881bb0f8c09682a7036a03746c68d8f0e4d) (ReplayFast.packedGroup 6 0x24bc4c186510529038e4c889d311aa038c18c8b69047219447ef417b93da29b44a38c7502eb206c0b6c08718b901de002804f05a20c54000810f02da01dc5ca830314aa301c495881b010e2fc20b6c0010dfa05b40b7c30316f105b637e8b92821f13dc08786fd2511014e0b6805306060b72029c05318e105b637786fd181a0c0c63b4077931a01dc4e7416b860624a20b3c9b7060626e2058c0b1020e297a094cbe30eda31a2027c04f056e04a45488ced143a2c044bf8159820e03640438cb68253013c18a8005000204a437e8c7306063022094cc0f060631e2061c3031261013e094804f17960b4c16180c282ab273408a89e682530adc027870d17960b2c37f80a90cbe2d1466e404f800a013c18a800106060bfa027c129009e31d2095c6fb13cd04a637d87dc822f04244ba8a3718e9042e08589e6822b0c0c000410b9426262c4ed89b3142104065c38319148903fe18c8b8a81ef4494083928481e31a0408540e1a2e23022068c9cd0eae262a055c18d245e4ae428786870945024e31987b6802f024c5074005866a005c27684df000a0c3c15b90ab049602ac3a082d1137e29140838bcb01620344340831f05321da48318b7920fa2efa068ccd9181a198c88640b197b61d2461940ab85a60ca447d4035981233543a48cec802f0cd400b83290069005e0028aad01560b4c3a0833f000a049c1878a451796005c89081c901e6041c98b82b7179a1af424e891b170e2de418f876d0d0204545df872924c2031c3b3877b24fa0a6427a80b90176092c2ef8bb70d724a0a00bd11101620b4c3a08127061e034436b8017031643a400086d10da62f3448d8b8716f201ac18f8dbf1bba37d470f8e210502068433486a91edd03461698211041603c417c84d301c20344355895516f103c6070818d0316146c28240e180021b4c5e692b11f463ff40ca8f7081b703443db8d5f173e1f7c03e40ab800a26fa032c11711ed012605a91bf269a01241134005800a0b44032832900a1019603280ab000a0b4415b80970652041c0db808f01b20b0c65b4065800a0b4406d806500a1036e055800505a20adc04b8065020e1bc437d81b7011e036465c40ab800a0b4448380658652001615b800500ca02ac5318ac9020e025c613893901b3138c06d40ab80ca001434e8a49012e01e6559807910362ec2032c9c5000b0b4c3a080e1000a139415b8065020e025c37880ab1596036c61440658de22992002c2d30e820014169874101c21bc427280f1017a036447282470dd6173c8a5873700c903c63788741012e039e5d9881b12450386169874101bb1bc44e340db886e494a06cca791036239206ac2470041033e0678c3a81a7415460f40d1a4161f42034c0690f65033e61f86ed1879029e27683251e46444c88c80ff014d03361b289908197096c35d40c98de229ba00ac01517e9030e418882f017a1a5c16540bf848e49ca05ec0ad152a1bdc54640b3a6721d0405440ad8dfa1bc454740518ffa1bec028406989ee1bf403440ab92721bc449d409996b2026463f40a986120a6a053c48f0d1645da04fc71f182d02663788c8081271804172408d87760ee2045c275069d020e3418154810308cc42c407f85a2124203dc1a713f101d624c854080e32d3c45640698dfe311a032ca75084629f2030c419085610f41de8c9680b707bc71a40538dfa1bc463e4027804e254a027c6ff18f500fe33089f080634674110402b805603da013c07111ed006e4378824802b1d5c61440119b4628046f24003800639b40698e2e8007032c06c8ebc8003000c00d80150022000400d8003004e18ac31b82472106143c28c85710bb619e406240278062000c008824f23b2485c33f8027004100c600d8b130001006e0018011000200c4519801a8063000c00891d9242e19fc01a8031068100d616888fa8063000c00891d900c2482490b867f054601a4002402d89c62c1a00dc649006a091200ac0011742016c1b180190042091c00a825100f9005602d920923f6213c00a401180060044907856d241619fc47d8019a41e15bc02d920924160b441b54015867e0ff40b88b3916da1a7c19b81570dba2f5a008c00300020064008801505520a4c04781b7004218dc1b48b37015900560088001002a006c03a80b3166e18cc02789668037004420f401580ae004600c80030002004400a82930c6a18dc03c80ad166e0da400240138a1e004a00ac0110032000c14981a8802300641a4800302c200040088015017e276418b801b006200fc43f816f096e00b200dc0190022000c000801502c20d244ec8641083200fc43f84b9096e239c487892112362324052891909d21f9200ac079016618cc0188004802300641a48003000206a489a80150caa0044018891c8033000c0b080010ada48740c7801b003246b4032862b02b2092410e805280cb46b4032807b0c5202cc05e804f0aa2100203dc15900620f1200cc0030ada063c00d921d000216840b0807b0c560064159407b80064874000807b0c4e18a4059803f05a201a48f0407b800615b40c7801b243a00042d081610bf200662fb80190ffd019e09382fa80cb16842fb81b70c5202ca029c07504920cfc1e28217069900c603a8b37009d009e168834d007100661688188802b05842b4854502561642009c5190bb5001e75c81e31d61)))) (q (q (q (ReplayFast.packedGroup 6 0x1241618bca80930c5400086fb005a1a5405c806900922d62034c6f90df60c540168bc7000a02fa01ac437087a29c2016c035171600d40168b8680ab1b44000402d8de200d40168b8c806b015401a8bca809f013c5294035862a001401a807524ea01a402a802d0656049c18a8005048e000436986d110c62de424e82bb0eda2efc27684b701061fac4d68d8b205219b438a852d0c7a072c1144075805a06a2034c9bf00ab01a402a8a4880d31bc403a806900aa00b401a8315000a296c537876d06062a040bc84b7118d01a637880750212049c2728055005a00d40028079048e2394419883514b60aec3b68a07150229d4276879d0b160d6c57a806880f3015401680ac80eb1bc402a802d132501560168315000a015419592750351014e029800080ab0154016809700f2025c36086f101cd01a603a863c80ab271406e802d806a1d0418a800100d200b405d8c3c805b0c5401a874100d2015400080a70576021c4ba8a87005a2bda053c06916f1021e3a083031725015602a89da80d30c540008005006a1a143a08069010e2e2c087879d16e21394257830314ba24cc93b8c1b020e1dd46d487be810f277c4eb89c880d300d403480a712422dfc3a082bb1732292418c922b005a021c06387a90e4a2b92053c069062a000400280350d0a139437e80a70162030c18580c914aa1e74527843d25da2892064c0c324561cd4063872d0f52308c39280871571030e3a08b7281631d0437e84e502121a1427d82bb0eda0c0c50380b1010612dc4c286b7172a1a143a0879d110e1c8a058c6850e8231ac3ce8c4e814f00143a0890d0d0a1db418189190ff21fdc233894280d30c5401a89c500021d040b3405593ce0344509403591f601545ea8055006a029c18a80c90001015647d8315000a01540588c3d000201a4123926f017730741818bda8163015418a8005000202c454386f91506091c9378a690606294a058c055006a029c3d840558df60b0c524403fa4562e4a01ac461062a001402a80010042091c1a08317109a2424067810901620aec48580350cfa00fc5b040b181c2302a01fc109100a12f401f405580aa0c5406180bb00022de408582c7016230f40828c7481630c0c09480b0818700040618bd501932df41818b9681870b0c37d9191019a298c53f810909c200fa05dcc09187602ec676405580aa015a054c0a91059005600a88dc81772a143ab8c7281730ca406a809f800a2cba02ac30f00a901de0808b9280ab0014715404b8096301a00ac31f121d001600a8315000a2acc5518115153d013e08a8a6880930c0c0704015856e001402782d1002a2484524802da60e00b409080ff138a01ac86a87350e5a1dac08d847f095e302c3ca8c3c805b27b463a8175184100560278049062a00140168055002a01dc078831505a2001403b80db01c613941238315016a173c11890a707de000420c83032296293203bc0c914d100561688247062a001415b80770d7e027c035810701720054956800124560c0c39a873b17de2f6c606872d0fda030c340889909ea2fdc5f385df01b102e619a82d1048e0c5400285cf010e1cdc956808500021b4c70f409f8172055203bc315000a0adc03b809f01762e4a06cc58b1679030e083842121be443c394847d023502ee08380d90de2317a04fc247000a0adc37585cf010e1cdc630836d18a101de6c0815480ab0cd41688315000a01dc47785f301860cd447785df056e015404f80bb02de000205dc10702a603645d4409f82ce000202ac9b91726041c0a980d918ad00b618a80050176013c1688049062a001415b809f066a0b441238315000a1a1403b90c509a600b4000805502d500b6016894081b7264c378898a8187030c06d80e301e3045452940e380020c0c526881b14a1036e5348a5d1036299a061c987022a262205dc8e1022a237a00ac0b9020e0364378801518bd02e66c086f1055d027e04f8977125225040788934813f027c37880c30001027e378894880ab1a14168802d00020c0c486402d924a232c49f8933005a1db449e89190b1612e41ae89a501b5013e15b804f00aa2a444bf8a1d02b233b202ac04f009218040028a49058631d44ba8a1301ee053408b8cf1163a0b5a027c049062a013c000830300aa02e418a80010606027c60440b98df645c202ac31500020c0c36a833500ee015452b8c09125a091c15b89d1020e03649298a07113a226c20c8c8b15320eba02ac31500020c0c37d8a5306060cd430081211252038c0a68055017202ec58e8319024a19fc61540e3800a4a4203bc335048e0c5400280b50222173c959822d075e0f5c3c94055820e240482a814e809f001415b804f17261bec5358945020e021c06c8c5a809f001409589ea809301240278315000a0b4415b805515822bdc4d088f715922b4c514810902420c643ea912d095203cc39a80c715de1cb43d488990e4a2b6c3818ae480ab0b440c980010dfa2b441818abe809301dc02782d1171601244bd8a8d19d2286440d808719650126002804f00ee0adc1688b8b02f60cfc19a8049150e284c605897506320a5411c806b06ea37d412b870719ae42740424049800a013c03b82d1171605ec19f8335062a1bdc071818111c6296405e823900d6206c126865111de431453b8def09b60154024418185a244b439a872d1846) (ReplayFast.packedGroup 6 0x467a071cf6d1ef607d47a540e193323d0206ecd570c79024e8ca809281b707ec0ff8e4a81b3153445440d7907a27f497d405b80b63bb205cc0b91a250346275831d22fa11ea01ac311006902e60ee8d4080972224687403580ae00143de80d125f612dc01b883d031217542d285a30172255c01a870301ae1c1c3448aec806b12dc002803709d600d402583fd1612005c01c8169058a352206bc00500ae062405c87bd01a24bec25b803709d600d42ea85a700960ff404383e7067a035645e843b104a098c13280c881a3001402b81890baa16942d180b9009600dc35880d10622035406b90a90989035e02b80d1000a06242ea85a50b4600dc2778b090266222c24a86b281ab13bc0c1839a81a3122c58540cf82721312066cd171a7a07bc6b140c99dba077471940b9893a255c2ea85250b422aea05acf3903f239ca059c86b0152077c0f5857c81532314731407980f221aa043c52105824a8a03fc0b900fe402c139902880ff02e413f8265202901e603c8267200a3a9c0ee8fd880f33f8474281dd1f6d00de1988079000a0ff40598021019a00dc043831100fd00de0598017000a03342db807901922d2c01080a921120ff415d83111b7602d405e80370fa903360598017019a01e400280c916961f8c059802106760cc40549089255e0ff407a83111b7601fc2ec805d1756028c74782651d090336002807901920cec5a587e301660084468833d255e370c77c8e3f01ae0172064c00500f202cc010833b170502e678b8f0104ce3c1a059c0790282015c19d8331000a4314361846b170502a603c92af000a2dec591833b009602cc05c80a911a20cc419e81391ffa01fc7f58dfb1df21944089811f1fc102e600283fd046e02e203cc13d00f200141fe833d16f64abc0648bef256a24a2064c33d255e00141fe807916f61bf45f992b5125d031e4ff8fe103de3a1205cc7530dfa24a2059c04b01661d04416408789ee16ec2dc8c26802f4ca400b4079862204f400283fd00f2021c07d80b902d2205c01c40c396d6496205dcd7b1a39022e04581fd200a07bc04540b9a55e01e404380b9000a03ec168833d000a03ec3fa881720fe0ff44288139025e11a413f919f0c9a19dc36680bb105502fe58480bb9126344a05cc005010e01e407d88170041021e957800501720ff203cd2af000a0ff403c808701730cf42e240878676021a01bc00507fa27ec07a8036810f01e4957800507fa0cf479487ab04ca021a05ad25f18b216e462e407986764abc00283fd00f20cf405a4079867a4abc09c800507fa10ec05c80bb086a07dc05f82651a8e01e472540bf9a8601e472440bb800a0ff47738d2d03ee01e492c40b99a9235141328d2e815b00141fe89ff015a11a205ac0b5028602e405d81fd169239e205dcfe104c63faa05cc1ef113d02d6404843a81631374445882b092a116413c8672815b099427840a79a7e2194688409f83e239da045cea703e23a02040c4c50af2050c040886910263a441388e4a80f341fc04a81350292223a03ac0710eca3d2a016c02d06a501b60b1815f256608aa011c855011601b400283fd004620dc19d80788047022c03a806d000a0ff4196809f014e022c011832510421d5c41d40a78a4a058c0af81610a2e05940b482b91a721eac4128aa51a8e176c12682e310b5027e29485250a3e145c436408b8a52149428f851710da215c036808b065a043443186f110e1022e42b806d06762cc2043c1430ea901e60af816102ca05a415c8f5709663c7203ac33d00db00141fe885502c6059403682f500020c1c180888c80db215419b816302be00141fe898f0a2e14942ed8001060e0c04458888d012e20ba025d3390096302a022d195211601140e1406983f23cd2029c301000101460f48eae809f391473281b11cdd012655982c5138900fe13d8f4a806b4224403402d9912022c13b82611dc1005600a8922800b00b418a8049007e013c5488a8711c600044c884af0d12001452c8051017a1f240538a7314ee00d403687250f5a1e44396877509060e241c385751686228a027c03f005a0c54002805300d249d4191804e80d30014016831500a6091c939803f00021bc404f8a6f0606296a029c03f005a014c54186ef00a22a22029c02d007e0144056403f809200b418a800503ae000401f80750c02091c939809f17aa1f24053805312ea1c046788a13193a1fbc034810700da12c43bb8735061a1cb43ba4053938a041c4908bd900a601a68928b9880a712bc39a80c70e5a1ea43928bf30d96323201fc315000a00b400086d100d21a240298079020e01d412387c924ea027c18b803f0e661cd483187910e5a021c05380b106062fbc5f38361086601b4258842717fe03cc25b8dbb0d6e0d2c87040b197c6314403684b10ee9029e123809f062a13bc05a85cf038608c41eb930e810f05ac4a0407580ea06a203cc053062a00040168079048e027c948407980a6005c03ac0510059014e18a8001000a00b43788053048e49cc04f8b9b06062e02029c079005a01d408386f10dfa0c5400086d500a2304c0298097196a10dc1ac803880f31bc418a8005005a01e41239273138d01e601686fd00a24c9a03ac02d00a20172034c315005a001402b824724e623ea028c005021901260168315000a1a540248069150e0b2c05f805080d3)) (q (ReplayFast.packedGroup 6 0x61c0a98111075643dc005926300ce063c00a802f1cb5005600c887705b2005415681610d62026200cc0a51b4d005618d82d91735000e001833f004600ec0008005066e052431586350c6e1f9c00a811111f500560f381f90aa2153c0858f31016a01a472880330409000e19b80050a9a000c093867b0281000e00283370a9a067408d803b0002079c19f814f0c6a18dc00c8ba1174e061c0a98161002605041d5800b001a498c2d2818f06ee0ab4015837b00ee005418d8061000637aa00cc005029e079c0fc8337067e08ac797806902ea47bc0d880f1010a081c00c90c104263aba015c0f31dde3eec6f48fb5092e1c84015402f9cde36847358003005d046e08d8525028107161458291031a390c72f81e11cb5055e0ab8e6903c2393a0dcc33f0676091207fc105067e03fa0cfcd491a8e1372091cd1903da344207fc0ff042e07e4085c5270d361a7c7bb4105843a0012075c22f01d603d635d810c816b02d40f381e11cad01ee0e2861f1f5900ee03d833f026e1e0c01d40e7800a0b44091403b81ce00ec00288db016d039e002807b166e04f40048d6b020a06fc07381cb021a03d44aa825d04b60ca4168812881eb072c011854d22fa4bec355814109da452408540e7800a04f4000813f025a35ac00490cd033e45040a085451f5a04344e5830701ea039c07081b915dd067e096813f000a04f40048d6b219a067a073c0e71b9103d64e580f501c2076c76e407b966e01ec119c13d046304dc117407b826e153400281410b4605240e5917d0cee116403d84ed096e4524891879d09324b92117c297021904ae002810d052e1aec0a2812b0ca627d2116c10d13ea1aea0d8c22d03620784115422d845a079c08f81bb1b3d08b611581bb1b8d08969218a44835b169c0e781ac823f047c74441c19ee23a840fc902a81ef407c0f58e8881e73e540f38f8081e303c407981f903ce08ac0d28f1881e7047c07980f680a33acc11281fb00a101be03781c103d207ec79941c19fa607847b941719b8e07a46e9405180a23aca003c0070441036e06d8b6680d305c403481e7038108ae7958e6503f23ee2114cfd7208a07847bc42279b2a348c0fc8d508447287c52542219c5e38b40f08e30829b00140a6869f02e105360028175029907060f08e5282eb00140fc81e7249d00c60e080310dca05d424a87fa843f0544177809c84073afc0f481fb1e7503ee07d8202842f085c752869b1d19085e34c89b0832b085c0ca421d935e1a6473e421b860e043210cc5510281085e51c869f01b7036c74781f91eb9065651c91a90d3e2d7a0a6c69f1ca60784737411f9cca078472540ff93ee407434c9022813b05440ca809d029902be07f80ae80d301a47374105803a003c05b410192962b1c007877c81ff03fc0808104808b0114122410d96f24cd4086874116e62dfc069811e841b06fc8744087896e11da03dc511010d00be017807a811b0234002402b84ca00aa0e7c653041902260e78088834306840024215833e0012109c4f3123d082e1058db084231dc416641c7838e084479581fb1f8108460f081e91eb9083617986cc83eb083469f8d5103ea352a106c20d03da07ec6c1420d9b2a07c46be420b83da36b2104c20b041a08246e4420d83e207d46e6420b9bf6374c0f68e16821f0edc2e5810e841307ec6f9410b82164332067c0cf0d75081e4cd80c5077e2ff44af420587921832100c64d0bd907f67df902703d63a320f2c8bd00ea09cc1388ede83af034c79e88bd050e050c77940d396f20c44069810d89262df2069d33516e628fc486810d136e12bc0698a9e821b0b4408640d386162dc4069922a83ab22d480281eb1d0106ae08981aa80f714d41c1807a83a72ddc00241d1a6260502095c1d70255031e0eb80c68127075c04941cf83ae0e2a0e6c1d7102d072e0eb8762808b075c02241c983ae2202002c00507f9004e0eb80128063075c018401b83ae006a026c1d7009903960eb80e48383075c11041bf83ae48da014c1d7005103e60eb80f8811b075c04641bd83ae1ef20dac1d705bd045e0eb8116823b075c08e417d83ae05f20d9c1d70fe906be0eb934082ef075c0bb41ad83ae16ca0d4c1d708d1068e0eb89aa8343075c523419f83ae0cba0cec1d70bad06660eb8666832f075c36c419583ae12120a8c1d702a1064e0eb90fa8317075c837418783ae4af20c0c1d7054105ee0eb928c82f3075c323417583ae48e20b7c1d71695048e0eb812282d7075c83f416783ae09420b0c1d720f105660eb869282ab084c1fe415383ae42da0a7c1d7049105360eb81cc8293075c218414183ae176a09ac1d703a104be0eb82f6823f001408f83fc8013002409781db03b2352a097cd7d03c234fa095c04302621c9c88440dda4420372063c04d0089027e13780c703fa027a094c90712110496002927b0bd60742090c00507fa030c234411f860a000208dc49d2315045e24e83d4822b12744ea4113893a342a088c49d075d043e24e84be821712748324109893a14b2012c49d004904160ff8f5d1e4a068c6e9410183f6040470581971bc504060d781991f2503fe07f81fb1b5606bc74740ff9b3e390c0d18e4a81f703ec7ba81e11fa903ee0fd81e91e6903de0d28e4281e706c40cd8e5c81e303c40d88a0281e33c7c0d28f5481cf076c6e3408b8116) (ReplayFast.packedGroup 6 0x8ba013c04b002b0cfc11940118016004400a8065132a36140fa80690c8602542bf8585004e016c08b8f47026200ea034c00b04620052032c33f005d016e2c58585004e1ab423c8047010d010626684d5024e027200ac015005f00bc3584011801601042408011002b002c00a404180820cfc0084041801601044ca804b82f218f2020c02716223d1a01ac00b0001009e017833f177204dc2c5810d006a002c4ca807f01f2082400588cf0cc600fc0b480e1046a009c464403f80ca268201ac00b132a0254045402f801600bc5dc80350e12020c3448040806b002c0178bb9045e010c0758102805f00bc0058bc515f500be017800b0b0a18bc0e184810b5a05f2017c02f066e18fa017c0230b1615fc2c28111006a06345e2800b005e057404280ae806b002c3448bc5030a08bc07582b50e12059c081400b806a074c002833b067a00d401f8143067a00d459f81af0096034c005831102ed00fe09e8076807b00f4042807d02e62e7c0348472806b0cec002804b067a04f40bf8003006a171c2e5813900960cf4412817f01a6035402d8075007e01e413f80c880b745fc02d88a88097001419e804b06222b7a02dc023010612dc02d404b827a0294188816b00960cec35880b301a601c4040404b8676027c59f831102d604f4069879b0e0e06cc32680ef0242073436682db017609ec449804a813f2cfc09e80d30272027a052c13d014a0c449518254814b04e4069833b00ee029405a40b3835e01da054c54d0b4e03f2053c0ff0009028e08a80028133172c088408b9b0a07d40da4055818a018c5e1808b0132076c02a40999d8e3b142328eaa81173aec76084651d51022604a910080ff4adc07181fb03e23fea03bcb3f01a601fc0448b3f01a621ac03b88ae807f00fc13f827d1dbd00fe01f8efa80f30264051407784fe01da005c0790166002c053826703ee0752044c2e7011101c60c180d3011602949498653161201c413e80ba814b0294428827f035101de45a81d500ee22ca052c287018501fe03f80a503ee02a44c0409f813e10ea052c0a5080502b604a816b032e182204fc0ad013e048205ac13d011502a6054827f04ca3f8a054cefb04ce3bca053c86b00f215f40ef88c1015102960528e8704ca3a42052c27f04e63a0a03bc0d303ba07dc03b40a3850e1dca04cc1ef03b20a1c71a40779fb201dc09c8ef080ef2e9c7e8827f04e63f047db8ba31bda2f140808fd505160a742998f830f0a157c0d3909b23ed01c60a180a7017d01a6011866b0cda06ac1bc810880c301846e68dd504da372a030c0611c020a0c6fe406184d209c470d405b8fd6042202acedb1da211947564033845200cc0f481fb1e71013e016810c808b0d7c0b881fb03c237b2020c0eb0196043201dc145033100de10683e7008100ce11e8228805f070401781ff03f6393a017c29f1ec1004631c86b0801f13b40e4400b8b1207f4435800b001e00444f7802f1cca07a4744402f83d607fc7dc400f8016003c2c4802f006607ac7be8ac70a1e420c0608eb680673974563894b0a1e3492017c00b0976003e4358589005e07ac0ff8fbd001e3ee2017c86b0b123a2c732800f03d203da005c86b0b123f0474781e7203e27bc008800b16b640a2005c1e7203e003c81280d30cae2774563894b1e0e01fc287800b0a6604043c2828b21362e940c78f92805b00b4644401b8036056c0f981f91a7d00ae0398982802b0cfc240400f974e0552001c00502920054001802f000a0604188811d001a18ac93d85a7001e13b40e8848b0055003e017800500060604188811d003a003400785a702821534081822e805f0cfc00ac0150676000c00a8311000a169c0a081b30aa2083c06780d28037048c0ad4015802a000c2d38005039605042a8854d00360d02015c5a7028215442a6822f01d6043408186bb08b606b200dc22d045d00660c08004802b000c00281810032001401d800f0006169c0a0854d135e151402a801480330004002800f0076000c2d381410a9a006409d81cb029204944d7801b021a09b41418e4901ce23ea00dc003000a0524092803b001e169c0a0854d0a8a072c00c800503f207cc4d7813b020a1b44086826d1e7a039c0db80a3196d006601d8005001e000c2d38001028215344d7801903e607e4070810c8033000400282c9050a043200ac8db01ca1edc559400f8006169c10c8004800700ec001800f008a0012007c00516ee001406980030076005403a800f02720064143805a8033034c002802f1db900560028003007600640e58215002a04cc06b400f800a00cc0ee802b03960c440698003007601d401b81d72526097476f800f04fe0cec00d40378006001401d803303ba034c125813903c900ce01581390076000c723800501a600547198071005f09fc19d8824805700140e5831101a6000c01d81e303b200ac00a8773050e3a02015cd190032034c0a381332526433445e821504e23a0200cc0cd0172078c0ec8d1a802b00140e592fb09da08540d0854d062200dc0698003007617b419d89bb01aa1e7412e800f06cd000e19e8002802708840fc8eae800700ec002833f066e00040018013029218043158635002a047c0ab80b500d205340e286dd0aba006416c859f064204640764019809e391413a85370421005631b86350c02057c2a88ba1174e))) (q (q (ReplayFast.packedGroup 5 0x1adc25b88a9005a2d1c09a8088808b000400280270e82007e01a810d0002049c0078005060e012400f807902a2025409f8159016248f40cf401f821a001413b8275026e04fc022804f003e34b40e7818a809300140248076801f00140c8800e80b733b404b8a90809b018c11286f1044500be04b80bc804f1ac431a802e801f009c0078004804f009c000805b009a001202dc089066e019c9a1805a81130cdc2f4400b8016029a02ac00b00a9021e005808a80c3002c030404f8016013a042c00b045d020e00581f480f7002c03d4081801604aa03fc00b217501f6005819480f3002c0e340778016036a03ac00b015d01c600582088013002c00440678016019a037c00b01c101b600592aa80d3002c4d740658016255202fc00b0901016e00590f680a7002c98b402d801600b2028c00b2459012e0058d6a808b002c699404380163612020c00b1e8500fe00582448077002c4ca40338016052a018c00b05f500a60058340804f002c06380048003002c0028027000200a45f18305181500a6183830118e9009e0138005021a0c1c01a40278016009c00289d300a627b2013cb7f001600040028301004e041c4a3816d000a0c044a384e3086e0d64569402794da002c002805314b1004e514806b1321001e0058221000e079c0058012804b002c12283e31329007e13b82751dce07a476e401d8c120bcc056401b80161b1c0184019801615340b78137048a48b400d85a70282006400e808d003e0bbc00580d925f6192c85d401f801605bc09b82450b4e15342778140803b002c0b781370302091200cc00b02de04dc1228019001605bc09b82450b4e064c2a68141003a112c22383d108de0004236801b245a01b4177810d00520c1c8a18113062600f402f80ab00c6024c01f820a803b169c2a68141026a11c42378088802b002c580800504360002006c00b001a120401d800b001a061400e8d210002005409d809c802b002c00a401d80160034240818502a23484020833f0276000400882f309ba005611381fb03fe3442008c00b01e90036005801503ea36140068095027e04ba006c01100460032008c00b00862652006c00b0022265431c862f0002016c368800d016e0074005801f00a24c84031401f97d20edc062401d801600444ca86390c5e000402d86d1001a009419f80ea801b002c019806f001a007400f80910a0201441fd8bba8023002c01380fb0022000402d86990da22c04022884f009607ec0cd81e11f05012e0058b01000201940f4804b1e4901965808f190097002c4ca81a50095016e0058202808b002c022899501f606ec025c33f038d010e021803b867e) (ReplayFast.packedGroup 4 0xb443a085a7026e02a44b6810d007200dc0328cfb267a007200ac0a10041004601c806b002d00260078011002a001c19f81b900060f641f4800500960024012812d0c1200040d186c700f600bc5e34015801e00440018007000a171c00084ef024e0cfc19a81b9004a014c2f48067006a0f9c09b810f0d92172c086820101a20c1c02a4011800e003c19f803a800f001c000802311f60c940364007800e003c00280110036005404a825302b200b200ac00f000e0044002814f0036003c00380010022008c002801f20ba0ca40928c050c5e236c03a807d0029007e0078007000a007c006401b801e001c19b8011800a00a4041804300be04fc10f40078002049c018800309de00cc011800f000a001c79180210022006c00c864b066e01fa00dc5cb0ce20042003c165000e001400082ed000613bc011801b11f5001e01180010062003c002803f004e135c36386c9004206dc05186372392013406280068063003c0118137006245fc0424031801e013a016c1370002049c018800f010a1e0c00f4027866e019a011c001004e008c0a780048047008c00080278052003c002802705da013c00881370032017a013c029001e0014004803b007e012c001818907b20f9c04d8080804700040078005004e011400181890b8e18d4011810d0226)) (q (ReplayFast.packedGroup 3 0x58c02f8003013223ec009800f000e00d419f800500be0004093800309de00cc00c80690da200242d38051007a0434141801115ee025c5144013801e001c01a833f000a017c0008127000613bc019801900d21b44004816300160cd404c802a802308d46e4806b0026025c509400b8012001c19f800f0022017c2d38003000a00d40288001024e13bc0198019037a01a44b686d10016016c1688741007a0434825801700ba00e40358060802300040038015001e001c19f8005003604dc00087410086020c086805d007200440b4823500e201bc87486a30d56016200dc001000e0cfc004800f000a000c1ec83e300ae) (q (ReplayFast.packedGroup 2 0xe00580090002004404a8125026e003c0038035066a0cfc0028013000603e400681bf02f6010432b8047002a0b443548dbb021a037432183070f6e106459980e901be2bda00ac00500e20004092812900d6023a009c00900221e0c0048011012a003c003833f010e0012008c00f000e002c19a833f0012) (ReplayFast.packedGroup 0 0x140048001001600d40088095024a000c039821b1305)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28770 : (runProg 6 (evenMask 217) (s28770,get4 s28770 0) p28770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h64 h78 h80 h84 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4046 u72 72),Z7679,(R u1 Z3 1)⟩,⟨Z1122,(R Z5039 u76 76),Z1122,Z1122⟩,⟨Z2020,(R Z5639 u90 90),Z2020,Z2020⟩,⟨Z2840,Z6837,Z2840,Z2840⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4500,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1324,(R Z5302 u79 79),Z1324,Z1324⟩,⟨(R u43 Z2214 43),Z5751,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3018 43),Z6980,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4802 u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1524,(R (R Z5415 u84 84) u126 126),Z1524,Z1524⟩,⟨(R u49 Z2490 49),Z5994,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7244,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4902 u72 72),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1850,(R (R (R Z5520 u23 23) u87 87) u90 90),Z1850,Z1850⟩,⟨Z2660,Z6476,Z2660,Z2660⟩,⟨Z3613,Z7493,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4190 u79 79) u84 84),Z7738,(R u65 Z30 65)⟩,⟨Z1139,(R (R Z5056 u76 76) u126 126),Z1139,Z1139⟩,⟨Z2053,(R Z5661 u126 126),Z2053,Z2053⟩,⟨(R u64 Z2858 64),Z6861,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z247,Z4662,Z247,Z247⟩,⟨Z1390,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1390,Z1390⟩,⟨Z2242,Z5813,Z2242,Z2242⟩,⟨Z3080,Z7012,Z3080,Z3080⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R (R Z4824 u23 23) u72 72) u87 87) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1594 u23 23) u32 32),(R Z5434 u90 90),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u113 Z2515 113),Z6068,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3412,Z7405,Z3412,Z3412⟩⟩,⟨⟨Z996,(R (R (R Z4950 u76 76) u84 84) u126 126),Z996,Z996⟩,⟨Z1881,(R (R (R Z5554 u23 23) u87 87) u112 112),Z1881,Z1881⟩,⟨(R u113 Z2708 113),Z6718,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3719,Z7537,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4294 u84 84) u112 112),Z7788,(R u65 Z65 65)⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R (R Z5223 u23 23) u79 79) u87 87),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2069,Z5702,Z2069,Z2069⟩,⟨(R Z2891 u128 128),Z6915,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4728,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1422,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2310 45),Z5842,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3121 45),Z7105,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4854 u72 72) u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R u96 Z1673 96) u128 128),(R Z5459 u112 112),(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u49 Z2531 49),Z6304,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z7425,Z3491,Z3491⟩⟩,⟨⟨(R Z1064 u23 23),(R (R (R Z4975 u23 23) u76 76) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1939,(R (R Z5573 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2756,Z6758,Z2756,Z2756⟩,⟨Z3810,Z7593,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4396 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1308,(R Z5254 u79 79),Z1308,Z1308⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5733 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2962,Z6959,Z2962,Z2962⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4773 u72 72) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1493,(R Z5393 u84 84),Z1493,Z1493⟩,⟨(R u45 Z2330 45),(R Z5860 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3252,Z7191,Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4882 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z5498,Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z6402,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3553,Z7453,Z3553,Z3553⟩⟩,⟨⟨Z1100,(R Z5001 u76 76),Z1100,Z1100⟩,⟨Z1984,(R Z5600 u90 90),Z1984,Z1984⟩,⟨Z2808,Z6801,Z2808,Z2808⟩,⟨Z3868,Z7639,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4064 u76 76),Z7691,(R u1 Z9 1)⟩,⟨Z1126,(R Z5043 u76 76),Z1126,Z1126⟩,⟨Z2032,(R (R Z5644 u90 90) u112 112),Z2032,Z2032⟩,⟨Z2844,Z6843,Z2844,Z2844⟩⟩,⟨⟨Z194,Z4524,Z194,Z194⟩,⟨Z1330,(R (R Z5306 u79 79) u112 112),Z1330,Z1330⟩,⟨(R u107 Z2226 107),Z5792,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3035 107),Z6992,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4811 u72 72) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R Z5419 u23 23) u87 87),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u49 Z2495 49),Z6007,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,Z7255,Z3326,Z3326⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4926 u76 76) u79 79),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1862,(R (R Z5528 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2668,Z6550,Z2668,Z2668⟩,⟨Z3635,Z7506,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4236 u79 79) u112 112),Z7764,(R u1 Z36 1)⟩,⟨Z1143,(R (R (R Z5206 u79 79) u84 84) u126 126),Z1143,Z1143⟩,⟨Z2057,Z5686,Z2057,Z2057⟩,⟨Z2869,Z6871,Z2869,Z2869⟩⟩,⟨⟨(R Z272 u14 14),Z4690,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1397,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z5819,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3093,Z7040,Z3093,Z3093⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4833 u72 72) u90 90) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1611,(R Z5439 u90 90),Z1611,Z1611⟩,⟨(R u113 Z2519 113),Z6134,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z7412,Z3432,Z3432⟩⟩,⟨⟨Z1000,(R Z4957 u76 76),Z1000,Z1000⟩,⟨Z1885,(R (R Z5559 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u113 Z2718 113),Z6725,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3758,Z7569,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4308 u84 84) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R (R Z5233 u23 23) u79 79) u87 87) u126 126),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2081,Z5706,Z2081,Z2081⟩,⟨(R u49 Z2902 49),Z6935,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R (R Z4737 u23 23) u72 72) u76 76) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1433,(R (R Z5361 u84 84) u126 126),Z1433,Z1433⟩,⟨(R u109 Z2315 109),(R Z5848 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),Z7119,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4858 u72 72),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5473,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z6312,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z7430,Z3498,Z3498⟩⟩,⟨⟨Z1076,(R (R Z4979 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1956,(R (R (R Z5578 u23 23) u87 87) u112 112),Z1956,Z1956⟩,⟨Z2764,Z6781,Z2764,Z2764⟩,⟨Z3817,Z7600,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u23 23) u87 87),Z141,Z141⟩,⟨Z1312,(R (R Z5263 u79 79) u112 112),Z1312,Z1312⟩,⟨Z2178,(R Z5738 u112 112),Z2178,Z2178⟩,⟨Z2972,Z6963,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4790 u72 72) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1498,(R Z5399 u84 84),Z1498,Z1498⟩,⟨(R u45 Z2335 45),(R (R Z5864 u112 112) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3262 u128 128),Z7200,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z894,(R Z4888 u72 72),Z894,Z894⟩,⟨Z1781,(R Z5502 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z6414,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3574,Z7457,Z3574,Z3574⟩⟩,⟨⟨Z1104,(R Z5008 u76 76),Z1104,Z1104⟩,⟨Z1989,(R (R Z5623 u90 90) u126 126),Z1989,Z1989⟩,⟨(R Z2812 u23 23),Z6810,(R Z2812 u23 23),(R Z2812 u23 23)⟩,⟨Z3881,Z7647,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u76 76),Z7703,(R u65 Z22 65)⟩,⟨Z1131,(R (R Z5048 u76 76) u112 112),Z1131,Z1131⟩,⟨Z2044,(R (R Z5648 u90 90) u126 126),Z2044,Z2044⟩,⟨(R u64 Z2848 64),Z6849,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4552,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1365,(R (R Z5310 u79 79) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z5798,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z6999,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z4815 u23 23) u72 72) u87 87),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R Z5425 u23 23) u87 87),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u113 Z2507 113),Z6042,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7260,Z3359,Z3359⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4935 u76 76) u79 79) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1870,(R (R Z5535 u23 23) u87 87),Z1870,Z1870⟩,⟨(R Z2677 u84 84),Z6582,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3654,Z7526,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4248 u79 79) u126 126),Z7777,(R u1 Z41 1)⟩,⟨Z1147,(R Z5213 u79 79),Z1147,Z1147⟩,⟨Z2061,Z5692,Z2061,Z2061⟩,⟨Z2876,Z6892,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4702 u112 112) u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1409,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1409,Z1409⟩,⟨(R u43 Z2251 43),Z5832,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3100 u128 128),Z7073,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4837 u72 72) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u80 Z1654 80) 96),Z5448,(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨(R u49 Z2523 49),Z6182,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7416,Z3460,Z3460⟩⟩,⟨⟨Z1004,(R Z4962 u76 76),Z1004,Z1004⟩,⟨Z1889,(R (R (R Z5564 u23 23) u87 87) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z6736,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3763,Z7576,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4352 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,(R (R Z5239 u79 79) u90 90),Z1278,Z1278⟩,⟨(R Z2098 u72 72),(R Z5720 u112 112),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2934 113),Z6940,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,(R (R (R Z4746 u72 72) u76 76) u112 112),Z359,Z359⟩,⟨(R u96 Z1446 96),(R Z5369 u84 84),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2322 109),(R Z5852 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3171 64),Z7138,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4872 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z5477,Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6334,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,Z7440,Z3506,Z3506⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4988 u76 76) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1972,(R (R (R Z5582 u23 23) u87 87) u126 126),Z1972,Z1972⟩,⟨Z2779,Z6788,Z2779,Z2779⟩,⟨Z3825,Z7614,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4418 u23 23) u87 87),Z161,Z161⟩,⟨Z1316,(R Z5277 u79 79),Z1316,Z1316⟩,⟨Z2201,(R Z5743 u112 112),Z2201,Z2201⟩,⟨(R (R Z2994 u90 90) u126 126),Z6967,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z455,(R (R (R Z4794 u72 72) u84 84) u112 112),Z455,Z455⟩,⟨Z1507,(R Z5407 u84 84),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5868 u112 112) u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3267 64),Z7223,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z907,(R (R Z4894 u72 72) u112 112),Z907,Z907⟩,⟨(R u107 Z1818 107),(R (R (R Z5509 u23 23) u87 87) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z6426,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3587,Z7464,Z3587,Z3587⟩⟩,⟨⟨Z1108,(R Z5022 u76 76),Z1108,Z1108⟩,⟨Z1993,(R Z5628 u90 90),Z1993,Z1993⟩,⟨Z2819,Z6819,Z2819,Z2819⟩,⟨(R (R Z3988 u72 72) u84 84),Z7653,(R (R Z3988 u72 72) u84 84),(R (R Z3988 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4114 u76 76) u126 126),Z7734,(R u65 Z26 65)⟩,⟨Z1135,(R (R Z5052 u76 76) u126 126),Z1135,Z1135⟩,⟨Z2049,(R (R Z5652 u90 90) u126 126),Z2049,Z2049⟩,⟨Z2853,Z6853,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z232 65),Z4618,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z5314 u84 84) u90 90),Z1383,Z1383⟩,⟨(R u107 Z2236 107),(R Z5805 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3063 64),Z7004,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4820 u23 23) u72 72) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1584,(R (R (R Z5429 u23 23) u87 87) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2511 113),Z6054,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,Z7398,Z3380,Z3380⟩⟩,⟨⟨Z992,(R (R Z4944 u76 76) u84 84),Z992,Z992⟩,⟨Z1876,(R (R (R Z5540 u23 23) u87 87) u126 126),Z1876,Z1876⟩,⟨Z2681,Z6590,Z2681,Z2681⟩,⟨Z3691,Z7533,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4260 u23 23) u84 84) u87 87),Z7783,(R u1 Z45 1)⟩,⟨Z1220,(R Z5218 u79 79),Z1220,Z1220⟩,⟨Z2065,(R Z5698 u112 112),Z2065,Z2065⟩,⟨Z2885,Z6906,Z2885,Z2885⟩⟩,⟨⟨Z300,Z4720,Z300,Z300⟩,⟨Z1415,(R (R Z5344 u84 84) u90 90),Z1415,Z1415⟩,⟨(R u107 Z2276 107),Z5836,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3104 u128 128),Z7098,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4847 u72 72) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u96 Z1662 96),Z5453,(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u49 Z2527 49),Z6296,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z7420,Z3465,Z3465⟩⟩,⟨⟨Z1008,(R (R (R Z4968 u23 23) u76 76) u87 87),Z1008,Z1008⟩,⟨(R u109 Z1924 109),(R (R Z5569 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2749,Z6743,Z2749,Z2749⟩,⟨Z3793,Z7588,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4376 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1302 u90 90),(R (R (R Z5245 u79 79) u90 90) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5728,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2953,Z6944,Z2953,Z2953⟩⟩,⟨⟨Z366,(R (R (R Z4768 u72 72) u79 79) u84 84),Z366,Z366⟩,⟨Z1468,(R Z5386 u84 84),Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z5856 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7142,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4878 u72 72) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R Z5489 u112 112),Z1770,Z1770⟩,⟨Z2574,Z6364,Z2574,Z2574⟩,⟨Z3545,Z7447,Z3545,Z3545⟩⟩,⟨⟨Z1096,(R Z4993 u76 76),Z1096,Z1096⟩,⟨Z1979,(R (R (R Z5586 u23 23) u87 87) u126 126),Z1979,Z1979⟩,⟨(R Z2784 u126 126),Z6796,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3848,Z7628,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4464 u90 90) u126 126),Z166,Z166⟩,⟨Z1320,(R Z5291 u79 79),Z1320,Z1320⟩,⟨Z2205,Z5747,Z2205,Z2205⟩,⟨(R (R Z2998 u90 90) u126 126),Z6972,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z483,(R (R Z4798 u72 72) u84 84),Z483,Z483⟩,⟨Z1515,(R (R Z5411 u84 84) u112 112),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5872 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3275 64),Z7234,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4898 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1830 107),(R (R (R (R Z5516 u23 23) u87 87) u90 90) u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2650,Z6442,Z2650,Z2650⟩,⟨Z3601,Z7483,Z3601,Z3601⟩⟩,⟨⟨Z1112,(R (R Z5031 u76 76) u112 112),Z1112,Z1112⟩,⟨Z1997,(R Z5635 u90 90),Z1997,Z1997⟩,⟨(R Z2836 u87 87),Z6824,(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R Z4008 u72 72),Z7657,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4048 u72 72),Z7682,(R u1 Z4 1)⟩,⟨Z1123,(R (R Z5040 u76 76) u126 126),Z1123,Z1123⟩,⟨Z2021,(R Z5640 u90 90),Z2021,Z2021⟩,⟨Z2841,Z6839,Z2841,Z2841⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4504,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1325,(R (R Z5303 u79 79) u112 112),Z1325,Z1325⟩,⟨(R u43 Z2223 43),(R Z5752 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),Z6982,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4804 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1526,(R Z5416 u84 84),Z1526,Z1526⟩,⟨(R u49 Z2491 49),Z5996,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4903 u72 72) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,(R (R Z5521 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2662,Z6478,Z2662,Z2662⟩,⟨Z3620,Z7497,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4194 u79 79),Z7739,(R u65 Z32 65)⟩,⟨Z1140,(R (R (R (R Z5194 u23 23) u79 79) u84 84) u87 87),Z1140,Z1140⟩,⟨Z2054,(R Z5678 u126 126),Z2054,Z2054⟩,⟨Z2859,Z6863,Z2859,Z2859⟩⟩,⟨⟨Z263,(R Z4666 u126 126),Z263,Z263⟩,⟨Z1391,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1391,Z1391⟩,⟨(R u43 Z2243 43),(R Z5814 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3082,Z7027,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4825 u23 23) u72 72) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u96 Z1599 96),(R Z5435 u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2516 113),Z6086,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3415,Z7406,Z3415,Z3415⟩⟩,⟨⟨Z997,(R (R Z4951 u76 76) u84 84),Z997,Z997⟩,⟨Z1882,(R (R Z5555 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u113 Z2712 113),Z6721,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3735,Z7542,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4296 u84 84) u112 112),Z7789,(R u65 Z66 65)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (R Z5224 u23 23) u79 79) u87 87),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2072,(R Z5703 u126 126),Z2072,Z2072⟩,⟨(R Z2892 u128 128),Z6932,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4730 u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1423,(R (R Z5351 u84 84) u90 90),Z1423,Z1423⟩,⟨(R u45 Z2311 45),(R Z5843 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),Z7109,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4855 u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5460,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z6306,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,Z7426,Z3493,Z3493⟩⟩,⟨⟨(R Z1065 u23 23),(R (R (R Z4976 u23 23) u76 76) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,(R (R (R Z5575 u23 23) u87 87) u126 126),Z1943,Z1943⟩,⟨Z2757,Z6760,Z2757,Z2757⟩,⟨Z3811,Z7597,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4402 u23 23) u87 87) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1309,(R (R Z5256 u79 79) u126 126),Z1309,Z1309⟩,⟨Z2155,Z5734,Z2155,Z2155⟩,⟨Z2965,Z6960,Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R (R Z4782 u72 72) u79 79) u126 126),Z406,Z406⟩,⟨Z1495,(R Z5394 u84 84),Z1495,Z1495⟩,⟨(R u45 Z2331 45),Z5861,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3258 u128 128),Z7192,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4885 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z5499 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2602 113),Z6404,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3557,Z7454,Z3557,Z3557⟩⟩,⟨⟨Z1101,(R Z5003 u76 76),Z1101,Z1101⟩,⟨Z1985,(R (R Z5603 u90 90) u112 112),Z1985,Z1985⟩,⟨(R Z2809 u23 23),Z6802,(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3874,Z7641,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4068 u23 23) u76 76) u87 87),Z7693,(R u65 Z19 65)⟩,⟨Z1127,(R Z5044 u76 76),Z1127,Z1127⟩,⟨Z2038,(R (R (R Z5645 u90 90) u112 112) u126 126),Z2038,Z2038⟩,⟨(R u64 Z2845 64),Z6844,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4536 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R Z5307 u79 79),Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z5793,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z6994,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4812 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1541 u32 32),(R (R Z5420 u23 23) u87 87),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u49 Z2496 49),Z6008,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,Z7257,Z3328,Z3328⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R Z4932 u76 76) u79 79) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1863,(R (R (R Z5530 u23 23) u87 87) u126 126),Z1863,Z1863⟩,⟨Z2671,Z6556,Z2671,Z2671⟩,⟨Z3637,Z7507,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u79 79),Z7772,(R u1 Z37 1)⟩,⟨Z1144,(R (R (R Z5208 u23 23) u79 79) u87 87),Z1144,Z1144⟩,⟨Z2058,(R Z5688 u112 112),Z2058,Z2058⟩,⟨Z2870,Z6872,Z2870,Z2870⟩⟩,⟨⟨(R Z273 u14 14),Z4692,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1400,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R Z5821 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3094,Z7041,Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4834 u72 72) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z5440 u90 90),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2520 113),Z6136,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3433,Z7413,Z3433,Z3433⟩⟩,⟨⟨Z1001,(R Z4959 u76 76),Z1001,Z1001⟩,⟨Z1886,(R (R Z5560 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u113 Z2719 113),Z6727,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3759,Z7572,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4310 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,(R (R (R Z5234 u23 23) u79 79) u87 87),Z1254,Z1254⟩,⟨Z2087,(R Z5707 u126 126),Z2087,Z2087⟩,⟨(R u113 Z2924 113),Z6936,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,(R (R Z4740 u72 72) u76 76),Z354,Z354⟩,⟨(R Z1434 u32 32),(R Z5362 u84 84),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2316 109),Z5849,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),Z7128,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4868 u72 72),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1731,Z5474,Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z6314,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z7432,Z3500,Z3500⟩⟩,⟨⟨Z1077,(R (R Z4982 u76 76) u90 90),Z1077,Z1077⟩,⟨Z1959,(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),Z1959,Z1959⟩,⟨Z2772,Z6782,Z2772,Z2772⟩,⟨Z3818,Z7601,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4412 u23 23) u87 87),Z158,Z158⟩,⟨Z1313,(R Z5265 u79 79),Z1313,Z1313⟩,⟨Z2195,Z5739,Z2195,Z2195⟩,⟨Z2975,Z6964,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4791 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,(R (R Z5401 u84 84) u126 126),Z1499,Z1499⟩,⟨(R u109 Z2360 109),(R Z5865 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z7206,Z3263,Z3263⟩⟩,⟨⟨Z904,(R Z4891 u72 72),Z904,Z904⟩,⟨Z1782,(R Z5504 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2612 113),Z6416,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,Z7458,Z3575,Z3575⟩⟩,⟨⟨Z1105,(R Z5009 u76 76),Z1105,Z1105⟩,⟨Z1990,(R Z5624 u90 90),Z1990,Z1990⟩,⟨Z2815,Z6812,Z2815,Z2815⟩,⟨Z3885,Z7648,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4104 u76 76) u112 112),Z7706,(R u65 Z23 65)⟩,⟨Z1132,(R (R (R Z5049 u76 76) u112 112) u126 126),Z1132,Z1132⟩,⟨Z2046,(R Z5649 u90 90),Z2046,Z2046⟩,⟨(R u64 Z2849 64),Z6850,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4604 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R Z5311 u79 79),Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z5799,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3047,Z7001,Z3047,Z3047⟩⟩,⟨⟨Z579,(R (R (R Z4817 u23 23) u72 72) u87 87),Z579,Z579⟩,⟨(R u78 Z1553 78),(R (R (R Z5426 u23 23) u87 87) u112 112),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2508 113),Z6044,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4936 u76 76) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,(R (R (R Z5537 u23 23) u87 87) u112 112),Z1873,Z1873⟩,⟨(R Z2678 u84 84),Z6584,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3680,Z7527,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4250 u79 79),Z7778,(R u1 Z42 1)⟩,⟨Z1201,(R Z5215 u79 79),Z1201,Z1201⟩,⟨Z2062,(R Z5693 u112 112),Z2062,Z2062⟩,⟨Z2878,Z6902,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4704 u112 112) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,(R (R (R (R Z5338 u23 23) u84 84) u87 87) u126 126),Z1410,Z1410⟩,⟨(R u43 Z2252 43),(R Z5833 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3101 u128 128),Z7078,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4838 u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1656 96),(R Z5449 u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2524 49),Z6196,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7417,Z3462,Z3462⟩⟩,⟨⟨Z1005,(R (R Z4964 u76 76) u126 126),Z1005,Z1005⟩,⟨Z1890,(R (R Z5565 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2731,Z6738,Z2731,Z2731⟩,⟨Z3764,Z7578,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4362 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1279,(R (R (R Z5242 u79 79) u90 90) u112 112),Z1279,Z1279⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5723 u126 126),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u113 Z2937 113),Z6941,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z360,(R (R Z4747 u72 72) u76 76),Z360,Z360⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R Z5371 u84 84) u126 126),(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2323 109),(R Z5853 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3173 64),Z7139,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4874 u72 72) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R Z5479 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6336,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,Z7442,Z3517,Z3517⟩⟩,⟨⟨Z1093,(R (R (R Z4989 u76 76) u90 90) u126 126),Z1093,Z1093⟩,⟨Z1973,(R (R Z5583 u23 23) u87 87),Z1973,Z1973⟩,⟨(R Z2781 u126 126),Z6789,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3830,Z7619,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4420 u23 23) u87 87),Z162,Z162⟩,⟨Z1317,(R (R Z5283 u79 79) u126 126),Z1317,Z1317⟩,⟨Z2202,(R Z5744 u112 112),Z2202,Z2202⟩,⟨(R (R Z2995 u90 90) u126 126),Z6968,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4795 u72 72) u84 84),Z459,Z459⟩,⟨Z1510,(R (R Z5408 u84 84) u112 112),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5869 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3269 64),Z7227,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z908,(R (R Z4895 u72 72) u112 112),Z908,Z908⟩,⟨(R u107 Z1819 107),(R (R (R Z5510 u23 23) u87 87) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z6430,Z2626,Z2626⟩,⟨Z3591,Z7475,Z3591,Z3591⟩⟩,⟨⟨Z1109,(R Z5023 u76 76),Z1109,Z1109⟩,⟨Z1994,(R (R Z5630 u90 90) u126 126),Z1994,Z1994⟩,⟨Z2821,Z6820,Z2821,Z2821⟩,⟨(R (R (R Z3994 u23 23) u72 72) u87 87),Z7654,(R (R (R Z3994 u23 23) u72 72) u87 87),(R (R (R Z3994 u23 23) u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4116 u76 76) u126 126),Z7735,(R u65 Z27 65)⟩,⟨Z1136,(R Z5053 u76 76),Z1136,Z1136⟩,⟨Z2050,Z5654,Z2050,Z2050⟩,⟨(R u64 Z2854 64),Z6854,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4638,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,(R Z5316 u84 84),Z1387,Z1387⟩,⟨(R u107 Z2238 107),Z5806,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3065 64),Z7005,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z4821 u23 23) u72 72) u87 87) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1585,(R (R Z5430 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u113 Z2512 113),Z6056,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z7399,Z3382,Z3382⟩⟩,⟨⟨Z993,(R (R Z4946 u76 76) u84 84),Z993,Z993⟩,⟨Z1877,(R (R Z5541 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,Z7534,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4270 u84 84),Z7784,(R u65 Z62 65)⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R Z5220 u79 79) u126 126),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2066,(R Z5699 u112 112),Z2066,Z2066⟩,⟨(R Z2887 u128 128),Z6907,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z309,(R Z4722 u126 126),Z309,Z309⟩,⟨Z1416,(R (R Z5346 u84 84) u90 90),Z1416,Z1416⟩,⟨(R u45 Z2299 45),(R Z5837 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7100,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4848 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u96 (R u80 Z1663 80) 96),Z5455,(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨(R u49 Z2528 49),Z6298,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,Z7421,Z3467,Z3467⟩⟩,⟨⟨Z1009,(R (R (R Z4970 u23 23) u76 76) u87 87),Z1009,Z1009⟩,⟨(R u109 Z1925 109),(R (R (R Z5570 u23 23) u87 87) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2750,Z6753,Z2750,Z2750⟩,⟨Z3794,Z7589,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4378 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1304 u90 90),(R (R Z5246 u79 79) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5729,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2956,Z6946,Z2956,Z2956⟩⟩,⟨⟨Z369,(R (R Z4769 u72 72) u79 79),Z369,Z369⟩,⟨Z1471,(R (R Z5388 u84 84) u126 126),Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z5857,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4879 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R Z5494 u112 112),Z1771,Z1771⟩,⟨Z2575,Z6366,Z2575,Z2575⟩,⟨Z3546,Z7448,Z3546,Z3546⟩⟩,⟨⟨Z1097,(R (R Z4997 u76 76) u112 112),Z1097,Z1097⟩,⟨Z1981,(R (R Z5593 u90 90) u112 112),Z1981,Z1981⟩,⟨(R Z2785 u126 126),Z6797,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3854,Z7633,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z167,(R Z4466 u90 90),Z167,Z167⟩,⟨Z1321,(R Z5294 u79 79),Z1321,Z1321⟩,⟨Z2206,(R Z5748 u126 126),Z2206,Z2206⟩,⟨Z2999,Z6973,Z2999,Z2999⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R Z4799 u23 23) u72 72) u87 87),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1516,(R Z5412 u84 84),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5972,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u64 Z3276 64),Z7236,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z4899 u72 72) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1833,(R (R (R Z5517 u23 23) u87 87) u90 90),Z1833,Z1833⟩,⟨Z2651,Z6456,Z2651,Z2651⟩,⟨Z3602,Z7484,Z3602,Z3602⟩⟩,⟨⟨Z1113,(R Z5032 u76 76),Z1113,Z1113⟩,⟨Z2006,(R (R Z5636 u90 90) u126 126),Z2006,Z2006⟩,⟨(R Z2837 u87 87),Z6825,(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R Z4040 u72 72),Z7658,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4060 u76 76) u84 84),Z7683,(R u1 Z7 1)⟩,⟨Z1124,(R Z5041 u76 76),Z1124,Z1124⟩,⟨Z2025,(R (R Z5641 u90 90) u126 126),Z2025,Z2025⟩,⟨(R u64 Z2842 64),Z6840,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4506 u126 126),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1326,(R (R Z5304 u79 79) u112 112),Z1326,Z1326⟩,⟨(R u43 Z2224 43),Z5789,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3031 107),Z6988,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z512,(R Z4807 u72 72),Z512,Z512⟩,⟨Z1528,(R (R Z5417 u84 84) u126 126),Z1528,Z1528⟩,⟨(R u49 Z2492 49),Z6005,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z7248,Z3320,Z3320⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4922 u76 76) u79 79),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,(R (R Z5525 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2665,Z6480,Z2665,Z2665⟩,⟨Z3632,Z7502,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4196 u79 79),Z7750,(R u65 Z34 65)⟩,⟨Z1141,(R (R (R Z5195 u79 79) u84 84) u90 90),Z1141,Z1141⟩,⟨Z2055,Z5683,Z2055,Z2055⟩,⟨(R u64 Z2860 64),Z6869,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4668 u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1394,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1394,Z1394⟩,⟨(R u43 Z2244 43),Z5815,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3087,Z7029,Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4827 u72 72) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 Z1602 96),(R Z5436 u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2517 113),Z6088,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,Z7407,Z3417,Z3417⟩⟩,⟨⟨Z998,(R Z4954 u76 76),Z998,Z998⟩,⟨Z1883,(R (R (R Z5557 u23 23) u87 87) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2713 113),Z6722,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,Z7567,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4304 u84 84),Z7791,(R u65 Z67 65)⟩,⟨(R Z1227 u32 32),(R (R (R (R Z5230 u23 23) u79 79) u87 87) u112 112),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2076,Z5704,Z2076,Z2076⟩,⟨Z2893,Z6933,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4732 u126 126),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1427,(R (R Z5358 u84 84) u112 112),Z1427,Z1427⟩,⟨(R u45 Z2312 45),(R Z5846 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),Z7111,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4856 u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5462 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z6308,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,Z7428,Z3495,Z3495⟩⟩,⟨⟨Z1067,(R (R (R (R Z4977 u23 23) u76 76) u87 87) u126 126),Z1067,Z1067⟩,⟨Z1950,(R (R Z5576 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2759,Z6779,Z2759,Z2759⟩,⟨Z3813,Z7598,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4404 u23 23) u87 87) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1310,(R Z5257 u79 79),Z1310,Z1310⟩,⟨Z2175,(R Z5736 u126 126),Z2175,Z2175⟩,⟨Z2968,Z6961,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4783 u72 72) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1496,(R (R Z5395 u84 84) u126 126),Z1496,Z1496⟩,⟨(R u45 Z2332 45),(R Z5862 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3260 u128 128),Z7193,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5500 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3569,Z7455,Z3569,Z3569⟩⟩,⟨⟨Z1102,(R Z5006 u76 76),Z1102,Z1102⟩,⟨Z1986,(R Z5607 u90 90),Z1986,Z1986⟩,⟨(R Z2810 u23 23),Z6808,(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3875,Z7643,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u76 76),Z7695,(R u65 Z20 65)⟩,⟨Z1128,(R (R Z5045 u76 76) u126 126),Z1128,Z1128⟩,⟨Z2041,(R (R Z5646 u90 90) u112 112),Z2041,Z2041⟩,⟨Z2846,Z6845,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z200 1),(R Z4546 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,(R (R Z5308 u79 79) u126 126),Z1361,Z1361⟩,⟨(R u107 Z2228 107),(R Z5794 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z6996,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z4813 u23 23) u72 72) u87 87) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R Z5423 u23 23) u87 87),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,Z7258,Z3339,Z3339⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4933 u76 76) u79 79),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1866,(R (R Z5531 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2675,Z6578,Z2675,Z2675⟩,⟨Z3639,Z7522,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4244 u79 79),Z7774,(R u1 Z38 1)⟩,⟨Z1145,(R (R Z5209 u79 79) u90 90),Z1145,Z1145⟩,⟨Z2059,Z5689,Z2059,Z2059⟩,⟨Z2872,Z6886,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z281 78),(R Z4696 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1407,(R (R (R (R Z5335 u23 23) u84 84) u87 87) u112 112),Z1407,Z1407⟩,⟨(R u43 Z2248 43),(R Z5828 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3098,Z7044,Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4835 u72 72) u90 90),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u96 Z1652 96),(R (R Z5441 u90 90) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2521 113),Z6174,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7414,Z3434,Z3434⟩⟩,⟨⟨Z1002,(R Z4960 u76 76),Z1002,Z1002⟩,⟨Z1887,(R (R (R Z5561 u23 23) u87 87) u112 112),Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z6733,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3760,Z7573,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4314 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1255,(R (R Z5235 u79 79) u90 90),Z1255,Z1255⟩,⟨(R Z2096 u112 112),Z5718,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2928 113),Z6937,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z356,(R (R Z4743 u72 72) u76 76),Z356,Z356⟩,⟨(R Z1435 u32 32),(R Z5364 u84 84),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2317 109),(R Z5850 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3153 u126 126),Z7131,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4869 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,Z5475,Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z6316,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,Z7434,Z3501,Z3501⟩⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z4986 u76 76) u90 90) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1961,(R (R (R Z5580 u23 23) u87 87) u112 112),Z1961,Z1961⟩,⟨Z2773,Z6784,Z2773,Z2773⟩,⟨Z3820,Z7602,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4414 u23 23) u87 87) u126 126),Z159,Z159⟩,⟨Z1314,(R (R Z5266 u79 79) u126 126),Z1314,Z1314⟩,⟨Z2197,(R Z5741 u126 126),Z2197,Z2197⟩,⟨Z2986,Z6965,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4792 u72 72) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z5402 u84 84),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5866 u112 112) u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3265 64),Z7215,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z905,(R (R Z4892 u72 72) u126 126),Z905,Z905⟩,⟨(R u43 Z1789 43),Z5505,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z6418,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3578,Z7459,Z3578,Z3578⟩⟩,⟨⟨Z1106,(R (R Z5010 u76 76) u126 126),Z1106,Z1106⟩,⟨Z1991,(R Z5626 u90 90),Z1991,Z1991⟩,⟨Z2816,Z6814,Z2816,Z2816⟩,⟨Z3886,Z7650,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4108 u76 76),Z7728,(R u65 Z24 65)⟩,⟨Z1133,(R (R Z5050 u76 76) u112 112),Z1133,Z1133⟩,⟨Z2047,(R (R Z5650 u90 90) u126 126),Z2047,Z2047⟩,⟨Z2850,Z6851,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z226 65),(R Z4614 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1381,(R (R Z5312 u79 79) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2233 107),(R Z5800 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,Z7002,Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4818 u23 23) u72 72) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R Z5427 u23 23) u87 87),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u113 Z2509 113),Z6050,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7263,Z3375,Z3375⟩⟩,⟨⟨Z990,(R (R (R (R Z4938 u23 23) u76 76) u84 84) u87 87),Z990,Z990⟩,⟨Z1874,(R (R Z5538 u23 23) u87 87),Z1874,Z1874⟩,⟨(R Z2679 u84 84),Z6586,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3683,Z7531,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4252 u79 79),Z7779,(R u1 Z43 1)⟩,⟨Z1213,(R Z5216 u79 79),Z1213,Z1213⟩,⟨Z2063,Z5694,Z2063,Z2063⟩,⟨Z2879,Z6904,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z293 78),(R Z4708 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1411,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1411,Z1411⟩,⟨(R u107 Z2270 107),Z5834,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3102,Z7086,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4844 u72 72) u112 112),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 (R u80 Z1657 80) 96),Z5450,(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨(R u49 Z2525 49),Z6200,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,Z7418,Z3463,Z3463⟩⟩,⟨⟨Z1006,(R Z4965 u76 76),Z1006,Z1006⟩,⟨(R u45 Z1892 45),(R (R Z5566 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z6739,Z2734,Z2734⟩,⟨Z3765,Z7580,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4370 u23 23) u87 87) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1293,(R (R Z5243 u79 79) u90 90),Z1293,Z1293⟩,⟨(R (R Z2100 u72 72) u112 112),Z5724,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2942,Z6942,Z2942,Z2942⟩⟩,⟨⟨Z363,(R (R (R Z4749 u72 72) u76 76) u126 126),Z363,Z363⟩,⟨Z1466,(R Z5384 u84 84),Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R Z5854 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3174 64),Z7140,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z750,(R Z4875 u72 72),Z750,Z750⟩,⟨Z1768,(R Z5483 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3519,Z7444,Z3519,Z3519⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z4990 u76 76) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1975,(R (R (R Z5584 u23 23) u87 87) u126 126),Z1975,Z1975⟩,⟨(R Z2782 u126 126),Z6791,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3845,Z7623,Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z164,(R Z4422 u90 90),Z164,Z164⟩,⟨Z1318,(R Z5284 u79 79),Z1318,Z1318⟩,⟨Z2203,(R (R Z5745 u112 112) u126 126),Z2203,Z2203⟩,⟨(R Z2996 u90 90),Z6969,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z475,(R (R Z4796 u72 72) u84 84),Z475,Z475⟩,⟨Z1513,(R (R Z5409 u84 84) u112 112),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5870,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3270 64),Z7228,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R Z4896 u72 72) u112 112) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u107 Z1827 107),(R (R (R Z5513 u23 23) u87 87) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩,⟨Z3598,Z7479,Z3598,Z3598⟩⟩,⟨⟨Z1110,(R (R Z5027 u76 76) u126 126),Z1110,Z1110⟩,⟨Z1995,(R Z5631 u90 90),Z1995,Z1995⟩,⟨Z2830,Z6821,Z2830,Z2830⟩,⟨(R (R (R Z3996 u23 23) u72 72) u87 87),Z7655,(R (R (R Z3996 u23 23) u72 72) u87 87),(R (R (R Z3996 u23 23) u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4118 u76 76),Z7736,(R u65 Z28 65)⟩,⟨Z1137,(R (R Z5054 u76 76) u126 126),Z1137,Z1137⟩,⟨Z2051,(R Z5658 u112 112),Z2051,Z2051⟩,⟨(R u64 Z2855 64),Z6857,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4640,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,(R Z5323 u84 84),Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R (R Z5809 u112 112) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,Z7006,Z3067,Z3067⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4822 u23 23) u72 72) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1588,(R Z5431 u90 90),Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z6064,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,Z7401,Z3392,Z3392⟩⟩,⟨⟨Z994,(R (R (R Z4947 u76 76) u84 84) u112 112),Z994,Z994⟩,⟨Z1879,(R (R Z5551 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6682,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,Z7535,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4280 u84 84),Z7785,(R u65 Z63 65)⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z5221 u79 79),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2067,(R (R Z5700 u112 112) u126 126),Z2067,Z2067⟩,⟨(R Z2888 u128 128),Z6908,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4724 u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1417,(R (R (R Z5347 u84 84) u90 90) u112 112),Z1417,Z1417⟩,⟨(R u45 Z2301 45),Z5840,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3108 45),Z7101,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4850 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u96 (R u80 Z1665 80) 96),Z5457,(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨(R u49 Z2529 49),Z6300,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z7423,Z3488,Z3488⟩⟩,⟨⟨Z1042,(R (R (R Z4972 u23 23) u76 76) u87 87),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R (R Z5571 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,Z6755,Z2754,Z2754⟩,⟨Z3799,Z7590,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4380 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1305 u90 90),(R Z5247 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5730 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2958,Z6949,Z2958,Z2958⟩⟩,⟨⟨Z372,(R (R (R (R Z4770 u23 23) u72 72) u79 79) u87 87),Z372,Z372⟩,⟨Z1477,(R Z5389 u84 84),Z1477,Z1477⟩,⟨(R u109 Z2328 109),(R Z5858 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3220 64),Z7189,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4880 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5495,Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6368,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,Z7449,Z3547,Z3547⟩⟩,⟨⟨Z1098,(R Z4998 u76 76),Z1098,Z1098⟩,⟨Z1982,(R Z5594 u90 90),Z1982,Z1982⟩,⟨(R Z2786 u126 126),Z6798,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3861,Z7634,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4496 u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R Z5297 u79 79),Z1322,Z1322⟩,⟨(R u43 Z2212 43),Z5749,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3005 43),Z6977,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4800 u72 72) u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1517,(R (R Z5413 u84 84) u126 126),Z1517,Z1517⟩,⟨(R u64 Z2449 64),Z5978,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3278 64),Z7238,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4900 u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,(R (R (R Z5518 u23 23) u87 87) u90 90),Z1837,Z1837⟩,⟨Z2652,Z6458,Z2652,Z2652⟩,⟨Z3606,Z7491,Z3606,Z3606⟩⟩,⟨⟨Z1114,(R (R Z5034 u76 76) u126 126),Z1114,Z1114⟩,⟨Z2008,(R Z5637 u90 90),Z2008,Z2008⟩,⟨(R Z2838 u87 87),Z6830,(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨(R (R Z4042 u72 72) u126 126),Z7663,(R (R Z4042 u72 72) u126 126),(R (R Z4042 u72 72) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4062 u76 76),Z7688,(R u1 Z8 1)⟩,⟨Z1125,(R (R Z5042 u76 76) u112 112),Z1125,Z1125⟩,⟨Z2029,(R (R Z5643 u90 90) u112 112),Z2029,Z2029⟩,⟨Z2843,Z6842,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4518,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1327,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R Z5791 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),Z6990,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4808 u72 72) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1537,(R (R (R Z5418 u23 23) u87 87) u90 90),Z1537,Z1537⟩,⟨(R u49 Z2494 49),Z6006,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3322,Z7253,Z3322,Z3322⟩⟩,⟨⟨Z960,(R (R (R Z4924 u76 76) u79 79) u90 90),Z960,Z960⟩,⟨Z1859,(R (R (R Z5527 u23 23) u87 87) u112 112),Z1859,Z1859⟩,⟨Z2666,Z6534,Z2666,Z2666⟩,⟨Z3633,Z7503,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z4212 u79 79),Z7759,Z35⟩,⟨Z1142,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1142,Z1142⟩,⟨Z2056,(R Z5685 u126 126),Z2056,Z2056⟩,⟨Z2867,Z6870,Z2867,Z2867⟩⟩,⟨⟨Z270,(R Z4688 u126 126),Z270,Z270⟩,⟨Z1395,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1395,Z1395⟩,⟨(R u43 Z2245 43),(R Z5816 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3092,Z7032,Z3092,Z3092⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4831 u72 72) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 Z1605 96),(R (R Z5438 u90 90) u112 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2518 113),Z6118,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,Z7411,Z3418,Z3418⟩⟩,⟨⟨Z999,(R Z4955 u76 76),Z999,Z999⟩,⟨Z1884,(R (R Z5558 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3756,Z7568,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4306 u84 84) u126 126),Z7792,(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z5232 u23 23) u79 79) u87 87),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2078,(R Z5705 u126 126),Z2078,Z2078⟩,⟨(R u49 Z2898 49),Z6934,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z4736 u72 72) u76 76),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1429,(R Z5359 u84 84),Z1429,Z1429⟩,⟨(R u109 Z2314 109),Z5847,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),Z7116,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4857 u72 72) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5463,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z6310,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z7429,Z3496,Z3496⟩⟩,⟨⟨(R Z1068 u23 23),(R (R (R Z4978 u23 23) u76 76) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,(R (R (R Z5577 u23 23) u87 87) u112 112),Z1955,Z1955⟩,⟨Z2763,Z6780,Z2763,Z2763⟩,⟨Z3816,Z7599,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4406 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,(R Z5260 u79 79),Z1311,Z1311⟩,⟨Z2176,Z5737,Z2176,Z2176⟩,⟨Z2971,Z6962,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z4785 u23 23) u72 72) u84 84) u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1497,(R Z5396 u84 84),Z1497,Z1497⟩,⟨(R u45 Z2334 45),(R Z5863 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3261 u128 128),Z7198,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4887 u72 72) u126 126),Z883,Z883⟩,⟨Z1780,(R (R Z5501 u112 112) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2604 113),Z6410,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,Z7456,Z3572,Z3572⟩⟩,⟨⟨Z1103,(R (R Z5007 u76 76) u112 112),Z1103,Z1103⟩,⟨Z1988,(R (R Z5620 u90 90) u112 112),Z1988,Z1988⟩,⟨(R Z2811 u23 23),Z6809,(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z3880,Z7646,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u76 76),Z7697,(R u65 Z21 65)⟩,⟨Z1130,(R (R Z5047 u76 76) u112 112),Z1130,Z1130⟩,⟨Z2043,(R Z5647 u90 90),Z2043,Z2043⟩,⟨Z2847,Z6848,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z206 1),(R Z4548 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,(R Z5309 u79 79),Z1362,Z1362⟩,⟨(R u107 Z2229 107),Z5795,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z6997,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4814 u23 23) u72 72) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1547 96),(R (R Z5424 u23 23) u87 87),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2506 113),Z6036,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4934 u76 76) u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1869,(R (R Z5533 u23 23) u87 87),Z1869,Z1869⟩,⟨(R Z2676 u84 84),Z6580,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3641,Z7525,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4246 u79 79) u126 126),Z7776,(R u1 Z39 1)⟩,⟨Z1146,(R Z5210 u79 79),Z1146,Z1146⟩,⟨Z2060,(R Z5691 u126 126),Z2060,Z2060⟩,⟨Z2873,Z6888,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z282 78),(R Z4700 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1408,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R (R Z5830 u112 112) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3099 u128 128),Z7069,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z4836 u72 72) u90 90) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u96 Z1653 96),Z5445,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2522,Z6176,Z2522,Z2522⟩,⟨Z3439,Z7415,Z3439,Z3439⟩⟩,⟨⟨Z1003,(R (R Z4961 u76 76) u112 112),Z1003,Z1003⟩,⟨Z1888,(R (R Z5562 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u113 Z2725 113),Z6734,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3761,Z7574,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,(R Z4350 u112 112),Z88,Z88⟩,⟨Z1276,(R (R Z5238 u79 79) u90 90),Z1276,Z1276⟩,⟨(R (R Z2097 u72 72) u112 112),Z5719,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u113 Z2930 113),Z6938,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z357,(R (R Z4745 u72 72) u76 76),Z357,Z357⟩,⟨Z1437,(R (R Z5368 u84 84) u112 112),Z1437,Z1437⟩,⟨(R u109 Z2319 109),Z5851,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3169 64),Z7137,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4870 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R Z5476 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6332,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,Z7435,Z3505,Z3505⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z4987 u76 76) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1962,(R (R Z5581 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2776,Z6787,Z2776,Z2776⟩,⟨Z3823,Z7603,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4416 u23 23) u87 87) u126 126),Z160,Z160⟩,⟨Z1315,(R Z5267 u79 79),Z1315,Z1315⟩,⟨Z2200,Z5742,Z2200,Z2200⟩,⟨(R Z2993 u126 126),Z6966,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4793 u72 72) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,(R (R Z5406 u84 84) u126 126),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5867 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3266 64),Z7219,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z906,(R Z4893 u72 72),Z906,Z906⟩,⟨(R u107 Z1815 107),(R Z5506 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z6422,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3585,Z7463,Z3585,Z3585⟩⟩,⟨⟨Z1107,(R Z5011 u76 76),Z1107,Z1107⟩,⟨Z1992,(R (R Z5627 u90 90) u112 112),Z1992,Z1992⟩,⟨Z2818,Z6818,Z2818,Z2818⟩,⟨Z3888,Z7652,Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u76 76),Z7733,(R u65 Z25 65)⟩,⟨Z1134,(R Z5051 u76 76),Z1134,Z1134⟩,⟨Z2048,(R Z5651 u90 90),Z2048,Z2048⟩,⟨(R u64 Z2851 64),Z6852,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4616 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z5801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3059 64),Z7003,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4819 u23 23) u72 72) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R (R Z5428 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,Z7288,Z3378,Z3378⟩⟩,⟨⟨Z991,(R (R (R Z4939 u76 76) u84 84) u90 90),Z991,Z991⟩,⟨Z1875,(R (R Z5539 u23 23) u87 87),Z1875,Z1875⟩,⟨(R Z2680 u84 84),Z6588,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3684,Z7532,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4258 u23 23) u84 84) u87 87),Z7782,(R u1 Z44 1)⟩,⟨Z1217,(R (R Z5217 u79 79) u112 112),Z1217,Z1217⟩,⟨Z2064,(R Z5696 u126 126),Z2064,Z2064⟩,⟨Z2882,Z6905,Z2882,Z2882⟩⟩,⟨⟨(R Z296 u72 72),(R Z4716 u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R (R Z5343 u84 84) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2271 107),(R Z5835 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3103 u128 128),Z7097,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4845 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u96 (R u80 Z1659 80) 96),(R Z5452 u126 126),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨(R u49 Z2526 49),Z6212,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,Z7419,Z3464,Z3464⟩⟩,⟨⟨Z1007,(R (R (R (R Z4966 u23 23) u76 76) u87 87) u90 90),Z1007,Z1007⟩,⟨(R u109 Z1918 109),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2748,Z6742,Z2748,Z2748⟩,⟨Z3767,Z7584,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4374 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1301 u90 90),(R (R Z5244 u79 79) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2101 u72 72) u112 112),Z5725,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2946,Z6943,Z2946,Z2946⟩⟩,⟨⟨Z365,(R (R Z4750 u72 72) u76 76),Z365,Z365⟩,⟨Z1467,(R (R Z5385 u84 84) u112 112),Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R (R Z5855 u112 112) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,Z7141,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4876 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z5488,Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z6356,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3521,Z7445,Z3521,Z3521⟩⟩,⟨⟨Z1095,(R Z4991 u76 76),Z1095,Z1095⟩,⟨Z1976,(R (R Z5585 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2783,Z6794,Z2783,Z2783⟩,⟨Z3847,Z7627,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4452 u90 90) u112 112),Z165,Z165⟩,⟨Z1319,(R (R Z5290 u79 79) u126 126),Z1319,Z1319⟩,⟨Z2204,(R Z5746 u112 112),Z2204,Z2204⟩,⟨(R (R Z2997 u90 90) u126 126),Z6971,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R Z4797 u72 72) u84 84) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1514,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5871 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3272 64),Z7229,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z4897 u72 72) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u107 Z1828 107),(R (R (R Z5514 u23 23) u87 87) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,Z6438,Z2649,Z2649⟩,⟨Z3599,Z7481,Z3599,Z3599⟩⟩,⟨⟨Z1111,(R Z5028 u76 76),Z1111,Z1111⟩,⟨Z1996,(R (R Z5633 u90 90) u112 112),Z1996,Z1996⟩,⟨(R Z2835 u87 87),Z6823,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4006 u72 72),Z7656,(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4120 u76 76),Z7737,(R u65 Z29 65)⟩,⟨Z1138,(R Z5055 u76 76),Z1138,Z1138⟩,⟨Z2052,Z5659,Z2052,Z2052⟩,⟨(R u64 Z2857 64),Z6859,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4644 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R (R (R (R Z5327 u23 23) u84 84) u87 87) u90 90),Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z5812 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3070 64),Z7007,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z618,(R (R (R Z4823 u23 23) u72 72) u87 87),Z618,Z618⟩,⟨Z1591,(R Z5432 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3399,Z7402,Z3399,Z3399⟩⟩,⟨⟨Z995,(R (R Z4948 u76 76) u84 84),Z995,Z995⟩,⟨Z1880,(R (R Z5552 u23 23) u87 87),Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z6716,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3713,Z7536,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u84 84),Z7787,(R u65 Z64 65)⟩,⟨(R Z1224 u23 23),(R (R (R (R Z5222 u23 23) u79 79) u87 87) u90 90),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2068,(R Z5701 u112 112),Z2068,Z2068⟩,⟨(R Z2890 u128 128),Z6913,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4726,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1421,(R (R Z5348 u84 84) u90 90),Z1421,Z1421⟩,⟨(R u45 Z2306 45),(R Z5841 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3115 45),Z7103,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4851 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u96 (R u80 Z1668 80) 96),Z5458,(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨(R u49 Z2530 49),Z6302,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z7424,Z3489,Z3489⟩⟩,⟨⟨(R Z1063 u23 23),(R (R (R (R Z4974 u23 23) u76 76) u87 87) u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1931 109),(R (R (R Z5572 u23 23) u87 87) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2755,Z6756,Z2755,Z2755⟩,⟨Z3800,Z7592,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4394 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1306,(R (R Z5253 u79 79) u112 112),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5731,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2959,Z6950,Z2959,Z2959⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4771 u72 72) u79 79) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1489,(R Z5391 u84 84),Z1489,Z1489⟩,⟨Z2329,Z5859,Z2329,Z2329⟩,⟨Z3237,Z7190,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4881 u72 72) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z5497 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z6384,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3551,Z7451,Z3551,Z3551⟩⟩,⟨⟨Z1099,(R (R Z5000 u76 76) u126 126),Z1099,Z1099⟩,⟨Z1983,(R Z5599 u90 90),Z1983,Z1983⟩,⟨Z2787,Z6800,Z2787,Z2787⟩,⟨Z3866,Z7635,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4498,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R (R Z5301 u79 79) u126 126),Z1323,Z1323⟩,⟨(R u43 Z2213 43),(R Z5750 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3009 43),Z6978,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4801 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1519,(R Z5414 u84 84),Z1519,Z1519⟩,⟨(R Z2457 u16 16),Z5984,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3281 64),Z7239,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z936,(R (R Z4901 u72 72) u126 126),Z936,Z936⟩,⟨Z1849,(R (R (R (R Z5519 u23 23) u87 87) u90 90) u126 126),Z1849,Z1849⟩,⟨Z2659,Z6460,Z2659,Z2659⟩,⟨Z3612,Z7492,Z3612,Z3612⟩⟩,⟨⟨Z1115,(R Z5038 u76 76),Z1115,Z1115⟩,⟨Z2018,(R (R Z5638 u90 90) u112 112),Z2018,Z2018⟩,⟨(R Z2839 u87 87),Z6833,(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R (R Z4044 u72 72) u126 126),Z7678,(R (R Z4044 u72 72) u126 126),(R (R Z4044 u72 72) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28770 ok28770)
