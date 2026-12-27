import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s25347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301994572759086) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 950352991003951142) (lf 59926403964965) (lf 59926403964965)) (node (lf 126457193447558) (lf 9445534687845413175316) (lf 126457193447558) (lf 126457193447558)) (lf 134706483601589)) (node (node (lf 2885787659) (lf 12214255644) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 1153044112905076798) (lf 105015240155303) (lf 105015240155303)) (node (lf 1826967) (lf 9445831934216913190948) (lf 1826967) (lf 1826967)) (lf 9445872513900345131196)) (node (node (lf 954846693886673028) (lf 139649520484396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995749) (lf 8560145008904202862600) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990887) (lf 8781695107665167712298) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 1351717) (lf 16912449632) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 8707745985290935238668) (lf 33539064504349) (lf 33539064504349)) (node (lf 68726792478797) (lf 9445795918614033694780) (lf 68726792478797) (lf 68726792478797)) (lf 3408225))) (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 950362886877184042) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285601103884) (lf 7231871364596804927524) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2023607)) (node (node (lf 9887797121271134789636) (lf 94568603549726) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8781505959783715618958) (lf 6272532570977943535624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1007691) (lf 7010564480006927826982) (lf 1007691) (lf 1007691)) (lf 9445881521099197104318)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 6936642381429482881036) (lf 34638307680295) (lf 34638307680295)) (node (lf 6778560549) (lf 8781496952580097933360) (lf 6778560549) (lf 6778560549)) (lf 3522869)) (node (node (lf 56628540153895) (lf 1153044109281198088) (lf 56628540153895) (lf 56628540153895)) (node (lf 138551150198964) (lf 6936741461720796839950) (lf 138551150198964) (lf 138551150198964)) (lf 69826438291535) (lf 3244397))) (node (node (node (lf 13221568645) (lf 86871619387416) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 950363986791481392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 7231916400593078714404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153056760913527000)) (node (node (lf 9597722761) (lf 138549069316126) (lf 9597722761) (lf 9597722761)) (node (lf 92484965266054652776169490) (lf 9445471630853560107016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1663131) (lf 8781695105466144456742) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 10671579275) (lf 12214435894) (lf 10671579275) (lf 10671579275)) (node (lf 1499317) (lf 6494001588452941152268) (lf 1499317) (lf 1499317)) (node (lf 15638257831) (lf 9003074054247129382960) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 57727649128487) (lf 846754800841752590) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866551) (lf 6567779561946705330196) (lf 140200551866551) (lf 140200551866551)) (lf 16040927409) (lf 3375485))) (node (node (node (lf 13355835527) (lf 954846689524023320) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 950367286131720252) (lf 61026184060943) (lf 61026184060943)) (node (lf 974931) (lf 8781496945983028166692) (lf 974931) (lf 974931)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 6936768480020026228744) (lf 33538661834773) (lf 33538661834773)) (node (lf 778319) (lf 9445525692740786323498) (lf 778319) (lf 778319)) (lf 3440925)) (node (node (lf 999903581552459918) (lf 14227767368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399648939) (lf 8560081960708442816524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925227) (lf 9445804920315730313266) (lf 1925227) (lf 1925227)) (lf 3375445)) (node (node (lf 102815948431499) (lf 950356289404665892) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 6936741465019331723284) (lf 1630403) (lf 1630403)) (lf 16846332147) (lf 10939990040)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 1004406082137194534) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532535098123534344) (lf 9445579723841686962196) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16443547861)) (node (node (lf 11476770955) (lf 622620) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 1099008066416705644) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288981) (lf 8560054953404329705510) (lf 6510288981) (lf 6510288981)) (lf 9445872510601273245884)) (node (node (lf 954862087250813060) (lf 100067235512366) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573461) (lf 9445777875628221857800) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925283) (lf 9445795908718429044778) (lf 1925283) (lf 1925283)) (lf 3457327)) (node (node (lf 88255274414894044026257412) (lf 950349690455752712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860061) (lf 9445777877827245113356) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429720636300764741676) (lf 9003056047545201262654) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3514795))) (node (node (node (lf 872488965) (lf 786499) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 950367284923760682) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339945998) (lf 9002758795676143108132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17114783927)) (node (node (lf 1171471) (lf 7822203200455068467230) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879528) (lf 6051198663690790535176) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1827037) (lf 7231970444888118886438) (lf 1827037) (lf 1827037)) (lf 70927023841377)) (node (node (lf 10268893321) (lf 12080218164) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503480342) (lf 9445399575458545303564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15638241445) (lf 8707718983484380266544) (lf 15638241445) (lf 15638241445)) (lf 3522871)) (node (node (lf 127005875364007) (lf 950356287794053132) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 8707655914397899292686) (lf 34638576148527) (lf 34638576148527)) (lf 16040943791) (lf 3285391))) (node (node (node (lf 11074183301) (lf 95667712540696) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1062972119417978928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206549) (lf 9002803831672416895012) (lf 134705007206549) (lf 134705007206549)) (lf 8523833403)) (node (node (lf 1171593) (lf 12080021544) (lf 1171593) (lf 1171593)) (node (lf 133602945179827) (lf 6936723444023752441864) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510321741) (lf 9003074048749571244070) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 138550679928886) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 8781397853597086302220) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 7010609522600271380530) (lf 16577781927) (lf 16577781927)) (lf 3408201)) (node (node (lf 57727112224777) (lf 950349691261059092) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015642808479) (lf 8560027921910960783380) (lf 105015642808479) (lf 105015642808479)) (lf 1941737) (lf 3473789))) (node (node (node (lf 1122313) (lf 100059182333980) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 1062972120223285308) (lf 34637770743823) (lf 34637770743823)) (node (lf 974871) (lf 8560145024297365651492) (lf 974871) (lf 974871)) (lf 68727329366077)) (node (node (lf 46731190542357) (lf 116553870278696) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 8781442887394336833544) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826975) (lf 7231970447087142141994) (lf 1826975) (lf 1826975)) (lf 3522847)) (node (node (lf 6509813789) (lf 639052) (lf 6509813789) (lf 6509813789)) (node (lf 105015911211163) (lf 9445525676248111906828) (lf 105015911211163) (lf 105015911211163)) (node (lf 7449960491) (lf 8707718990081450033212) (lf 7449960491) (lf 7449960491)) (lf 3490133)) (node (node (lf 6862972516324592599178) (lf 950362886474530852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 55530505183301) (lf 6567833605142233874452) (lf 55530505183301) (lf 55530505183301)) (lf 2007157) (lf 286748)))) (node (node (node (node (lf 1597573) (lf 12483584058) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 1071979318001647654) (lf 59927477755949) (lf 59927477755949)) (node (lf 128656485138570) (lf 9445777882225291624468) (lf 128656485138570) (lf 128656485138570)) (lf 139104664461493)) (node (node (lf 13624500363) (lf 16912449564) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 1153055659991761012) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510288921) (lf 7010555472807673069606) (lf 6510288921) (lf 6510288921)) (lf 115457138711704186634616894)) (node (node (lf 10268893331) (lf 11677532206) (lf 10268893331) (lf 10268893331)) (node (lf 12148056213) (lf 9445831918823750402056) (lf 12148056213) (lf 12148056213)) (node (lf 7852597349) (lf 7231925414389403238448) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 125906229436549) (lf 950356287525617672) (lf 125906229436549) (lf 125906229436549)) (node (lf 68723570745373) (lf 6125057700878335901710) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104127639725) (lf 9445804930211334963268) (lf 139104127639725) (lf 139104127639725)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1071972721200316458) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 7010528450110397169700) (lf 1745107) (lf 1745107)) (lf 2023657)) (node (node (lf 10671480971) (lf 100066161770526) (lf 10671480971) (lf 10671480971)) (node (lf 11879702701) (lf 9445399573259522048008) (lf 11879702701) (lf 11879702701)) (node (lf 1810587) (lf 9002857875967457067046) (lf 1810587) (lf 1810587)) (lf 2105597)) (node (node (lf 972861642219094152) (lf 138550545711156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16577388723) (lf 6936714439023520940044) (lf 16577388723) (lf 16577388723)) (node (lf 16443547845) (lf 8707746005082144538672) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 1035927981531652258) (lf 950363984375562252) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216705583) (lf 8707709957593427836942) (lf 69823216705583) (lf 69823216705583)) (lf 140203773485231) (lf 3178869))) (node (node (node (lf 2617319431) (lf 10201137176) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994347) (lf 846774592051052594) (lf 34637904994347) (lf 34637904994347)) (node (lf 9003002018649834406036) (lf 7231925407792333471780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980599019)) (node (node (lf 1450125) (lf 12214255656) (lf 1450125) (lf 1450125)) (node (lf 133603213631667) (lf 9445480638052814864392) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369941) (lf 9445831935316424818726) (lf 8389369941) (lf 8389369941)) (lf 3326221)) (node (node (lf 33537050976269) (lf 116560715481146) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487963) (lf 7231889365801174908940) (lf 33539064487963) (lf 33539064487963)) (node (lf 57731273269289) (lf 9445579740334361378866) (lf 57731273269289) (lf 57731273269289)) (lf 3440973)) (node (node (lf 58827831894059) (lf 950356288330924052) (lf 58827831894059) (lf 58827831894059)) (node (lf 860289795624386718) (lf 6567788569145960087572) (lf 860289795624386718) (lf 860289795624386718)) (lf 2105577) (lf 3408255))) (node (node (node (lf 79791760605869319544422404) (lf 139646432772124) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585063) (lf 1153024867290472508) (lf 61027123585063) (lf 61027123585063)) (node (lf 1777863) (lf 8707745998485074772004) (lf 1777863) (lf 1777863)) (lf 114852565098911132447113276)) (node (node (lf 83417800140907063963435012) (lf 100067101294636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 9445534681248343408648) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 9002857878166480322602) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 303139) (lf 17046683724) (lf 303139) (lf 303139)) (node (lf 7010609527555859234970) (lf 7231970430594467725324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906726059) (lf 8781532987974186729532) (lf 15906726059) (lf 15906726059)) (lf 3424599)) (node (node (lf 8633913991695749628042) (lf 1044951123033391140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 97926681115943859833552900) (lf 8560081965106489327636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727329169461) (lf 10603487262)))) (node (node (node (node (lf 1597575) (lf 1335372) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 792726998475997226) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153092) (lf 6494001601647080685604) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8523800631)) (node (node (lf 42334217805837) (lf 819741997224230942) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 6493884492663606050824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777817) (lf 8781442903887011250214) (lf 1777817) (lf 1777817)) (lf 141304358985919)) (node (node (lf 12282159251) (lf 11677728814) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460773) (lf 8781289767206029213708) (lf 134702859460773) (lf 134702859460773)) (node (lf 7315693637) (lf 7010609521500759752752) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 1026919682161262724) (lf 1004407179635572744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 139100906021045) (lf 9445471634152094990350) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104127590573) (lf 9445831971600308535400) (lf 139104127590573) (lf 139104127590573)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 138551552344136) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 950357389721616432) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 9445498667844487168036) (lf 1744981) (lf 1744981)) (lf 2007257)) (node (node (lf 11745353871) (lf 10603823134) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 6936714436824497684488) (lf 1466419) (lf 1466419)) (node (lf 1728715) (lf 8707718977986822127654) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 1946378251) (lf 1135006070466150452) (lf 1946378251) (lf 1946378251)) (node (lf 16577388711) (lf 8707601870102859120652) (lf 16577388711) (lf 16577388711)) (node (lf 7449944167) (lf 8781695110963702595632) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 26940786663461) (lf 950352989393338382) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 8781713106670514438158) (lf 69823216672799) (lf 69823216672799)) (lf 17248936173) (lf 3252619))) (node (node (node (lf 11208302727) (lf 10201333784) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 1044957721042681906) (lf 26941189316623) (lf 26941189316623)) (node (lf 729159) (lf 7010609514903689986084) (lf 729159) (lf 729159)) (lf 17114816699)) (node (node (lf 10403094675) (lf 102261024309288) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 7231889363602151653384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369885) (lf 7231916403891613597738) (lf 8389369885) (lf 8389369885)) (lf 3408153)) (node (node (lf 4228112399) (lf 9298113878533520130106) (lf 4228112399) (lf 4228112399)) (node (lf 105016045559987) (lf 9445498654650347634700) (lf 105016045559987) (lf 105016045559987)) (node (lf 1621353597059530792) (lf 8781695112063214223410) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3440975)) (node (node (lf 90068884532266470469812234) (lf 1153044110086504468) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1144019320927797406) (lf 8560036929110215540756) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1153052362330144944) (lf 3539327))) (node (node (node (lf 10268778629) (lf 954857684640038940) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 1044957721847988286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2023635) (lf 9003056033251550101540) (lf 2023635) (lf 2023635)) (lf 141304224719037)) (node (node (lf 99516071190661) (lf 11543363628) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058227) (lf 8707709954294892953608) (lf 12685058227) (lf 12685058227)) (node (lf 1925349) (lf 9445588743135569625130) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 1351843) (lf 17046683726) (lf 1351843) (lf 1351843)) (node (lf 9224218816401005428890) (lf 9002857861673805905932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16846250155) (lf 9003056046445689634876) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 26941055131661) (lf 1071972720797663268) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276495052932) (lf 6936777493816350752788) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443662549) (lf 1335336))))) (node (node (node (node (node (lf 90117) (lf 11678277678) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 1004396186532397094) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259970569) (lf 8560136008302017871892) (lf 57729259970569) (lf 57729259970569)) (lf 16980549861)) (node (node (lf 2885804043) (lf 12482723868) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221927) (lf 1099005866588143720) (lf 131403519221927) (lf 131403519221927)) (node (lf 2023623) (lf 6494019617145101828134) (lf 2023623) (lf 2023623)) (lf 9445872513900345000124)) (node (node (lf 954862087250813074) (lf 94563100852268) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995733) (lf 8781505937789120135176) (lf 103915996995733) (lf 103915996995733)) (node (lf 1892547) (lf 9003056036550084984874) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 29140078370853) (lf 17046683744) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860085) (lf 8781532961585907662860) (lf 68723570860085) (lf 68723570860085)) (node (lf 68726792429645) (lf 9445804925813288452156) (lf 68726792429645) (lf 68726792429645)) (lf 3440993))) (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1004406082405629994) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556239) (lf 8560036937906308562980) (lf 61028197556239) (lf 61028197556239)) (lf 17114783987)) (node (node (lf 11610988683) (lf 6715398556030482104350) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 6493893499862860808200) (lf 1450033) (lf 1450033)) (node (lf 614427) (lf 8560090982201348735014) (lf 614427) (lf 614427)) (lf 9445881518900173848766)) (node (node (lf 1677893641) (lf 102266661453876) (lf 1677893641) (lf 1677893641)) (node (lf 11437260579116744491030) (lf 7010429357724455305228) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15906709733) (lf 9002857881465015205936) (lf 15906709733) (lf 15906709733)) (lf 3359031)) (node (node (lf 88859811084653856798556166) (lf 950349690724188172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138551150198956) (lf 8560054940210190172174) (lf 138551150198956) (lf 138551150198956)) (lf 69826438094895) (lf 3309933))) (node (node (node (lf 10000375941) (lf 10200875032) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 1004407182319927344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 8560081973902582349860) (lf 119311307415701) (lf 119311307415701)) (lf 2056315)) (node (node (lf 11879440525) (lf 139648580960286) (lf 11879440525) (lf 11879440525)) (node (lf 92487031301390908245950482) (lf 6272640657369000624136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056347) (lf 9003056034351061729318) (lf 2056347) (lf 2056347)) (lf 3293449)) (node (node (lf 12550660251) (lf 12214452278) (lf 12550660251) (lf 12550660251)) (node (lf 1499289) (lf 6936723446222775697420) (lf 1499289) (lf 1499289)) (node (lf 16577847527) (lf 9445795912016963928112) (lf 16577847527) (lf 16577847527)) (lf 3293509)) (node (node (lf 57727112241161) (lf 1004406080526581774) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911243935) (lf 6936714443421567451156) (lf 105015911243935) (lf 105015911243935)) (lf 2105583) (lf 3391869))) (node (node (node (lf 11208417415) (lf 86864103194652) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 1004410481660166204) (lf 34637770743847) (lf 34637770743847)) (node (lf 679959) (lf 9002857874867945439268) (lf 679959) (lf 679959)) (lf 70926889558125)) (node (node (lf 1220629) (lf 786472) (lf 1220629) (lf 1220629)) (node (lf 64325524299827) (lf 7010555456314998652936) (lf 64325524299827) (lf 64325524299827)) (node (lf 1040479) (lf 6936777505910978658346) (lf 1040479) (lf 1040479)) (lf 3490077)) (node (node (lf 999903581552427150) (lf 786504) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399648923) (lf 8707655913298387664908) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449976939) (lf 9445831941913494585394) (lf 7449976939) (lf 7449976939)) (lf 3391829)) (node (node (lf 129205167038635) (lf 1004399484933111844) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 8560054943508725055508) (lf 1663171) (lf 1663171)) (lf 16443662515) (lf 10201096216)))) (node (node (node (node (lf 1138821) (lf 13087703092) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1004407181648838694) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123517960) (lf 8560145015501272629268) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16443547829)) (node (node (lf 13624254603) (lf 639004) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 1153051261945249900) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973385289) (lf 9445498668943998795814) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 1237015) (lf 9371765740242601426990) (lf 1237015) (lf 1237015)) (node (lf 12685058213) (lf 9003074032256896827400) (lf 12685058213) (lf 12685058213)) (node (lf 8929278100447367282850) (lf 9445831937515448074282) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522863)) (node (node (lf 99517413499013) (lf 1004392885984198664) (lf 99517413499013) (lf 99517413499013)) (node (lf 33538661785629) (lf 9003074034455920082956) (lf 33538661785629) (lf 33538661785629)) (node (lf 110016824868412175078228012) (lf 9445777905315035807806) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 1597536) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884139) (lf 1044951123436044330) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 9445480653445977653284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577781943)) (node (node (lf 43433863536651) (lf 9371729702649489375262) (lf 43433863536651) (lf 43433863536651)) (node (lf 167129056133164) (lf 6124985639985762959368) (lf 167129056133164) (lf 167129056133164)) (node (lf 1810643) (lf 8560136018197622521894) (lf 1810643) (lf 1810643)) (lf 17249067261)) (node (node (lf 10268876937) (lf 12080234548) (lf 10268876937) (lf 10268876937)) (node (lf 12819292339) (lf 6125057699778824273932) (lf 12819292339) (lf 12819292339)) (node (lf 16443613413) (lf 8781505959779352690736) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 127005338427527) (lf 1004399483322499084) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576148511) (lf 9445525677347623534606) (lf 34638576148511) (lf 34638576148511)) (lf 17114718439) (lf 3342703))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1071979318672736304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704470204565) (lf 9445525689442251440164) (lf 134704470204565) (lf 134704470204565)) (lf 8255266875)) (node (node (lf 1450127) (lf 98960878764072) (lf 1450127) (lf 1450127)) (node (lf 133603213615283) (lf 7010510420318724866056) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389402717) (lf 9445795906519405789222) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 15944730714125) (lf 139650191573046) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399027) (lf 6494019602851450667020) (lf 34638710399027) (lf 34638710399027)) (node (lf 15503777959) (lf 8560136024794692288562) (lf 15503777959) (lf 15503777959)) (lf 3424585)) (node (node (lf 57727649128457) (lf 1004392886789505044) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551833775) (lf 8707601874500905631764) (lf 140200551833775) (lf 140200551833775)) (lf 15906709681) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 102258474024988) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 1071979319478042684) (lf 61027123585067) (lf 61027123585067)) (node (lf 103367511432038938879508502) (lf 8707718976887310499876) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 114852675792889672658419804)) (node (node (lf 46730922074117) (lf 116553870311464) (lf 46730922074117) (lf 46730922074117)) (node (lf 33538661720085) (lf 9445525674049088651272) (lf 33538661720085) (lf 33538661720085)) (node (lf 8657838169) (lf 8560136020396645777450) (lf 8657838169) (lf 8657838169)) (lf 3178789)) (node (node (lf 6509813785) (lf 14227767372) (lf 6509813785) (lf 6509813785)) (node (lf 138001528610987) (lf 7010564465713276665868) (lf 138001528610987) (lf 138001528610987)) (node (lf 16040960235) (lf 9445588753031174275132) (lf 16040960235) (lf 16040960235)) (lf 3539285)) (node (node (lf 8633913991695816810658) (lf 1004406082002976804) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 42336097181701) (lf 6936768486617095995412) (lf 42336097181701) (lf 42336097181701)) (lf 68727329415221) (lf 1335324)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 1099000915765919782) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 9445795896623801139220) (lf 42336231399437) (lf 42336231399437)) (lf 139104664330421)) (node (node (lf 7453250302387237781643) (lf 17046683676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 6051162634893771505672) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973286937) (lf 7231916401692590342182) (lf 5973286937) (lf 5973286937)) (lf 115457138711704186097745982)) (node (node (lf 10671562903) (lf 11677564974) (lf 10671562903) (lf 10671562903)) (node (lf 16443154597) (lf 6124958620587021942796) (lf 16443154597) (lf 16443154597)) (node (lf 7047258181) (lf 8560090987698906873904) (lf 7047258181) (lf 7047258181)) (lf 3260721)) (node (node (lf 810742502000967812) (lf 1004399483054063624) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11658617006051033448476) (lf 6272631653468280750094) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16980484325) (lf 9445795942803289505896) (lf 16980484325) (lf 16980484325)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1071979318270083114) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 7231889378995314442276) (lf 1728707) (lf 1728707)) (lf 2105589)) (node (node (lf 11745222795) (lf 102265185058846) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 6125057697579801018376) (lf 11879702701) (lf 11879702701)) (node (lf 1827019) (lf 9445579733737291612198) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (node (lf 12819292327) (lf 7010501415318493364236) (lf 12819292327) (lf 12819292327)) (node (lf 16443547813) (lf 9002893910262034235440) (lf 16443547813) (lf 16443547813)) (lf 3522875)) (node (node (lf 1035923583015338118) (lf 1004407179904008204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69823216705567) (lf 8781496933888400261134) (lf 69823216705567) (lf 69823216705567)) (lf 140203773452463) (lf 3228021))) (node (node (node (lf 2617368583) (lf 10201169944) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 846774592856358962) (lf 26941189349391) (lf 26941189349391)) (node (lf 9002984002601856041108) (lf 8560090981101837107236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980598971)) (node (node (lf 1450121) (lf 100062001020968) (lf 1450121) (lf 1450121)) (node (lf 6863008549520194945170) (lf 6494019600652427411464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241820701) (lf 6567833617236861780010) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 85837127663780156267462668) (lf 12483035194) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67624059232307) (lf 8560054939110678544396) (lf 67624059232307) (lf 67624059232307)) (node (lf 1621353597059760200) (lf 8560145031993947045938) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3457357)) (node (node (lf 90067113590792198824411146) (lf 950357387842568212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1144019321196298414) (lf 6936723450620822208532) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 17248886961) (lf 3441023))) (node (node (node (lf 9740205152083657170950) (lf 810742494416699420) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 1153037515701092412) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023641) (lf 9002893903664964468772) (lf 2023641) (lf 2023641)) (lf 139105067245805)) (node (node (lf 83418980840614172431630340) (lf 102266124582956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716799950764785700) (lf 7010609499510527197192) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 942187) (lf 9445579735936314867754) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 319523) (lf 14227767374) (lf 319523) (lf 319523)) (node (lf 9224227824150620029098) (lf 8560136003903971360780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846282987) (lf 9445615774628938547260) (lf 16846282987) (lf 16846282987)) (lf 3473751)) (node (node (lf 1417261) (lf 1044957720103157796) (lf 1417261) (lf 1417261)) (node (lf 125358554259650) (lf 8707655917696434176020) (lf 125358554259650) (lf 125358554259650)) (lf 13724904574675183108148) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 1597516) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 950356289807319082) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249052438445024641036) (lf 6567788577942053109796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2023667)) (node (node (lf 9887652997285959254020) (lf 837756396002148382) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959783715651750) (lf 6936606350433440595976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 761931) (lf 9002803832771928522790) (lf 761931) (lf 761931)) (lf 140204578824383)) (node (node (lf 10671546503) (lf 138550143057966) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 6051198665889813790732) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315693605) (lf 7231970450385677025328) (lf 7315693605) (lf 7315693605)) (lf 3227955)) (node (node (lf 8412526040113556504708) (lf 1044951121154342920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021037) (lf 6494001589552452780046) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135037413930598572) (lf 9445831973799331790956) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 83565568294936) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 1004400585250062384) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 6567833613938326896676) (lf 64327135043605) (lf 64327135043605)) (lf 2105577)) (node (node (lf 96217938911371) (lf 10603839518) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439284441139) (lf 7010501413119470108680) (lf 32439284441139) (lf 32439284441139)) (node (lf 2056403) (lf 9002866883166711824422) (lf 2056403) (lf 2056403)) (lf 3318163)) (node (node (lf 3959660571) (lf 102266795671606) (lf 3959660571) (lf 3959660571)) (node (lf 105015642742935) (lf 8781388846397831544844) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047274535) (lf 9003056039848619868208) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 22542605918217) (lf 1004396184921784334) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216607263) (lf 6125057704176870785044) (lf 69823216607263) (lf 69823216607263)) (lf 1958125) (lf 3449251))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 1153037515030003762) (lf 61026184060967) (lf 61026184060967)) (node (lf 974937) (lf 7231970443788607258660) (lf 974937) (lf 974937)) (lf 16846315707)) (node (node (lf 12013707411) (lf 589864) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8560054936911655288840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353237) (lf 8560081977201117233194) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 1135009369001033786) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105016045559979) (lf 6936768482219049484300) (lf 105016045559979) (lf 105016045559979)) (node (lf 1621353596925313064) (lf 9003056040948131495986) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3457359)) (node (node (lf 102816082665643) (lf 1004393987374891044) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371806279240076607646) (lf 8781397857995132813332) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7852679219) (lf 1335363))) (node (node (node (lf 83572078723204) (lf 11677319196) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318524510375) (lf 1062972120357503038) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728663) (lf 9445777891021384646692) (lf 1728663) (lf 1728663)) (lf 139104664527069)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170917) (lf 8781496930589865377800) (lf 12148170917) (lf 12148170917)) (node (lf 1990885) (lf 8707746001783609655338) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 1368227) (lf 14227865684) (lf 1368227) (lf 1368227)) (node (lf 9224227823600260169882) (lf 9445579719443640451084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772246187) (lf 9445777904215524180028) (lf 15772246187) (lf 15772246187)) (lf 3539291)) (node (node (lf 59926672416811) (lf 1099000915631702052) (lf 59926672416811) (lf 59926672416811)) (node (lf 1026937276495052932) (lf 7010564470111323176980) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443662517) (lf 1597480))))) (node (node (node (node (node (lf 90119) (lf 13087653934) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 1004399485067329574) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532535098123534404) (lf 8707709960891962720276) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16980549845)) (node (node (lf 9597722763) (lf 954865381221548060) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 1099005867393450088) (lf 105015105904807) (lf 105015105904807)) (node (lf 2023575) (lf 6936741474914936373286) (lf 2023575) (lf 2023575)) (lf 9445872513899808129212)) (node (node (lf 7822230218758660702340) (lf 98967723868206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460787) (lf 9445588724443871952904) (lf 134702859460787) (lf 134702859460787)) (node (lf 1892515) (lf 9445777894319919530026) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 88255274378863047984037892) (lf 139654889193596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064438813) (lf 9445615748240659480588) (lf 33539064438813) (lf 33539064438813)) (node (lf 68726792233005) (lf 9445831947411052724284) (lf 68726792233005) (lf 68726792233005)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 786467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 950363986388828202) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920488879339946054) (lf 8707610890496253411364) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16577880247)) (node (node (lf 11610988677) (lf 6862972508620426952734) (lf 11610988677) (lf 11610988677)) (node (lf 26941189365801) (lf 6936615357632695353352) (lf 26941189365801) (lf 26941189365801)) (node (lf 1007643) (lf 9445534697741017825318) (lf 1007643) (lf 1007643)) (lf 9408965512754617893054)) (node (node (lf 10330573011789929414664) (lf 837768493180338228) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 7231790286609372577804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16443580645) (lf 9445579739234849751088) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 88859811120682653817520134) (lf 1004392886252634124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138551150149804) (lf 6936768483318561112078) (lf 138551150149804) (lf 138551150149804)) (lf 13503584176538450182190) (lf 3342701))) (node (node (node (lf 11074117765) (lf 83569326489624) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 1044957720908464176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771093) (lf 8707655926492527198244) (lf 134704738771093) (lf 134704738771093)) (lf 8523849851)) (node (node (lf 1171597) (lf 11543085096) (lf 1171597) (lf 1171597)) (node (lf 92487031319405306755432466) (lf 6494001586253917896712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956932425629850) (lf 9445777892120896274470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 12550627475) (lf 116560447045686) (lf 12550627475) (lf 12550627475)) (node (lf 1482905) (lf 7010510422517748121612) (lf 1482905) (lf 1482905)) (node (lf 16040911047) (lf 9445804919216218685488) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 26940786647049) (lf 1004407180038225934) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866543) (lf 7010501419716539875348) (lf 140200551866543) (lf 140200551866543)) (lf 1958065) (lf 3416479))) (node (node (node (lf 13356032135) (lf 10603446300) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 1044957721713770556) (lf 25841409253391) (lf 25841409253391)) (node (lf 974919) (lf 9445579732637779984420) (lf 974919) (lf 974919)) (lf 70926889558077)) (node (node (lf 46730922074131) (lf 16912449576) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 8560081958509419560968) (lf 29140480991253) (lf 29140480991253)) (node (lf 778271) (lf 8560090984400371990570) (lf 778271) (lf 778271)) (lf 3522845)) (node (node (lf 8191210140077751713934) (lf 16912449608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393267) (lf 8781442889593360089100) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315742763) (lf 7231979464182001549372) (lf 7315742763) (lf 7315742763)) (lf 3424597)) (node (node (lf 102816082649227) (lf 950357388916310052) (lf 102816082649227) (lf 102816082649227)) (node (lf 1613893) (lf 8707628896098669903892) (lf 1613893) (lf 1613893)) (lf 16577880243) (lf 13087473688)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 1044957720237375526) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 9002866873271107174420) (lf 5302231115) (lf 5302231115)) (lf 16443416757)) (node (node (lf 11476787339) (lf 14227767324) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746027) (lf 1153052361456877678) (lf 131404458746027) (lf 131404458746027)) (node (lf 5973385241) (lf 6567833615037838524454) (lf 5973385241) (lf 5973385241)) (lf 70927023726655)) (node (node (lf 3691192343) (lf 102266258800686) (lf 3691192343) (lf 3691192343)) (node (lf 12685058197) (lf 9445795890026731372552) (lf 12685058197) (lf 12685058197)) (node (lf 1876069) (lf 6936777509209513541680) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 125906229502117) (lf 1004393985495842824) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810925) (lf 9445795892225754628108) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980484331) (lf 9445795919713545322558) (lf 16980484331) (lf 16980484331)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 1044957720505810986) (lf 130303739125901) (lf 130303739125901)) (node (lf 696403) (lf 6494019616045590200356) (lf 696403) (lf 696403)) (lf 2023669)) (node (node (lf 43433863536647) (lf 98966650126366) (lf 43433863536647) (lf 43433863536647)) (node (lf 167129056133160) (lf 6493920521460625080328) (lf 167129056133160) (lf 167129056133160)) (node (lf 1810635) (lf 8707709970787567370278) (lf 1810635) (lf 1810635)) (lf 17249067261)) (node (node (lf 14563877013) (lf 116560312827956) (lf 14563877013) (lf 14563877013)) (node (lf 12282388647) (lf 6272631652368769122316) (lf 12282388647) (lf 12282388647)) (node (lf 15906676933) (lf 9002866888664269963312) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 127005875298439) (lf 950362884863918092) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705591) (lf 6936777490517815869454) (lf 69823216705591) (lf 69823216705591)) (lf 16040911023) (lf 3482023))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1099000916437008432) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 6936777502612443775012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114833147)) (node (node (lf 11879424137) (lf 954862082686615592) (lf 11879424137) (lf 11879424137)) (node (lf 133602810945683) (lf 8560036922513145774088) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510321693) (lf 9003083055948826001446) (lf 6510321693) (lf 6510321693)) (lf 3260685)) (node (node (lf 1946329101) (lf 12482838586) (lf 1946329101) (lf 1946329101)) (node (lf 34638710399019) (lf 6936741460621285212172) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076870068535266164902) (lf 8781496953679609561138) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437)) (node (node (lf 1400875) (lf 1004393986301149204) (lf 1400875) (lf 1400875)) (node (lf 140200551833759) (lf 9002749779680795328532) (lf 140200551833759) (lf 140200551833759)) (lf 2105581) (lf 3359103))) (node (node (node (lf 9740061028098481635332) (lf 327708) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049810447) (lf 1098994320172548156) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777875) (lf 9002866882067200196644) (lf 1777875) (lf 1777875)) (lf 114852675792889672658288700)) (node (node (lf 46732801155093) (lf 95669054717996) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299813) (lf 6936777487219280986120) (lf 64325524299813) (lf 64325524299813)) (node (lf 12987084341976450695256) (lf 8707709972986590625834) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3195173)) (node (node (lf 6509797401) (lf 786508) (lf 6509797401) (lf 6509797401)) (node (lf 102816351084699) (lf 8560090967907697573900) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846266603) (lf 8560172059089269456956) (lf 16846266603) (lf 16846266603)) (lf 3359063)) (node (node (lf 8633859947400709554314) (lf 950363985986175012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 7010555462912068419604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 64329148440629) (lf 548892)))) (node (node (node (node (lf 1204359) (lf 1335368) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 1153037514224697382) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 9445831925420820168724) (lf 59928551710733) (lf 59928551710733)) (lf 9298262528114529304756)) (node (node (lf 1155085) (lf 116553870311452) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 6124949611188743929864) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777877) (lf 8560081975002093977638) (lf 1777877) (lf 1777877)) (lf 115457138711701987074490430)) (node (node (lf 10268893319) (lf 11677581358) (lf 10268893319) (lf 10268893319)) (node (lf 16443154581) (lf 6493893502061884063756) (lf 16443154581) (lf 16443154581)) (node (lf 7047258149) (lf 9002812845468741419056) (lf 7047258149) (lf 7047258149)) (lf 3309873)) (node (node (lf 1026919682631049378) (lf 846751502306869256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11658900734477227950124) (lf 6936714440123032567822) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15906676909) (lf 9003083092232709718120) (lf 15906676909) (lf 15906676909)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 1098994318964588586) (lf 103915728511117) (lf 103915728511117)) (node (lf 1990867) (lf 8560054952304818077732) (lf 1990867) (lf 1990867)) (lf 16443580633)) (node (node (lf 10671480967) (lf 9371783745845017919518) (lf 10671480967) (lf 10671480967)) (node (lf 1450159) (lf 6272631650169745866760) (lf 1450159) (lf 1450159)) (node (lf 2056415) (lf 7231979452087373643814) (lf 2056415) (lf 2056415)) (lf 3227907)) (node (node (lf 2080612379) (lf 954862082686812212) (lf 2080612379) (lf 2080612379)) (node (lf 12819292311) (lf 7231862344203410636812) (lf 12819292311) (lf 12819292311)) (node (lf 15369543845) (lf 9445615768031868780592) (lf 15369543845) (lf 15369543845)) (lf 3178813)) (node (node (lf 1035927981061849222) (lf 1153044109549633548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638307647519) (lf 9445579720543152078862) (lf 34638307647519) (lf 34638307647519)) (lf 1144045712696983726) (lf 3277173))) (node (node (node (lf 9597689991) (lf 10201186328) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 1004407182454145074) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002017000365523092) (lf 9002812838871671652388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816755)) (node (node (lf 96766553849992) (lf 12482723880) (lf 96766553849992) (lf 96766553849992)) (node (lf 8929061901273753084066) (lf 6936741458422261956616) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8389369933) (lf 6936768498711723900970) (lf 8389369933) (lf 8389369933)) (lf 3293461)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 8707628891700623392780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1621353597059760168) (lf 9002866889763781591090) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3359055)) (node (node (lf 90068884532267570048622626) (lf 950362885400789012) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1144019321196298398) (lf 7010510426915794632724) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1908913) (lf 3473791))) (node (node (node (lf 9740205152083657170948) (lf 11543085084) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123585039) (lf 1153044112770859068) (lf 61027123585039) (lf 61027123585039)) (node (lf 1777815) (lf 9445615761434799013924) (lf 1777815) (lf 1777815)) (lf 139105067180221)) (node (node (lf 83418980840616371454885892) (lf 11543314476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716799950764785684) (lf 7231970428395444469768) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 106994141370981130044981282) (lf 8560145027595900534826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 352291) (lf 786510) (lf 352291) (lf 352291)) (node (lf 9224227824150620029082) (lf 8707709956493916209164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943819) (lf 8707908141265799938108) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 26941055131685) (lf 1062965521542905892) (lf 26941055131685) (lf 26941055131685)) (node (lf 116561454579844) (lf 9002803822876323872788) (lf 116561454579844) (lf 116561454579844)) (lf 112434676543674628493180980) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 1335374) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 1004399485335765034) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124496039062568972) (lf 6936723459416915230756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2089207)) (node (node (lf 9887797112474035109892) (lf 10603528222) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781442908838841073806) (lf 8559919828922833928200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1007709) (lf 9445525690541763067942) (lf 1007709) (lf 1007709)) (lf 9445881521099734106334)) (node (node (lf 12282224791) (lf 139649654702126) (lf 12282224791) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 6272559594774731063308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852564549) (lf 8560136023695180660784) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 1368103) (lf 1044957718224109576) (lf 1368103) (lf 1368103)) (node (lf 139100905971885) (lf 6936723447322287325198) (lf 139100905971885) (lf 139100905971885)) (lf 1957999) (lf 3178861))) (node (node (node (lf 10000343173) (lf 10200776728) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 950362887279837232) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 6936768495413189017636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105561)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (node (lf 63225610018867) (lf 8560027915313891016712) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728667) (lf 9445588740936546369574) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 3959676955) (lf 9371783759039157452854) (lf 3959676955) (lf 3959676955)) (node (lf 9076653868811560468630) (lf 9002749775282748817420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927719) (lf 9445777897618454413360) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 57727112241189) (lf 792711605313208334) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309487) (lf 6272631656766815633428) (lf 105015911309487) (lf 105015911309487)) (lf 16040960177) (lf 3187075))) (node (node (node (lf 10134610055) (lf 139648178307096) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 1153044112099770418) (lf 34637904994319) (lf 34637904994319)) (node (lf 729111) (lf 8560136017098110894116) (lf 729111) (lf 729111)) (lf 16846250171)) (node (node (lf 12013723795) (lf 622632) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8781415865796572561416) (lf 1482805) (lf 1482805)) (node (lf 16913244372) (lf 8707655929791062081578) (lf 16913244372) (lf 16913244372)) (lf 3375389)) (node (node (lf 999886538786652302) (lf 622664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105016045559963) (lf 7010555458514021908492) (lf 105016045559963) (lf 105016045559963)) (node (lf 1908967) (lf 9445777898717966041138) (lf 1908967) (lf 1908967)) (lf 3490127)) (node (node (lf 96218878664843) (lf 950352990869733412) (lf 96218878664843) (lf 96218878664843)) (node (lf 565315) (lf 9445480644649884631060) (lf 565315) (lf 565315)) (lf 111830139851395719213236274) (lf 878297595049787416))) (node (node (node (lf 1138699) (lf 837768490630152220) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 1071979319612260414) (lf 105015240155307) (lf 105015240155307)) (node (lf 1827015) (lf 9445795905419894161444) (lf 1827015) (lf 1827015)) (lf 139104664527037)) (node (node (lf 117110136316053) (lf 11543511084) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 9002857859474782650376) (lf 12148170901) (lf 12148170901)) (node (lf 1876131) (lf 9445615764733333897258) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 1400995) (lf 138552693194836) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 8707718963693170966540) (lf 1548349) (lf 1548349)) (node (lf 9224444023324234301610) (lf 8781713131959281877052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)) (node (node (lf 33538124898341) (lf 1153037514090479652) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 8707664924895688933396) (lf 5302198343) (lf 5302198343)) (lf 139104664576213) (lf 11544059948))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061240366) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1004400584578973734) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101460469257547055112) (lf 9002857866071852417044) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16980549813)) (node (node (lf 10403029131) (lf 589852) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 1153049062921994344) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002143725928598) (lf 7010528451209908797478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9335178535360133824700)) (node (node (lf 954862087049461892) (lf 6863008546213539004462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 9003056017858387312648) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990891) (lf 9003074050948594499626) (lf 1990891) (lf 1990891)) (lf 3457325)) (node (node (lf 88255274414891845003001860) (lf 138546787385420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860077) (lf 8707908114877520871436) (lf 68723570860077) (lf 68723570860077)) (node (lf 13429788191944845590572) (lf 9445615775728450175038) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490145))) (node (node (node (lf 1089541) (lf 1335392) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1004407181917274154) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322848423038629232654) (lf 8781397866791225835556) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 17114783975)) (node (node (lf 94567463469188) (lf 95668115193886) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369121227842879528) (lf 7010402333927667777544) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 104576584825608356753915930) (lf 7010609516003201613862) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2105473)) (node (node (lf 10268893333) (lf 12080185396) (lf 10268893333) (lf 10268893333)) (node (lf 11437512784544503578646) (lf 8707529812508821061644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15638241477) (lf 8560145030894435418160) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 100617059360903) (lf 950352989259120652) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 7010555459613533536270) (lf 1564735) (lf 1564735)) (lf 17114718443) (lf 3162479))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1062965522348212272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 8781442902787499622436) (lf 121510330671253) (lf 121510330671253)) (lf 8389615675)) (node (node (lf 11879440521) (lf 11677319208) (lf 11879440521) (lf 11879440521)) (node (lf 102816619602099) (lf 6567788562548890320904) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510321749) (lf 8781713119864653971494) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 12550627467) (lf 12214599734) (lf 12550627467) (lf 12550627467)) (node (lf 12215287960) (lf 8560036924712169029644) (lf 12215287960) (lf 12215287960)) (node (lf 16040911015) (lf 9445831940813982957616) (lf 16040911015) (lf 16040911015)) (lf 3375433)) (node (node (lf 57727649128485) (lf 1071979316391034894) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866527) (lf 7231862348601457147924) (lf 140200551866527) (lf 140200551866527)) (lf 17248919785) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 98959536488476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1062965523153518652) (lf 61026049810471) (lf 61026049810471)) (node (lf 581655) (lf 7231979450987862016036) (lf 581655) (lf 581655)) (lf 70926889492541)) (node (node (lf 29139004497941) (lf 17046683688) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 8707655911099364409352) (lf 64324987412517) (lf 64324987412517)) (node (lf 2089183) (lf 9445534699940041080874) (lf 2089183) (lf 2089183)) (lf 3490079)) (node (node (lf 2080612377) (lf 17046683720) (lf 2080612377) (lf 2080612377)) (node (lf 105015911276715) (lf 9002803818478277361676) (lf 105015911276715) (lf 105015911276715)) (node (lf 7449960523) (lf 8560145037491505184828) (lf 7449960523) (lf 7449960523)) (lf 3473749)) (node (node (lf 129205167055019) (lf 846766895469658148) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734412161093) (lf 9445498659048394145812) (lf 46734412161093) (lf 46734412161093)) (lf 9224480056519836713138) (lf 107212584845336)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 1062972118746890278) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996939) (lf 9445588731040941719572) (lf 5167996939) (lf 5167996939)) (lf 139104664461525)) (node (node (lf 11476885643) (lf 786460) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 1153055659186454644) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288969) (lf 6936768496512700645414) (lf 6510288969) (lf 6510288969)) (lf 115457138711704186634747998)) (node (node (lf 3691241495) (lf 9371783754641110941742) (lf 3691241495) (lf 3691241495)) (node (lf 16443220149) (lf 9445804897225986129928) (lf 16443220149) (lf 16443220149)) (node (lf 7315726437) (lf 7010564485504485965872) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 125905692565637) (lf 950352988990685192) (lf 125905692565637) (lf 125905692565637)) (node (lf 68723570810909) (lf 9445831921022773657612) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726061) (lf 9445831948510564352062) (lf 15906726061) (lf 15906726061)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 16912449603) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 1062965521945559082) (lf 103915728511141) (lf 103915728511141)) (node (lf 942163) (lf 6936741473815424745508) (lf 942163) (lf 942163)) (lf 2105591)) (node (node (lf 43433863667727) (lf 6863008537417445982238) (lf 43433863667727) (lf 43433863667727)) (node (lf 167129056116776) (lf 7231790284410349322248) (lf 167129056116776) (lf 167129056116776)) (node (lf 2056413) (lf 8781496947082539794470) (lf 2056413) (lf 2056413)) (lf 2105599)) (node (node (lf 14563877001) (lf 12080382004) (lf 14563877001) (lf 14563877001)) (node (lf 12282388631) (lf 6493992581253686394892) (lf 12282388631) (lf 12282388631)) (node (lf 15906676901) (lf 9445588746434104508464) (lf 15906676901) (lf 15906676901)) (lf 3440955)) (node (node (lf 819750800901554310) (lf 1004406080392364044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638576082975) (lf 8560136005003482988558) (lf 34638576082975) (lf 34638576082975)) (lf 17114718383) (lf 3424627))) (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 1153044111965552688) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117540287063797563540) (lf 7010564478907416199204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980599027)) (node (node (lf 1155209) (lf 98962489376808) (lf 1155209) (lf 1155209)) (node (lf 102816619585683) (lf 8707610875103090622472) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820749) (lf 9445804913718660546598) (lf 6241820749) (lf 6241820749)) (lf 3293453)) (node (node (lf 4093878293) (lf 12482871354) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487979) (lf 7010528436916257636364) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 9002857882564526833714) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 32438747504683) (lf 950352989795991572) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551768223) (lf 9445471637450629873684) (lf 140200551768223) (lf 140200551768223)) (lf 1941681) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 6442778652) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 34637770711055) (lf 1099000917242314812) (lf 34637770711055) (lf 34637770711055)) (node (lf 1827033) (lf 9445588739837034741796) (lf 1827033) (lf 1827033)) (lf 114852675792889672121417788)) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299797) (lf 8560090965708674318344) (lf 64325524299797) (lf 64325524299797)) (node (lf 843877) (lf 8781496949281563050026) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 1335331) (lf 16912449612) (lf 1335331) (lf 1335331)) (node (lf 138001260109995) (lf 9445534683447366664204) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726091) (lf 8707746011679214305340) (lf 15906726091) (lf 15906726091)) (lf 3408215)) (node (node (lf 8633913990596238000266) (lf 1004407181514620964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115941660810297348) (lf 7231916391796985692180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727329300533) (lf 1597468)))) (node (node (node (node (lf 1335431) (lf 1597512) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 1153044111294464038) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 6272640672762163413028) (lf 59928551661581) (lf 59928551661581)) (lf 2023543)) (node (node (lf 42333143932939) (lf 1135023662652096540) (lf 42333143932939) (lf 42333143932939)) (node (lf 131404458745999) (lf 6272523563778688778248) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564368537) (lf 8707655927592038826022) (lf 14564368537) (lf 14564368537)) (lf 115457101795695841518534718)) (node (node (lf 10671546515) (lf 116559910174766) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 6936615359831718608908) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852630117) (lf 9445534703238575964208) (lf 7852630117) (lf 7852630117)) (lf 3326257)) (node (node (lf 1026915284114751620) (lf 1004406080123928584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103916399665325) (lf 8781388847497343172622) (lf 103916399665325) (lf 103916399665325)) (node (lf 16980484269) (lf 9445804950002544263272) (lf 16980484269) (lf 16980484269)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 116561319460936) (lf 4630683653) (lf 4630683653)) (node (lf 130304812916909) (lf 1153037514493132842) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728659) (lf 8707628904894762926116) (lf 1728659) (lf 1728659)) (lf 2007273)) (node (node (lf 11745222791) (lf 10603790366) (lf 11745222791) (lf 11745222791)) (node (lf 1450157) (lf 6493992579054663139336) (lf 1450157) (lf 1450157)) (node (lf 1826971) (lf 8560145025396877279270) (lf 1826971) (lf 1826971)) (lf 3252619)) (node (node (lf 1946378259) (lf 9298113875234985246772) (lf 1946378259) (lf 1946378259)) (node (lf 12282290327) (lf 8560027917512914272268) (lf 12282290327) (lf 12282290327)) (node (lf 1892455) (lf 8707908134668730171440) (lf 1892455) (lf 1892455)) (lf 3244349)) (node (node (lf 8486322024707295297670) (lf 1004393985898496014) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216672815) (lf 8560145012202737745934) (lf 69823216672815) (lf 69823216672815)) (lf 16040960233) (lf 3309941))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994343) (lf 1044951123972915250) (lf 34637904994343) (lf 34637904994343)) (node (lf 729171) (lf 9445534696641506197540) (lf 729171) (lf 729171)) (lf 17114816747)) (node (node (lf 3422724115) (lf 102259413696552) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 7010528434717234380808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241755165) (lf 7010555475006696325162) (lf 6241755165) (lf 6241755165)) (lf 3375385)) (node (node (lf 2080595983) (lf 139650460008506) (lf 2080595983) (lf 2080595983)) (node (lf 94905178124558541550600218) (lf 9002776796880513089548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282128667113555558440) (lf 9445588747533616136242) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408207)) (node (node (lf 90068884478223274941366282) (lf 1004407180440879124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1144019321196232862) (lf 7231871355800711905300) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 2105521) (lf 3506559))) (node (node (node (lf 10268778631) (lf 94563100622876) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122137102) (lf 1004410481794383934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728711) (lf 8707908128071660404772) (lf 1728711) (lf 1728711)) (lf 141304224719085)) (node (node (lf 117108257235091) (lf 11543347244) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716799950764670996) (lf 8560136001704948105224) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1892581) (lf 8707718980185845383210) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 417827) (lf 16912449614) (lf 417827) (lf 417827)) (node (lf 9224227824150619963546) (lf 8781496932788888633356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943787) (lf 8781695117560772362300) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 33538393350187) (lf 1062972118612672548) (lf 33538393350187) (lf 33538393350187)) (node (lf 125357547602052) (lf 9445525680646158417940) (lf 125357547602052) (lf 125357547602052)) (lf 16980549875) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 1597518) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 950357389318963242) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285601153036) (lf 7010510435711887654948) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2023655)) (node (node (lf 9887797121270128132100) (lf 86867861372958) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651726) (lf 8707493781512778776584) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1007699) (lf 6936777503711955402790) (lf 1007699) (lf 1007699)) (lf 9445881521099733975230)) (node (node (lf 12282159239) (lf 954858784957300782) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 6493920523659648335884) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 8707709976285125509168) (lf 7852564517) (lf 7852564517)) (lf 3506485)) (node (node (lf 30239724216359) (lf 1099000913752653832) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916332548268) (lf 8707610878401625505806) (lf 103916332548268) (lf 103916332548268)) (lf 69826438324303) (lf 3195245))) (node (node (node (lf 11074084997) (lf 711652306692849688) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 1004406082808283184) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762089264516544363790356) (lf 7010555471708161441828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1908953)) (node (node (lf 783713206178758790) (lf 10603986974) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 63225878470707) (lf 8707601867903835865096) (lf 63225878470707) (lf 63225878470707)) (node (lf 2056395) (lf 9445615762534310641702) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 10671579283) (lf 12214403126) (lf 10671579283) (lf 10671579283)) (node (lf 12282405017) (lf 9445471633052583362572) (lf 12282405017) (lf 12282405017)) (node (lf 16040927463) (lf 8781713125362212110384) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 26940786663433) (lf 1004399483456716814) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309471) (lf 6493992585651732906004) (lf 105015911309471) (lf 105015911309471)) (lf 1958121) (lf 3219847))) (node (node (node (lf 11208351879) (lf 954846689523990552) (lf 11208351879) (lf 11208351879)) (node (lf 61027123601455) (lf 1004407183125233724) (lf 61027123601455) (lf 61027123601455)) (node (lf 680007) (lf 8707709969688055742500) (lf 680007) (lf 680007)) (lf 9372081034555501134010)) (node (node (lf 12013756563) (lf 639016) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 6567833598545164107784) (lf 33538661834789) (lf 33538661834789)) (node (lf 794719) (lf 9002803834970951778346) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 999903581552459926) (lf 639048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001528627387) (lf 7231916387398939181068) (lf 138001528627387) (lf 138001528627387)) (node (lf 1908965) (lf 9445795913116475555890) (lf 1908965) (lf 1908965)) (lf 3539279)) (node (node (lf 129204361732267) (lf 1004396186398179364) (lf 129204361732267) (lf 129204361732267)) (node (lf 1614019) (lf 6494019607249497178132) (lf 1614019) (lf 1614019)) (lf 16577896691) (lf 10200834072))) (node (node (node (lf 1006739467) (lf 12080021532) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 1099000917376532542) (lf 131403519221931) (lf 131403519221931)) (node (lf 2023647) (lf 9445804912619148918820) (lf 2023647) (lf 2023647)) (lf 9445872513900345131228)) (node (node (lf 810731505810817156) (lf 138550008840236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16443154611) (lf 9445579717244617195528) (lf 16443154611) (lf 16443154611)) (node (lf 1925351) (lf 8707908131370195288106) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (node (lf 33539064504365) (lf 9445588726642895208460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1941613) (lf 9003074060844199149628) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 24741897609229) (lf 1153044111160246308) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777927) (lf 9002812830075578630164) (lf 15503777927) (lf 15503777927)) (lf 139104664576181) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p25347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23f474284ea999f1ab42d786a089d7383c47e84eb0eba39f2666c61f0aba19025edcd2d187e0b9c687475b8802121a275c39902860f0c73e88c511e223b40cf83a712021864089875b09d6137c274815d015239fc47c44eb874e13aa5cdcc83173609b464c44eb822623c43fe84e902ba02d40d784ea8eb7126408988c511e223b40cf89010ffa1ffc27486b102ba02d447c81af0b4613ac50a8ccf0eb6187c31885b5198a13e40e3819518551d6e6ea848689d723b448088f90b4602a424c88c5033e23bc30c84cd09be1ff41be84eb0e4a0ca4192846308ce10ac3aa875b0f9e1eb436e87610faa1a5c2528e1f1d16333417482e717b6309c0248e109d1723bc70f86b10ffa3a2c23c861f0b6a13e42b9856b032a136c47b88fb01de10fc2208153082e0b9c6124e8b8b7e190270fc5e90c0a387c47d47278e4e2284744c653078e3a1e27386ab0c3a1a7a742ce7d1d070f1c2738e148e4f1c9c48044518c0a11423aec4e91c29022e274808a8e4f231447e88a1028613a4329816d1c1e211c47881131c2a05741d383c3015223b447c819f0b4618642718725064a0ca415c846706f210ac0e6875f04f21c2e39d870a8e4b138c39387250f121eec3ae87d30852128434b4e81833e0ca273fc5a30d2a1c2613b87d50f5a1c2273ec16d108d39ee274811d0286059273cc4af09620dd270fc0ef0881383e2748e1e87830f047074e7780f201dc0124e758f8a1cb2739c42d07ce10f2738c6451c4d1c8e3e787229cdf16c47354e6d87fa1db63e7876d08d539ae31186270a1539a63ea8e678f5a1d6a732c2bb06e5398e27483c70115398624784ec9cbf10d42624e579cae1a4272ec55f0a16396e2c686510cfd3966294819488a3136c22846e98e761ba272bce2d09d9395626186829ca70bb462b4e518f761c92727c7830db71eec36d4e4d8c3e186c28547b38f721eca725c6570caa142a724c04301fe391e00d80a69c8b10d432a85e68dab10c436a4e4384da3482720c4e70cb20f1c3524e3f88621142226c43108991e1e3c487869c7b036c1694e3b89ce0f3c2d786a29c37157c70d4e398b6216cc285460b8bf6182c2854e358d5e187427385f70c06193471a4e37858e0dd271ac69d1c67169c2d5850a9c630504058815c8e531cec3944e2f8ae207b2716c77f1c571f3c3e64e29828613a40458375022e047416b4e2789c618641dc86909c4b06a419e47c38f8a1f0a711c7c71c4211023b2c7650cda1eec3e3440b88161d8e3b187498f8a1d22710c7bb0ec9387e1df811d011538763e287d08db31d8c3e286d89b5b36b43e14e1b8c3a139c2ae850b0cae169c34e4e198bee180c28546e78f121b9a36fc7c50dbd385e322866c9c2b044c0454185807206126ddc089051236ea709c06f0def1bdc3de86c09c230c2c0c94e0f8cb23836314869e9be305ec2a58df09bfb05ec7068339090e152c6fe4e0d82f606c46f7c61f1bdd382e02180a69c131a243754e078d1a1692702c571011208b40f74ddf9bbe1bb2701c08f098938062b4826d0106075a6ffc08304ca075a6fec065036537ee37e86ea9bf305fc17f85e305ad1d0e3be87429bef04841a34df5808603fa6f9c07f013537c603281b49bdf152c243444b8096112a3cbc7110f721e5a0a2c147028a00926f6c25f054d37ae29c85549bd3373c15643f187ba147421d83f08e330c2c6f146898f7a1c6207ac5f501ea1aec3db46818d0212bc34443fb87be0fea6f3c065090d1ed63d487b49bcb377c3cf4de382f2011411c81928f4b15940ba8081082e1e926f0c05f03651b263648ddf8f7e1c3a6eec1af0362004c27f81f0960714cc0bc831303291e9658181d68d7b1af43d24ddb8f7a1bda3cec179009a14d40cc458b8a2e0f74019841707e217c42c546f98f3a1622359c6b30ded1ade35b86f89bb3374c2b287050f2313d435e87909baf0f840308dd58a8a10026e9c56503a937461538dcf8dee1ef43864dcd810207e40e946ff8f7e1bfa6e3c17904f6372c0cb84f709f2371a6e5c009001606cc27f81ec8e6b035c160439382a20204101839303a61bf439a46c78dfa1b1a6e4c3df009a14d41fb43f987be013429a83f88dab125422946bb8d761b5237ec7bd0df9371e0d9801303d91b3e3be86ce9b8b1b2c3a0c7b90e81370e2f182d89b8305e40268535032d1bbe3dc86ee9b7f15ec04881ee9b7b036c2f1836105b11ace35987930aa91e3635b878d09e936ee2bb81ec96071624574c6fd0f7a1e7256ec17500a609940d14ad780a214ec0d14aa7954e2b5c571826b15d12b5e12a825116052a9e5698add04be2b5a551caa315862b4c12b8ad695472a8c565825115892a8e131824f15c52a865518aa115ae094c5534aa184ba09445504aa395c62a8c1348ad29b7302342b881f0957b151c2b585b4936707040dc8abc936326c44d984869b6f139c1ec89ee9b6b0de432ec65d0cb6142a6d9cda102ca36c60a0802488970f7c225853107f515ce2ba85730989156e3e287628ab3156c27785589b5f1d943dd86e09b5b1f143c04dab881a106a35fc7d7084a1afc3ae4da98ca6076c1cd83769b4f19643504da58aee07c21b9c13b07020d521b8c37309860dc26d1c5650b0d368608b813f02c9166614a81b68b2316442cc850a8117050c0af4087810e022c2624d9f81b60b5a6cec1710309) (q (ReplayFast.packedGroup 6 0x179a348c6190d2116ce73387848b6316cc2d88e189d4f0f340af440b87ce133c205843e9d4b011c1fb4ea3890a057a750c629079a1a9274fc3c71d353a7600a80fe9d37196434f4e998c8a1a3a74bc6250592179a74ac4a10d1d3a4e0a181649d23006c07f47638ec610f2745cccd0ca21a0a743c3fd084d39fe02083f4823f02140534119823e0462734ce69084939ee1f3843f083239863a987669cbb10ac73486929caf10fc2ad878109d9386e26783e71d2210fa704c11700491a4632286909c0f058c6ffc15d02860f4a6eec77b0aa9376629883f69bab36746e9cddf055d373620684269b9714546ce4dbd822e03823bbc0a9084d0d4e1a987728d731ae43bb4db79c120b0a6d9c52707ed2b5e0268535033526ce326869c90eb103421247cf889a1f1602583f68f7f149c1f94007800e1b2a17ac2f510e91ef601e8041089d1eee08f87b980b6121a08cc11900491ebe2ae8e5c82eb05d46ec439382ea0e4a3d6c4e91b651eae30c8dd48f531abc70d47a78a72381a3d2c2070f491e7e2748db6830b14840c2479b82fa37723c7c1731bfd1cd60df89b286070c0c6de417782ee1cd23c5c1c315ad1e260ba8dcc8e7705d46e9459982fa372a1f6c17b0b310b0e0bb82c2858b05dc16242c182ee0b020d1c1730345075e0ba81d683a705d40e941d982ea07620eac17503a90f761ee83ec87df0f741f7418982e20622213c4e1084d11062168440887b10b421e44ed89be13b2348c4e30d21056e272815a8d27138c349468f89c61a3a34bc4e30d2d10ae270842a884b1384212442989c210a20c3c171030d1cce39d87328e431cec39047758f121dd2371c7890dc5001e3dc80068e7f1efc39f46ed8f7e1bb23bec7bf0f3d1d4e3d687528e0f1eb438345dd8f7617723b7c7bb0edd1c763dd871c8ee31f143b8474f8f8a1d3a3b9c7cf0ee51cae3e7872a8e731ce43d5477b8e721e6a3a2c7390e891b0e3be86c28da71ea436944f58f7a13d23bcc7bd0f4d17763d785dc89eb1e2c27a47778f1e13d2253c77b094d1dd63bc84a68ee71dd425347718eee129a235c77308d51dbe3b8846a8d6b1dbc23540078d6a001a722c53b034b05cc0d24e3d89be3982718c2ff0bc6037419782d69c47044c0af469589c61a52702c17f1c790fc601b83f09c0305d47004de182f637826ddc17d1b7536e60be8db89b8705fc6e14da789ce369a6d2c17d1b49066e0bc819a833305e40cc43f387be0fca2f3c4350bcd038621b80e0832b05e40ca419782f2065a0c9c179032506d60bd81b4836f05ec0db41e982fa07a20d9c17b036506c60bd81b0835f05ec0d7445588621152227c431089d114e218845288230f8c20843f587be0fd21fbc3df07ed10061f0840083e305f40f841eb82fa07aa0f7c17d03dd07b60be81ec8d4b139c352469d89ce1a72350c4e70d410b660bf82d885b705fc16d42d782fe0b5a169c17f05a50b560bf82d49b3f05fc6cf416389d2058a0aec4e902b9057e274815e8d3f139c34f46a389ce1a8a6e3c3bf1cf536fe3268e869b43188c722490182fa381247fc17d1b7d23f610f8dc691f313a46d048f5822204c20b2c4e902c923ce21d812491e30f9c20348ef9c1e0d1a476c40d0831228600a8104908f385401247ff81721ff60a183c302c313a40b047698b1a39aa275ca9b1686070c5b942f591fa23d427588ff02da211c1a288ef071e0d0c47883a502d2228408984e905ea125421884d90ffa1ffc4628e8b11da37f40cf876911e6038c0a68131019e2d0a3b4c48f0d4e1abc3b489010c8a23e270ac4e91c6123ce476811309d20bd424a843109d623fc3fe88c5068a0d0c6fe83a511de23c41c7819f1c2a2f4c35489011d0623cc71e82bb193d23ee2f88e2285eb0bd447d4e23885a13641c78e229c5b387c3e5474987fa36ac20387490e9d0bd647e816d108e23f447a84eb11fe0bd4245842d09b205a4450876911e60e2432383451d2623bc711c66d01de388a70aca7311da23141a18dfd11e2067c65948f991e6137c4808e7f11f2168c2768e2d0d251da627484df1d0638547078901074e23c432286191cad0bd647f86a912020d1447780ef1d260e3c216848b09b211043b487890e3e0bd40b488a11d060d0c47982bb11e13a4e2f8834511dd3a463b184049d1f02c405a80249d1b0c341a34e5982f23962328c6510c9e142a3a5c7bb0e953a162858e190c36190273ec5931cf91b9639d86e49cfb163428547278c9a0f3c3934e35861a0e7a3e6c7cf09c61f34348471b8f721c6a275c8fd09d639f270ecdf1090d1cb632484e3075a186434846bf9c3a1cb2275c7fd0ffe13ac71a86bf11f938d6358849909ce193430e8e350d3a19042db8345073e1a0235fc4eb0d7e3a1247bc649075a399235fc8f909be126447a83fd068623cc4808e7f0c921ff43ff88f10c3223dc2068e8b11da168c35f86969d17044c27482b50172057409f81411cee04c470580d49d0b05a44504e0d89d20f347064e818eaa1d1a21fc42d087d39fe08984e9074e0ec40b180b911d910261fe84089c5f038c228c49508a11ae6003877d0d710f0627383c089d723f40b484ea9c3f1e243b447558f9e1d52708c17d1c5d37561db8e8089d713ac4504d0f8c3a1aac71a8ccf8c82391470d472789ce333a275c4eb0e4d1146218845088bb117422d832889d7) (ReplayFast.packedGroup 6 0x2822507ca0f0cd2284a7e0c05903653efe0d881af0a8201644ce4fbd80b206ba37fc6ff055529be1148a6e95170164544c541036529be5448a7514d2198c1898a6e95130c4c54586670cca2a227ddca4f0cce29227d3cfa7147d3ee67dc824310c621bc5064fb989ce16dc55e8a0d9f723eec4ed81c714193eee0e081b913e53ee64f18a45037a28127d3ca4f0cca2932784c4b509523c22192c263064a2af4502435386a6271e4e3825f04e1271e7d38a4286a7271c53e825d14950d461a883529f6f123c4b04eff9dfe026a7dac4b7096a139c27483d507b2076c1bc4fb38032142a7d8c16911393ebe1dc83ad11653eb627384e9121a229c1d9891c9f57053404d4469850e11a27cac0511f293ea61d5895684e3093413a8271137e11a45024fa7849a098412d89c508d2282a7d2c3af0762230a7d1c5470365069602881a49f4313a402a80be9f3f15a40eb4f9d8a72155a7cdc36707a93e6619983d89f2f014c1398f949147139c27488a307b1243e1d5890e9f2b14f40d148a3908a0f5a44fc4e709d2228a44dc16911c521be27385770a8e16d2431c4e70aee14fc2da4845896e12d41638378907f155c3bd86fa90770d1441f8845107621ba41fc4e9107e218a422c167108920fe274889f02da20fa422c169108920ee0b5883a90d7226c0b4886a9f27151c6f0446989d211a2519c24d09d2094412e8a33138e11a6046805f017d0c965218a1d04d6292a191c32508d20c8a7c8c49900f53716046828703d9027601983dd1b8a02727c7c02b1b393c8629c8f209f1702047c54f218a2a3c847c6c0311b393e2e2b4825505521bfc0eb4dcf80a6373a7c4c28f03d91b26364809e9b9f14ec12c82a91b9e068a277c4ef09e216227c3c7450d891a4e2d186928677121434e869f0a8e0a4c19d81b69f0b178c16b4f83892a136c302844c9f03149c02083fa9cc3122c7304f7f891e3df626584ec9ef71f543eb8e670f0e109422c84ec9ef3125c03c80fb02613dde24781089eeb2d6c61e82191a3d3dce0f581f10112092a7b8c0411b653dbe1138045014d3db61148f3a9ed709fc0f64c1989b60fea562c52d0a621a02559cac5038e07040e58ab2958b30640e481bd1589306660c8ab69ed3312c10a8b689ecf312410a8b669ecb3d946758c5d03ea34727b2cf6503ee082461a4f65988607f466d4ed98aee3b627b1cf6318ba2dcc1058d1c9ec73d8c5b08209166d3d8e10a820f18852b1e7b181c9037a2b1a7b1cca303762bba7b0c03d00f53d2e7b08f4b169a08045984f4b840e3d2a7b0cb7518be07fc6764f5f9ebe080c10a8c369ebf2d540fe8b389ebb06f40e08c3c9eb7007c00880a69eb3005c00c8e6a9eaf335c61f81fd1a313d567aa8f5718d6084462c4f57841208346b44f55987e34a410b8d189ea714bc0cb4f51837a070461f4b25806a00e40188b249e9f0a240d84f4d8a6606527a5c219185d3d2602281928e431dac39082f69e8f0b9c60a4f4598962cfc1098c7c9e8709fc7a0c57703d530660e18c189e7f006c0834f3d889a041a79dc52f03293ce602181069e6f135c04c815287db151c1f64f3589b6164c307867e9e6713242764f31809201342274f2f895e12c41bb4f2d83b6090a2b7c56f082139a61db8e689e57010c023844e9cd3168c1fe840d1cd21a5a747cf171d1e36c678b816302c2046c6d84f299cd61a8a793c0b3016e0092777c0451ddd3c96323866c9cdf1a7c73786a09e4713ec16a4f218aae3c7e3bd86f49e3b05346d54f1b8c92042278cc14302c13c5e09f811702bd3c5617183269b7b04fc6de4f138aae01bc788c6c30f313c3e47b86bf0e593c3620684289e1702645904f098b2e1a12783c1db06e13c1632983749c13046c7044e6d89c239b2781c5af0bb13c062cb86809a930aec1d583831a91398626783e71cc13bfe37786ca9dfb16143374907920e3bfc77e8cd5042a2d2a77fc1f5041608245a64efd83fa07fc5ad4907920e30f459782031859241e4838b2d041e30ba77dc1f5041a08246764ef983fa080468f490783f207dc59848af9a462d9c1018cde9143002445048a5809214cc0cd48a3914a228c1dd83b1115d228e45183b3120d229645a83ad0772229245ac3b507520edc45a4ef78b2e090a77ac04b07f53bce26784409dbf131c22045258ca2149476f4ee783fa08246704e539dce3bcc7298d509de70b8c1738c649dcf32047738d849de31864084c10909d93bbe2978eee8e531ca43b54eef847a066a1edc4e909ce0f6a545ca8b0cd22a42776c3e7087d38b67168e169dd7002c0f64ee9845a3842773c2df1ac53b960ed83769dc7078c2854ee18e521f6237fc6ff0e1d1f362d786a282131f343bf4103821200340814e7b891639ea76fc5230d013b7632288fa9db715dc14481ec9db302240f643e387c6131276bc5af1b4d3b5629f8e4a9da7392c34e4ed1808a066a767c56b0a153b3632c83749d9738fc226867f01f63b2629683f69d8f10042434e61887a39842104ec58a620fca761c59307ed3b0632c86a49d7f04540984ebd8942107a3b4c5930ed13aee20687729d73186c2f34eb788e612140984eb5808e0fd2759c53107f53ac61fe88749caf131c24483e71cad3abe0b280bd817602f401243ed80be0fb2756c65307321a1a37cc4f50df13aae355864d1d53187434e478585a2))) (q (q (ReplayFast.packedGroup 6 0x12dc25a84e709d20dd41bc83331339280e78f855493d707d44f549fb801e029a4f9ca69147e08344f549db808a3d4a4ebc4f9032d26ee04481e8936314a44d7c045032d26ae19989a58a8206c2162c5db058926864d089ab135e08244d249a19342278c10789ea9343082c10a8a3e933f14a449e499d850a0f6249ec03f032d242e36186f2920707e47c5425f882e240a11ac25f056608d244fc1df03ba271c7d981b490df21bc4ce81c513e521be0e3890a9077151c0da473795d2368a259c4b5096616a42be42698fee05a43f7423584d224f441d84e709d2227c11a831106820f5443789ee846b09a449e823509ce13a41a0834507aa1cda44fc269127a139c274889f14852116018807f1dfe0622341c9b102d71a0c447816b10791a0e0b382ff82d22162134c4b5046a12dc12f81db06f2211441d84a905fe0bec120824313ae18ec34182691342267c0e289eb13fe276c4fd49a1818226ea134c4a9096a1a0c7d38268933f12a425a8683132e267c4d089db8cca09a24ebc47f08de27362e68640938f140c0d580249327278c4c981c9148926ee2db89bb053a27162a081b4937f06d414e49bb80b2015414e493d846a097c25b84b5074e3b9449e4235872e24f411a49b782d2260a4d8c4e9133322fc432816d108126364a981691105262e45e83e7116d24f61a0890f89ce13a44878faf123f3ea4461490f89ce13a4458894b116b0ecc49d48a385f20cf211ac8a3046922a60a68df291470e5c27484e7113f0d041ea47a58a321e9211ac235061627ba11ac25f049a20ec0f982dd061a0be418789d714aa29fc01a85db01ae147c0c486eb0dfa1a24161831f046a290c437c1c70372071453c8a0b1332218e2a0879f80b206d211ac1f308fa11fc240846f044208d411b8a27136229ec04082c18aca075a12fc25f072e20ec0f982dd06160c3417c830f058213a438dc87b0b8f24641cac169114d0b0627484e707ae0b0418f834d13de29fc4eb8a550a3e00d42ed80d71b6e06221a6c4e9069a0eec1d888b2869b139c27488c3075e255a160c4e909ce0f5c16088b5113e252a160c9ef14fe275c52a851f006a176c06b81890dd61a24161819f141609c40d7879b14fa017c513826d138909a62748981118205a4448425f9076139c27482c1069a09a41ca81b1035e097c2a0805907b226fa1cac39505f609a41a682c11076139c27483d9096e12d41ba85c71416070412d824f14f229f44318a268b8f139c2748257116a227c5048a07069624f212fc25f04e228ca134c34d072a0b04134883b0b8e0b7425b84b509d212a423782fb06260c4471f879f06ea1c6c5058a7f13ae29540df81c10bb6035c4cc8a791f0229dc01b843b0a3a22a448f816901e91e7e27384e907b1171e27384e9036206bc2a0805905f60f6425b84b506ea1c6c4df434d867e171c1ca84b7096a13a417d831106660dd41a6873794be275c0a7883d10ca05ac44745c7872a09a425a847f090212a417d8313067e0cf445182290d0e2604234c89102da216a1cac34110760b0415184691f863ee413481f309ce13a42e381b914220f6416e84b7096a282c12f871b06920dd41ca82ff05fa1cdc50989cd0dde147c01a81888b8f20ec160846913b6139c27483d90b8e1e7a234c469036206bc2a0805910de27cc485c1cb131521be0e381c51f7d11a61998e37069a27bc0e381c514f22a2c4cc42c1907612dc25a84e709d20adc51f834107b2290c487834d06ea0bec7dc8a4b138e0b021a6c4e709d2242c7d282c084e3151c0d8426984e20adc13489c3147e3f1c1a0834c86a7017c0d7434d907612dc25a8a5f069a1c6c1ba837703c20bec2348fa110dd0d3612b8251141211a4511427190760d4c7e38271136e0d344c689bb1bc215042a380c9137e0b0412f8a32937f26640e58a78931b171c5408a27049e3f222e3c25705810d3625b84b506a63f1c4db837704e20adc41d89bf137607044c680c1048e171c53c834d145926fe02f8341035d26ee25b84b506ee280c1a68a0a936f09c41a9883b08d202347d0886f14de08a44c68633141d26360df81c10c762672138c3531f8e0adc41d8271121e11a40468a051f42264c0e1863b1489243e52184b7096a28741bb834d869a242e27384e905820c9645983bb12ad09c615b8fc71486139c5278fbb1f9209c41928a1c84e30adc41d8a6f04e23ee4525486f90de06e40df898a90df26340e289da86a70adc1348fc7137e271448582c104ae0d4c43789b69217271425b84b513760ddc1288fac84d30adc13448ab8ac61622160c4e709d23eb471b826f923a229c1dc890884d33f1c25b84b504de0ddc13482c11156290a160cfc704de09a425b84b506ee0b04455c3410e37139c274889f1156243c48542c19f8e20ec52f82c1141606e40e089ef14f20c4c53f86650cd22a042e38a7a85833f1c1378a2714be20ec0f98abd14fa3804380871b058229fc33286691502173453d42c185ba0c4c4f7831505fe071c0e289d714aa3efc06b834f063e0b0255eca5f1076139c7dc8abd14f619a41898a7e84d309a412e8253144d09a65218269143909be7e380a91f960d4c437826f14160974502426f84de09645214fcb868a246443d816d10913f262738fc49c6f12dc25a8e369f8f139c274834107b13f1648c86a912393f0e4f58a3f0372) (ReplayFast.packedGroup 6 0x354483f8bcf05c2315a83fc2eb05be30026a8cc6518120b946a8507d95fe100c6b943098612367a44ac4c70992133444a489982d22262485c90b02e1261e26b84d9130d41ee7df81b10a8221ba7c3c08d03e1369e1e381431d36369c24289eb02c90f76289840300023e1c1ee50799f72091c0c95077807e41d62948198a0e702340f45071886e10c4083506f8bc60b5209ec13d021e0eac0ad506d8c9a1ab47064fcd86363f3281ac04f0e7f00a403743ef8a421bb439f83ef030d3dd67ba9034a0d715e40f74a5ba05e296a834c7551c5610a213bc19f04ed419e71587550b463f967f2868ea0cb004c0d94a6994d21852831c3131f4941860e38f8ca0bf014c12c81a2966b016403d4b25964a417c58d80371669417e0178033178d3dd682f8f750412082c5ba4f75a0be2d8c10a8f74a0bf085c10c820d16b540d682f9035165e086c7ba5035842240d282fcc451672083c62f505d9bde3b1a82dc619065141662bc81eaa0af0acc50985d8a0ab0e7453f505389c2132475d505189b6193433f40ff81b203fa827c431086a1852214c42b0852119474a504d8226058a825c6590d3941262b4826b03a9411e43f892f02d222b2822c00d00120b5c28081b487df03b41f75043801a002c1b0822503de141c16c50418052143c20b903f88060f7281ec2050e75066e1b38da480c308a40cd405d80ba0184243812d092a22822bdc57b03d920361a1880ca01b25f4354897e9dbf259435489668f0b122476f46258c4a1e1270dc48b1c35045e09f81168eb733343ad489f82f6227a765c4db1d951ebe35887ae9cd318647344e29a01a38a281dc3071d83178c30a43c5878a3b0281cc5af149140de1238fb9048140d61098b30a06714ac30a50318c8a19ba817c437086a0b5a816c6af078140ae354885aa053231c05788de87c710cc1f1502784063382812cd7f19e207ec6914fd38b9a3f4a811c4cb1c2d40860d4829a9cbf142c32e8e5ea03f05a43f54f2d8b3a0a72158c2b11e5940761be839b1e6e0bd27d4c4c91f51406e15882f49b43368471950198eb21d2c8025017870a0bd2712c3bd1c49405607484408eef02543bb4087810e029a22acdc908a9188e311869ea0270a9417a50118092041a7f7c28b018209026ecc44f1bb238fa3bbc77701a90b1e1638feea01f06fc7ca500d82fe05f41b8500b92f605a44465009856e092a803c16912c540161fe8406a00705a4444500180be06d247ac8f500491ae615b82f487d70fac35c4fff8b3a3ac21d7c3af12393ff64418ffb82da213a7fcc169110d3fde3c38e3c8ecb13443b24ff580aa00927f9c4af06f5275e0228089044e275c0f646018c02179a7f8c7750e613fbe1de83971e0d3fb60ed8244916b0ee445a4feb8a5a0fca6abcd57181e0b9463746118c2217fc2854fe39b923f8c1fb4fe986ee3f9e2bd84109daf0f1476b4fe588ca21d27f1c52d04851f3631483cb0f993f86314869c8ecb03b43b24fdf83ea31927eec40d00e93dae26a8f6a9c271e2c0288e129fb7399c3b3445f881a1d543b9845f10e93f660228fa49faf37bc0da49d993fe27641728a5c9fab15c40f84fd38b761a727e8cac507e53f3e1888fcd809206627e5c04903353f2606d82d89f8f277c0434fbf835e06c40318dee8f7b1ef41fb4fbb841231f224dc57103dd10860bc817d0481107620e849b08410bf606d82fd05ad3ee629781989f6714c402383fa9f5b18a4351446f88de13127d4c40d0b463dec34a4fa78ae207aa0cdc52f03353e9629981989f4333cc670820918713e2e0ed829a9f13073c6794f6b8c8e3daa7b7c58f0a153dae1c38efc9ea719140844f4f8a5a3bd277fc371065a0a6a75ec1cf06ad127624e8ebc9df331142ee8cdc87c30f8421984869de7132471e4eed8146029401248f5892e03dc47a4ee99dd234f42e48d429dd317442e68d3696cf354c60582e91b111c863908ef2963f2d9c21d8b1e9dcb04440704d8b9a36310410b8d30960b2c146c581c918dd1d8e68d8d2308762faa202c7d11cea0d5203ac42d099e1dc2039c76308090006039800100e93a9e1e1808a9c6f04741e481629c37133c7764dcf8382373a205c48b081536de2458e1a938f05ec4e3434d869a3eb208bc11702b917760fa8ef8885f10bc2ee4a8189ce2a02522c4c71489368e2a38f4e8677018c19d4ae98aee3daa572c0891edd2b3601f8192830b0474753417182e20612181c17f0605229618d88a4957b0b2c6d046238c4e188c7258e330d4110961fe84249567050c0ae4a8b881a3a1a540c43307c2126430e848694ff181c34047658be21d942204a6f89861a1239acab314de1cd461181c5159929f60c08f4b042e3d7a53dc369098929de7b9824294df2acc5728c4303763252534c495089d29563f2816d0fdd293e40d83e7104529263578ea8948b12242764a238b3a153c2ec49f7878a3a6a4f5c08d0aee3e224efc9f713d6288c10489de93d707dc4f549f7947e278c0fe8a1c93e727cc4fb8209042e29224fbc9e3042227da519c8e7113a0ee44684a2d808e14b41fd4a2793fe29d41048a4e942716b42d4850a8d070d143414a118012002c05f4a0f8a8214a40cb80090365282e0f481eb0016275a504c0891dd1281e0bf817d06f128162f3850a932715f4285478b82e61e2a437c86f1325267627f81ec86eb)) (q (ReplayFast.packedGroup 6 0xf7c85b8f830fde205c7588755098d04264008619106e116c26484e10ede124408684ed02121dfc24f876d07fa1ffc403476f906e116c3f3848f07fa132427084ed02121dfc3c1849f0eaa2a2c3b780a90216427474983c30fb91f9e40390ff0fcd200622d8e0f0ffe200241bc3a708b613243ff8f190eba1f74054849109da1dfc3aa8a8b100d116e26485a30d1e191422d8fa9084a0e9c78c80a9212220da22dc4c908b6119427685b310e9204e30e86af20951a3e264840d1ef63f94347877f08b613b21f0c3e1102542de41886a91069421e30e86af1d3d414e0cf82a519053d2e0548e369e3b33cc69281fb1b0129561e68e0d023a05921f0c3e114aa20aa53eca7d1e95293e88a8c3f186207e4599483988ae1dc241bc3df106e3e0c41c43e1903e205c41583df210e20c47c18823085a1fbc09d84c70eaa38ac1f086a71036414c75886430c921674754883487c3446c24c83e10226203c39690b6898f20ac41184c70e9a1d84411881b149e3c7470d511d898619fa88dc1690fed421e41587ef210e20ac2478816a10f132c323849902d21fdc1f08113101e42dc1d69086a0330f9c2468ea11d62048c80c51198c3a1abc71d43e38ca60f8a20cc66908312a060898a8087c713a40a183e2a20f125c88343e18c4213a408e83e0a22f12ec25a84868813123c2045115a22a082c0ff8cd6a22b2d740fa8b4ea22715c46e24a6f896229ba888c9b7118514962928684a20708bc87a4f6f8b2a3dba18bc049062e064a81dc53320751dce270840d0ee6440a36cc48b0db2386a740d0630c8133d61fe83e7081a40147408426958b0c647d246b5958a0f7c7c1446b89c20ff421684cf07ce1ad43b6846b0e9e1d1c7338cf4958b1254562417382e614f43c84f239e460662887cab9037e3072886c03f00f5442e1db8fa8a2131f547338eb0a20f03f42295105879e413605c904c800f001c04d51038e9a107a880c11302be057405c83d2a1ff044c75350fd8c321a52723c0431c8e040267ad00500d211725dbc3cd1f592e8e5d1825304ba33d25d1cbb704a22e8a19dc33b20bb379c82e407389160f9c1fe8072a1f7188424346bf8c32192447b86bf0d2d43e615c83228613178c18450f7895e15f287ac3191e9943ce08687aa9b2300b46c84ed58c3a3d7c76a869ea1e3323c5d2826519a91d261f38748a1df139c1388fbf21db12ec75450eb838e307a870c19f21c10d3e6418c8f069e3232874c29304e1439e1998270a1cb012c1fa4e8b9d8619fa562cf830c0a136c5628e8a8c4f06c413886271365438e0d88353035e140c0048db0a1c30ea465050df8e5e394419150dd80d603a420550db9e763d3434046d98db2049286cc5a31d41435e027840300de3c442ac50d586b20be416a50cda19a24c2293c5271d490a0e1418fa287df125c22642c581ae0b12038c7950f320fbc3618070a1a714ec0d150d180823b22241c4830c81218632086210c360b5a07ac4170876218201bc43b006e035c2ed82e901e9433e2cb908aa18302f43d64ea1a182386a6d5c18509863a823bbc0b91c6d1d66704848688bb0ff420687771b5511063ab87590ab6394422e84409cbb168c72e5091a1222912687c4991a1d333e30e8ccea19b1aa449950cb8932432630e86af212a19027edc61908493bf62068fda9d2b13641c88efc884b38f42d1877f0eaa38ac74a8424a18f03a421f50c589b6114430290c39f0619fc0258ec89d7b0ec475e50c18ec21d547584e9b8c3a3a6a80ac4d3202942fe30e8e9ea133136c2625085822638548428e769f9b12ac24345b18b623aaa2bac57508213cbe264909886e30ec42d186490d2d0c1e2998fcd06e23cbc18385e30f3a29a281fc5331f993646289903e95bb050c32c83c706ed1ace6ed86fd15ba13c43c741a38d66068a587cb0f1b2e100c6c850bd8b2e1ac484550bb920e090417a50b9817a0a2c78b50b7950220d247fc8ff0ae2380c0f750b582fe05f41bd50b3886a0b62858c11302b90276201809ca15f3d4464850ad822a1ee2094c1b5025237ba855c207185942a60bd817d0539429e1e090591e821a72061c0c302b917768538efb0bba3352853cc3d18be07ec61750a58b824252851c14102b9428603b81291d8d427e2df90948bf7142c32e85fb05963ae26fecfbf066e37f284ec11315653f963aa8e2b1fc9426e01e81069b5b123c7b58dad1e65101615d84050e593af609d83851d790d56323838902760d5284cc5a3081a3dec34950558b2e1ac482a509780ca06ca84ac7a90caa2922849c1cd04894246834877ea11f3604632820119e5423673589b2a117194c1cd8684a11304740af4f979e66414c3bf42a7854e1c4435b8f969ebf18743514993850e15046f044b9886610d425c84bb132537fe23a833717fd353e117830b03293156040856503b12ffe6f881b500c6121a5fccdff07b12f365e68d4f17f20bb416f8bfe980f05340a78b30979b2f346038c6305d23132603c2e105de31525e6cbc117860b8c5e64bf99a9e2fe41738c069a9f0bc417582e51a9d3d2e7a58f5f0436081459645df8bbe179418e40f381ae03ca485c02d121601ba37dc6fb0e0a068c00281d682cb130c0b24fdb9c363f6c21350878d523bc2842c0c9027e0572841c115016a0572840c32b05a503c606b80f0a0ff06ec0e28c9c9aa3) (ReplayFast.packedGroup 6 0x9d41418049206e2012141c187143628841078095139e05444398867206e072c00489c5145508c65108435086e0b6450f8275030e286c0df8231046728ac04289dd0f3a28a420188ca846302144ee84310a5208c431b8fcf145223343788a34846302143ce89dc830f02144ee8187045e12f425d8435086e08c417d82d905ae0cac1bb4231810a27740c38233145e08bc5108231134e10c450f828306220c4c4e78a3502a219a401bc03702ed0a0e04289dd030e08bc5108a1f04ea08cc5178231134e1e745148417125109d604289dd05c20b8c4e7903f1469061e04289dd160628d40c38085100a27720c3c08513ba12f425d8431139e3704514843b030e28ac29489b11cb2353c4d382fb1442287c1bc8151006e22141c38878830f273c04289dd1b8228a421d818708f611b40988187131e28a420184310246217a0c3c08513ba00fc25e84bb086212ac8318a3501ae273c0c3893d159a3704297830b05f628a451786871442287c1bc843b0cd200dc80b8958830f02144ee80d7139e00fc8318a35097610c42558231045e08cc4d38a21145e1a1c3348151112e10ec0bbc3f91451035e01f8431086e0c440958104810b02144e78d3f125902166e18a2b125a02140c08433086e00d43b78a351bda26e406b8a1b1bce071c0c386eb1bb637fc500817b00b23bb206bc0351b8628ac28a80d7140206f429d8a03030d035e04282b3125a37b44dc82831f7a28c41998a2504ea2894496828314621dbc51a80351b8628ac28a808503e612f425d831f065a287c1bd80d705ca062437586890ef205dc161834b09e628843d3830f146e19e41d04dff8a76417a6f6c181010a24b43b78a35018e03046f3c241058a09123b7c92d019202140f980351b8628ac28a82f103121bcc367892d1372033c3b789a69b870604042892d0b922e7a69fc431086e04ac01e8100973f034c0678244925b2e7c4968a1a973f263c1518dc3173e28ac2df898f0546370c5cf8a2b1a7e28c26e1c98f005607140c386f30d860a8c04281811b5226e46f682451bce16ec6e14ded9bda263a6e1ca2b131e370c5184ded838a00ac0c386f30d8636a406289b89bcf02140f98181134e09142dd8f2114612e7e04281810b962e7c1224dc3805607140c386ed0e1e1bac6ed808503e6331c6f68a01144a0a444d54d3f805607140c386ed0e1e1bac6ed808503e6331c5008541055209341308de11371331e12d900e925b24b44c74b9f8862100c7f58a28925b00ac2ea8a2b0392061c37a877b0baa28ac2e78a2f0a3617146f58a30830f02140f98d9d0a3e145451a8637145502160c385d70109172e2188dc2861b10c421b830d213512e61868d3e830f061c042892d0bd211b423c8a370c8233342e5855f145e198c2e0882d097124b60c385e9010a12ec23c84ab08da19fc2e58640830f02142e78186858b0c3c5cf4187946a0bd46638a21010a28bc10c89a7061e34fc25e847b08da030c066813102d5021650d8e25010a28d41878b9f145e083417a408594360bd4105820d134e28bc0c381c7037207145158a01131e05ec2a088631f8202146ff8333053d061e16281868de310ec4e742c585ba0bc469f89ce830f10c45168a291bce147c71281870dd61bc434487b51cf6198449682f9061a287c16289ce9cf710c45168a291cf60be41868a1f139e176c21d85f49cf710c45168a29125b34fc4e7843b12590b161628e7386920e8a712ca2104120bd26ffc4350866148c7674de7886200e40188a29145a269a6e1c4031d6a28a26d4c04f00dd34fe0219070973f19f45cf4085807610cc21b80851fe9331e10b81fd145d11be236846e977307dc5ba4b3996722ee45a5820516b52ee610d820719a92ce65b18cdd0406347a596cb2d0416084c0fc8c36965b2cb459c81f516a92cb60fd820d16592ea66e4903f08992e7e295904e96cb33446cc81c316212d262458e7294f7188430e83d886d70dac53d4b1f963e2d7a454c1431d991dbe01788a887bb00b41ee46b5844a1dba28ec6b10d6900de28e803680e7133c03946bf875a1afa591c48d218d2c6631490a6962b082c83042c183f60b02589c29321cd0b1617482c493b70cac86a4999891a4052180c03f16690a36180904283370a340cd4987899a261a41bc03f20c508f611e89da812302447f3457b812215ea41ac2871bc213fc6e2475b80461d6a411c0c71fdd117e270845e903f0ef477f481b892e3b2a40bc4cf1cf518ae354902287b718ac71241b787b606dc0318de6900f044c7bc8e8e8c4b196c312428380b20a0a402c0490622064a400c2951f250b06129808305810c16182836301be370a3f3c2e505d232023b7c30b0edd1f760be800b003e02346d8476f832a064c27c800b03dd058683981e9028205823b6c51b1f1d131e22984dc893f127c6638261173d127e12d82591771116e109845b04b6096458c445b96920984589444f96822d941398b1487c7325c69f8273175105ae0b5899887c3122447d431b849a06c48704269889a0c6c227414b89b60f8a03aceb10eae1d3c26b840d09c20f9c75080750296106a011c82b04d2008c1f090871069008e01183e0821312146ff40238d1609a440d881f0212116c0a1868b07be004401185a3100a43fc1e187e5216e1fbc7c18da91046040417a8f5b01d202643468b2288b7)))) (q (q (ReplayFast.packedGroup 6 0xa060b488b0836f12ec27384990c3a044c243880d0686203c32c865505aa193426184af1c76333c3d48df111a224241a78e230cae196425d84e70d3606dc17982e50502300c655812b03762bda179cc61183a09cc1338b951f0e30ba140c2e5039206f45e9812b159106de6a58281189904f60c283dd09321874326865907420c6c1b985cb0712195432b86430976139c18f82bb05aa04f4540811309e60e9c34d83cf1cca35340db872f193e1c741bb8803199e1ea446385e91a9606f4179413d86360dcc2e583890cb2195418f82d50c9a0e840c282bb14a629441ee813b09b2190c277816907563524732869b0e6235343738775027a108c4ba44ef8cb2195416a84990c3a195c32684bb095e139c3f987f7199e1ea444e8d4b0da616ac7af8281189a0d3e81f84ee86170c2c564418587ba1264326865907420c6c1b985cb0712195432b84c30976139c8238113030a388c8418e1502ba0b54490869b079e07c44648fd7120a067c6428caf019609541a7474581de039c42b469980163a4230ac1132106211a2e5c37306361964491838f0c9a0e8432b84c30d5e254c0b68169109e22cc711849906864464089869b11aa43bc49d890d02ba067c7c38caf190a032c12a8c8e863721fc1b9865911060e0c2e5883d0fde1fac32683a10caa195c25d84af09ce187424c886d0d321d143d48ccf0686220415d8d4b06361a8c36984f70c2a0a046268f3120c50a060de81c7193e34341408dfc8da7142c5ff8533193e06f4626431b910221b432c88830d3616ac2d7831b10f51a662e5883d10fe0dcc32c88830c9a0e8426186990e8a0d0c36947458cb219541a182d48da722046a48e2310c91b3683c90ba8b9704841eec4c302d606141a340ed81da22321b9c3730c9a22421b9c6d30ef2044c26183dd0d9a193432c895507020e843bc87450caa195c3218bb705aa252415d8d4d0f460e9c1e783730b96246a3d1c77909e61b4a3bcc64d130219343b7c16911811b4e369864d10b51d16369869b0c9a130c42d87451c4623023a2c64d0de305a44c046d382da19344c0445f88be1b72366c64d12611b1e1a1816a836f37bc0db4689920e0bd20d1c0530a7609640d1468791a60aec46c45cb86ee437a185c30b1955162673b813087db0fb465944f38986388a277c79d0a6629a2219c04920e90996132826d195d0fc664782731a410f7634c815e86ef09cc1338bad1f0e338a1a5cae103863472185c1c918390b8e6538d19037207040df8c591ace41dc57942c3886e42ca141c3c31d5d09d6145907284bf191c09d8ff106ad08ce13082a8845708ac17a423184520bd20c3c563082e16220bbc177038e07144cd41779312072c4f84151838237fa080c24b05e903d62a3828920ca3b6a078c18d1e81035e199829106a5027e2b480370a721c14042c7390b4901f6363809e806f09547cf402f810a2774017807d006e0c2c83b4037810a277403e803f005e061c50d8435086210dc51580d7145200dc4d38837146a0c3418589cf1f7210ec517841711d624d40e082e91402287c19682d680fb00bc0c38a1b010a27744c7830b01e2048407a8a2b00fa072c01b823b134e28bc080879d1451040620b83dc81eb02144ee802f0616263c0c38a1b086214a431b9075146a378c72c879d1f9e00244d3823b1452273c5178417087623ac49a81bf05d2280450f832d138903c604289dd005e0c2c21880f10a5218dc83a8a351bc639643ce8fcf004e269c0f9823b1452273c5178417087603d41f889350e8a039c36880a081e302144ee802f131e061c50d8a2b039600dc4d3807d03e608ec517850f01ae28a42019041082e1d0c3d1879909de155a06bc08513ba10c41fc407d945600dc04289dd005e0c2c4c78ad71452100c06b82c51f9628d403e89ce81af28a44d38187143628bc109825e80fb263c04289dd005e0c2c56b8a290806061c50d81cb086210ec4744037810a277438c802f810a277406b8311010a277406b8a21062628d417d8a1f139e053c510802f010a277411e8a2f0cd210c401b402f830e286c51089a7041e035c04289dd005e01560c582f4805f10c421b802f020228844d389cf02a2035c04289dd08620c4c51a817708762232017c187143628844d3820f01ae0b7404289dd08f611b40908231139e00bc0a882fb143e03c436986cd1be626e4098802f010a27740bc8433086e0154012807d1f5508c606b80850622277206bc4bd097610d421b80d706ee0de419582d681af288421a843705b2287c1188a25069608cc06b898f010a27740228187143641d451581cb0b96235a119c437010a27742189011134e288421a843705b2287c1188a250696273c0a882e110f908c621a843705b2287c5108187143602144ee82310466269c1998a0104ea00fc024898f139e06fc0a882e110cd09d60c3808520f22772119ca1f01ae263c04289dd1dde28bc022831f030e286c83a8333145628040e5850f0b96014429d883f1c8908c621a843705b2287c5108275086a10dc16c8a1f0462269c06b898f010a27740228187143641d451581cb0465035e510808513ba3bbc13a8a2f144202144ee84bb086212ac41b80d70f3a28d434389cf145219a421d89368463061c04289dd012a08c44c7803f20f108c604a8435086e0b6450f8a21030e02144ee82311402) (q (ReplayFast.packedGroup 6 0x3c86497885913063c564a98f0f1e270d0c4a34eff9dfe22fc87f885889c3138442a4f0189b2385a77fceff0686216277fc9811232251c4c1864512da25d473489629dfb41dc57f4efb83723192451c11d079a18a445143ed9b060fb45da40cd819a04c247acd1705ca312a141c1430505192e7bc88f483a3192c0e8835689a7105c6c0447b89a6135c4b544058c921012165c3990595042623d810898b3196462c46d380561b4a42fc65b10bd172e30d85ca9647134c5914b158a2a2c5277cc5ab0b4e3b9e011850a9c333aac2d385ab00e3008c70c4035806a01c2667c6af199d0a9e12c82a6880b0eb42024edb82f6438a3b2c17d2171123624687649807300c0a68b729da309b45454ecf8bd605d2159c2b31fd93b366de85889d973cac79882448b13044c70a85889d5b186432487230e5638ac19483571d5a1a5a737c3cf0b5e02e40b24e438b2a390a1bbc3771cdd3aee302845109b61ac432990c29d5f1abc7198cce9d1718147c186b11d153ab60ce81cd1e5938ce357861d1cca18342fc8e3314913a761a2849905aa41bc70284fb0fed3a4609e90389cf7181424a861d1d561aac82885b70c81399624a86090abe19023e7c57d095a1f3c71f4e458f3a114a721c18d048938ee14485b4817b02f41e94e3982860f0c85a8282817b03dc07d80bc9c4b15142434dff8c4212542188dfe9c27168c88486929bff37f419e4ded89b611447c1804b0c0a3b247564de79ee60f7253eca7d05e9378e32990c49b8704f470683469b6f05ec0be829899eb122c67a4dab80463c9a270c4e11d75353e30f861b1edd35361fe8efc9a971ac42cb90bd19e20adc255862d0c6e35262438dd70bb100062ac8f11000134fe20a81528f2311d424286408b3f167c2d087909a2b1ffc0b54d0d890e37bc84b4cf787924222678c39b1e01338e1fe8db6997b07b4653c00b032d23e647c82d691970f3c78b8023119532765028d2499172e947218cd487e30fc45d246a1895a15f20b2c6a30d4212140b24c59878e050c1bd4c4d8686008c24c86af0c3a139c31b87a9199e10d461782d2986f090c3a28246985f00540888ec69773090c7ec8246976f008c71c4bad9c963aa25d4c4bd02b9211e42387d08c471864885431b8636188a5bed0591d510bce2bf82f296c7002c0f84b5d82d222f25abc3851f11292609e8a4896ab266c50489f0969f168c8344b4b9c9a121a56ecda715b92d2642b816d11192d06357834110cd23167fb87d684d309a44624b3d967a2d0462e821b166d2d0610b821916e52cf65c38c77042a35d21b5c09106d52ce674e807a84d33724134466b8c8a186408783b91c4e1f443e987c31ca219ac78a866e918b3cc45d48fa508a90906483824111891d16022907481db1d14076883c9667248c498838910fd2cbe57f8c65039235ea596cb7b1b02081c6794a999c321a0254ac85d20562162540d00d12f5294e47386a911c529461a1807a946f24b479c437989620de251aca35146e08241058b78946f3d9c6914a3598c631241078b3c9463288469181f519e128be5df82ef189121ae6d0908c825f04bc850480f85e23452343c68710d60aec4074a2b86a63ef406a4a298012004c0534a2580a214ec78945118a22068a510c1fd04120bac5ef4a1f99de09845d04a1b8ca60de2509c02d21ad1e5e68d8b5f04063362156c797055928165028cf3041e2d62502c1f903ee2dea500c24d134a095c6708c9d04c634ba12bc257197a09446454257849e095c67c49fb931e0a6a4f8cfa113e23f7c69249f19dce07dc62545dd8bba27c44fd81f7042230da4fdcc45040a30b24f8c5dd1df6085c77c49dd8c6e1a02475c08911d5120e23884828bbf0c4c86d42cb8ca60b2c2ff85df0bcd273e50880d49373133c5a449a782fa263c6d2499b93363da4104820f167d266e5bd8c65041634924c7c0231425007600e89fa931313847ee48af915e26245bc81f919e1262610781f716ad25664ac81c1037e2a724acca9503962d1a49bca991682070c5b04935967224d449b81f9177124de49a8ced041e2d5249ac211042607ec5a6492d8036003405348eb8076029a474c25919092366218909891a700fc06a46758cfa19d446948d7801e008408348d38bce39f2467c0150012041a466c62720a5232e05e8db083ff2cb40ff48a983d241cc047815c83ff07fc4548219215522a65978201169521e643c8b5c9137002c79f48998aba386244bc5331da1221616a82d30a0e006c0f7487d895212d433f487996fa083459942a385463d14106820b171921ce6d5880102c521a630e869e90cf187409e869e90bf0b2c2f346f98a2e1be241fc83f1139211e73a8354907f226c436480f913221a23fbc3f708a507fe5968c4519ba07fc5b146878d0e233a0a3c1ed0af607ac0a384c48f471e8c3fb8c31040e2cca3fbc21904022d3a3d1cb7d18d607fc67b47799b5e386a38ec3c711511bde03686f71f291b4e28a81c91b39195e2b4826703ad18d67fc88b68b9717dc2f344f38052384a0cdc17d03362812277c495090d108e31a8fcc87bb090c2ee82f487570a1c06a43778caa195c71c8f2886e72bf457f866315f10c6e32a86571c663ca2179c095212500e601c8dd4836f002474e41858256035209ec6af030a0f74326865907420c6c1b985cb071204f41a18947036e) (ReplayFast.packedGroup 6 0xf2c7d64eb388e211cc2a68ed29be73b7c4b143018602008c0bc8005212a27746c84ddf92de25c4354896c8da31b4465782591765374e4448887111601cc4464dd1996232a421d8bd29b772a6c49acaf9082e2bd2123c247126a0bd26bccdbb143e072c6bc4dc595aa07ec57c4dbb943e198c0e58d749b530d044854d91911e2244354889294db072c0df8caa94c311c432049d594da298421d89d49a332a940e58bae943f2be43318afc93573f1448d490b8a8218fc78a42c195aa2be41608aa490ef287c12a825317651b2e67582551aed0c063a1830115c20c041ee8c3d10da06ec64781c91a3a1b2c51f85410212264c5d288771a310c063a183008de708346ba430186020f7443687030e821bcc0e286cb13e6150408481f3106a3d545ca887782c621da455c71705550c061808743819e0402180c86d060231840e28afa8e831d0455c81cb18b91d060e381c515ed0c06002874102021764293874318be316c5ca85630a320984155870f0efa0c042c34743800a17643a0886d0e060f740be81c5154a1b2c579868d0e86008c6d8887782b221923a1c541001227140d987cd11251d0606281008e07443c0e281b915911bce55c820d15f11b4612d826117391b2e14289aa8d8b100c36246c18ef61c5c15741019eea040235bc17d0cba41aa296ccc704b63742119cddf04650c06331863718c509fe10f827f0aee32f20c4c3430601048e299898e80df04ac7b040299156146428b8d731b0a01347d2860d1d65001601485cf00520014091803f0a5e065c01480050246033c5bd822919e602040f98dc91ae600cc69285bb1b0600dc38186cf00dd048e63280050052033c5bd8031133634948688d7303121bcc3678df3014303245da406d86823cea002c0050b9e00a2002caff1a4a01b45bd8029000a37246b986b71af616ec3a18d8280df07cc114809b010233ca036c005047a00a2002caff1a4a31940e2802b005202845bd899b0d6e35ec58a86f30d9e1b0c04d800500da01bc83e81230a5a1f1460446b78b9200a2050caff1a4a31940e28f3f018a35cc5da804f0b9235ec83e86c103e6242a014c02901a602822a9c4171e2505460f9819681431d045bd80290aa63602014c74116f63604692821300522bfc0648bb5014237246b980330a32105c6f988770d961b4412386b70d7a061c6c185bf1af6054465983010686368a050c02915fe03245da874116f63604692821318ca092c01888771be6105c3658d730dde3dc458a8d7a80531d0469280290e822dec6c080a11e2500a65bd80291b0234941098c650a3607146ea474181a2033c6c08d250e822b946798f1d018a2cbe5da82c104a61bfa3a0caff1a4a360463281c5041a374c3b646c5805a144c6d48f111f391b06632851515fe013c69281c5005635cc83e8da912161b0436289f11bb61dec0a88f9d196636ec6c143398672121a0c4cc650a4200cc0b88b15031206e46bd8cb310c60cb431b8e52814300a41098519082e028436586d10e821af46c881871af6280e2df8d828e87072c4818cf30ae200a420185131f3a28943ca879919661bb43618b15206a31945da82291b89154e2ea85c50aa6360a04ec50f082e02722a9cd7b0a72143c57f85531ae637246328b2f0432280c3b645538a72143c20190410e861e642a94f3f8a5a3a92790c0d116f53c563188bfe9e2737246b94f0b928e24640cf88e288d7122c2354eff92da3c844bd4efd93060ee44a34ad790f62b5c4414ef59112221c4459019111905961e785af02c939264418893075a2202701c88310f60ea44404df7a0fa35ea269cd7309a62dea2bcc5791f0d2b5e0e782f4931707040dc81bf1af63bf463243ed849e094c12a83ec908f380c0f8470990f6220c1d88892864f262c45c421d8e5a0eb442340e7925e0c9c34a870901ce0872384c6b1091b24bc193821d0d2a1234073c0e7181207cc4718183100a3192246c92f043a039c1938695024207cc4c089830c8a12344bd8ad712da392404c85850e112b5e56b8ef517852b5e24a81f315ae114c4b688971e152dd604c8b748f932f0c602821916411c1e0df8c2a8d2b0874090832703e60e7c34a86e19c1e05aa34acdf7043910561db8690843b260c1938859125e25b434a88bf026a08744bd80ef1e6e1b847108e1b12c508764b6821d082a260234ac92f11c60d0c4a386191e1e254c3ae90ff0d2a427210ec09909ae19142c28e950f821f247158707043a22fc3358f12843b238c0c1821d054a24648268777074e1a444a347098b9a2dd234ac3a7123202a44ba82a5033e168c38486949deb060c471497d81b63ce2373c0ef12f90c9e77f8167064d13960ee829f10760a62193ceff05ea216449789831e2a0c9c77a8327130624bc20acebb1e290c9e4c1892f13023c4c32284d9026a139408783b90c3239c433587d10fa61f5c36f87c30e9639443738f0102b602a41938153012a0adc4b1896d082a105c06a877100d2115c796d00512e90c9e17483269dff3bfc09088bf13060d1c4b68e0f12a625d43bb89190762192470989628f571f4c72887aa9e571ffc48c83b70d223ca63e98e5121e6238a793c3b11c253bfe77f885905ea3c4c4c1892f1e1e254c75d8ef5925e25ec077839b0b2e1ac43408c0912da180c77a8d731e430f9c4b14eff9dfe3c8247dc64711f5))) (q (q (ReplayFast.packedGroup 6 0x7040df8af680b711b45f54019800a027400c8c8f02e6016c7c780cf168605342ef8bd280b705cc0028019191e32b43a1803f133e07cc02d8b43019216fc6d98b9d0da232a403f82ab0066105c3644173800a00646478ac90e0629b42948fcf17a6001404e8cad04fe016e2948fcf008a26c43a2822720c607cc16e82fb190a32c464f85650cc6145c2ed85870f421ecc2fa843907f6374200cc005013a05cc2b181c10cb2006406785df180500660b98659106e1a0401f80051bce14a44cf90771f9e08d417d863f0c620d1403d801900ae016c66784ef090e3e044ea8a808d7b3b9473b4659800a1d0c0b94563813a158c68e8f5d019e2d6c0a68beb0bbf0c44037812b036d158e3a185291f9e2fac067809d08db05345ad4173800a087c6f3809d08da07040df8af915ee18dc3408a1f02e601340228dbb12dd05ce4c081c1037e2bdc41788310c6e41d40b9834502da2a52236c09d1a3e2b840e18d1d0a5218fc31b8fcf1a461a045f5866312ca01ac42d83450f3a24c422986e682e72bf428b852920ea065c17d81f315da36842ed8afb04b6158c0b988aa84ff05345a1421f8e061af461e400584fe087c00280d116f60adc17a809911b90b36028873e84ff034410f8b7b000a0b3415b880504fd0b366598caf18c909fe0a68c0884cb06540c984f91dd5087e13282cd0bbe1ea410f82b51416196401184e702fa187447490a51d3615dc236827e8f53177c13280d11b4a0ad415b82f511d23d0c4f59087157a40a444e45df859a099406888e50bbe087c6e087a88bbf0b346d288e48603301c5e142cd84ca1a04166821f0bbd0b366d2868104ca034443686070c0a232447080ef056a0adc46382f506021f2446e889b01322ba406582cc9b4b1754069830a84cb034415b82f5056a36945ba85c5019609925bac87b1236244c2c28b748f530adc17a8d911bbe02645a185d501a61ea26d2c2b701a235de1248d6d8bbe1a02675c34502d532be0de85d51af531862a38da30366004c1e08da497673d7c4724b4b8abe12645a54a539aea33ac1038b7291cb294c4724b4d96ee2d341368b16975f06c40d784f70012065a5d0cb771686099c5a64a5f807e3f0402c8f9114bd2e566b78b71040e33a23d4c7a91b76070c6ba841716e52df624c834689e32df42784af58f3606bc0d881e3209613dc7ac44f1859a13c457a88478a7614542aa8f1f1f190c2e423830a96fb13c40de8af59aee09cc5d74579902615e47544abd97622c5c10c8b9494fb2dc410c8c5a933b06bc0d880131339277634e904b20b123a64098b7c86030c046564847908e06f40e18ab8908f317457b81bb195513be21884ee8f5335b457a81c319511a8e87684e71f5a1a8c2398fbe89e331841398b9486032d0c10c8c1c859b2ddc1398b168493092453e426584ca32bc642826d17390996166826504ce2eca166ccef04e62e8204ec0051bce0c0404e85ad0b5e16a40118a991b2102761668d1f1bce0c0404e85a70b56008c54c84f10f52211c12383010b56169c6f38023153203c2423c0051ece348c33188908f530b3404e830109e2347434d902d04e2323c7ae886c89e30c042d38de70046157c76a84f1108e1ea412348478b56008c2af85a71ece211c3a244f19bce16ac011855f1c9618742d383dd0202022431b819a813b0b3468f8301000a1fbc6c886810c0e277468e84f110da3f647d2879d11d22d6c01f8d1b013a2e92278c9dd1a3a1a04302866107ba2af42a38c8f1eba13c24eec6810c0e14fc55e8b40926b284c570409d95c201fc04e46bd83762b82278cd1f07ba040461e8ed91f66146c0f98d1b02e21bd435e877b0b0e13c42df8d1d0aae100c0678ae091d320040648c8f03862b82166c9dd059a1a046f383010c0e181470c8b411fa238ec72f8fd91f4a00fc4368a6d11d224d44444e5f93ba397a5a0cb410d012d8e7d28b63177127764ee82cc9bcf05e40be83dc96830f745dc90da957b05f42bb8a988d370f742bb8de6859b0c0416685af1b2200121b4c013001601ea166c301000a364443d8369059a03c412380c504a609c45898b4081e305e4011861d0b4e139c078869b08da3d1455e484785f63682236c5331cca19042368846957b008c078869b02f2169c2738ef9033210d400588470bf23d6a078c17910ce3a6c078831a859b05e401185a70abe0c6c16687a99f1232f2166c179004616ac2af8e4b0f52169c1238f670e8a26c46d08e97157a0b3413883d11dda02d4129484789ba211a1b4c0051b22008c18085a707ba04046f380891d3640b487483691cbf3e3c436436981223a6c1b4865902fa16ac2d384e70abe1ea47ad8e5f0bf21372423c09106d6211a7c7cf8f0372070462e4f8f983a071c655412382f2048a0f5c1f303d53e2601181790abe0c6c2d58e4b0c6e3d6c6d0801b03c20bec8404f879be60f9c5404f7192ea3da64bc86a912ed3d9e0bc860b1fb11d66274875894bf418c666490f921e297a2a1c5430b693d8685b882a9eb7008c2d585a71cd6066c18d4f4585f60c4c6d04f15802607b219dc0230b56169c2738ef91cd6392c21a833a91d32dcc0e08b4284a7094c5d0824f1739094e12988e89e272a941298ad498c730745ca8c5d0a22318a71dc5770a8e38ea788c313069d3b7e3208621068d0c0618085d89da72ddc12d8b428797) (ReplayFast.packedGroup 6 0xf0400c8039000a165c17a80f102fa1474237886d08f6090446e88e311b6238446f80690132123c3a4424184822372237c57102fa164c0118e4d12022824062865305420d9c2e58e7d0a9a11c423b847d0c8219ec1b543fb8452148c2b8817d0aba39347b681970a16182c005885f09350b264f48a3d041626b20a3c653028d094e0119094830f00fc2c340f181e20b2401f80050a5e05e40c3861d004642547598e80830f0b240c380190192094a164c187003203c400283c102e60b22129c253053a26aa164c52f02f2239475484af0caa1fec5d68eb31e2233320c3c00501e2061c01f824a855f00fc11e9079068a01ea125c52f0b2e065a0b9c1730592323a0c3c00501e20f0411e80190b2e0bd4125818684830264157418780320014078823d0b2e0bd40c38f3b118e0d14120829c87bb1b1c1ec43c18b92001219dc6510b950b260b98a6d15910a9e5908b7108762de2125c17309d60a9c6424187830e2e840fc824a855f2d6c1578b42854f07e4647424b990a096c6774241817205aa11aca610a99087e3b489b281e30064078821f0482231c0628252843f0064002818d8b9200e20c3cc8f19aa099c69040f180320a7407880c5048103c600c829b053a00a441180c10d1100e67c78c8f1eba3472014c21f0e06323a00cc5cf000b00140c68039003200a2039c51904c2084c0c38de5055500a60398d8111fa34946c185d9132603c45da82f504c2089c5bd82ab0e1e1df42a9802880730064153818d000a31946c0851b1a4a083411a82f50072092a11ac54705123f0457f81c5046900e66c08d25041a146c16485d90a4e00e46b942c99a4a07140678afe858308645bd42a7803231946c086b904323c820f4c159114d06960018036831b00646798d81000a06946928f1d031a2004597418d803200140d28f1d05ea29d453985d91b5230da0a4c877191502763a08c3d15c2072468e40738512318471d401980320014039854702f602742d785a7004606cc0d88c610c520f741238a2903d205240c6813d16261a7a0a4c5470b5e06cc00985a70822005440081b114aa0f040a486290012008c0bd81990a16392c19d82c908de180426e41e987f61a0204ec00500e6006404e8e3b048d027600280731c76001403980190a8e0f74022809d036216d427c83410331027600c82c107ba372400280731002008c067804502f609341498db1013a14cc34088e51be6149415381e88a4b0ac40e58d191af2359c0ac88c08563346c2018d1c813b01cc12680051002006406783dd008a05ec4d78199131e07cc04e81e911ca0ac46f94423868606d2160c5bf00e50ac60358189868a2a5204ec5ff0d0101ce00c800502f6176404e8247020214a42b180231b9201cc0c482b115122694004834120e90ac6002801902021504123817b056237cc1608dde8313062443142c1800a05ec2a08019048e040415882850a5236ec0358a9509320b040ed81df1c9a142c21a8343121e2ffa160c529032e3964004833f13890ac66b681df1531027601180190bb200140bd909f003217640628023000a033c2a0817b00e6027454489a500ca018c514862106860ac46f989ab152a01ac5708afb04c22a92158c6811e12108c292409d813a1ddc363409d85820014142817b0032176404e855f0a8201cc57280230a9e37c44e28009002a018c514889f0562077c21a861b121e2a645a584ef1be6377c54a90dd1501158e011854102f6392c18d8fe1050a2692160c00500321764067854102f60f7402289b10a5241d40f98023018a42542b180731be60d1454a806b15c23c4c0f4cae10dfe0b0200cc005034a23f400c8c5f04f60adc41a85990bbe2ec42ea8d7501a62be41fb81c9142635ba00cc2b7000a069447e827b106a0bd42cc85df03d2034400c8abd167a0fdc2ed8a7c8bbf13dc27c8f150365176e201895d082e2cc40e48a12803323f406880d3003107a60d28005106a09ec4ce8a89002607a46e386c6834b0adc2e282f501a209246e08b95034a33b42ea8d751afa0ad406980cb15f22ec4201826d122106962e281a48b0f3e4474041a5800a034412482b7056a0bd46e08a0f14a62e5406980cb034a100c6bb8b7512ba105c5a645638a4a19443508a988a5b18e4340434b84d626aa18fc25b21a5028610080a0855f3b4c6f48a9b198e2dda153cdc515c109fe13990d2834b2a6c1038ad481431acc375876c80332ae410c8a9a800b001400c8cb31a4a36040508d7b0bb214ec28781c1034615545da87930ef6376c38b80c91a4a070429d8aff034a1e2c18f83ed19e627ac0f982ae814334946c0827f054e2bfc2df80a0854f09fc078852d140509fe53a8a73037206fc4c58c6515fe0d1401f863f0c6201ec02bc0570f7108d60158dd48143360469280f11b060a9c05040f183e6084c1068b7b1362319200cc005046a176413f80191bce02743fd834b0b5e169c2d58a99019e091c0788100869717642ce834b11c9094e12990f080e7153c039446d807e3e921fdc611168109fe0028019046a09fc1fd809d11c6239430e85af02da05a4421889d09323a0c0898641026240fc34d43fb8b3a02741a5c6810c0a181c46488e101de236c46e8ea111bd09fe11a80050bb108d62df80050a9e00646f380738046425446d88dd11be239434086050bd201cc47041738696)) (q (ReplayFast.packedGroup 6 0x216c265883d0d4e137c30e837d1d3e446442788490c8e04ec1d4885310aa01d4206898904be1d5c768400780a607440b584910d4e187474f9119074607cc0b688870fd21fb4440886d111a21ec035810d1116222467a86d9003e02b405580eb01ca001a029c05302d50746357861d0c1a12547328e8d05f20f02029c1d1061e213c1cb861d1c820f1c029430f87660746187861d06fa0d241d181f30676216c3f187df109a20f442184cb0c8e04ec3579119079a21244288857033e10b420d8e3d0efe13841d4813b0c8e1dfc3c0872b0f860d540e88f250cde0afc37c441b8a6e15440d88cc486770c3c30e837d09220cec26586af079a05b4440888d10da221c086806b111638f41fe87810f061f0c3a586db1e4a23cc20343cd8c1a0f2e24a86408767421c1d9430f8c7e0be418783cb0fca1f8466743cb85f20c3c31f816d0fd61fbc66743c188a60f7c1fb800f199d0ece0b6888286ef049472784ec867705b44484339885a13443b843019e8222a424289dc8563161404c84d909da1e043a787c3093a3a52157c2f910d50ab607790d88517371c47c42878ece1dac3a986e50836128c0a9427f81c61144076424189aa090213ec1bd15a1092e1f380e9164636bc79b424187ce122c2f88e2d087908a632483568447086461f41a99b6e13940124197909e1cb4426418d8c923c9a0c3c3b30762229a06bc06b0db1027e42783ad109901b6036891f129501b645a8faf1161014e0298f1880b7228c08e83cd10e5014e4f582f918b1007e267874880332a4c54f8201152d004645d88c30b46229a002c0050b9e0064036801f000a0044029835301820d0c85d86e11b71014e6f0854900be2a240c3401f802200640368287003e030485d401f800a004400c806d050e017c1574011803201b4400805f00222a2400f805b013a239402980c52175016e00c806d100200441a9818d000a00640368197003e017c0088a8906a620044d588e51be6035c1a08aa70f3a088c158401f80da031400c806d000a007c85d85972225007e00c806d00220d4c00283410b2e3cea008c01100da02e43634011800a004411e801900da0a44143805f02f640044e284f70a0602741bb88e50a3a165c51682f5003e236a008c09f068201b404f801910020f2c14390bb035200443108f6105222ecc02f817b000a3cec7dc8f6f00920cb419b805b0c6e18fc20091170bcd004600282290022092a114c0050a5e00640bd832d06820cec2c88f3a813f00140368019050e42ec29782911002017c0bd9001138a140c1bb822917663f3c02dc28721760a44126880108de36440f98c0300b6072c04f8afa845301b400c8287000a02e485d859719d63cea04fcaf715362b5457980810d1a027a111c1cb0d95087e7c38dde832f08a4889418d86661a8a0b9c4f7055905962b487a682530cdc19c409380b20d0c24c81b509ee33341a2904f0251007e0498f650806007a049c22315c101b603680d1000a01b411e8173012628240a483c1019e0274463409382e6008c002806d047a00640bd809302ca4254067809d107d024e0b9800500da08f400c817b0782033c79f809d11ca165c28e82f504fe35c400f88e70d1a0a146b2408f80b23e42036c0050b9e05cc011801902f60014049806d043e023c0c690bb163226720c6c52f175e166c2b68fe0811f024c0b9801900da1a8c047828b2175023e00c809314be0352036c0050032024c2e4830105ea01b485d89a10ae2177c4ce85991f4e38442bd859b1d86194c009808f04fa236413f8a51013901b600c800500da2eba049c173004600640bd8005031a087c3e6809304820c6c14290bb032e00240da82ad89fe166a120c4f70a5e06d485d80130481024e0c68005003205ec0b98023043e16542c7831b1cd60a1434e90bb095e12fc26186551c96024c0d58fcf1e2204f417d818b004a038423a8ccc831b0064002830107820634472846f217602742b8828500b2166c27b8423055911be2978f3b032e166c1a0846e831b0c04126801908fa42ec14283c105ea3d8c4d082c9217605cc00c817b000a14747f5827d031a0ab4275c34302510ab61b4849b1e3205aa13fc8dd11b60f9c470418d813a09fc156818c88fb00142c9830111a6065a180c019000a165c47285c908fa027402c806f1b22300c02d81c7060111f60028019004617240bd8d4f01aa01640c3446f801213fc0da428b86662bd2094c059093204a213fc935174909f62758b7084472b540fa8ab8803f316c00f8d1a831b144c2ac8555080614e457d41738b760012078cefd117d006600285bb00310236354882c807312542fc8640803f07d4674401981e2001400f82290a5e00646538240803f0014078801902e605f400f81f3045a014c01190950072023446386d109e2323a046c01901e2008c0be8173212a00e4737883e80a715e41458f5e803f00140788019044605cc2b8817d05ea090400f8089011a063484a80530b3509067088ed70935088e0be8023043d05ce00280f10032088c7af827d11d1051e2b881471f4d014e7b1850d0a5628d423e8173191e34845d2805304fd05ce1058c6280330f0400280f108de0064114852f05ea08f40cb803f02e60904436450b801a0b4a275cd1b0416316a23ecb5b1686144458b446f8782006401c846f11c911c601e8b3888df) (ReplayFast.packedGroup 6 0x25bc7878d0f12e1027e04f858888fb205472b881888df038c077809f1042162220ec01f084610f408984e9099a202c4048921124e12644648e3d0efe38ac39689330c3a441452486af21de241420e819f142a121a234c63b0e6910f61a1801e88470d1400f441d822615146eb815d027e1624467840088370e241c083451261103e274835317523efa1f6d03f0f3a012479e409f89d236f416a85010bca074200fc01f068e027c00f813d0d5e383204fc01f068e05b404f43e585ea0ce41e0c38b00a50ec618c805316660e3c0ebc38112a9027e04f86211c1e2a5400f884b04fe217435384cd109e04ec324885103ae215c21688531c3613843b041d788a23e0c73287c4813f05b4707885d109e19243bb88551092168c3478852803f05b400f40978d52252a046c08d1065007e04b801f013e001c02986a7217e213c1c4905510b5027e82a8a94812f05b404b8341109a1ffc42490870762217204bc09720aa007a04bc16d10b6213c1a0809f2232025a04fc84f109a21241d48389003e001c26684df056e214c04b86af14e2349442a83ed081a075a04bc389003e07cc04b885c803f001c04f801f0d4e2b7417a8007003e014c1c28ffa803f001c17a809f2232421c357801f02da213c5ab8848813f05b400383c100a61a9c04f82f5152a181c6f6868110ae214c2bf809910a20f9c20e87511c42053c70d43c1813e1ffc1e043c7856a3dd21e0c34102da212442e884d0763214c1db86191f5221521cec91b076e252213bc2a504ed027e0b6839d10ba001c17a884f070a014c2668777013e21421cec16d05ea001c424884f10ba0e141ce86490762014c73a87d10d2621521d2c4b11ca90e8e1c8838512a909c613889a50bb10c066d38300874306f4423439f8f7a39fa1cec6491d7902860dd80a08733001c34a439783961b121b8c50f1f3900e630d803882131204084431d800e0c7219dc00707490ce6003839e8633001c1d0430f8c9e172a179c3ad1d590abe2ae8c4c84bf0b74343419b8aee066a125c4f90f9d075e1c4825e83a310dc61741a3838628920cbc4db1d15062e4ac8936824b070c27940f38382068a074c90709363dd2041c353035e046c7494005800a3492029c6a70009001e0038053111d001e1a28083000e0e64029895302760e7417a837d10b225b4074897b0496258a074c0070d5a193402988271056184c26d8f351cb60aba041c34500a60d040b58859000e014c4a3810d13060e644a983ad02760e7417a837d12da020c15a80b91d5a258c36e824b1e6e38bc4bd40839306254c4a383ad05ea24641e98f0b02c2073c041405399d6001c07480530eee1c9c1a288811126186441e810d000e014c15a839d0732221c445812501e62232092c46b111103a61a2816d000e014c074872710b903a60b6800700a61ddc42686190732213c324813b017213341ce82f50c0e0ad442a80e901e738d422840e990a21ac442b842d01d20574085846b10a503a625884c30cfe214c2bf80990ee5027e462819680a70d140298341000e05ac04f816d11263aac2ce81d11de9027e003839d05ea0e6442e8849109e213435583011d56073c31388430b8a414a029c00707320e740b583410d160f4c0b08023013e05b43f5870910f62b5c4408e8f001206bc029886c813f001c1cc839d0d160f4c0b0802305ea027c42487e1109e21340e78e8f001206bc4218053833e321a003c00713020d14234800780a6001c079898280a70d140798053111d020e76d8c8680a705ac07988590682251c322805312a618643ff8919076e020c79486968107168c4ba405381e621641a0894701060d2409d83ad07460adc0298349074604ec26c8645000e0df42f4860d06322a0407489990ec21dac710872b0dca1f1c114815305e619c2029c34907460adc4a383ad10b20434003837d11ca062c05c8ead0e8e1b5c4b1849300d6014c092849501c6114c1f28f2c8317251c30c891921e639443e9837112e9020e18780f305ea0adc1e0813b06922164415882709b21914271800706fa0b740b58341128e0eb4396821d0fa21f5c15f8e750f8608a47809031039a15942bf851703163a3c1e9824d017225b419c85f30f621ed437e871303ae0aac2078083137a1dd219cc6df09b2191427180e91a7e0ce2187c1f3074603cc0b5885906823cac4a340f3868a05ac1a2830f068a0f1c19d8883107a0d0444086a90ffe21ec1db86910fa63944079433b878e1914354833b02da213442783970ffe0bd442483b70d221f443e18e9510a50f1e1a2816b061e0d043548e73078e191c1a484cb000e0df404b849102da3924778888081e743cc4364097856e1aa41a484cb05ba1f843f2809f107a21340cb813b043a1f443eb82bf0dbe39d43e18787045218ac81881cd0aca15fc28b818b1d1e0f4c1268853148a17cc3d887b70dfa1aec0eb8003012e03cc0a9418b8316029412242238426088a1e3c1f31ce50f0617a839712a50ece70a8355804639da19dc16b1c1e3ff2187c007112605b442e4007868a001a17ccbf31a6210ec6a040eba03e1fca072c4891f6d02b6458819f114d016e0b488b2800f05ac02d8006815710c424a8d0c800f001c42c81d111c6258c0358947021a014e4b1897b111e03a436c896c803f1abc7a088e8800f014c003884d03a205ac42b842d10a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1106847844118fa081461c444183fa085c684412980ca04a221fc17d1dc50dfe58481bb19890b6670782d884e70e2c1bf888284db09cc60b826d172109ce1398267172510f60e38aba885b070c595442b801e039a208c4ff0821109e43d889307762192211c1f7163a10ec5a8441d841e080c5ef843b19b1106e10d8d4288271914347440189223df21f6c4970f3a3cc47d283ee87cb2d8c53b439986fa0e621bbc4cb09220dda1f0c50b1e450f7e0298d7a8763199c585439d99ae34ac1368ba686af0b8468b435381ca0d4c4ad838112710d4e1c7838912490cf65e78bf7038e3042156c31108a909e6156827920fe1c1a167c8cf02610aee0d889a51f7e13dc30f904f0c810ab613c8ac103722b4213ccaeb20fe312a13bc4fb05ad065e2f282fc82df06c40d785010297005416b40e580a6039a05ed0f3076e3b8434840a1821e1eac738409f871e1232046cfbd20f50086167833c803f12243548edc801f003c050801f0042027c0a1808d1f0611440a58e89009603dc4198614811b007c050800f0042027c089808c813f1264089895706860d14882840f127639ec1d8892311aa24344aa8319071e067c3578cb28043007c0078021013e3a244bf909d068a24cc0778967015225e46a68970813f008400f800f014220444ab83450d560ada010c01f001e044c0508021011b398c007883301c9008624c811312aa25444ab831906860d14882840f12760ec449188d5121a17c41c7819f196218cc659400f803e0284345800f011a0084353845101f63e0c6f188111d8602f2010c01f01421a2c007808d013e0d140b78277102a20840108809055a20720b7c68b103209da04fc811013d0236007868b011a0392010d0ff1005003e0cb801f0226133401182790ca605bc0078021103a205471c8e3d213a200c3bf80a9169d05be0cb82791d7605ba13cc1970d16007c072881d102a20b41fe875d213a43fc32283a70152397440141978142204434580e5003e05bc34583432202130c22880fb032d09de00f80a1068a03940b7809f00460e74071875d074e427405490ff0686050c872827712d625144b98961122e23847348a8b0c32168c392819f094a1d5c3af83230dbe1c2c15c901d04f2073450d4277803e1d741d3834321fe42741a980a909321a9c08984e9099a0aec1ab83df0b460f8475083fd11ba09dc21543e186ae1a9c4ae88db1e1a09de0cf875f08821c2c2f4827719e20bd21efc95f12d2237c1f3819f0196352c8098c9286af24544888d4d12250aee4a1893f121243644a0409f8d4e0d14491809f07c905be211835707be038c00f84cd068643fc0b782bb1cae244c4b48fdb12810f7e011801f073b1264089909d0eba3b342c4813106b20d9c00680c701821b321abc4230142254449180ef129a395c4a742bb9222257c4ae8623127d05be70782ba81cb039421190cd02de261485b83b1003e13341a1909d0eba43fc1ab88e5129602a41d38f69135640346ef819f01de17c4206878508821d84213872308ce1194194416f81ca1aa421190cd216e0ec400f8343213a43fc1ab88e5073a25240548f691356403407784890b4618640cf84cd0e4a416c233842b0eae156c10f843e81cb028400f80e502de43fc4ab416f803e43fc050801f099a25543228343209a24ec1d386191eee2532072c423003e0284266802301ca255c4c28933123a0d0c84e875d06ae239c4a580a9074e25e44bf819f01de0f842f884a108823a1c4b340e58046108c00f80a101ca05bc072801f1c1e0d5c15dc2bb122d0d5e0a1908302263854559875d1ef2192c06080250256031c6de835906ce1b3215dc94512d6188c4b9416f804625441a183d3100d0396050848901ca383c0b7891b12ee2524311896e82df383c2448edd120a24ac4908623125103964aa8edd124502d628b8ece814303940bd817f01420d2400f880d068a0ec440482bb016a39ec393882111ae200c0778bd1033e1fe205ac01f01ca20341a480a1068a202415d838107620d0c05a81f30d4e04ec419864911ee1afc39787310e66165c71086e302de181426d867f098644020b7c8090fb605bc0bd817f099a137c41088d7085a12240778785087e129c5e88bfd02a617b420985670a7a1be2072c35701420d2421183b11cf603921abc01f01ca028405a86a706920d141d88597017b136c08984510c0a3e0c1a1867f07be130c71180bd02b90396050834908460ec4353801f01ca0ade24c8e190c3a0abc320413f9d42288c67140e5814202d41a4842307621a9c00f809f8932165c08984e9056e0d0c0119101013e12c425e84c3027e04ac33f8f390c6e18b46a480d4816b0d2419c901700a5028600f80e5068a008c0898f79092e385409d834909d213341a18e9d0802027c74780e301ee0e9c0958025016a420c25884c307da065c18c841b01423abc09d8349099a0f4c15a80d5012a054c36f878109da123c49f8f0f12cd028626f8921124e24ac49489311c7a1034323877f0f021dc4391872b0f86118c23089c1132a279c1ab866f01420ca2200c0170a0a203440484011e1e13bc30e883281cb10f4211841d003e008c0728349099a1264237847d128a25844b5897309da3c3c3bf897f0eaa3ffc524447d803e1264011834911f611f404f8e050902395c49f89651e1e343c4b344819282) (q (ReplayFast.packedGroup 6 0x1e245c247e9830a02dc05984cf0686001c07581b50a02152409681270c9640cc3204185847e08dc0c247e781d616ec211858f099e0c641e287bd049a1f9c21187c5099e0c641a485cd0b9216ec115823b047e1fa437f81d58f1207542b48b3a8fd32ad461c8c351866100c6f9465b8c5215742ff85e70cb60c623f3c12b02d51f963de816a8f930ccc1a344a38946315c3e48d628fc7125424c81028a7f14fc2a0829a8fc3354c1738d888fbf1f7c63682e9189d1f7e17882e51aa91f6e5fd8bc505ce30323e7c0c90e691f366c78c6f05e2303a3dec0b9099e1ef23e4c2f118011ef63fe83188f731edc44543c58ace0f123dbc16911751ed600388ef02d51ece61a8be305ca33923d8cc2917760ba460d42198a0229a2100c201186a08645a942018402081c59b47af86660a723d6c0f700491eae6688c2b05ce32923d4c9ed13de3efc60f47a78d5e21a23c5c3e718cd1db6003876d125d1df680d80eb045640842ff476f8c8e16c23b6c0070ede1db4007887e8edf05543b74773881a205c2bf813e8ee30384012476f800e411a3b6c00711591dae2bb81ee874734a464b826319b90e1e1d183868713223c4a9838913011da608b83548ebf1d7c4484589893216223b3c5ed02b91d9630084ee8ec71534773475f801e26021c3c883070e22423acc05314e5068e289840303450906003837d12da25ec4978981130609044b1475796de2ca41748b8e8ea72fdc68b82e91a8d17c64bb85f112e51d4680188b88e9322e4801896c8e872604007876e8e830d0c70241f383e62c0a246c1f309190f960f98f4881d307cc07442f587ca0bd2011c02305e91cfe78382f482e707cc0b9430183e60c02159c2b305e906a60d482f481eb07cc07a426583e609922efc1f30bbd1cce0f988ea828f07cc0a3473183e626ba397c1f3133919660f986588e5707cc7234725a19e0bd2389ce4305e91c3e7f682f48e173b2c17a46298c520bd2384c1f31c211c1e0f98cbc8e0730dc17a46f997720bd2043c1f3010d047e0f9811e8de707cc51b46f183e624b200ec1f300391b9e0f98a288dcb07cc44b46e383e622a236fc1f3110905860f981608dbb07cc47f46db83e626ea13ac1f304e91b665cf82f4893707cc24d46d783e620122ffc5ff05e90c5e0f983168da307cc88946cd83e643d2365c1f321b51b260f9893c8d8b07cc72c46bf83e63d3235ed08b05e916462c882f48d773e2c17a42c7858e0bd235bcfe305e9161e2c382f48d6707cc4cf46ab83e626c2351cfb505e91a8678482f48d3f07cc76c469b83e63d0234bc1f315991a560f98f3a8d2707cc452468d83e6382a2cdc1f31b8116660f9859884db09b417a423b84760bd211bc23705e908be11782f4847f08fc17a423984720bd21cdc39b05e9089e11382f4845b08b417a4225844a0bd20efc1df05e9078e0f182f48443088417a41dd83ba0bd20cac1f30329064e0f981928b1f163c17a459583e6166a053c1f3014d07be0f981ee83db07cc0f64245848a0bd2211c59505e9063e0c782f4867707cc19d433983e60ce20edc1db05e9028e05182f4814b029417a41e183c20bd2111c05319e5082e43c8223041507f6851802483eb00bc0fe81f703ea27a20feca3d03fa278220ec3110626114a17cc68d05f2083c1088b81171610ec59342a7915e10743b182a703f22f8421d8ce885f30be410d8b1e883b10742118b1e8a2320ec288468d8ec60a9c1098c051ade10ec6bf468980a63602343c5d9019e20ec39a443f978a2f041908bba8047008c21f467580463b3230ac0230c2906a601181a887f7008c1fd467180463a12331c0231ecd19760118eb28cb3008c35b465580461d62328c0231759192e011864a8b13008c2c44647804638ca315c023218118a60118d4e8c4f008c54c461380462262308c0231b41182e01186748c03008c726419b8046066a141c02305050c6e011831a8bff008c7b745fb804639f22fac0230c2117ce01190848bdb008c70445dd80461d922edc0232195172e01190c88b63008c66745af804642922cbc0230bf5164601190568b0f008c7764119804604620a2c023028915ee01185b08af3008c305457380461eba2b3c0231cd5158e0118e4a8ab7008c32e455980461eb22a9c0231b6909b60118590804b008c012425984da309c12c8b968aa3154462e86f31a3915462a88209042e34da2a8cc770422310a292c20519b1146e14281b28a3328bc61e4511938a1762285c02302561af21e3c24920120bd41e381ec871b0e3444843af8de223020c3c187075e230a281c4e31c1e3e12279c52b1d8113c60408dfb03a5139614d8a01118d138e78b83591b790b061608c65167e086c63e42c189c60b046c044e3842e08545c6412588060492105cc6b10f2082c69444e188921372268cbbd1796081c58d44cf8b2e0bd2075c82701d6003c3f540eb81d6209a25fcef705e9129e0e18ab4894b173c12444a38fce3d1c5e744a19aa218cc5e6442182fa05e421086888487090c2ee82f4893b15cc1254493925e003c823448d9e76064c02282468913014c6b5426b99c235141358d2e88df11bc64e4481a0aa0bd223ec217189511be502902716d111a661d8c4905d22efa22ac4551e3a33841028d42864b0c9448644679b560352232c46904f1118e2658f5288ab3c740fb82111a11) (ReplayFast.packedGroup 6 0x239418d85db0f92023a082c031038e133c18c80850a2a03ac31483d70a6e1b042aa40858c6606b40428165089600c428a823f046e05c404686f50ef6163c04982370aaa14dc29c8105025216d45254171835a02140b2844b00621454115823f02e2095429b85470aaa1e4c3ca86fd0dda3e346ce8b51034a2e0a12ac1ad000e059404980eb0bfe17e40d981b106862282082c007058a024c273810482e30214018851502e21bd43bd8deb010a05c437a877b035a0594018851501d6155429b85ff0b1e133c04985f90252139c2da821f151904a600382c5012604160d981b1020a04a20d6c0850062133c11f8633035a139c4728a17074226d20d6c085035a053426781650c660b142118093045603ac27088c704aa3a34095833704ae19744724337847e08dc1ae835f098a20fc06a80b10add09564638343205a23941df835f04ad06b60428165089600c428a823f046e023437a877b011f155429c853b0b763262046c1711f1a2d7a042c007088a059416280310a9e024c115823b046e021439a8a0d0c7204ac1a387bb00dd02160e386391bfa023425a84b706660dec1a68a4280630594049822b046e021429e8031011e0b1419b84c6811f1db40d682e714b2295c6898dfd038a023c57741ad950634ec54281c51bfa2c1c047c03d011d00c6042853d012608ac11b876d035a00c41738d031a7616ec6ca8255118d00c60d680850a7a08ac11f82371ab62db46898ce50a3e00c40408d9d0dd61bf401b85bb1ab111160758628820b00540048445093204120d6c0850a7a06b40b2433789d2139c25a84b71f320dec1a68a78835b0b1421184cf0126001c0758473035a06cc0d785010a960ccc19b90330c6613bc32e85a488e711cc23f8dfc835b018c03284cf0126001c07585690bfe40cc0d684450c6613bc87785a591ca2a1a2b4c4cf045608fc11b857f0bc216ec2e68fd311ca3ba46cb8b891206341229ec0eb0a8217fc2678093036218dc3128318877f0c640b58143077e0dea278cd3305ce3442133c4cf01d618dc32d4085845608fc11b85c9010a2d842788b46810b133c049822b046e15fc2d28c9519b616ec77480811a72099c29e85690cae26ac382868b0109169611585a509e306e42788093118d169621184cf012608ac0758c890b7617340408cc1198a09542b4803713561c14328868b0e7214dc2d243dd8d5e0f72278c24f04b616ec68043dd899e42fc18c41878e6a23920b2c187000e133c1ee90330bc203ac0b2822b0632050c1bd83bf0c7219d41a343dd82ca36f407585890126133c0b2800707ba0d1a209c8931122222444784131115025e4a48097128d0f76274811d1bfe0efc18c41658b76024c267831910260f742dd8237047608ac04984cf0846061c00380eb0c520c6440985cd0b920b143b681651aae05ac24c834311ca023439a8a0d215a434409780790a0205147f98a6882cb16ec11b823b0456024c2678319102617343b68427077605942e384f104ad0eee0498427099e0eec377c6d311810eee267809313560eec4db46d3917e1aa4461465d8d5e0c6a0c3c0eb0cba126411d86290846024c33a818707ae1734666465d899e1ed418c43d7884617fc2ad85e6830f03ac0c386110d5e0c6c2d8825307a20ccc32e41878eda0f5c0c3832488d311a42f2c5e517d20b9c5fa45e585ca203a1e2c3c513a10c963ef87da830f061c19242d998f630441788d9885af001c4ed8f1705b20b5a2a4ce310bc60c144ed815e8a7f0cb40b744f18eda128c4ec82c5098f18e46fe43c585ca28e21b1c4c7098904f609e8e0c85231db4003829114b50cf66258d4705ce345a148c9fd05ce2a3a0c2ca5d13fe0b9c54840df800e0d8c06f82d2812716ec11b822b01260614196832b053508661ac831883ab0d641ea4185812606142f185c90bca1734320800716f906160498423099e08ac11b800701d617fc4ed853f13f61df42a4902f068e367c16b9045093203746f784a91bb213cc4e6416591ea2fda0a6c4cf0631024e26783190692024c0c285cd0b9216ec126822b047608fc11b876d029a08640138ec91649053611b823f01aa03ac211858f099e0c641e28349049a08ac11d876d1b22239439a829103aa1f9c19e87050e7205342788c4702ca30b2278c1c909e105365b0814d17e10cf619e84f1039234e482487b289e32ab41728ade867b311c8248c2c83ab0aac38686fd067a071c0e581d515690cf63d981d50f12071454e421989e2086419e82a90e221c3437786fd0da60b946ce851518211b4e0ea8c38867b0cf41728c7b03962b0210ccb6f19ce2bc46b08d5d0396240a049c1850b9a16ec267822b047608dc3b682190fca2764049439f8f5e0a7a10cc1850b76108c2c784cf0f7a08ac11d823701d60c641e2862902d617342e485bb000e12641a1864111ca024c2548a0d073e08643cf40938126032414e41858b76108c2c784cf0f7a0934075818506320f14369812b0fc91b4e2678319069217342e4822b047608fc11b80eb09e218a40b585cd0b9223944378735025a049c1a18641058a3872278cd3d18962da46708aeb09e21b4a3f3cd2f1a4e30fc57181c911c906163f380eb0b76108c2c784cf06320f141a485cd0b921ef4126822b047608fc11b87c502d6061406487e90e6a0aa447287110e1a1bbc37e817119fa))) (q (q (ReplayFast.packedGroup 6 0x3c0c2ec829507b618cc31b85d9052a0a3c2ce8f03015217a425281230bf22a046f98ddf13721d843aa8f0d1ee112960ff803b030d0f6e4728fa50f9d017602e8ec6862b177408b430d810a19e433e80eb0bee180c31b8119856a0c32042c33b20360c6419d903f00621c3c18c833b0c6e18b418a86390972010c11c8085023204ac09390ff107e023c4378e1c82330c541a3408581d60d0c1de81030d32021407f85f90c1204641ed8092852f0a5c6d580d906f5124e2bb80230c023892032c06500c643ec7df4473a036119a231c17902fa090a20ccfe90989095e12b8418876729046fe8c9087630ecc1d8444b86361b2c1624449868a0c6a0a0c499068a1b5c34b81308177050405d815c8377112464481bb15b511260e481bd1585095e12b8cb703762c0212bc1c904ad11160e481bd159d106620c8c68883710ec4b54419983e070c55d4411895a43da1f7c00b02a10f7663d8c2b03862b021ebc33b1d760ce2103cd5f05d2304a100cce717ce0ba4685417181d618040b84019877e00641008207094e305a1e8ceb7025106960d288e2877f309463b81c3157d006659b8b2b03860062166c4030f321b0c166438d8112029a16fc2df13a60bac4f242df85c20b7c4e442c986260efa10ac38d0592083c10a89e08347068c1e5c5770ad6090a1c1c383071e220a1e3c5770bb10efe25d84ab0a66413c319868487771b8419c438d871a0b221d9c79703f2083c67443b18f2e07dc5a8439d87160c6a1c6c9a90412268a1c2c0531b090de618e8bcd06350dce5df81f71779022e04587dd0bd90d7e297804902a10d3625290ba869715c4297859484ef064c0ca800d04ed0cf61048c3080c31c240058060866f001420d8b68866317542e481008637124c43f430d931e176211ac61f04690c1624a876e860712543fb42cf8d52118a0d1cf73048500b601681a2858b0e2c1c641ff83fe09120cbc331032d05fe0bf85e31dcd0ade32686ad10d238642d88ea90c3a19042db868106b2001c19582b7068d0abe08983b2855303ac157428b9fd60fe475a810084d70f9c3a68761083226e2133cfeb07f23ad41f984f9078d097e2578378805f00bc12f81f7040a291a12fca3d03f6299a12bc1bd159509561c8838b1261027e16e809e847f08fc4f089f5042227a211fc23f0412085c523423f94ce083451e423b86e608ec1d88b10847719943348b0c846f22241c7896e8457221c1c78964843308ac11b8219156d08de1068211157108ae5738abf04122be210cc21715c106b624d8230834b003c436416f96b207ec5c6414d9d0627dc508410582860ce206ec27312460e1443f40b1928e003c44040ab8686126401880eb063217dc30286790c0618dc05580b10b22001c35c883f0e6a08e44e7819881b7070c0e08ae28163001c05881af022a0b3a058c03101d61642055c343063203ac0588dbf00da18dc30186790bee00c405585911f7902c61e8857b07a902ae095800708da18dc1a1906f015632846278d530742033c5b540ab8eda097c0558c1f18d21ae47a840ab85ca302c0de8bd48127156c011837a811b023443d88931116109c4438e13111102361cc85c702d21d443dc88b10c46230a042c031000e03ac0818699036e0c0c06d84490e160092018c031029a001c0468f8501ba006c00a808501d6108c05584cf0cba178c2ff84f30b92163c049822b047608dc0b7883f141a1d943198545017e02c44d583bb073a04b45d140b1820a1c6a042c085099e00c40a680070a060c62042c4cf0b1e00c40a685e3000e03ac21180ab0cba02142ff84f3060a0b141848fc908921b1c274828b098a02c4208414d8b92001c0a685cd01d61ed43148171868604a20b2c49707de1f1471f412d838243aa094cb7d0c81041612b826a8157133c10c8030810b0d9432f4031810a00c4049822b047602ac08284e909ce12d425b8f9906f60d344f740ab815602140188165045608ec11f80eb086a00bc18689a30bfe151c2a089f902ee240a082c08502ca024c00387e31bf902ae0428031012608ec11b89e113c602ac625863d1bf902ae04281050a8e00c411d823713c627840b28093000e37f42398fa3021204b405588a0820b08dc018823b045630b404281650846133c0498c4713c6278400380eb1bfa04b43e4865d069630fa042c08500620594267822b047608fc11b83190692099c6218c23166e30d412787890dfa1c34154873502561ed2042c085011b0d0c370814c810b001c0b2854f011a1f8c042408d800e08dc11d8165011a023e39a812b068d023616281650846133c049800701d618cc04684e706360f741e8835f06ba138432384c5113615ba046c1650c660b1426784e1099e0c64003803102ca08ec1a388e5107e04ac3ae89ff066d021607586290a9e2732018c0850062153c0b28093047608dc3b68105011e02340e481bd025218f40b8830d034a37f464d82e71919069652682e7147505c639a886f132237f2094c105011e0214018854f02ca108c2c7823b046e001c075876d067a1f1427881290ace0c6c34e85630bb61f2411a4129899e03ac10f86290795023e04280310a9e059421184cf047608dc075876d0b72184419e8ddf0c520f2c7a78f8709e102360828085006214540b28423099e08ec11f82370eda173419e87c5011a1bd43bd800701d6) (ReplayFast.packedGroup 6 0x3542a187b9016602dc14b864b0c8607541328075098d03ee00380eb093216c404c833b044a08bc3ce871906320d0c0ba84af09620dec26e86d501ee03ec095861508ce0f620bac00707da026407584990b620cec11781811be6377c540848b0eda3644077801f06fa1dcc2f8872082830b540364105912622041dc8864817f007c3b683dd16ca0b9c5634099817e0f5c0ba8277003e0d0c0758499056e0f5c0ea8099199a044c08281a503a20ad406181b1028107564b6800f0e9105063b68183050e0754089849d02822caa143c91112c624fc4b3819f076e003c1ec8b4483a30f5c0e8827783aa099680388b683ab1d2423d833903aa02645ae820b8eda0df407783e7050e386a0eac76d117e25ec4b6813501de1de480e41d1803e1db4007897b12ea25b44b180ef0ee505d600f80bf0672194c00380eb09320adc666834310da05d409484850c3617ec06d81d107ae221c446888907ce1db40c183390686126487f814105ae103c0fc87b121ca30820e8c61710da0f5c44681d1056a222c44488651102043c235888683a31db40c18339000e06c453d842703f2307c13b826506f505d63b680bf000e12644368183003e0f5c66683430d8a1efc1578887111a05d419c876d0baa1d241f38bc718e6172417481d106c231420bac631000e1b140758499056e0f5c19c88cf11361bcc0da85d502ea07541ad860b03fd05d62af833901d6082c0ba81ff06c2079c1878ee682eb03ac2db860b02ea0a6a105c427149e1c2410542af803e0ce41eb855f0c62001c36280eb0932333408282af0de6388c1ac835b061e182c2b98ee7082207fa157c113067203ac09884e3055d0b56724800f0162260c1d6895281b712c488e40bf803e00c443e839b000e03ac24c82b7199a0d0c3b686b9017e13ec21a830f0c36193c5ff80df07c21d04169867f103644040068c1900da0f5441f80db187e34b41788bec81b7036c0dc84c7196a32ec21d8bd481b731b46338bc50876131a05fc00701d6007c35c839b09320adc1a1876d05aa113c05f807701b6233c40d84db04d2130c880806d07aa20fc5ed83250fc231a2192c1cb0879036e05f8077003e113c1a1800707a102fe00f86b90062113c2ec839b0686001c16a80eb09320adc666876d036a02fc33f8e5b098616d4880824d00da0f5406d83b30649036e003812b107e023c35a87190f3a036c1f840bf803e0d0c24c8ccd036a1ae4227839b000e0b5407582b70eda12c4880806d07aa02fc192808f107d02fe1cd800701d6126415b801f068612c488083d500da136c66681b50d7200c422786b50e321e741d9812b1136035405f824d07e220fc06dc0db160206fc69343b38736001c0758499056e007c1a1910107aa01b466681b50d7200c42278129090a176416a887d0eda03845b383b302e216d40c78dab03510ece00384f90b52066441f803f01b60ecc0e58aca889f0e6c00f8343000e0b54018887d01d6126415b8ccd0eda18c42b9855f095612b425784b109b63b9c880806d07aa113c3ad8127064a16fc35a857c889f1db40038009119e41d419244118b821042073c0e718d10fc66438cb519721e945a243e387c6116c1f8821b089d0f8e24f83e288ef17f43078ee6885f08441028bde847310bc11c446997ca07dc5f94239a04a08e46a0442fa04a08440fb8d06857b33543348cde8473081466f41bd85e22faa0bac3610935042e6ee86fa816b11a405a87b1038212da073ccb70372349a05ac5e5038e06e425d401983060062046c477086a1d8a00fc6b106321ed4358800706fa1a9c28f8319003e044c731842a803f147c3578499068602d43b686b1000e1a9c1be80e702d22304461833b116218640de8f010bde133481882bd003e22f421886450fe21fd435c831906921d243dc86230d1e16842cf88b7011a05d438b848f1c7a076c155877f1906287450c8e6d0c5e042c82e41bd8f961e1c3a48ef3116d02d6353851f000e0df435780e702d218ec358833b068622c446088c3057a1db400f88bd0fea126435c803106320d2441f81a1033e229c0ed8239016a06f40e1853d0a1e2b9c6228837085d143e28781748a7b12645698c2d0c6610be0958e44857b1864322876d06fa0af42f5842f0f8e3c0205ac0310c761db469b8cdb0c6602d469d4239800e0aac0e081b9037e1c3437e82390e7630d456d879d106e04ac36a4239806233fc63b878904722e1a29bc143022603ac8418e150eba192c1ac850a8a3f1abc35386b10a3e0d0c44388931122191443288811c4e1f5c3c38f7f111d147e44888930c8a223c18c90ff0eba21ec1d3888b1e5e2222281c113017238543b480d485ff129417f884089e3003c44644c7a01622f225dcbd919460ba466143ab8c5e2ffa13dc27b075512e63b680ed12f622343ae8b5c896f31e45e482e918a5129e1a28e90894b20f40078858893b0694785800f03f10c5e07d87ac83a3310463881fb1865041e05c811681ff03ac773841101fe092c0e8810681ff41c407f849d02050a8e78b816a851b238c43681a51f61081e78581f902d202b20fcc881033e21ea0b7c2a302de084c10781f91b0234243b686cd1b360c5c024828d040d0c5e109820f1b02001c0c9416f82de2e341088b7b0d9a1db40038193062e0a343ab42c586563e6a12ac255058a21fa1edc6370c66)) (q (ReplayFast.packedGroup 6 0x18e126801b0c6e0d0c00387190f3a14cc0ca910308da089441f80790316018c04980ab15a6336c0928cd880f32b1400480070a6606540189103003e1442031c031003e09341a4801b0c6e001c0c5806300fa0f6c06a4063810205d2019c05d0692126400380eb004619d400c801b0c6e0d0c03c80630e321e74299819522062b141128009035e026441f83d9031602d401980b303f23c2c1278394816700c400f80bf135602cc65f40bf954609440e58cb680670f64018801f00fa26ac04b83a3033e00cc64940b587b200c400f8093015601f466b8cd30642025a055c1c1037e2b6a04cc01b158a440c38c862d003e0212049cac31912072c6414085829a0352031c079093203ac01186750032006c31b8343003e1db419d806307b2024c6ab8085084d024e018801f0d7209c40c340858686126400380eb004619d403183d90036006441f833b00f218dc00f876d13b2355c1cc82bb072a1cd41ee82210376098c0424063804601e403184991d7d018e00c833b00620174003801f10ce0d6c011835d1dca03ac2c38062810b2b1c1728bd903922aaa03cc05d000e03ac0118019003611b403c8077028a3b94285833b0062161c0f080638d7207fa02ec0190631008e00c833b00620c6400d8085207e18dc1a1801f000e008c41f86b904e2023a011c0310eba42741ad86b9018a07fa00cc01b0c6e0d0c24c800701d6007c33e86030bee046470c801900ba018c81f833900461ae476d808f0349018e24c80eb00c6006600380eb0036386433e85f70c06007c31b81190c0a0d0c24c839b0d7e006433a828d0eda060c049809901de131a04cc3d9084e07e43d4409387b227244e58bc51bfa0414078843f05010066003801b07361afc0758e190cfa17dc301801f0c6e046430283430bd21db41be80e30256049c46781af051a060c04782f70e3e387c04981430eba030c1ad801881270f6412b810501e205a43c288bc80c719d4011405d81d60f4c1ea830d0ce9008e00d83390155006e05a883f012602d4031805d01320cec0188319003e0d0c24c80eb003612d475c8ccd0abe008c77384b3040d006e04980bf016a018c02e801b01320cec0188319003e0d0c24c80070c62081c0ed855f0566010c66680eb0ab63ae44c780fe8127018c02e801b0686024c00f876d0522061448587aa812702d4031805d0036026418c833b003e0d0c24c80eb199a16c42af8d910ab63ae40758ee7004637cc2ad80310d72091404a8ddf130e082c5408165049612c44c783d9012502fe02e801b016a018c04c849901d616c400f876d09460cec018831901d63644666855f0d72156c6f98eb90046091404a80a50606377c4c3820b098d02d602e849901d619d400f80990632050c08984e900c6006c1a1849901c614dc84180b5052218c43ad40b5803e0c6485f833b0062364454086b9001e37cc6ef8075827e25d2031c05d0036026400f8343000e04a430f861d0c2e121400f876d00c6128c095828d063202fc80081b115661d2419d901b0062007c2ec859d05262c140788105099a1ee40b4840d1182230c7bd8e9880c7121419d80310632007c4728d910d7217642ce8ddf130e018c3cf900103620a4c15980951d6e038c0b18d91075e0df43698169026a260c4ba81530c8a117a031c76d000e023c05a405d8036026419d80310632007c1a18499000e0d841ac8e9b00ba04a4430861f032e00540da875d00c6239435c86870489018e19d8031003e1db43e68a330db2007c3b682d907ba2d9417881c91561017604c833b0d72026418c836100360cec01882450a4e026418c83610036126400f8ccd06b23a6c0038343205e018c36a844d1b3e12a430d890b024e04ac243807511ca025c02e829913562a840cf85bf1736071412c40759402119427288c71bae0a62031c00701320cec18c8361003600c4122897d0932007c66683591d360d0c03a81b50f3e018c0984075803e1db403a8a010f9a0cec01882450632007c3ae8a330482041413c839501820a6203ac76d11ca3644540821f01de2fbc5eb81b9178d006e04c833b0632126400f876d000e1e74117807506b23a6c07d88e51b2233340c0801b20ee10cc2298a81043e03bc5f78aaf037e2f5a00dc0990632007c03a80070f3a0cec0188343205e0d9406f822f0932006a0c0c01f0686126400381b5208a005483a886081f7026418c801f00ea0d6474d8007068640bc1b280df06760894117879d0e320d2401884990eba060407d801b825221842ec847f032e006c2ba836281f70c641ac833b044a08bc003801f20ea280482280fa83032dfc6c68d87006633e207dc33b0632041407883950b7e1aea059c03319962c346c9824f024901f66a18b691a6a3384019c0330102315420b807c80eb026419d8225045e001c38c83190692007c1a1849901d61db466685b101f601d429484330ab608043ab87531d720204773856103b21bf43868675055609341ec8a0080eb007c04c833b045e00c42ec8343000e04a407d80eb093216c4112871906320d243b6807504021d5c3a98081016600fc0cc84f90a8609340bac6ff03a502ce04c801f01f612641a1800701d616c40948eb700eb007c19d822f006217642ce8fcf025613e4209833b006208bc00f85d906fa001c215839900921674242833b044a08bc38c831901d6) (ReplayFast.packedGroup 6 0x1c244424f800e1082125c00708a90926003844081d3001c0744247800e0bd2002c0070009091600383528487001c39f4241800e0f02072c00701c908fe00383a480a7001c029409d800e02720a4c007029108ce003890e845f001c2374225800e1c0a110c0070df108360038b3c8417001c3134205800e27c2101c00705c50806003824683ff001c38e41fb800e29ba0fcc0070a3907d600386ca83d3001c18341e1800e3542080c007020107760038a0683b3001c7e841d7800e1ada0eac007103d074e0038d8a83a3001c4d041c5800e1a8a0dfc0070d4106f600383748377001c7e141b9800e394a0dbc007217506c60038e28835f001c73c41a5800e154a0cfc0071839066e0038b72832b001c655418b800e2dc20c2c0071ae506060038d1a82f7001c6544177800e1a020bac0071b0505be0038c6482cb001c1244153800e090a0a6c00714e9050e0038c088253001c5384127800e29ca092c007191d04260038a9a81ff001c56440fb800e2d6a07cc00715c103d60038cf281e3001c5bd40ef800e35ea06fc0071965036e0038afe81b3001c5da40cd800e3492061c35717ed02fe1068018816f001c05b801917c207ec5f540b7885e11a205ac00714ca29ac51f899713860e5c53140b3842211f200fc007003e2cb2055c963001e221a04cc00f12e902460038519146228840de408d9232003c43d408790fe003c497403d800e18dc31d8680806b001c01a899b13e21ccc13c8901010e2d5201ac007133627c4480857102fa022451380350a461504055808d1dce00f4168890a806b001c4f886d101ea266c3998f3f006a2ed457f8d731af6360c1cb8d24806b001c4cd89f101ea1ccc3688091000e27c436880f5133602242bf8d351dd2312c5d58d450a42033c29c8aeb0392100c0278557006a1a345fb4091841231d45608c7b18fe0e5c5cc408d8b2a3b9c34682ca810f1ffc41f403d800e0c6c34a8e53007a3542038ce03001e02c448c83a912a5017e00380531df6001202ec0071eba34740dc8c5c8053001c0144051800e0172015c1bf00a2096c37b4019800e00ac6b7801915f201c43448d750bae100c68f81cb11b500ae04680d1000e00ac00c8af900e235d468f81cb011a011c043817b018a3724752824309ee20fc28d81090ab100ae003801915f201c46ba8d1f03960234043805f17621a246e485c318be35f401586e70466372a046c0070d1237242eb81008033034c003808700b2033c080803f221a00640c9833f00850066003808702f601640678101221a17cc68f80c9176202345158019066635a2046c007010e05ec02c80cf020244342f980991ade03245d88247050a07746b48159064e125c18b883708a5021e0038cad010e2be40468d6f0122026600380cf1b920402048c007195a021c0698af8811b001c656808715f201c406980071aea021c57c8d1f011a03245d8408d8a2603ca043c007010e06fc0e18d1f0baa35d2043c00700a2021c6b78dc918be01c46ba85150d12175c2e18d1f063e35f2043c007005a35d4038c0070ba21a22021c03f0f3e13dc0a8403d800e1a4c02190bb0ae214ac2ca800700e200f434980432176268433d8215028e19cc36e81e50cee266c2b784c50286035413d816b06621f3c07c809110d901c60038693008642ec2b889a10cf608540a384210ce61b7403885ad03ca15bc1b584c501b205144e380b70541010e00380430d2614ac04680ab016602642ca89df0ada138404340b3803a02342c684770bea1bca055c007086a07d40be85711dcd02360b9867b0ce6010c349852b0b76172404680070d1a02247e3408d800e141427f8479086e07d40468089138e282204cc52b0ae21652049c0071eae07dc19e4091873a014a040c00708821a7c160407d800e18f4296403380fa2cca018c00700661aac31f80d10a4e090c01884528067175400386ab00660de4121855d0abe022432c84630c6202441958367033607bc36f827504a6141c040811705b50246003863b0d56090c044803306f215742af8659047e27cc34086310c7e024c06284dd0dce02443ad84c502120db415086da8127001c3558243011215742af8659047e27cc3b5836d000e137420c4081800e090c1a082c500da3d52019c0070d56090c018c0890d19007e00f8d0904362d6200fc203040a2e3200dc5b31de5006612e81e8800f00cc24a801b000e006400f83d7034a00c435c80810632114430284db1f060d1c0db847101b6333413487c519ee06cc2af87348103006c00c800711dd00ce00d80190eda001c0768081001e25ec01988ef001e007c19c803112da01d44b140818eda0064019888d01da001c00f8347077600c44458889027e221a03ec38303ae224203cc3c7048d01de0b7833680c7173c02ec6ad0d0100ce00c87b506721ae200dc16b00330d0c01980190036126400f876d000e41bc1848f8506c20d6400681111d363e9402e86050cfa0e6c03180cd0f460414519818309a203bc25c40638de207fa02ec01b000e00647c2800d1f4a41bc08883610612126419d80310db204c2019c0190a92006a011c3431bf1006600d86370c5a0d0c24c80eb0032008c33a805d0066018c19d80eb0cea1db4018901b107e1c3c05280a300ee01e40bb83c513c101de03b81450a1501e639a886f1be22ffc2438111138d)))) (q (q (ReplayFast.packedGroup 6 0x2e43bb811705a617340808257020e37d2000c00300020084143402782860bc416040218006157400082b5063603ac010828d00560e2c1c780270e8500ae029827700be053406f863712160cb40dc40218006149c2a78001056a00b418d80eb10da22244438021030602cc0298d9103f2223437983e7178e0bbc6e940219112008424c8003110e00b4449886d0aba000415a831b01d6009c448802b00d20294051888f1b223bcc13c877f0c6e18c41a18e2b037222046f88691205e1954082402b800617240758001000615740138891019e00aa010c003110e21b42ae855f0a9e000415a80eb107a01ac0108027112217240a981db03be00cc3008ee7086a00ac01d8b350c7e01ec0dd8056805718dc11d4027856a133c13181df04150086016831b01d602cc6c881f904fe102c446400380020ad418d80030166014c120827304aa21b475d8183004209fc081837317922efc10781cb16361ccc554402180060c6c15a80010166014c1398241009215fc12a80eb1d7622342c685930932180432085e9004206dc0f2821503a219ec1a1802d10da060c444850304ce0414443836b0f15008644480951cc2221a001c021099e00b40138d91000600cc2bf831b046e223c4488893099200ac1a188810cd61ffc432402b805a009c01084cf1b22000c01981db0846163c15a80390055009e01084cf0636000c1c787428007008400082b5000a0acc029816f038e009c07a80030b7605d2010c0010092014c010404980020ad407581530bb216b42d4820b04aa076c019403980020c6c07585ad131e00e408181e102fe00de0428080800714546f587930f2a1bf437680370006372a013c515045a03c458a83a10dea037c3bd82891bd605d2010c0ef02de145415a80cd02a61764144828f01be03cc06c400180020ad409380490bb203ac2d685a90416018c1008045005a0c6c3ce81990a1a023c0138127056a000402485d90b5a03ac2d4820b00c608841008045033213ec3ce850d011e00cc06183490f22093418d812f0246008414186c702160d1a010c127056a000402485d90b5a03ac2d4820b00c608841008045033213ec3ce850d011e00cc061879101ee18841de802081ef093415a8127000201242ec80eb0b5a16a410580630442080402281990a1a1e7404780330692048c09784fb01860c6c1a380f70786042e085883e8247350c67081231a8d04be6828d931b32048e81e86690e6d042e0e081cb19a22b44177812b17b903de15a8201018a0a62061cb1304860cb40a581b4811f08041268053000a006411182b3030a159404780df019e0a5406d80d90396284a047c53b0382042a031c1db05120a3c0198053000a0acc06f8dcf01b101260248001024e0ad4075855d0f3a1d14112843303be076c105803300a618dc03140498002049c15a80eb092a01242af855d044a1e7421981df08a617e4773404981d607e424a8001024e0ad401685d9007204640918e65031e14d422984830f223b7c1a18197089a03dc09584731b56161c572806704be2c4c0a0803304a1000609384cf005a0c6c0008053004f36441c789810047003c0b486ee8003049c0008023004d00ae0ea8346804f133c68a80328047049c0008fb9009200fc00682b5063600ac0138bf7011e0bbc0118d4680572ac406182ef00462c42013c4990242049c26780eb0c52108c118800100663ee401f8027001a1e742c7831b0b9216ec1a18171209e3e140f4825f038a0d3c2808bff04562c3c0158cc5080632fa000cfb9007e1e7411882b5000a04bc09085c901b60acc13881cb000104be15a834702d60f2405c85bb053d049e34a82b503ea095402983e500ed00c6018810081872bc455882e101b5023e0618004810b0bb41758c14810332040b782ef179d00b6357886714920204173861d01d600b432085b10b6e0cac1a382a906ce054c12c8224805b1abc31b80850566014c09380eb05ce0adc323813d149216ac748861d09ce0aec1a380df025e036c0168ec50309021607582e7056e00cc843816b01d60b9c15b80810d5e219c323803303e6421c18d813d0c6e29242d385ab1d22187427382bb107e021439a808f05be04ba042ce810cc620dc04241f386ce40ec2798152810303ac17382b70d5e18742d786411492020412a86b8810316f415a80530d7207cc040413d868604f2173c4990d5e370c0b54051899e386402842e58b1e01e2171c62900f2180205fc0bf12da0b8c3a840bf817e0402171c10105b202fe6e480be85b32224007896c827b04f40b540bf882e086c1098180816700d416c80b3017e05ba059c0b31f750b6600280b31a850b5e0a2877084d3166c36b81f304d10b560f9910680c70b040c2814305aa106a003c00700c50b5600384d2857b001c15e42d1800e0f8a165c007069901de00380768473001c11c4079800e01e2164c00708950b1600382c88583001c1c242b3800e0f7a157c00714fd0a9e0038462852f001c18541a3800e068a10ac00704290a4e00383b08523001c1bc428b800e0f2a143c007066100be003802e8477001c11d4267800e099a140c00705150866003821884bf001c12f4277800e1d62111c007044509d600382a684e3001c6fb4269800e0be2132c0071e09098e00384be84bb001c160425b800e154212cc0070919095e00384a084a3) (q (ReplayFast.packedGroup 6 0x33ac18d404582d2251a003c039056a007c00383d910f622041da801f02d61ae402288890fd60ad401c805d051a07e41a2888d010a076418d82c907ce060c63340078fd6011470c8006808b007c022805880bb0a3400c80531f7a081c06f405980720a3400f82b50d720f6402c801900a609440638fbd01b2056405680de80b300e415a801f0d7201e414688931122219443d88811b220282022c06d02d500e61a1816b003f173c2eb80cb0d720ad401c8301008a007c1468dc70e5e1ae406885d501a6021a022c6e302c204741e94039803e00be0688164803f1ae400f86970032175c164401f8196173c18980d30d7200642eb85d502ee0e1c3c88ab28033006406880588033006402c805d0bae014c12e401980b2173c017808900b217142eb8019003e017c0298045007203cc15980f101be05d416683708113175402c401f80b223f402e85d700a6007a02fc0590bae014c06d402f80ba166c029805f008e00bc1c6824880bf0a3402c859b00ba014c12e85d302ca0ad414b85990bbe0fda02ec5cf00b3016402e8f3f00ba014c07b808480bb014c02c805d01662b94125405d805e016602e801900b20224042805300ee02fc2e8805f0315022602e8dc9020101762e6808500a602cc6e480f680b303e4109810880930c4c156404580a60acc06d81c301bd00e66e48074805f175c067802f051a00e42e682a7005602244eb8045002a044406285c30092039438d4045851a00e4044802b008a0d140c94045851a00e42e680890c7600bc4eb82a70056161c08a81d7018a170c02480b50d5e12641a283431c0e2fe409890711f7e171c2138202805f00bc022802b00070d140014045805e17340158227008a0d141124045805e089c051828d00721734153802b019e03142e181d7053a0e7c05a8df1008a009408a8499068a18bc09884ef1e71011600a8437022212647eb402f851a00e4017815109ee064c01580c50b860cfc3738ae5137d00be14680390b9a0172015c5cd051a175c1538039005e028c0158ae5018a170c0a4816b09d217b40ae862f097a18f482e829d011900ae2e8828d0bae00e401780a30b9a0a9c04e802b02d6030402c85ed01c900e62e68039008a02262e8809c805f17342eb81030dce0a9c053811f0112054c12c802f0d56054434184f702d6039423a8485023a2ffc06785c3010a0a7424e80f48207166c07fc04700bb0e340a9402b80ba00ac0ca40f78b9203da07dce61010903d607f817b08060652077c1810a4a34c2072c11703f903360db81d1042a051a041c0830f3502ee39a828c810f083414b8087042e1112043c297041a0efc10d842d152501e61c8874280eb014c13840738d72133c100810100e61ac40bb86030bee120400080eb037e01f401e8347058a01e42ec82470d7a124c1978335035d01ce35884cf02ee180c240800101d61ae4080903f033211b40068589139d004616c80f5010900166758865009e001435880850e8605ac03688c30c8a22fc02784d70d4e3dfc24780730f020ac43e18f010cde0d1482385eb009e160c2c085e90d721a9c45f8f7f0efe1d540b5806d118619143fa87f111761a3c8338a8b002216842cf80030f1a13d438b87050f3a1e8439e82ab1c0206042c582bd15ca03ea039c38f089101c63af809f010d016e02d895280c7224c0078982809f25b416c8750800b0214002831b009e0e0403189530ca60e2c0a790c512f61ae4267807480c70c6c02783810716053c002800f02d222cc04286b9099e1c9426d88bd027e22ea027c00500a6013c0078169010a018c7c1860508a2012c764817680c7018c45e400586361d0c1c78005009f00b4072400586361d0c0078169000a00b4461400582d2003c1c7805309ae19140028085071e036c322800f0fea1fc409484d7091e3bcc158877f0f021ae43aa874f0f8622ec337866d1f2e3ac4545845d0b02160c2f58139026e168402783ea800b014c0348085091e3bcc3bf87810f06032406780d30eaa1f0c3a588bb01b203c4002866f1d6201cc80240518176003c028875f0996137c01680ab01620a340668349010a187403691190d5e1294038849d021a01ac077810300a6222420681070e8e09ac204888d0a9e0f32083c72306520c8c2308350820702ec04280510ebe003c3f5806d094a02ac058828d01de0ff40359119093a03341a48071091e10043bf87830e461d2c191840705720c145a483e705b102ee14680ab00a203341a480850712014c03691190d5e129424e80ba81ef173413840f59dfe0f9c2784051a0da1c9c356864d019a0d24075808d01623aa40288e190d36073c00388cd051903ce029818481df026444540cda10e254c84380c3801e220a05dc06b01be3ef406d40ab868200b2047c345000102164b180ab0c6901b61a2802c80c70f9c0ec818480bf100c0cd4049829203141004039807600fc080402b80ba04940e3819e80530f3c75186a480430ffc0d5854c80070ad400181db000217340a9400380021ac415a80210052008400180010d6200cc15a802d0c660d0c0958291107e0f540368233058613ac1014029806618ec04e883e8043000c00085cd01720ad40a98113017600b400086b100661a9c215831b01d6045c8588e3702c604cc142802106aa00a2010c87111aa1014468400380021a9c15a831b02d6) (ReplayFast.packedGroup 6 0x1ba43ec805f00da260a02fc5a321f9016e05888b080b301b40194053806e444201ec001068a01c201cc97501321eda019c011006605ac01bc05100c500ce01980358002007a019c16b0162129405e828c80330e4400c4027809a14d41fc8c1900921e72011d0b10949008613d80ba803f1d0c448401d802202cc1a58076802700440408037004d0006003801d0d6200f42ec801f00e6004c303800100423f640d1401f803a1ac40098607000e004405986e500ed007635880130c0e000400884cf003a001c0598061045d007626786b1002208f4003803480271ac40bb8593099e004400380b3047a08bc2dd801d0026019a00ec00100c1004e35881770b1a164c0bc860107f6190424c823f0b2e0bec02c8235050a0992008c6a700a6004c0038011003e007432990c50046133c2c68593006608fc66681dd0de2165c79c831b00023bbc1c58a0901220a34152887a8067014c0098023099e181c18d838b0bd215fc353801d0ca6431400f8095111a03ec444402380261a9c00e8653218a007c003805302ee0abc7d9831b010a0084372838b007222341f3888880430abc0bb80070442001c15382af005a05dc0f18ae50c2617640678e3b0175007600f80070026014c353801d02ee0abc0fd82a70bd2181430185f70636000401080a50146008c4d385d90a9e03146e987670702016a011c0130d4e0074157801f000e05dc000822100431b6c3728152803b004c02984cf003a181c06e401d8026133c02980dd00221a9c6668013003e164c26783410e62007c48080130b2616342678011000e014c353801d056e19c40a0803307a6024a00fc011000e004c353824f004216342c98601003e1724320401f8d4e004c003801f004301cc0bb82af0d7e040200fc013000e093c0fc86a700e6014c33d8607063600041c580cd111a22241fc8061010a0f9c14940118026007c24a8593099e126400380210c0e008c00886e70de21cac3988291068218fc06780bb036a140468a82da80231264008816b0046004c35380210c0e08fc00f85930b1a133c24c8475000e3a9c0af81ef00ce0a141b4863f01750046009801f092a3fac2678499000e014c0b58011052501662c9858d099e07ac3838709068202241b4872f0175008e00986a70042181c11f801f092a3fac2c684cf093211d4003805302d638540ae81ed0022031414940218026007c26780850932125402986a7063600b4000838b01da224c43d888d11124364445401f80fa004e009801f00a205aa00fc06d002700846c88341002626ac00f8983012e260402986650042008c54088e50312266439490f280471a0c00f88270026014c3538431092a18341a08d910712333478589811f7e199c1c886651992108c2c785968043007c029831b13020e3c6c8401f803e1bbc0078d90803f05a46c840138d4e023c54a805f00a6004c1c4401792a6260c1d6905a802b039c09690ae8027377c04289810d4e004c0ed8017043e2a0441380530cce199400a401780020ad424a80591b92107200ac6a70002004c163809703b60d2400a82dd056a093402984391cc20a0404a82cb0e260b9410082e311ca01542cb83450b76008454a807b00d6043406b839315b100560298d91002a008c1c440158aba157c00986a700020ad40ed805902f2021c2ad85a90b1e15f426082fb0349004e353800100a6007c0be80170ae2004c044838680271a9c00f817d0002005c2b8809d0af20d1403780090f220054009849b050605aa037c2b500f202743538001068206d40c3805300de0e1c00f817d0d4e000400b85710af201e414882b506ce032403a409d82e6005a03cc01f002e15c40be86a7000201e41fd852f0b2e18042d680210139005e00f86a700020ad401880790682005a00fc2b50142054c10080530b361cc429982390dae1b5405b8a810876007a050c2b5014e02842cd823d06be1b5413a8a80814f1a9c15a805881431a9c189800080f31a9c0008345152a01e40294067835a0fbc11840178d4e00040f3808703b6005c04e800902a214bc29985d90f22120c6d1828f00cd021e0bc8529010d02760f281db03ce05e43538001013a13dc280834b023102760bc85790b2e0c4417d879103220b5a00bc1e503b6079c0bc86a7000200fc36486b309ee14cc00b87910dae051401282fb01c1022629180878aba165a03ac2990542076c2dd8030802f1a9c00080170af2076c2cb859b0dae14bc36a8a81019e09a2019c1530b6e157429180010d0600cc2bc82530c023b9c42f84350682242c14e829b01720f5202cc1b702a6033c2e480851e7e01d402c8001068a05ac68a84a500a201e61c4805f82da364202cc1b7019e054c79f85c9010a01d406285bb053a0a7c19983a7215200cc10280a5014606740008629068a0f340b58d150ece045c05883890986271c44a848f09da17fc2bc877f0bce1c8c87c403380660a2c27f81b702a6031414e858f0dce06d2019c28b036e00cc060839e80670a2c0ea850709fe14240a98341006600642ff40338a0e142427f80dd04da00ca018c1010062033c10c4031820203fc02f8069003200e4018805880bf01a400c8039010a100c31b825a80bb05a40024059810a100c12d403983a608440e9820918e1007e07781f7042233ea003c5d7003e001435c82b5003e00e402e80070716))) (q (q (ReplayFast.packedGroup 5 0x14fc03380130ba20052004c05f0636183418e400380120034005802700420114001816a804307c427c83f68013002c0088027004a00240238041050e00840f88fd509fe04042eb80390519008615a8020804b05f40058049004e3b24012800702020fdc6d980cf09f213ec29880bb03e2069c16d82908017002c0144049809a012402580299d92009c0518028807306cc01c404d8096111c1fa404980960fdc27d8db31d92012401380070202033c05d804d037a0cb417e404d804e001c05d804b07ee13f40a981db07ea110c218836b00ca0132024c04b1d92009c02480d10a4e033c1fa83f7054e054c05d8431088613dc27c81f105120a142ec804d034e0a3443783aa809b009418b82a28093012c76480270053001c08040278f3a0d141fc8535009a009c0bc860d003e00ec029849102d601ac037834101620bec02484af09623ae40148141006618641674029976e00a2037c0270056004400f828d068202c405e803680d70a340b5803b00220d0417d80b100d607fc01580bd006501ae1e1901b1d4e02e478b811b0351003e007884480c7003c082405d801e026a02bc00f1115014e007888e807f003c440403d801e223201dc00f107900ce00788928057003c43d401986ce06c200bce0f00c1003e00b82ff001e0d144978019002200042538053003d003e007805c803300cc046803c802f05b40b388bf00d6000400f802b003200ec058810d024234541c480168077059c45f877700d500ae0008167117e01ac090802b007e251c1e48e0f19ee3c5c25e803b00ad00fe015812100c600ee01f803b001601ac68a80d301d1018e000801f0056059c45f806b104e04840088d1511960184031872d0fa21f0c7b5804e80af188408e806b079213a441383410c560914433863d00ad00ae0b388bf00d602e4000801f024238dc3fe80b10712043400bc061027602c403580b920360a3426c882510520044019805100c60504348821d05e61f443e982bf0f8239d47288e17206208a400b857f0a2e15940e681a10f1a0804380871100561e3c1558baa80d72464019888e80cf109c019826e80c3254c4c680c311650076000801c80bf004412b405b899223b202cc17d0115014e330809e808b003418a403d8066171a01cc3dd06fe072413e403380660d0c0b58099007202ac019403980a600f42668085002238f43bf8e2b0eaa0ff42d1842910ea02bc01c403d80661b1c4b68983010a0044019818d1c1e254a01cc2d9117100ce022803d001e133402d8011007200cc03688c30c321094042403d808a004401988bf00b200f2022c135008a0044019816900720ed4057810f02b6) (ReplayFast.packedGroup 4 0x188c39680068007014c0088003002a00fc027808500ae3bcc007877f015238ac01a802d006639c43968415000a001e004802a8007013c00a80070006000400f85850022014c00b80850b9a170c02b8dad1de6003c018878101521d3c06a805b1b92010c1f382d1007a00ac16a800c8007000c02b8055002a00fc075804f000e0044029808507fa123c779800f0efe1e0c05487551c561d2c06a8eb100d216744788001007a007c1a2860d092a172c009872d0065000e16e80190005003e00d8a8a8007013c0038001003e1354080857f010a000c2e680570022014c592840d091e3ccc3bf87810eaa1d3c5458eb1083e016c03f805d07d21b3c0078715189609841554019809e001c000801f0202005401f80e3010a173402b801100a61dcc2478f33007a1dfc07e875500762a2c08680a901aa01a41bb40178022007411740158d8e013c02980150022014401980851de61dfc3aa8057009e06345458f4b0055005600b86c6802701ac030400d9a2a0182005c349028100263fe80608007009c0018009008e0b2a004cec9005e054a001c049004e000c005853107ee0fcc006860d0bf200241b78f8500321b1a005c003004e0124148836f06ce1e9c1b681db00220a34003800b02d60164707808300821192005c28d05220d141a18e230636)) (q (ReplayFast.packedGroup 2 0xcc30c8623005602e40048023000e002c32481330fa220e478d400d80da000a000c057000600540368155009e103402984c909be004401f803300c61864000801f0c8a39c416787d50fae115c22c8e670eea055c6e6400382d6014c01d84910022000c00a803f009e031479980570efe38ac01b8007809e) (ReplayFast.packedGroup 0 0x15009e00fc008805309be1324001812100ae10340008005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25347 : (runProg 6 (evenMask 217) (s25347,get4 s25347 0) p25347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h72 h78 h84 h92 h96 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u104 (R u72 Z2085 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2091 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2094 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2095 72) 104) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4376,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,Z6350,Z1102,Z1102⟩,⟨(R (R Z1833 u100 100) u103 103),Z7247,(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,Z2982⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1179,Z6628,Z1179,Z1179⟩,⟨(R u107 Z2237 107),Z7488,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3206⟩,⟨⟨(R Z507 u78 78),(R (R Z5472 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1338,Z6858,Z1338,Z1338⟩,⟨(R u113 Z2512 113),Z7624,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨Z883,(R (R (R Z5781 u32 32) u96 96) u112 112),Z883,Z883⟩,⟨Z1525,Z7018,Z1525,Z1525⟩,⟨Z2742,Z7793,Z2742,Z2742⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4566 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,Z6414,Z1123,Z1123⟩,⟨(R Z1969 u40 40),Z7404,(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z273 u8 8),(R (R Z5212 u32 32) u96 96),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1199,Z6735,Z1199,Z1199⟩,⟨(R u45 Z2309 45),Z7514,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3261⟩,⟨⟨Z565,(R (R Z5588 u32 32) u96 96),Z565,Z565⟩,⟨Z1371,Z6908,Z1371,Z1371⟩,⟨(R u49 Z2532 49),Z7657,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3570⟩,⟨⟨Z945,Z6028,Z945,Z945⟩,⟨(R (R Z1568 u78 78) u96 96),Z7098,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,Z2804,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4927 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,Z6462,Z1142,Z1142⟩,⟨Z2178,Z7427,Z2178,Z2178⟩,(R u124 Z3099 124)⟩,⟨⟨(R u72 Z380 72),(R (R Z5275 u32 32) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1275,Z6792,Z1275,Z1275⟩,⟨(R u109 Z2326 109),Z7558,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5664 u32 32) u96 96) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6947,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u113 Z2605 113),Z7683,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨Z996,Z6133,Z996,Z996⟩,⟨Z1611,Z7191,Z1611,Z1611⟩,(R u120 Z2873 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5030 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z6574,Z1158,Z1158⟩,⟨(R u43 Z2217 43),Z7458,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3158⟩,⟨⟨Z455,(R (R (R Z5376 u32 32) u84 84) u96 96),Z455,Z455⟩,⟨Z1313,Z6820,Z1313,Z1313⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7577,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3454⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5755 u32 32) u96 96) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1497,Z6977,Z1497,Z1497⟩,⟨Z2681,Z7731,Z2681,Z2681⟩,Z3707⟩,⟨⟨Z1076,Z6302,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7218,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2924 113),(R (R Z4082 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4430 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,Z6368,Z1106,Z1106⟩,⟨(R Z1862 u40 40),Z7264,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5149 u32 32) u78 78) u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,Z6696,Z1187,Z1187⟩,⟨(R u43 Z2243 43),Z7496,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3210⟩,⟨⟨(R Z511 u78 78),(R (R Z5522 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,Z6877,Z1343,Z1343⟩,⟨(R u113 Z2517 113),Z7629,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3540⟩,⟨⟨Z908,Z5970,Z908,Z908⟩,⟨Z1529,Z7030,Z1529,Z1529⟩,⟨(R Z2757 u56 56),Z7810,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z6422,Z1128,Z1128⟩,⟨(R Z2020 u40 40),Z7409,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u107 Z3044 107)⟩,⟨⟨Z300,Z5229,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),Z6749,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2313 109),Z7532,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3267⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5609 u32 32) u96 96) u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1385 u28 28),Z6916,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2552 113),Z7663,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3579⟩,⟨⟨Z980,Z6054,Z980,Z980⟩,⟨Z1583,Z7114,Z1583,Z1583⟩,(R u120 Z2817 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4969 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z6480,Z1146,Z1146⟩,⟨Z2200,Z7432,Z2200,Z2200⟩,(R u45 Z3121 45)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R Z5342 u32 32) u84 84) u96 96),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1284,Z6797,Z1284,Z1284⟩,⟨(R u45 Z2331 45),Z7562,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨(R Z665 u78 78),(R (R Z5670 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,Z6956,Z1466,Z1466⟩,⟨(R u113 Z2616 113),Z7697,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3653⟩,⟨⟨Z1005,Z6174,Z1005,Z1005⟩,⟨Z1615,Z7197,Z1615,Z1615⟩,(R u120 (R u104 Z2878 104) 120),Z3877⟩⟩,⟨⟨⟨Z141,(R (R Z5076 u78 78) u84 84),Z141,Z141⟩,⟨Z1162,Z6588,Z1162,Z1162⟩,⟨(R u43 Z2224 43),Z7463,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3176⟩,⟨⟨Z472,(R (R Z5384 u84 84) u100 100),Z472,Z472⟩,⟨Z1317,Z6826,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7598,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z5761 u32 32) u96 96) u102 102) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1506,Z6981,Z1506,Z1506⟩,⟨(R u49 Z2694 49),Z7772,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3713⟩,⟨⟨Z1089,Z6314,Z1089,Z1089⟩,⟨Z1743,Z7227,Z1743,Z1743⟩,Z2946,(R (R (R Z4149 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4514 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z6392,Z1110,Z1110⟩,⟨(R (R Z1939 u102 102) u103 103),Z7286,(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,Z2990⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z6712,Z1191,Z1191⟩,⟨(R u43 Z2249 43),Z7504,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3234⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5542 u32 32) u96 96) u100 100),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1347 92),Z6883,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u49 Z2524 49),Z7636,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨Z929,Z5982,Z929,Z929⟩,⟨Z1539,Z7068,Z1539,Z1539⟩,⟨Z2769,Z7831,Z2769,Z2769⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4584 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z6438,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7415,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u72 Z328 72),(R (R Z5248 u32 32) u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u72 Z1230 72),Z6763,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2317 109),Z7537,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R Z613 u80 80),(R (R Z5615 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1390 92),Z6937,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u113 Z2556 113),Z7669,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩,⟨⟨(R Z984 u84 84),Z6070,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1587,Z7141,Z1587,Z1587⟩,Z2828,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5012 u32 32) u96 96) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1150,Z6497,Z1150,Z1150⟩,⟨Z2204,Z7437,Z2204,Z2204⟩,(R u109 Z3139 109)⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1293,Z6805,Z1293,Z1293⟩,⟨(R u45 Z2335 45),Z7566,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3380⟩,⟨⟨Z688,(R (R Z5711 u32 32) u96 96),Z688,Z688⟩,⟨Z1472,Z6964,Z1472,Z1472⟩,⟨Z2638,Z7704,Z2638,Z2638⟩,Z3674⟩,⟨⟨Z1057,Z6186,Z1057,Z1057⟩,⟨(R Z1619 u96 96),Z7204,(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u120 (R u104 Z2883 104) 120),Z3882⟩⟩,⟨⟨⟨Z165,(R (R Z5087 u78 78) u84 84),Z165,Z165⟩,⟨Z1166,Z6597,Z1166,Z1166⟩,⟨(R u107 Z2228 107),Z7470,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3183⟩,⟨⟨Z480,(R (R Z5444 u32 32) u96 96),Z480,Z480⟩,⟨Z1327,Z6838,Z1327,Z1327⟩,⟨(R u49 Z2495 49),Z7603,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5767 u32 32) u96 96) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1513,Z7002,Z1513,Z1513⟩,⟨(R u113 Z2714 113),Z7779,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3719⟩,⟨⟨Z1094,Z6330,Z1094,Z1094⟩,⟨Z1756,Z7233,Z1756,Z1756⟩,Z2965,(R (R Z4213 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4558 u32 32) u96 96) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z6401,Z1114,Z1114⟩,⟨(R Z1964 u40 40),Z7399,(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u43 Z3018 43)⟩,⟨⟨Z267,(R Z5196 u84 84),Z267,Z267⟩,⟨Z1195,Z6719,Z1195,Z1195⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7509,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3241⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5546 u32 32) u96 96) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1351,Z6898,Z1351,Z1351⟩,⟨(R u49 Z2528 49),Z7652,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3553⟩,⟨⟨(R Z933 u84 84),Z6000,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1552,Z7081,Z1552,Z1552⟩,⟨Z2778,Z7848,Z2778,Z2778⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4616 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,Z6450,Z1138,Z1138⟩,⟨Z2155,Z7422,Z2155,Z2155⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5269 u32 32) u96 96) u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1254,Z6784,Z1254,Z1254⟩,⟨(R u109 Z2322 109),Z7542,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨(R u45 Z627 45),(R Z5645 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1395 92),Z6942,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u49 Z2576 49),Z7679,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨Z990,Z6118,Z990,Z990⟩,⟨Z1591,Z7167,Z1591,Z1591⟩,(R u120 Z2868 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z6516,Z1154,Z1154⟩,⟨(R u43 Z2212 43),Z7453,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z437 65),(R (R Z5368 u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z6811,Z1305,Z1305⟩,⟨(R u45 Z2339 45),Z7571,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3433⟩,⟨⟨(R u16 Z732 16),Z5741,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1493,Z6970,Z1493,Z1493⟩,⟨(R (R Z2653 u56 56) u60 60),Z7724,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3683⟩,⟨⟨Z1067,Z6232,Z1067,Z1067⟩,⟨(R Z1623 u96 96),Z7210,(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u120 Z2888 120),Z3886⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5096 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1174,Z6612,Z1174,Z1174⟩,⟨(R u107 Z2233 107),Z7481,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3197⟩,⟨⟨Z499,(R (R (R Z5466 u32 32) u96 96) u103 103),Z499,Z499⟩,⟨(R u92 Z1334 92),Z6852,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u113 Z2507 113),Z7611,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5773 u32 32) u96 96) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1517,Z7007,Z1517,Z1517⟩,⟨(R u113 Z2725 113),Z7789,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3739⟩,⟨⟨Z1098,Z6338,Z1098,Z1098⟩,⟨(R Z1781 u100 100),Z7239,(R Z1781 u100 100),(R Z1781 u100 100)⟩,(R u124 Z2975 124),(R (R (R Z4274 u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4382 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z6352,Z1103,Z1103⟩,⟨Z1853,Z7260,Z1853,Z1853⟩,(R u124 Z2983 124)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,Z6682,Z1181,Z1181⟩,⟨(R u107 Z2238 107),Z7489,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3207⟩,⟨⟨(R Z508 u78 78),(R (R Z5473 u100 100) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1339,Z6860,Z1339,Z1339⟩,⟨(R u113 Z2513 113),Z7625,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩,⟨⟨Z894,(R (R (R Z5782 u32 32) u96 96) u112 112),Z894,Z894⟩,⟨Z1526,Z7019,Z1526,Z1526⟩,⟨Z2751,Z7795,Z2751,Z2751⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4568 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z6416,Z1125,Z1125⟩,⟨Z2012,Z7406,Z2012,Z2012⟩,(R u107 Z3037 107)⟩,⟨⟨(R u72 Z276 72),Z5223,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1201,Z6736,Z1201,Z1201⟩,⟨(R u45 Z2310 45),Z7517,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3262⟩,⟨⟨(R u16 Z576 16),(R (R Z5598 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1381 u28 28),Z6909,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2549 113),Z7658,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩,⟨⟨Z959,Z6042,Z959,Z959⟩,⟨(R (R Z1569 u78 78) u96 96),Z7102,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,Z2807,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1143,Z6464,Z1143,Z1143⟩,⟨Z2196,Z7429,Z2196,Z2196⟩,Z3105⟩,⟨⟨(R u72 Z382 72),(R (R Z5276 u32 32) u96 96),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1278,Z6793,Z1278,Z1278⟩,⟨(R u109 Z2327 109),Z7559,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5665 u32 32) u96 96) u103 103),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6950,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u113 Z2612 113),Z7684,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩,⟨⟨Z999,Z6136,Z999,Z999⟩,⟨Z1612,Z7193,Z1612,Z1612⟩,(R u120 (R u104 Z2874 104) 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5057 u78 78) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,Z6576,Z1159,Z1159⟩,⟨(R u43 Z2218 43),Z7459,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3169⟩,⟨⟨Z459,(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),Z459,Z459⟩,⟨Z1314,Z6821,Z1314,Z1314⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7579,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3456⟩,⟨⟨(R Z775 u80 80),(R (R (R (R Z5756 u32 32) u96 96) u100 100) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1498,Z6978,Z1498,Z1498⟩,⟨(R u49 Z2682 49),Z7732,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩,⟨⟨Z1077,Z6304,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7222,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2928 113),(R (R Z4083 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4432 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z6372,Z1107,Z1107⟩,⟨(R Z1863 u40 40),Z7267,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5150 u32 32) u78 78) u96 96) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1188,Z6700,Z1188,Z1188⟩,⟨(R u43 Z2244 43),Z7500,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3211⟩,⟨⟨Z512,Z5531,Z512,Z512⟩,⟨(R u92 Z1344 92),Z6879,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u113 Z2521 113),Z7632,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3543⟩,⟨⟨Z926,Z5972,Z926,Z926⟩,⟨Z1536,Z7032,Z1536,Z1536⟩,⟨Z2759,Z7811,Z2759,Z2759⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,Z6430,Z1130,Z1130⟩,⟨(R Z2021 u40 40),Z7410,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u107 Z3045 107)⟩,⟨⟨Z316,Z5234,Z316,Z316⟩,⟨(R (R (R Z1225 u8 8) u32 32) u56 56),Z6750,(R (R (R Z1225 u8 8) u32 32) u56 56),(R (R (R Z1225 u8 8) u32 32) u56 56)⟩,⟨(R u109 Z2314 109),Z7534,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5610 u32 32) u96 96) u103 103),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1387 92),Z6932,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2553 113),Z7664,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3589⟩,⟨⟨Z981,Z6056,Z981,Z981⟩,⟨Z1584,Z7117,Z1584,Z1584⟩,(R u120 Z2818 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4981 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1147,Z6484,Z1147,Z1147⟩,⟨Z2201,Z7433,Z2201,Z2201⟩,(R u45 Z3125 45)⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z5343 u84 84) u100 100),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1287,Z6798,Z1287,Z1287⟩,⟨(R u45 Z2332 45),Z7563,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨Z676,(R (R Z5671 u32 32) u96 96),Z676,Z676⟩,⟨Z1467,Z6959,Z1467,Z1467⟩,⟨(R u113 Z2617 113),Z7700,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3654⟩,⟨⟨Z1008,Z6176,Z1008,Z1008⟩,⟨Z1616,Z7198,Z1616,Z1616⟩,(R u120 Z2879 120),Z3878⟩⟩,⟨⟨⟨Z161,(R (R Z5077 u78 78) u84 84),Z161,Z161⟩,⟨Z1163,Z6592,Z1163,Z1163⟩,⟨(R u43 Z2225 43),Z7464,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3179⟩,⟨⟨Z474,(R (R Z5391 u84 84) u102 102),Z474,Z474⟩,⟨Z1324,Z6828,Z1324,Z1324⟩,⟨(R u16 Z2454 16),Z7600,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3488⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5762 u32 32) u96 96) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1507,Z6984,Z1507,Z1507⟩,⟨(R u113 Z2708 113),Z7775,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩,⟨⟨Z1090,Z6316,Z1090,Z1090⟩,⟨Z1744,Z7229,Z1744,Z1744⟩,Z2953,(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4516 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,Z6396,Z1111,Z1111⟩,⟨Z1950,Z7289,Z1950,Z1950⟩,Z2991⟩,⟨⟨Z244,(R (R (R Z5156 u32 32) u78 78) u96 96),Z244,Z244⟩,⟨Z1192,Z6716,Z1192,Z1192⟩,⟨(R u43 Z2251 43),Z7505,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3235⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5543 u32 32) u96 96) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1348 92),Z6887,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u49 Z2525 49),Z7638,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3548⟩,⟨⟨(R Z930 u84 84),Z5984,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1540 u32 32),Z7069,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u120 Z2771 120),Z7845,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4586 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,Z6440,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7416,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u72 Z329 72),(R (R Z5258 u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u120 Z1231 120),Z6779,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2319 109),Z7538,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨Z618,(R (R Z5616 u32 32) u96 96),Z618,Z618⟩,⟨(R u92 Z1391 92),Z6938,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2557 113),Z7671,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3596⟩,⟨⟨(R Z985 u84 84),Z6072,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1588,Z7142,Z1588,Z1588⟩,Z2831,Z3845⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5013 u32 32) u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,Z6499,Z1151,Z1151⟩,⟨Z2205,Z7439,Z2205,Z2205⟩,(R u109 Z3141 109)⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R Z5358 u84 84) u112 112),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1301,Z6806,Z1301,Z1301⟩,⟨(R u45 Z2336 45),Z7567,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3417⟩,⟨⟨Z696,(R (R (R Z5712 u32 32) u96 96) u112 112),Z696,Z696⟩,⟨Z1473,Z6966,Z1473,Z1473⟩,⟨(R (R Z2649 u56 56) u60 60),Z7707,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3675⟩,⟨⟨Z1063,Z6190,Z1063,Z1063⟩,⟨(R Z1620 u96 96),Z7206,(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u120 Z2884 120),Z3883⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5089 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1167,Z6598,Z1167,Z1167⟩,⟨(R u107 Z2229 107),Z7472,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3189⟩,⟨⟨Z483,(R (R Z5454 u32 32) u96 96),Z483,Z483⟩,⟨(R Z1329 u28 28),Z6848,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u49 Z2499 49),Z7604,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5768 u32 32) u96 96) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1514,Z7004,Z1514,Z1514⟩,⟨(R u113 Z2718 113),Z7781,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3721⟩,⟨⟨Z1095,Z6332,Z1095,Z1095⟩,⟨(R (R Z1778 u100 100) u102 102),Z7234,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,(R Z2970 u60 60),(R (R Z4214 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4560 u32 32) u96 96) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z6402,Z1115,Z1115⟩,⟨(R Z1965 u40 40),Z7400,(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R Z268 u8 8),(R Z5197 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1196,Z6722,Z1196,Z1196⟩,⟨(R u45 Z2299 45),Z7510,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3252⟩,⟨⟨(R u107 Z556 107),(R (R Z5549 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,Z6902,Z1353,Z1353⟩,⟨(R u49 Z2529 49),Z7653,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩,⟨⟨Z934,Z6010,Z934,Z934⟩,⟨Z1554,Z7083,Z1554,Z1554⟩,⟨(R Z2785 u102 102),Z7851,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4905 u78 78) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z6452,Z1139,Z1139⟩,⟨Z2175,Z7423,Z2175,Z2175⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z340,(R (R (R Z5270 u32 32) u96 96) u103 103),Z340,Z340⟩,⟨Z1255,Z6785,Z1255,Z1255⟩,⟨(R u109 Z2323 109),Z7544,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩,⟨⟨(R u45 Z628 45),(R (R Z5653 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1403,Z6943,Z1403,Z1403⟩,⟨(R u49 Z2579 49),Z7680,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨Z992,Z6120,Z992,Z992⟩,⟨Z1592,Z7188,Z1592,Z1592⟩,(R u120 (R u104 Z2869 104) 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5019 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z6530,Z1155,Z1155⟩,⟨(R u43 Z2213 43),Z7454,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5373 u32 32) u84 84) u96 96) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z6813,Z1306,Z1306⟩,⟨(R u109 Z2361 109),Z7573,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3434⟩,⟨⟨Z750,(R Z5745 u112 112),Z750,Z750⟩,⟨Z1494,Z6973,Z1494,Z1494⟩,⟨(R (R Z2654 u56 56) u60 60),Z7725,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3684⟩,⟨⟨Z1070,Z6296,Z1070,Z1070⟩,⟨Z1624,Z7212,Z1624,Z1624⟩,(R u49 Z2902 49),(R (R Z3935 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z5105 u32 32) u78 78) u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1175,Z6616,Z1175,Z1175⟩,⟨(R u107 Z2234 107),Z7482,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3201⟩,⟨⟨Z500,(R (R Z5467 u32 32) u96 96),Z500,Z500⟩,⟨(R u92 Z1335 92),Z6853,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u113 Z2508 113),Z7614,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1518,Z7008,Z1518,Z1518⟩,⟨(R u113 Z2726 113),Z7790,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3741⟩,⟨⟨Z1099,Z6344,Z1099,Z1099⟩,⟨(R Z1782 u102 102),Z7240,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u124 Z2976 124),(R (R (R Z4276 u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4384 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1104,Z6356,Z1104,Z1104⟩,⟨(R Z1858 u40 40),Z7261,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z221 65),(R Z5142 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1185,Z6684,Z1185,Z1185⟩,⟨(R u107 Z2240 107),Z7492,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3208⟩,⟨⟨Z509,(R (R Z5511 u32 32) u96 96),Z509,Z509⟩,⟨Z1340,Z6862,Z1340,Z1340⟩,⟨(R u113 Z2514 113),Z7626,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3525⟩,⟨⟨Z906,(R (R Z5788 u32 32) u96 96),Z906,Z906⟩,⟨Z1527,Z7021,Z1527,Z1527⟩,⟨Z2754,Z7796,Z2754,Z2754⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,Z6418,Z1126,Z1126⟩,⟨(R Z2017 u40 40),Z7407,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u72 Z285 72),Z5224,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1202,Z6739,Z1202,Z1202⟩,⟨(R u45 Z2311 45),Z7521,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3263⟩,⟨⟨(R Z589 u28 28),(R Z5603 u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1382 u28 28),Z6910,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u113 Z2550 113),Z7659,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨Z960,Z6044,Z960,Z960⟩,⟨(R (R Z1571 u78 78) u96 96),Z7109,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R Z2809 u56 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4947 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1144,Z6476,Z1144,Z1144⟩,⟨Z2197,Z7430,Z2197,Z2197⟩,(R u45 Z3108 45)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R (R Z5317 u32 32) u84 84) u96 96),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1279,Z6794,Z1279,Z1279⟩,⟨(R u109 Z2328 109),Z7560,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R u109 Z663 109),(R (R Z5666 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6951,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u113 Z2613 113),Z7686,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩,⟨⟨Z1001,Z6140,Z1001,Z1001⟩,⟨Z1613,Z7194,Z1613,Z1613⟩,(R u120 (R u104 Z2876 104) 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z6584,Z1160,Z1160⟩,⟨(R u43 Z2222 43),Z7460,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3171⟩,⟨⟨Z463,(R (R (R Z5380 u32 32) u84 84) u96 96),Z463,Z463⟩,⟨Z1315,Z6824,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7583,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3458⟩,⟨⟨Z776,(R (R (R Z5759 u32 32) u96 96) u100 100),Z776,Z776⟩,⟨Z1499,Z6979,Z1499,Z1499⟩,⟨(R u49 Z2688 49),Z7769,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3710⟩,⟨⟨Z1082,Z6306,Z1082,Z1082⟩,⟨Z1731,Z7223,Z1731,Z1731⟩,(R u113 Z2934 113),(R (R Z4084 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4474 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6384,Z1108,Z1108⟩,⟨(R u45 Z1892 45),Z7270,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,Z6708,Z1189,Z1189⟩,⟨(R u43 Z2246 43),Z7501,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3220⟩,⟨⟨(R u43 Z522 43),(R (R Z5532 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1345 92),Z6880,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2522,Z7634,Z2522,Z2522⟩,Z3545⟩,⟨⟨Z927,Z5976,Z927,Z927⟩,⟨Z1537,Z7033,Z1537,Z1537⟩,⟨(R u120 Z2762 120),Z7814,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4582 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,Z6432,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7411,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z319,(R (R Z5237 u32 32) u96 96),Z319,Z319⟩,⟨(R (R (R Z1226 u8 8) u32 32) u56 56),Z6752,(R (R (R Z1226 u8 8) u32 32) u56 56),(R (R (R Z1226 u8 8) u32 32) u56 56)⟩,⟨(R u109 Z2315 109),Z7535,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u92 Z607 92),(R (R Z5611 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1388 92),Z6933,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u113 Z2554 113),Z7665,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3591⟩,⟨⟨Z982,Z6066,Z982,Z982⟩,⟨Z1585,Z7119,Z1585,Z1585⟩,(R u120 Z2820 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4992 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z6488,Z1148,Z1148⟩,⟨Z2202,Z7435,Z2202,Z2202⟩,(R u109 Z3134 109)⟩,⟨⟨(R u72 Z391 72),(R Z5346 u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1290,Z6801,Z1290,Z1290⟩,⟨(R u45 Z2333 45),Z7564,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3376⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5708 u32 32) u96 96) u100 100),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1468,Z6962,Z1468,Z1468⟩,⟨Z2626,Z7702,Z2626,Z2626⟩,Z3671⟩,⟨⟨Z1042,Z6180,Z1042,Z1042⟩,⟨Z1617,Z7200,Z1617,Z1617⟩,(R u120 (R u104 Z2880 104) 120),Z3880⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1164,Z6594,Z1164,Z1164⟩,⟨(R u107 Z2226 107),Z7466,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3181⟩,⟨⟨Z475,(R (R Z5421 u32 32) u96 96),Z475,Z475⟩,⟨Z1325,Z6830,Z1325,Z1325⟩,⟨(R Z2456 u40 40),Z7601,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3489⟩,⟨⟨(R u16 Z790 16),(R (R (R (R Z5763 u32 32) u96 96) u102 102) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1509,Z6987,Z1509,Z1509⟩,⟨(R u113 Z2712 113),Z7777,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3716⟩,⟨⟨Z1091,Z6318,Z1091,Z1091⟩,⟨Z1754,Z7230,Z1754,Z1754⟩,Z2956,(R (R (R Z4151 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4554 u32 32) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z6398,Z1112,Z1112⟩,⟨Z1953,Z7292,Z1953,Z1953⟩,Z2997⟩,⟨⟨Z247,(R (R Z5166 u78 78) u102 102),Z247,Z247⟩,⟨Z1193,Z6717,Z1193,Z1193⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7507,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3236⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5544 u32 32) u96 96) u103 103),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1349 92),Z6889,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u49 Z2526 49),Z7641,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3550⟩,⟨⟨(R Z931 u84 84),Z5993,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1541 u32 32),Z7073,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u120 Z2773 120),Z7846,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4588 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,Z6442,Z1135,Z1135⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7418,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u72 Z331 72),Z5267,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z6780,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u109 Z2320 109),Z7539,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3321⟩,⟨⟨(R u45 Z622 45),(R Z5626 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1392 92),Z6939,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2558 113),Z7672,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3598⟩,⟨⟨(R Z986 u84 84),Z6100,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1589,Z7144,Z1589,Z1589⟩,(R Z2839 u103 103),Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5014 u32 32) u96 96) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,Z6504,Z1152,Z1152⟩,⟨Z2206,Z7442,Z2206,Z2206⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R (R Z5363 u32 32) u84 84) u96 96),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1302,Z6809,Z1302,Z1302⟩,⟨(R u45 Z2337 45),Z7569,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3418⟩,⟨⟨Z724,(R (R Z5715 u32 32) u96 96),Z724,Z724⟩,⟨Z1489,Z6967,Z1489,Z1489⟩,⟨(R (R Z2650 u56 56) u60 60),Z7710,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3680⟩,⟨⟨Z1064,Z6198,Z1064,Z1064⟩,⟨(R Z1621 u96 96),Z7207,(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u120 (R u104 Z2885 104) 120),Z3884⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z5092 u32 32) u78 78) u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1168,Z6600,Z1168,Z1168⟩,⟨(R u107 Z2230 107),Z7473,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3193⟩,⟨⟨Z484,(R (R (R Z5464 u32 32) u96 96) u100 100),Z484,Z484⟩,⟨(R Z1330 u28 28),Z6849,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u49 Z2505 49),Z7607,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5769 u32 32) u96 96) u103 103) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1515,Z7005,Z1515,Z1515⟩,⟨(R u113 Z2719 113),Z7787,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩,⟨⟨Z1096,Z6334,Z1096,Z1096⟩,⟨(R (R Z1779 u100 100) u102 102),Z7236,(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,Z2971,(R (R Z4215 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4562 u32 32) u96 96) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z6404,Z1121,Z1121⟩,⟨(R Z1966 u40 40),Z7402,(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5198 u32 32) u84 84) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1197,Z6726,Z1197,Z1197⟩,⟨(R u45 Z2300 45),Z7511,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3258⟩,⟨⟨(R u107 Z557 107),(R (R Z5550 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1358,Z6904,Z1358,Z1358⟩,⟨(R u49 Z2530 49),Z7655,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3566⟩,⟨⟨Z936,Z6012,Z936,Z936⟩,⟨Z1563,Z7086,Z1563,Z1563⟩,Z2787,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z6458,Z1140,Z1140⟩,⟨Z2176,Z7425,Z2176,Z2176⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z343,(R (R Z5271 u32 32) u96 96),Z343,Z343⟩,⟨Z1258,Z6788,Z1258,Z1258⟩,⟨(R u109 Z2324 109),Z7545,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u45 Z634 45),Z5662,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1412,Z6944,Z1412,Z1412⟩,⟨(R u49 Z2588 49),Z7681,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨Z993,Z6121,Z993,Z993⟩,⟨Z1609,Z7189,Z1609,Z1609⟩,(R u120 Z2870 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5020 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,Z6532,Z1156,Z1156⟩,⟨(R u43 Z2214 43),Z7456,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5374 u32 32) u84 84) u96 96) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z6815,Z1307,Z1307⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),Z7574,(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,Z3451⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5753 u32 32) u96 96) u100 100) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1495,Z6974,Z1495,Z1495⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7726,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3686⟩,⟨⟨Z1071,Z6298,Z1071,Z1071⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7214,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2916,Z4068⟩⟩,⟨⟨⟨Z194,(R Z5116 u78 78),Z194,Z194⟩,⟨Z1176,Z6620,Z1176,Z1176⟩,⟨(R u107 Z2235 107),Z7485,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3202⟩,⟨⟨Z501,(R (R (R Z5468 u32 32) u96 96) u112 112),Z501,Z501⟩,⟨(R u92 Z1336 92),Z6854,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u113 Z2510 113),Z7617,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5777 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,Z7012,Z1519,Z1519⟩,⟨Z2731,Z7791,Z2731,Z2731⟩,Z3756⟩,⟨⟨Z1100,Z6346,Z1100,Z1100⟩,⟨(R u43 Z1789 43),Z7244,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2978,(R (R Z4330 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4388 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z6360,Z1105,Z1105⟩,⟨(R Z1859 u40 40),Z7263,(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5148 u32 32) u78 78) u96 96) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1186,Z6688,Z1186,Z1186⟩,⟨(R u107 Z2241 107),Z7493,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3209⟩,⟨⟨(R Z510 u78 78),Z5521,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,Z6876,Z1342,Z1342⟩,⟨(R u113 Z2515 113),Z7628,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3531⟩,⟨⟨Z907,(R (R Z5830 u102 102) u112 112),Z907,Z907⟩,⟨Z1528,Z7027,Z1528,Z1528⟩,⟨(R Z2756 u56 56),Z7802,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R (R Z4570 u32 32) u96 96) u112 112),Z35,Z35⟩,⟨Z1127,Z6420,Z1127,Z1127⟩,⟨(R Z2018 u40 40),Z7408,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5225 u32 32) u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1223 u32 32) u56 56),Z6740,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u45 Z2312 45),Z7531,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3264⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5608 u32 32) u96 96) u100 100),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1383 u28 28),Z6913,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2551 113),Z7662,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3578⟩,⟨⟨Z979,Z6050,Z979,Z979⟩,⟨Z1572,Z7110,Z1572,Z1572⟩,(R u120 Z2815 120),Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4956 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1145,Z6478,Z1145,Z1145⟩,⟨Z2199,Z7431,Z2199,Z2199⟩,(R u45 Z3115 45)⟩,⟨⟨(R u72 Z385 72),(R (R (R Z5330 u32 32) u84 84) u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1281,Z6795,Z1281,Z1281⟩,⟨(R u45 Z2330 45),Z7561,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6954,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u113 Z2614 113),Z7687,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3652⟩,⟨⟨Z1002,Z6160,Z1002,Z1002⟩,⟨Z1614,Z7195,Z1614,Z1614⟩,(R u120 Z2877 120),Z3876⟩⟩,⟨⟨⟨Z139,(R (R Z5075 u78 78) u84 84),Z139,Z139⟩,⟨Z1161,Z6586,Z1161,Z1161⟩,⟨(R u43 Z2223 43),Z7461,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3173⟩,⟨⟨Z471,(R (R (R Z5381 u32 32) u84 84) u96 96),Z471,Z471⟩,⟨Z1316,Z6825,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7587,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3465⟩,⟨⟨(R u16 Z778 16),(R (R (R Z5760 u32 32) u96 96) u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1503,Z6980,Z1503,Z1503⟩,⟨(R u49 Z2693 49),Z7771,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3712⟩,⟨⟨Z1083,Z6313,Z1083,Z1083⟩,⟨Z1742,Z7226,Z1742,Z1742⟩,Z2942,(R Z4088 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4476 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,Z6388,Z1109,Z1109⟩,⟨(R u45 Z1899 45),Z7271,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2989⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1190,Z6710,Z1190,Z1190⟩,⟨(R u43 Z2247 43),Z7503,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3232⟩,⟨⟨(R u43 Z531 43),Z5541,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1346 92),Z6882,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u49 Z2523 49),Z7635,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨Z928,Z5978,Z928,Z928⟩,⟨Z1538,Z7036,Z1538,Z1538⟩,⟨(R u120 Z2764 120),Z7817,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4583 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,Z6434,Z1132,Z1132⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7414,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z320,Z5247,Z320,Z320⟩,⟨(R (R (R Z1227 u8 8) u32 32) u56 56),Z6757,(R (R (R Z1227 u8 8) u32 32) u56 56),(R (R (R Z1227 u8 8) u32 32) u56 56)⟩,⟨(R u109 Z2316 109),Z7536,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5612 u32 32) u96 96) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1389 92),Z6934,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u113 Z2555 113),Z7666,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3593⟩,⟨⟨(R Z983 u84 84),Z6068,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1586,Z7140,Z1586,Z1586⟩,(R u120 Z2822 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5002 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,Z6492,Z1149,Z1149⟩,⟨Z2203,Z7436,Z2203,Z2203⟩,(R u109 Z3137 109)⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5347 u84 84) u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1292,Z6802,Z1292,Z1292⟩,⟨(R u45 Z2334 45),Z7565,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3378⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5709 u32 32) u96 96) u102 102),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1471,Z6963,Z1471,Z1471⟩,⟨Z2628,Z7703,Z2628,Z2628⟩,Z3672⟩,⟨⟨Z1044,Z6182,Z1044,Z1044⟩,⟨Z1618,Z7201,Z1618,Z1618⟩,(R u120 (R u104 Z2882 104) 120),Z3881⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5083 u78 78) u84 84) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1165,Z6596,Z1165,Z1165⟩,⟨(R u107 Z2227 107),Z7467,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3182⟩,⟨⟨Z478,(R (R Z5433 u32 32) u96 96),Z478,Z478⟩,⟨Z1326,Z6834,Z1326,Z1326⟩,⟨(R u49 Z2490 49),Z7602,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩,⟨⟨Z830,(R (R (R Z5766 u32 32) u96 96) u102 102),Z830,Z830⟩,⟨Z1510,Z6991,Z1510,Z1510⟩,⟨(R u113 Z2713 113),Z7778,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3718⟩,⟨⟨Z1093,Z6320,Z1093,Z1093⟩,⟨Z1755,Z7231,Z1755,Z1755⟩,Z2964,(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4556 u32 32) u96 96) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z6400,Z1113,Z1113⟩,⟨Z1962,Z7398,Z1962,Z1962⟩,Z2999⟩,⟨⟨Z256,(R Z5181 u78 78),Z256,Z256⟩,⟨Z1194,Z6718,Z1194,Z1194⟩,⟨(R u107 Z2272 107),Z7508,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3237⟩,⟨⟨(R u107 Z551 107),(R (R Z5545 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1350,Z6892,Z1350,Z1350⟩,⟨(R u49 Z2527 49),Z7642,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3551⟩,⟨⟨(R Z932 u84 84),Z5996,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1550,Z7079,Z1550,Z1550⟩,⟨(R u120 Z2775 120),Z7847,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4600 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,Z6446,Z1136,Z1136⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7419,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5268 u32 32) u96 96) u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z6781,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u109 Z2321 109),Z7541,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3322⟩,⟨⟨(R u45 Z625 45),Z5641,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1394 92),Z6941,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2575,Z7678,Z2575,Z2575⟩,Z3601⟩,⟨⟨Z988,Z6116,Z988,Z988⟩,⟨Z1590,Z7147,Z1590,Z1590⟩,(R u120 Z2867 120),Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5015 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,Z6514,Z1153,Z1153⟩,⟨(R u43 Z2210 43),Z7443,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5364 u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,Z6810,Z1304,Z1304⟩,⟨(R u45 Z2338 45),Z7570,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3432⟩,⟨⟨(R u16 Z726 16),(R (R Z5716 u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1490,Z6969,Z1490,Z1490⟩,⟨(R Z2651 u56 56),Z7711,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3682⟩,⟨⟨Z1065,Z6204,Z1065,Z1065⟩,⟨(R Z1622 u96 96),Z7208,(R Z1622 u96 96),(R Z1622 u96 96)⟩,(R u120 (R u104 Z2886 104) 120),Z3885⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5094 u78 78) u102 102),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1173,Z6604,Z1173,Z1173⟩,⟨(R u107 Z2232 107),Z7479,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3195⟩,⟨⟨Z489,(R (R (R Z5465 u32 32) u96 96) u102 102),Z489,Z489⟩,⟨(R Z1333 u28 28),Z6851,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u113 Z2506 113),Z7608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5772 u32 32) u96 96) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1516,Z7006,Z1516,Z1516⟩,⟨(R u113 Z2720 113),Z7788,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩,⟨⟨Z1097,Z6336,Z1097,Z1097⟩,⟨(R (R Z1780 u100 100) u102 102),Z7237,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,(R u124 Z2973 124),(R (R Z4216 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4564 u32 32) u96 96) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,Z6406,Z1122,Z1122⟩,⟨(R Z1967 u40 40),Z7403,(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z270 u8 8),(R (R Z5203 u84 84) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1198,Z6727,Z1198,Z1198⟩,⟨(R u45 Z2307 45),Z7513,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3260⟩,⟨⟨(R u107 Z558 107),(R Z5572 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z6905,Z1360,Z1360⟩,⟨(R u49 Z2531 49),Z7656,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3569⟩,⟨⟨Z941,Z6024,Z941,Z941⟩,⟨(R (R Z1566 u78 78) u96 96),Z7091,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,Z2801,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4921 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,Z6460,Z1141,Z1141⟩,⟨Z2177,Z7426,Z2177,Z2177⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5272 u32 32) u96 96) u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1267,Z6789,Z1267,Z1267⟩,⟨(R u109 Z2325 109),Z7551,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5663 u32 32) u96 96) u100 100),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1442 92),Z6945,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2602 113),Z7682,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩,⟨⟨Z995,Z6124,Z995,Z995⟩,⟨Z1610,Z7190,Z1610,Z1610⟩,(R u120 (R u104 Z2872 104) 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5023 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1157,Z6572,Z1157,Z1157⟩,⟨(R u43 Z2216 43),Z7457,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3153⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5375 u32 32) u84 84) u96 96) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1312,Z6818,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7576,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3452⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5754 u32 32) u96 96) u100 100) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1496,Z6975,Z1496,Z1496⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7729,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3688⟩,⟨⟨Z1072,Z6300,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7215,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2921 113),(R (R Z4081 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,Z6624,Z1178,Z1178⟩,⟨(R u107 Z2236 107),Z7487,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3205⟩,⟨⟨(R Z506 u78 78),(R (R Z5471 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1337 92),Z6855,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u113 Z2511 113),Z7623,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5778 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1524,Z7015,Z1524,Z1524⟩,⟨Z2734,Z7792,Z2734,Z2734⟩,Z3758⟩,⟨⟨Z1101,Z6348,Z1101,Z1101⟩,⟨(R u107 Z1830 107),Z7246,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2979,(R (R Z4332 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25347 ok25347)
