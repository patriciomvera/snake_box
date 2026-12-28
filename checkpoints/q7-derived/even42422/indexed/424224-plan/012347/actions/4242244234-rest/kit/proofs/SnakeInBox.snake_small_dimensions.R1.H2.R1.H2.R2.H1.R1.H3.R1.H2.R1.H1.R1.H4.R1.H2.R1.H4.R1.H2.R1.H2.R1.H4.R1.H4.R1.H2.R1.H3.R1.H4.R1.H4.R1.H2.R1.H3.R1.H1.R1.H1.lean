import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s32526 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201017) (lf 7331842055243824) (lf 3589)) (node (lf 10562741395806762) (lf 12527378918424) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 8177645701663940) (lf 15418160365626) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28087851) (lf 9776435043336) (lf 28087851) (lf 28087851))) (node (node (lf 73355) (lf 205711) (lf 8390123883911230) (lf 73355)) (node (lf 15183667759) (lf 13217510218782) (lf 15183667759) (lf 15183667759)) (node (lf 43603) (lf 17072526516320) (lf 43603) (lf 43603)) (node (lf 15195218481) (lf 9021511193108488) (lf 15195218481) (lf 15195218481))) (node (node (lf 40185491) (lf 30107549726) (lf 40185491) (lf 40185491)) (node (lf 16524801579) (lf 17347405463582) (lf 16524801579) (lf 16524801579)) (node (lf 63051) (lf 15348108648484) (lf 63051) (lf 63051)) (node (lf 17144231350488) (lf 13076581087252) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 85543) (lf 27700027470) (lf 85543) (lf 85543)) (node (lf 17071665) (lf 7894104549651502) (lf 17071665) (lf 17071665)) (node (lf 124651) (lf 15352406777904) (lf 124651) (lf 124651)) (node (lf 34559345345) (lf 6274935689863210) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 99975) (lf 214345) (lf 25517652024) (lf 99975)) (node (lf 6589011471) (lf 8738938850148376) (lf 6589011471) (lf 6589011471)) (node (lf 5984586550283113540) (lf 8739906291539008) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16806894157) (lf 8174062599686152) (lf 16806894157) (lf 16806894157))) (node (node (lf 27829018251) (lf 215971) (lf 8601235755161704) (lf 27829018251)) (node (lf 5516420955310408722) (lf 24457014302) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 8599858840176788) (lf 14522662278152) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65924851) (lf 11701384664078) (lf 65924851) (lf 65924851))) (node (node (lf 14863981684872) (lf 17343525746732) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740173357) (lf 8878442073316396) (lf 8740173357) (lf 8740173357)) (node (lf 128667) (lf 16797525927972) (lf 128667) (lf 128667)) (node (lf 17346910781) (lf 9018903611069476) (lf 17346910781) (lf 17346910781))) (node (node (lf 46485157) (lf 33874049136) (lf 46485157) (lf 46485157)) (node (lf 101059) (lf 8739903875619886) (lf 101059) (lf 101059)) (node (lf 26511909) (lf 28374507576) (lf 26511909) (lf 26511909)) (node (lf 211867) (lf 16790399774762) (lf 211867) (lf 211867)))) (node (node (node (lf 76421) (lf 218453) (lf 17623895038008) (lf 76421)) (node (lf 14910508559) (lf 8739900922829848) (lf 14910508559) (lf 14910508559)) (node (lf 32132931215) (lf 17344184227912) (lf 32132931215) (lf 32132931215)) (node (lf 17075330639) (lf 9018899852973064) (lf 17075330639) (lf 17075330639))) (node (node (lf 21258761) (lf 217471) (lf 21258761) (lf 21258761)) (node (lf 64047252) (lf 15418957791262) (lf 64047252) (lf 64047252)) (node (lf 108183) (lf 14521858541582) (lf 108183) (lf 108183)) (node (lf 66450165) (lf 14312731080718) (lf 66450165) (lf 66450165))) (node (node (lf 113301) (lf 15419384053818) (lf 113301) (lf 113301)) (node (lf 17062723119) (lf 8738941534502956) (lf 17062723119) (lf 17062723119)) (node (lf 49759) (lf 15348110221354) (lf 49759) (lf 49759)) (node (lf 17626207213788) (lf 16377276037156) (lf 17626207213788) (lf 17626207213788))) (node (node (lf 87595) (lf 15413589064728) (lf 87595) (lf 87595)) (node (lf 101959) (lf 8738530559816758) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 32804497468) (lf 27577895) (lf 27577895)) (node (lf 199973) (lf 9020691122784298) (lf 199973) (lf 199973)))) (node (node (node (lf 6977933276680327) (lf 197987) (lf 17620136927292) (lf 6977933276680327)) (node (lf 25681548943) (lf 17337742325784) (lf 25681548943) (lf 25681548943)) (node (lf 15187876425) (lf 33317511244) (lf 15187876425) (lf 15187876425)) (node (lf 16455422287022) (lf 15961199507464) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 76435) (lf 17343520503832) (lf 76435) (lf 76435)) (node (lf 16930540709014) (lf 33317492766) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765065) (lf 16797520160782) (lf 31765065) (lf 31765065)) (node (lf 64868023) (lf 5992633124538388) (lf 64868023) (lf 64868023))) (node (node (lf 22051) (lf 15420057501768) (lf 22051) (lf 22051)) (node (lf 25954184879) (lf 15416281317420) (lf 25954184879) (lf 25954184879)) (node (lf 52837) (lf 16383600024618) (lf 52837) (lf 52837)) (node (lf 17347437153) (lf 11704606938150) (lf 17347437153) (lf 17347437153))) (node (node (lf 8245948290520738) (lf 6767377047903256) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14114132489) (lf 17066889371702) (lf 14114132489) (lf 14114132489)) (node (lf 12674084653025352) (lf 16797534316612) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 208171) (lf 16241447170096) (lf 208171) (lf 208171))))) (node (node (node (node (lf 9735) (lf 199997) (lf 8317829114798128) (lf 9735)) (node (lf 31856089771) (lf 7471889128649752) (lf 31856089771) (lf 31856089771)) (node (lf 8177645701663880) (lf 17067427819578) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 8383657005292552) (lf 62248651) (lf 62248651))) (node (node (lf 44899979) (lf 215409) (lf 9021519246172228) (lf 44899979)) (node (lf 29655601) (lf 14591904996382) (lf 29655601) (lf 29655601)) (node (lf 108179) (lf 17072528093280) (lf 108179) (lf 108179)) (node (lf 17343750705) (lf 9023435338471432) (lf 17343750705) (lf 17343750705))) (node (node (lf 48049799) (lf 33328787486) (lf 48049799) (lf 48049799)) (node (lf 5660817894048289818) (lf 33087518) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113363) (lf 28362962980) (lf 113363) (lf 113363)) (node (lf 33356411) (lf 16375128553492) (lf 33356411) (lf 33356411))) (node (node (lf 10351222038742022) (lf 28505333844) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17070641) (lf 13217513373742) (lf 17070641) (lf 17070641)) (node (lf 100003) (lf 16385212210224) (lf 100003) (lf 100003)) (node (lf 34560131264) (lf 6908254392180778) (lf 34560131264) (lf 34560131264)))) (node (node (node (lf 99987) (lf 212301) (lf 31703726136) (lf 99987)) (node (lf 14911036967) (lf 13764325838872) (lf 14911036967) (lf 14911036967)) (node (lf 11688645605233732) (lf 15418962001984) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 6561611630829422636) (lf 7329775102217224) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 14179603649670) (lf 201607) (lf 9023998516062316) (lf 14179603649670)) (node (lf 49112723) (lf 13219120837662) (lf 49112723) (lf 49112723)) (node (lf 45591) (lf 28355622920) (lf 45591) (lf 45591)) (node (lf 16808995443) (lf 12113702576142) (lf 16808995443) (lf 16808995443))) (node (node (lf 29031213192) (lf 13426113413166) (lf 29031213192) (lf 29031213192)) (node (lf 21723960603692) (lf 12530059602988) (lf 21723960603692) (lf 21723960603692)) (node (lf 25475661) (lf 14523475451942) (lf 25475661) (lf 25475661)) (node (lf 6849983639570135100) (lf 8174890991509540) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 61170343) (lf 17350645315704) (lf 61170343) (lf 61170343)) (node (lf 11428729413) (lf 15416546082862) (lf 11428729413) (lf 11428729413)) (node (lf 61196965) (lf 29980392508) (lf 61196965) (lf 61196965)) (node (lf 216337) (lf 14316489177130) (lf 216337) (lf 216337)))) (node (node (node (lf 51718789) (lf 218455) (lf 16243326221372) (lf 51718789)) (node (lf 25682075307) (lf 8740313239693336) (lf 25682075307) (lf 25682075307)) (node (lf 8389164252630158) (lf 15420035743816) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17074789935) (lf 8174887233413128) (lf 17074789935) (lf 17074789935))) (node (node (lf 6040083) (lf 13425302336536) (lf 6040083) (lf 6040083)) (node (lf 8470687271) (lf 25802866718) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 15347297571854) (lf 126663) (lf 126663)) (node (lf 66448085) (lf 17611278546958) (lf 66448085) (lf 66448085))) (node (node (lf 15897) (lf 26222827584) (lf 15897) (lf 15897)) (node (lf 17062196791) (lf 8739491290320940) (lf 17062196791) (lf 17062196791)) (node (lf 115423) (lf 28364535850) (lf 115423) (lf 115423)) (node (lf 6886012574028577854) (lf 8176265381054500) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 5372024291182269986) (lf 20434140184) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54366919) (lf 7894517940256822) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 34418262076) (lf 64869095) (lf 64869095)) (node (lf 208165) (lf 8319477576945706) (lf 208165) (lf 208165)))) (node (node (node (lf 40178311) (lf 207203) (lf 17623358165052) (lf 40178311)) (node (lf 32128196263) (lf 13217241782302) (lf 32128196263) (lf 32128196263)) (node (lf 29663821) (lf 33855961164) (lf 29663821) (lf 29663821)) (node (lf 15195757105) (lf 17610473240584) (lf 15195757105) (lf 15195757105))) (node (node (lf 55915157) (lf 24445217822) (lf 55915157) (lf 55915157)) (node (lf 16255315481) (lf 15420836846622) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 15348104454164) (lf 56994505) (lf 56994505)) (node (lf 16271594041) (lf 11427313110036) (lf 16271594041) (lf 16271594041))) (node (node (lf 87715) (lf 26894728264) (lf 87715) (lf 87715)) (node (lf 25819968694) (lf 17065548771372) (lf 25819968694) (lf 25819968694)) (node (lf 58983) (lf 17620550615082) (lf 58983) (lf 58983)) (node (lf 17346916961) (lf 7330466323521574) (lf 17346916961) (lf 17346916961))) (node (node (lf 88621) (lf 7471064494922776) (lf 88621) (lf 88621)) (node (lf 5912387943877872648) (lf 7472306008916026) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481412297) (lf 16248990390376) (lf 33481412297) (lf 33481412297)) (node (lf 220461) (lf 13492657616944) (lf 220461) (lf 220461))))) (node (node (node (node (lf 69253) (lf 209815) (lf 8389847126954032) (lf 69253)) (node (lf 46488229) (lf 8879264022688792) (lf 46488229) (lf 46488229)) (node (lf 28088907) (lf 13769698218048) (lf 28088907) (lf 28088907)) (node (lf 62772907) (lf 10188751906824) (lf 62772907) (lf 62772907))) (node (node (lf 88709) (lf 214387) (lf 9023993147353156) (lf 88709)) (node (lf 50684591) (lf 17340694551582) (lf 50684591) (lf 50684591)) (node (lf 6128983214411523140) (lf 33855961200) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6633810030940430384) (lf 5992632319232014) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 14955031) (lf 42794014) (lf 14955031) (lf 14955031)) (node (lf 33738815155) (lf 6415536008748076) (lf 33738815155) (lf 33738815155)) (node (lf 114379) (lf 15352403632164) (lf 114379) (lf 114379)) (node (lf 66451179) (lf 6204153822991396) (lf 66451179) (lf 66451179))) (node (node (lf 60645031) (lf 30115946592) (lf 60645031) (lf 60645031)) (node (lf 34544647857) (lf 13217522810926) (lf 34544647857) (lf 34544647857)) (node (lf 30724709) (lf 15350796683314) (lf 30724709) (lf 30724709)) (node (lf 201607) (lf 8385998030921770) (lf 201607) (lf 201607)))) (node (node (node (lf 9703941) (lf 213327) (lf 14319173532728) (lf 9703941)) (node (lf 8468059687) (lf 14588952221720) (lf 8468059687) (lf 8468059687)) (node (lf 14918915599) (lf 17068231548992) (lf 14918915599) (lf 14918915599)) (node (lf 33885115620) (lf 11700580406280) (lf 33885115620) (lf 33885115620))) (node (node (lf 7689) (lf 215421) (lf 7689) (lf 7689)) (node (lf 47008405) (lf 24993887262) (lf 47008405) (lf 47008405)) (node (lf 6165082517612825622) (lf 14527762571272) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13097123769017444) (lf 8597100506931214) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 15480339) (lf 13426115510326) (lf 15480339) (lf 15480339)) (node (lf 8740697655) (lf 7894104281216044) (lf 8740697655) (lf 8740697655)) (node (lf 32815693) (lf 29974100006) (lf 32815693) (lf 32815693)) (node (lf 34023009005) (lf 16239836557348) (lf 34023009005) (lf 34023009005))) (node (node (lf 61164169) (lf 11977602120728) (lf 61164169) (lf 61164169)) (node (lf 5840189336935760900) (lf 17065815629870) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342725) (lf 29985120316) (lf 64342725) (lf 64342725)) (node (lf 205077) (lf 16790399776810) (lf 205077) (lf 205077)))) (node (node (node (lf 10231303) (lf 218459) (lf 14319978842172) (lf 10231303)) (node (lf 23802498703) (lf 8741137873420312) (lf 23802498703) (lf 23802498703)) (node (lf 15187877453) (lf 17344184246344) (lf 15187877453) (lf 15187877453)) (node (lf 6597710796859939886) (lf 7330599735944200) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 7400970914441363) (lf 26212341784) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619561984091158) (lf 26872942622) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111193) (lf 28357195790) (lf 111193) (lf 111193)) (node (lf 33354359) (lf 8317824551395342) (lf 33354359) (lf 33354359))) (node (node (lf 49695) (lf 15419385626688) (lf 49695) (lf 49695)) (node (lf 8470158879) (lf 7895890987624492) (lf 8470158879) (lf 8470158879)) (node (lf 6345578553394901072) (lf 14526160865322) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 131713) (lf 9021514951204900) (lf 131713) (lf 131713))) (node (node (lf 25144679083) (lf 11840171038744) (lf 25144679083) (lf 25144679083)) (node (lf 54365831) (lf 15417615620150) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 15972899016766) (lf 62770855) (lf 62770855)) (node (lf 204071) (lf 8601227433662506) (lf 204071) (lf 204071)))) (node (node (node (lf 27017941637) (lf 202089) (lf 16799526607932) (lf 27017941637)) (node (lf 8386960926004390) (lf 14591636559902) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 29672017) (lf 27681939534) (lf 29672017) (lf 29672017)) (node (lf 17343766097) (lf 7331836686534664) (lf 17343766097) (lf 17343766097))) (node (node (lf 55913093) (lf 25786598942) (lf 55913093) (lf 55913093)) (node (lf 21456597838872) (lf 27681922078) (lf 21456597838872) (lf 21456597838872)) (node (lf 65389273) (lf 15972888006676) (lf 65389273) (lf 65389273)) (node (lf 17345860153) (lf 8385582761268244) (lf 17345860153) (lf 17345860153))) (node (node (lf 20079520533026) (lf 30107549772) (lf 20079520533026) (lf 20079520533026)) (node (lf 98881) (lf 7471617203530798) (lf 98881) (lf 98881)) (node (lf 120549) (lf 28366106672) (lf 120549) (lf 120549)) (node (lf 17346904641) (lf 13078997004326) (lf 17346904641) (lf 17346904641))) (node (node (lf 8199099941) (lf 8878439388961816) (lf 8199099941) (lf 8199099941)) (node (lf 31327621831) (lf 8879680902955066) (lf 31327621831) (lf 31327621831)) (node (lf 65393381) (lf 17623383081064) (lf 65393381) (lf 65393381)) (node (lf 201009) (lf 16378886649904) (lf 201009) (lf 201009))))) (node (node (node (node (lf 99973) (lf 204101) (lf 9023578146135088) (lf 99973)) (node (lf 16241464267940) (lf 7261195211407384) (lf 16241464267940) (lf 16241464267940)) (node (lf 16108059722890) (lf 17343110486080) (lf 16108059722890) (lf 16108059722890)) (node (lf 121453) (lf 6203737748031496) (lf 121453) (lf 121453))) (node (node (lf 20725263) (lf 203659) (lf 9023445002147920) (lf 20725263)) (node (lf 10770410849977362) (lf 24447577118) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32939281045) (lf 15343537888264) (lf 32939281045) (lf 32939281045)) (node (lf 6669628066400871474) (lf 8385169639098382) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 14955017) (lf 15419380383788) (lf 14955017) (lf 14955017)) (node (lf 17205419664554) (lf 7259960945171500) (lf 17205419664554) (lf 17205419664554)) (node (lf 128723) (lf 16247770109988) (lf 128723) (lf 128723)) (node (lf 17351060346042) (lf 7330053738222628) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 24607805063) (lf 17347424090208) (lf 24607805063) (lf 24607805063)) (node (lf 34410429616) (lf 15416541878318) (lf 34410429616) (lf 34410429616)) (node (lf 28625477) (lf 55343160) (lf 28625477) (lf 28625477)) (node (lf 209815) (lf 22832771114) (lf 209815) (lf 209815)))) (node (node (node (lf 18106885) (lf 221519) (lf 17620136927288) (lf 18106885)) (node (lf 14914706987) (lf 17337741776920) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485730830) (lf 17343111034944) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33885112492) (lf 8174474916549640) (lf 33885112492) (lf 33885112492))) (node (node (lf 41487) (lf 210303) (lf 41487) (lf 41487)) (node (lf 46745748) (lf 13769684058142) (lf 46745748) (lf 46745748)) (node (lf 126681) (lf 16246152157192) (lf 126681) (lf 126681)) (node (lf 66448115) (lf 14312731078670) (lf 66448115) (lf 66448115))) (node (node (lf 95899) (lf 17068650459190) (lf 95899) (lf 95899)) (node (lf 8740695599) (lf 7261197895761964) (lf 8740695599) (lf 8740695599)) (node (lf 66435797) (lf 15972892725286) (lf 66435797) (lf 66435797)) (node (lf 17626208790764) (lf 13491047004196) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 15966584522888) (lf 13764315331608) (lf 15966584522888) (lf 15966584522888)) (node (lf 14595424355460) (lf 17065817206830) (lf 14595424355460) (lf 14595424355460)) (node (lf 118375) (lf 31703744060) (lf 118375) (lf 118375)) (node (lf 213279) (lf 8175853869497386) (lf 213279) (lf 213279)))) (node (node (node (lf 39657095) (lf 215393) (lf 17618526308412) (lf 39657095)) (node (lf 32124526223) (lf 17337741795352) (lf 32124526223) (lf 32124526223)) (node (lf 15192072783) (lf 30094180428) (lf 15192072783) (lf 15192072783)) (node (lf 32139496622) (lf 16236078460936) (lf 32139496622) (lf 32139496622))) (node (node (lf 18977855382532) (lf 15413589083672) (lf 18977855382532) (lf 18977855382532)) (node (lf 25683650199) (lf 27669338142) (lf 25683650199) (lf 25683650199)) (node (lf 23374361) (lf 15352397864974) (lf 23374361) (lf 23374361)) (node (lf 65400563) (lf 8390117441460238) (lf 65400563) (lf 65400563))) (node (node (lf 25461273) (lf 17343530989632) (lf 25461273) (lf 25461273)) (node (lf 5730834862954798110) (lf 14591647590444) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 15491736383696) (lf 15971283161130) (lf 15491736383696) (lf 15491736383696)) (node (lf 17347443265) (lf 8601226628356132) (lf 17347443265) (lf 17347443265))) (node (node (lf 25144678027) (lf 11840180475928) (lf 25144678027) (lf 25144678027)) (node (lf 14114132549) (lf 14180672904246) (lf 14114132549) (lf 14114132549)) (node (lf 16270021223) (lf 17622166470718) (lf 16270021223) (lf 16270021223)) (node (lf 199979) (lf 8315767530480688) (lf 199979) (lf 199979)))) (node (node (node (lf 71179) (lf 212331) (lf 8317830993846334) (lf 71179)) (node (lf 8386960790473870) (lf 17340426115102) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 58827470) (lf 8881883415887956) (lf 58827470) (lf 58827470)) (node (lf 15195230801) (lf 8177086256685064) (lf 15195230801) (lf 15195230801))) (node (node (lf 8139287) (lf 26894700574) (lf 8139287) (lf 8139287)) (node (lf 8471737899) (lf 17345794844702) (lf 8471737899) (lf 8471737899)) (node (lf 65385113) (lf 15346766466084) (lf 65385113) (lf 65385113)) (node (lf 6777925770114281528) (lf 7330463907602452) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 88741) (lf 33337176140) (lf 88741) (lf 88741)) (node (lf 17331158589) (lf 6768204634420270) (lf 17331158589) (lf 17331158589)) (node (lf 120551) (lf 15349990849584) (lf 120551) (lf 120551)) (node (lf 17343758913) (lf 16240104994854) (lf 17343758913) (lf 17343758913))) (node (node (lf 14642600485) (lf 7893826718952472) (lf 14642600485) (lf 14642600485)) (node (lf 28104297097) (lf 17342305179706) (lf 28104297097) (lf 28104297097)) (node (lf 120427) (lf 17623916806252) (lf 120427) (lf 120427)) (node (lf 202035) (lf 8175854674803760) (lf 202035) (lf 202035)))))) (node (node (node (node (node (lf 5637) (lf 205113) (lf 8176266991667248) (lf 5637)) (node (lf 10562741395018788) (lf 6768201681630232) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 7614145052117128) (lf 17067426242618) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6525512327493358634) (lf 6694807132445704) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 79499) (lf 209263) (lf 8601230118017086) (lf 79499)) (node (lf 29647407) (lf 13767268129822) (lf 29647407) (lf 29647407)) (node (lf 109267) (lf 17347405471840) (lf 109267) (lf 109267)) (node (lf 17343763025) (lf 8319473013542920) (lf 17343763025) (lf 17343763025))) (node (node (lf 40185479) (lf 30115938334) (lf 40185479) (lf 40185479)) (node (lf 8471209515) (lf 30097850398) (lf 8471209515) (lf 8471209515)) (node (lf 38427) (lf 15348377084964) (lf 38427) (lf 38427)) (node (lf 17625670865112) (lf 13488899520532) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 10347922430116870) (lf 17070130262094) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8740172337) (lf 12805205947438) (lf 8740172337) (lf 8740172337)) (node (lf 120515) (lf 16246162642992) (lf 120515) (lf 120515)) (node (lf 34560143584) (lf 12117459623978) (lf 34560143584) (lf 34560143584)))) (node (node (node (lf 75403) (lf 216393) (lf 26324531256) (lf 75403)) (node (lf 14911036971) (lf 8879676339552280) (lf 14911036971) (lf 14911036971)) (node (lf 11687544482993220) (lf 14182015081536) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 16806894125) (lf 8314800089090056) (lf 16806894125) (lf 16806894125))) (node (node (lf 27829018247) (lf 217465) (lf 9023448223373416) (lf 27829018247)) (node (lf 49114803) (lf 17066889341982) (lf 49114803) (lf 49114803)) (node (lf 8600133718083732) (lf 15347295998984) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65922739) (lf 11701385712654) (lf 65922739) (lf 65922739))) (node (node (lf 29031214228) (lf 23128243244) (lf 29031214228) (lf 29031214228)) (node (lf 16794286651) (lf 11980307455020) (lf 16794286651) (lf 16794286651)) (node (lf 8811378329097370) (lf 17622159654948) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 16807942717) (lf 12116655366180) (lf 16807942717) (lf 16807942717))) (node (node (lf 43862665) (lf 42794096) (lf 43862665) (lf 43862665)) (node (lf 102083) (lf 8880641365023790) (lf 102083) (lf 102083)) (node (lf 62247653) (lf 31730751544) (lf 62247653) (lf 62247653)) (node (lf 198921) (lf 17615036641322) (lf 198921) (lf 198921)))) (node (node (node (lf 84613) (lf 210263) (lf 13494536666172) (lf 84613)) (node (lf 14914706959) (lf 8880638412233752) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252632262) (lf 7895482428857416) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17075330607) (lf 12112897269768) (lf 17075330607) (lf 17075330607))) (node (node (lf 41521) (lf 219519) (lf 41521) (lf 41521)) (node (lf 93751) (lf 25799196702) (lf 93751) (lf 93751)) (node (lf 114375) (lf 15346492262414) (lf 114375) (lf 114375)) (node (lf 65399525) (lf 15962004813838) (lf 65399525) (lf 65399525))) (node (node (lf 57750676) (lf 25007284282) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 8879679023906860) (lf 17062723103) (lf 17062723103)) (node (lf 48719) (lf 14523744937002) (lf 48719) (lf 48719)) (node (lf 17347436095) (lf 17614231336996) (lf 17347436095) (lf 17347436095))) (node (node (lf 7931189803) (lf 20430470168) (lf 7931189803) (lf 7931189803)) (node (lf 20746823) (lf 8879268049220662) (lf 20746823) (lf 20746823)) (node (lf 29150791) (lf 34393335356) (lf 29150791) (lf 29150791)) (node (lf 202021) (lf 8177090820087850) (lf 202021) (lf 202021)))) (node (node (node (lf 70153) (lf 200035) (lf 16248963387452) (lf 70153)) (node (lf 32128196267) (lf 11980286482462) (lf 32128196267) (lf 32128196267)) (node (lf 21273161) (lf 33855430732) (lf 21273161) (lf 21273161)) (node (lf 15195757161) (lf 16236078462984) (lf 15195757161) (lf 15195757161))) (node (node (lf 55913107) (lf 26212367384) (lf 55913107) (lf 55913107)) (node (lf 16929599868054) (lf 33855412254) (lf 16929599868054) (lf 16929599868054)) (node (lf 23368217) (lf 17622153887758) (lf 23368217) (lf 23368217)) (node (lf 17075645566134) (lf 6203739358644244) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 26147) (lf 26894721096) (lf 26147) (lf 26147)) (node (lf 25684700847) (lf 17065547194412) (lf 25684700847) (lf 25684700847)) (node (lf 54885) (lf 16385210637354) (lf 54885) (lf 54885)) (node (lf 17347437121) (lf 8315216432485414) (lf 17347437121) (lf 17347437121))) (node (node (lf 8245123388097674) (lf 7048852026711064) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877872708) (lf 24460714038) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674634408839240) (lf 15971293122640) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 211245) (lf 16378886647856) (lf 211245) (lf 211245))))) (node (node (node (node (lf 9739) (lf 203069) (lf 8388197859500080) (lf 9739)) (node (lf 45438629) (lf 7894101596861464) (lf 45438629) (lf 45438629)) (node (lf 8177645701662856) (lf 7895069038252096) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 8594763239398408) (lf 62248619) (lf 62248619))) (node (node (lf 44906123) (lf 216433) (lf 8319481066606660) (lf 44906123)) (node (lf 10703754299202604) (lf 15416541862942) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 109141) (lf 17347406002272) (lf 109141) (lf 109141)) (node (lf 6633810031209926736) (lf 9023985094289416) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 12527385519238) (lf 33337176094) (lf 12527385519238) (lf 12527385519238)) (node (lf 5660817893911712794) (lf 17350626701342) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 113355) (lf 29973575716) (lf 113355) (lf 113355)) (node (lf 32831035) (lf 17612083853332) (lf 32831035) (lf 32831035))) (node (node (lf 5299825684776764422) (lf 17345813477460) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33849917) (lf 7261198164197422) (lf 33849917) (lf 33849917)) (node (lf 8530729332999330) (lf 16797529073712) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34559082688) (lf 7330466860392490) (lf 34559082688) (lf 34559082688)))) (node (node (node (lf 6836920372497540) (lf 216397) (lf 31972685880) (lf 6836920372497540)) (node (lf 8468585999) (lf 8739488605966360) (lf 8468585999) (lf 8468585999)) (node (lf 11688645606021700) (lf 8741143242129472) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 6561189211801688108) (lf 8314937528044552) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 27694538378) (lf 211325) (lf 9023998784497774) (lf 27694538378)) (node (lf 63796915) (lf 14181197181982) (lf 63796915) (lf 63796915)) (node (lf 42567) (lf 29966235656) (lf 42567) (lf 42567)) (node (lf 16271074901) (lf 7330463102296078) (lf 16271074901) (lf 16271074901))) (node (node (lf 79387) (lf 15419380908078) (lf 79387) (lf 79387)) (node (lf 11126791401141292) (lf 8738254339730476) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 32817757) (lf 15348109172774) (lf 32817757) (lf 32817757)) (node (lf 6849983639568037948) (lf 8315628480913444) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 61165193) (lf 33337179256) (lf 61165193) (lf 61165193)) (node (lf 11428727301) (lf 8741140826210350) (lf 11428727301) (lf 11428727301)) (node (lf 64346853) (lf 28371355708) (lf 64346853) (lf 64346853)) (node (lf 198933) (lf 15965762910250) (lf 198933) (lf 198933)))) (node (node (node (lf 51726981) (lf 210267) (lf 16380765699132) (lf 51726981)) (node (lf 23802500751) (lf 8881050729097240) (lf 23802500751) (lf 23802500751)) (node (lf 8389164117101710) (lf 8881881805275208) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6597710796861000750) (lf 8315624722817032) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 13380115) (lf 13216056901656) (lf 13380115) (lf 13380115)) (node (lf 7664848407) (lf 26863505438) (lf 7664848407) (lf 7664848407)) (node (lf 102039) (lf 14523469160462) (lf 102039) (lf 102039)) (node (lf 64342741) (lf 8386956345506830) (lf 64342741) (lf 64342741))) (node (node (lf 17055257) (lf 14182435036224) (lf 17055257) (lf 17055257)) (node (lf 8471207455) (lf 15416273442860) (lf 8471207455) (lf 8471207455)) (node (lf 114383) (lf 29975148586) (lf 114383) (lf 114383)) (node (lf 6886012574026480702) (lf 8177090014781476) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 5372023466279846922) (lf 6133920906631192) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 60658375) (lf 13218596552758) (lf 60658375) (lf 60658375)) (node (lf 61198023) (lf 15350799829054) (lf 61198023) (lf 61198023)) (node (lf 197927) (lf 8600952555753514) (lf 197927) (lf 197927)))) (node (node (node (lf 27017941639) (lf 209251) (lf 16386939738172) (lf 27017941639)) (node (lf 32123997839) (lf 13766999693342) (lf 32123997839) (lf 32123997839)) (node (lf 15192072777) (lf 15420841050190) (lf 15192072777) (lf 15192072777)) (node (lf 17343766121) (lf 7331424369671176) (lf 17343766121) (lf 17343766121))) (node (node (lf 40184453) (lf 26220194846) (lf 40184453) (lf 40184453)) (node (lf 16257413657) (lf 27678252062) (lf 16257413657) (lf 16257413657)) (node (lf 65385173) (lf 28358768660) (lf 65385173) (lf 65385173)) (node (lf 17345866345) (lf 6204151675507732) (lf 17345866345) (lf 17345866345))) (node (node (lf 91811) (lf 27700010060) (lf 91811) (lf 91811)) (node (lf 25819968686) (lf 17340426680364) (lf 25819968686) (lf 25819968686)) (node (lf 58987) (lf 17622161227818) (lf 58987) (lf 58987)) (node (lf 17346916929) (lf 8315628749348902) (lf 17346916929) (lf 17346916929))) (node (node (lf 6588487205) (lf 7893276963134488) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877871624) (lf 7894518477127738) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65393383) (lf 16248993536104) (lf 65393383) (lf 65393383)) (node (lf 216367) (lf 14317294483504) (lf 216367) (lf 216367))))) (node (node (node (node (lf 71301) (lf 222127) (lf 8390122004863024) (lf 71301)) (node (lf 31856089765) (lf 12802256827416) (lf 31856089765) (lf 31856089765)) (node (lf 20223499) (lf 14182002497600) (lf 20223499) (lf 20223499)) (node (lf 65918635) (lf 7328538151626760) (lf 65918635) (lf 65918635))) (node (node (lf 45159556) (lf 199029) (lf 8319482677219408) (lf 45159556)) (node (lf 50684589) (lf 23386938398) (lf 50684589) (lf 50684589)) (node (lf 6128138514200037396) (lf 17350627227768) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32303731) (lf 11289068849166) (lf 32303731) (lf 32303731))) (node (node (lf 6564361) (lf 51182622) (lf 6564361) (lf 6564361)) (node (lf 25684694683) (lf 6556273498151980) (lf 25684694683) (lf 25684694683)) (node (lf 128735) (lf 15971281588260) (lf 128735) (lf 128735)) (node (lf 66451131) (lf 11704337454116) (lf 66451131) (lf 66451131))) (node (node (lf 48057991) (lf 17072537792608) (lf 48057991) (lf 48057991)) (node (lf 50691248) (lf 8738941802938414) (lf 50691248) (lf 50691248)) (node (lf 27576901) (lf 16246163167282) (lf 27576901) (lf 27576901)) (node (lf 203659) (lf 8597104265027626) (lf 203659) (lf 203659)))) (node (node (node (lf 18092549) (lf 215375) (lf 16243326221368) (lf 18092549)) (node (lf 6319525391) (lf 15413589088280) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485732934) (lf 17343110504512) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17349179197612) (lf 6696731277808648) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 12852745) (lf 217469) (lf 12852745) (lf 12852745)) (node (lf 64317093) (lf 17067426214942) (lf 64317093) (lf 64317093)) (node (lf 111315) (lf 14311929716744) (lf 111315) (lf 111315)) (node (lf 13097123769010260) (lf 9019312975142926) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 15480331) (lf 13770115551286) (lf 15480331) (lf 15480331)) (node (lf 8740697647) (lf 12804941181996) (lf 8740697647) (lf 8740697647)) (node (lf 59095765) (lf 15349988228134) (lf 59095765) (lf 59095765)) (node (lf 34560404205) (lf 16789594468388) (lf 34560404205) (lf 34560404205))) (node (node (lf 61170313) (lf 12527360031768) (lf 61170313) (lf 61170313)) (node (lf 30791799493) (lf 17340694585390) (lf 30791799493) (lf 30791799493)) (node (lf 64342693) (lf 31193878588) (lf 64342693) (lf 64342693)) (node (lf 205079) (lf 17615036643370) (lf 205079) (lf 205079)))) (node (node (node (lf 18632199) (lf 207763) (lf 15969252575292) (lf 18632199)) (node (lf 32124526247) (lf 8881875362824216) (lf 32124526247) (lf 32124526247)) (node (lf 21274189) (lf 15420836846668) (lf 21274189) (lf 21274189)) (node (lf 6597710727469374510) (lf 18269368328) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 76309) (lf 14182424550424) (lf 76309) (lf 76309)) (node (lf 5588619149531696150) (lf 17069305270302) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 25473621) (lf 29967808526) (lf 25473621) (lf 25473621)) (node (lf 31780407) (lf 8388193296097294) (lf 31780407) (lf 31780407))) (node (node (lf 25461279) (lf 25812590656) (lf 25461279) (lf 25461279)) (node (lf 17062194735) (lf 14591643920428) (lf 17062194735) (lf 17062194735)) (node (lf 34553051857) (lf 15350794586154) (lf 34553051857) (lf 34553051857)) (node (lf 17347443321) (lf 8319476771639332) (lf 17347443321) (lf 17347443321))) (node (node (lf 31587130027) (lf 7259820821862424) (lf 31587130027) (lf 31587130027)) (node (lf 102985) (lf 24457025590) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 16247776925758) (lf 64868007) (lf 64868007)) (node (lf 207143) (lf 9023439901874218) (lf 207143) (lf 207143)))) (node (node (node (lf 52761221) (lf 204137) (lf 17624163474492) (lf 52761221)) (node (lf 8385998717799566) (lf 15416273426462) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 30253883081) (lf 17344990083150) (lf 30253883081) (lf 30253883081)) (node (lf 17343766065) (lf 8176261622958088) (lf 17343766065) (lf 17343766065))) (node (node (lf 109205) (lf 25812566046) (lf 109205) (lf 109205)) (node (lf 21456599675416) (lf 15421642156062) (lf 21456599675416) (lf 21456599675416)) (node (lf 59093657) (lf 16246155302932) (lf 59093657) (lf 59093657)) (node (lf 16267915833) (lf 9018901463585812) (lf 16267915833) (lf 16267915833))) (node (node (lf 10280714512909316) (lf 30115938380) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740698681) (lf 7893829671742510) (lf 8740698681) (lf 8740698681)) (node (lf 124645) (lf 29976719408) (lf 124645) (lf 124645)) (node (lf 17345864289) (lf 13078997006374) (lf 17345864289) (lf 17345864289))) (node (node (lf 14641550885) (lf 11977623100440) (lf 14641550885) (lf 14641550885)) (node (lf 28104298121) (lf 13219137093690) (lf 28104298121) (lf 28104298121)) (node (lf 61197001) (lf 16386969361516) (lf 61197001) (lf 61197001)) (node (lf 203057) (lf 16791205083184) (lf 203057) (lf 203057))))) (node (node (node (node (lf 71303) (lf 206149) (lf 16241715607602) (lf 71303)) (node (lf 89647) (lf 7472301445513240) (lf 89647) (lf 89647)) (node (lf 14649955909) (lf 25802872896) (lf 14649955909) (lf 14649955909)) (node (lf 15195231821) (lf 11288263542792) (lf 15195231821) (lf 15195231821))) (node (node (lf 20733455) (lf 211321) (lf 9023582441102416) (lf 20733455)) (node (lf 10774259678340642) (lf 14180660309022) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8600134121530564) (lf 15344343197704) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64875251) (lf 11426507803662) (lf 64875251) (lf 64875251))) (node (node (lf 23360025) (lf 26217603116) (lf 23360025) (lf 23360025)) (node (lf 17205419664538) (lf 7893279647489068) (lf 17205419664538) (lf 17205419664538)) (node (lf 108187) (lf 16383598451748) (lf 108187) (lf 108187)) (node (lf 129661) (lf 8174478674646052) (lf 129661) (lf 129661))) (node (node (lf 31052357287) (lf 30107565152) (lf 31052357287) (lf 31052357287)) (node (lf 67207856) (lf 17340694566958) (lf 67207856) (lf 67207856)) (node (lf 28625445) (lf 58488888) (lf 28625445) (lf 28625445)) (node (lf 215971) (lf 13079533875242) (lf 215971) (lf 215971)))) (node (node (node (lf 70277) (lf 211285) (lf 16248963387448) (lf 70277)) (node (lf 14910510607) (lf 20434163736) (lf 14910510607) (lf 14910510607)) (node (lf 32132931275) (lf 14183076239432) (lf 32132931275) (lf 32132931275)) (node (lf 122479) (lf 8315212405953544) (lf 122479) (lf 122479))) (node (node (lf 21258767) (lf 211867) (lf 21258767) (lf 21258767)) (node (lf 64054436) (lf 25789759518) (lf 64054436) (lf 64054436)) (node (lf 111255) (lf 16247762769928) (lf 111255) (lf 111255)) (node (lf 64349909) (lf 16236883767310) (lf 64349909) (lf 64349909))) (node (node (lf 49100435) (lf 17343528368182) (lf 49100435) (lf 49100435)) (node (lf 8740695583) (lf 7472304129867820) (lf 8740695583) (lf 8740695583)) (node (lf 113365) (lf 16247770634278) (lf 113365) (lf 113365)) (node (lf 17626208790748) (lf 14315683870756) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 31182112904) (lf 20421032984) (lf 31182112904) (lf 31182112904)) (node (lf 15694935983236) (lf 17340695115822) (lf 15694935983236) (lf 15694935983236)) (node (lf 29151847) (lf 31733897276) (lf 29151847) (lf 29151847)) (node (lf 217375) (lf 8316591358901290) (lf 217375) (lf 217375)))) (node (node (node (lf 43851399) (lf 217441) (lf 15970863194172) (lf 43851399)) (node (lf 25681548967) (lf 20434182168) (lf 25681548967) (lf 25681548967)) (node (lf 25469519) (lf 17072526508108) (lf 25469519) (lf 25469519)) (node (lf 16455422287022) (lf 13074970474504) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 18977856170500) (lf 15419375140888) (lf 18977856170500) (lf 18977856170500)) (node (lf 33201942195) (lf 28476217374) (lf 33201942195) (lf 33201942195)) (node (lf 25473609) (lf 15972886433806) (lf 25473609) (lf 25473609)) (node (lf 65400551) (lf 8601223675566094) (lf 65400551) (lf 65400551))) (node (node (lf 49729) (lf 26222853184) (lf 49729) (lf 49729)) (node (lf 5733016363414871070) (lf 15416277647404) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 17622443342040) (lf 15972893773866) (lf 17622443342040) (lf 17622443342040)) (node (lf 17347441265) (lf 9023439096567844) (lf 17347441265) (lf 17347441265))) (node (node (lf 31590276779) (lf 8737564460603416) (lf 31590276779) (lf 31590276779)) (node (lf 10890807817) (lf 14592989767734) (lf 10890807817) (lf 10890807817)) (node (lf 16270021221) (lf 14527778299972) (lf 16270021221) (lf 16270021221)) (node (lf 203051) (lf 23638077488) (lf 203051) (lf 203051)))) (node (node (node (lf 11279883) (lf 209261) (lf 9021518440865854) (lf 11279883)) (node (lf 90673) (lf 23118501918) (lf 90673) (lf 90673)) (node (lf 30119664840) (lf 15421650026580) (lf 30119664840) (lf 30119664840)) (node (lf 15195230769) (lf 8317823746088968) (lf 15195230769) (lf 15195230769))) (node (node (lf 14430743) (lf 51157022) (lf 14430743) (lf 14430743)) (node (lf 8471737883) (lf 28487231518) (lf 8471737883) (lf 8471737883)) (node (lf 8741146621743256) (lf 14522669618212) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 34559355625) (lf 8315626333429780) (lf 34559355625) (lf 34559355625))) (node (node (lf 84613) (lf 33874049100) (lf 84613) (lf 84613)) (node (lf 8740696625) (lf 7049679613228078) (lf 8740696625) (lf 8740696625)) (node (lf 124647) (lf 14526162438192) (lf 124647) (lf 124647)) (node (lf 34560406241) (lf 16377544472614) (lf 34560406241) (lf 34560406241))) (node (node (lf 14645748269) (lf 12527375248408) (lf 14645748269) (lf 14645748269)) (node (lf 29178038921) (lf 14181209775162) (lf 29178038921) (lf 29178038921)) (node (lf 29153899) (lf 17624188387438) (lf 29153899) (lf 29153899)) (node (lf 205107) (lf 8316592164207664) (lf 205107) (lf 205107)))))) (node (node (node (node (node (lf 9733) (lf 210235) (lf 8317004481071152) (lf 9733)) (node (lf 10562741395806756) (lf 7049676660438040) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 8177095005538440) (lf 24997584954) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 7328125834763272) (lf 62773995) (lf 62773995))) (node (node (lf 87691) (lf 211313) (lf 9023992342046782) (lf 87691)) (node (lf 17064493) (lf 23373831198) (lf 17064493) (lf 17064493)) (node (lf 108227) (lf 30097858656) (lf 108227) (lf 108227)) (node (lf 17343762993) (lf 9023160460562440) (lf 17343762993) (lf 17343762993))) (node (node (lf 48050839) (lf 42786846) (lf 48050839) (lf 48050839)) (node (lf 16525325867) (lf 33317511198) (lf 16525325867) (lf 16525325867)) (node (lf 6237280849675981850) (lf 28362960932) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17625670340824) (lf 15962810120212) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 10351222040579618) (lf 17345008171086) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 17070649) (lf 8738529486074926) (lf 17070649) (lf 17070649)) (node (lf 120483) (lf 16247773255728) (lf 120483) (lf 120483)) (node (lf 34560143552) (lf 12117460672554) (lf 34560143552) (lf 34560143552)))) (node (node (node (lf 83595) (lf 218441) (lf 27938289720) (lf 83595)) (node (lf 8468586023) (lf 13214573690904) (lf 8468586023) (lf 8468586023)) (node (lf 11688643994620996) (lf 7895893671979072) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 15195216429) (lf 5992768952880136) (lf 15195216429) (lf 15195216429))) (node (node (lf 23391442054) (lf 219513) (lf 9023997979191400) (lf 23391442054)) (node (lf 48064147) (lf 17341768297502) (lf 48064147) (lf 48064147)) (node (lf 45639) (lf 15348101308424) (lf 45639) (lf 45639)) (node (lf 8813030826419378) (lf 8315213211259918) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14863981684872) (lf 26217610284) (lf 14863981684872) (lf 14863981684872)) (node (lf 16793237037) (lf 6767929488075820) (lf 16793237037) (lf 16793237037)) (node (lf 113245) (lf 14522670142502) (lf 113245) (lf 113245)) (node (lf 16807934525) (lf 6697147352768548) (lf 16807934525) (lf 16807934525))) (node (node (lf 61165221) (lf 51182704) (lf 61165221) (lf 61165221)) (node (lf 104131) (lf 14179599162414) (lf 104131) (lf 104131)) (node (lf 64344805) (lf 32002333752) (lf 64344805) (lf 64344805)) (node (lf 206089) (lf 13079533877290) (lf 206089) (lf 206089)))) (node (node (node (lf 100997) (lf 213335) (lf 14319173532732) (lf 100997)) (node (lf 5444222897855679502) (lf 7895888303269912) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7825252091006094) (lf 14183085153352) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195741743) (lf 6908249828777992) (lf 15195741743) (lf 15195741743))) (node (node (lf 18702447680520) (lf 21917350936) (lf 18702447680520) (lf 18702447680520)) (node (lf 8470687283) (lf 17068231524382) (lf 8470687283) (lf 8470687283)) (node (lf 126687) (lf 15346760698894) (lf 126687) (lf 126687)) (node (lf 65399509) (lf 16236883769358) (lf 65399509) (lf 65399509))) (node (node (lf 16530959) (lf 26221273146) (lf 16530959) (lf 16530959)) (node (lf 8471211567) (lf 13217258045484) (lf 8471211567) (lf 8471211567)) (node (lf 65119) (lf 28364533802) (lf 65119) (lf 65119)) (node (lf 17076903487) (lf 8316590553594916) (lf 17076903487) (lf 17076903487))) (node (node (lf 14376786475) (lf 17062862797848) (lf 14376786475) (lf 14376786475)) (node (lf 27041351) (lf 12806283359286) (lf 27041351) (lf 27041351)) (node (lf 29150759) (lf 34415116348) (lf 29150759) (lf 29150759)) (node (lf 204069) (lf 8317828309491754) (lf 204069) (lf 204069)))) (node (node (node (lf 19149321) (lf 202083) (lf 16386402865212) (lf 19149321)) (node (lf 32123999887) (lf 12530044393502) (lf 32123999887) (lf 32123999887)) (node (lf 15192072781) (lf 33087564) (lf 15192072781) (lf 15192072781)) (node (lf 17343766125) (lf 16373517940744) (lf 17343766125) (lf 17343766125))) (node (node (lf 40184453) (lf 26218093598) (lf 40184453) (lf 40184453)) (node (lf 16930540702870) (lf 33069086) (lf 16930540702870) (lf 16930540702870)) (node (lf 31765017) (lf 14522665423892) (lf 31765017) (lf 31765017)) (node (lf 127609) (lf 11289874155540) (lf 127609) (lf 127609))) (node (node (lf 84643) (lf 17069324955720) (lf 84643) (lf 84643)) (node (lf 13219823971502) (lf 23118536748) (lf 13219823971502) (lf 13219823971502)) (node (lf 58981) (lf 16795916888106) (lf 58981) (lf 58981)) (node (lf 17347428929) (lf 6274935152992294) (lf 17347428929) (lf 17347428929))) (node (node (lf 8245948021818506) (lf 11977609993240) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5911824443228325896) (lf 17341768857654) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12674635349150792) (lf 16247781644368) (lf 12674635349150792) (lf 12674635349150792)) (node (lf 212269) (lf 17615841947696) (lf 212269) (lf 212269))))) (node (node (node (node (lf 34323) (lf 205117) (lf 9021516561817648) (lf 34323)) (node (lf 31855040165) (lf 12802253157400) (lf 31855040165) (lf 31855040165)) (node (lf 104011) (lf 13769694548032) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 9016975707610120) (lf 65920747) (lf 65920747))) (node (node (lf 53302923) (lf 218023) (lf 8600956045414468) (lf 53302923)) (node (lf 46489261) (lf 23383268382) (lf 46489261) (lf 46489261)) (node (lf 15726848581) (lf 17350626701424) (lf 15726848581) (lf 15726848581)) (node (lf 6633810031209914416) (lf 10189557213198) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 78361) (lf 33865660446) (lf 78361) (lf 78361)) (node (lf 25684698795) (lf 33319088158) (lf 25684698795) (lf 25684698795)) (node (lf 128733) (lf 15349987703844) (lf 128733) (lf 128733)) (node (lf 33355323) (lf 9023436949084180) (lf 33355323) (lf 33355323))) (node (node (lf 48062119) (lf 28505341012) (lf 48062119) (lf 48062119)) (node (lf 17068593) (lf 7472304398303278) (lf 17068593) (lf 17068593)) (node (lf 117349) (lf 17622162800688) (lf 117349) (lf 117349)) (node (lf 17694793515200) (lf 8174891796815914) (lf 17694793515200) (lf 17694793515200)))) (node (node (node (lf 68101) (lf 218445) (lf 32779565112) (lf 68101)) (node (lf 14914708015) (lf 8880226095370264) (lf 14914708015) (lf 14914708015)) (node (lf 106063) (lf 8881880731533376) (lf 106063) (lf 106063)) (node (lf 34019333805) (lf 6204150064894984) (lf 34019333805) (lf 34019333805))) (node (node (lf 27694538374) (lf 212349) (lf 27694538374) (lf 27694538374)) (node (lf 32664022707) (lf 14593515615262) (lf 32664022707) (lf 32664022707)) (node (lf 60999) (lf 15349980363784) (lf 60999) (lf 60999)) (node (lf 16808995429) (lf 8315625528123406) (lf 16808995429) (lf 16808995429))) (node (node (lf 8140307) (lf 26218127406) (lf 8140307) (lf 8140307)) (node (lf 21732014455340) (lf 12530063273004) (lf 21732014455340) (lf 21732014455340)) (node (lf 24422989) (lf 29974097958) (lf 24422989) (lf 24422989)) (node (lf 34560407285) (lf 9019315927932964) (lf 34560407285) (lf 34560407285))) (node (node (lf 46484105) (lf 33874050172) (lf 46484105) (lf 46484105)) (node (lf 5840188786643076100) (lf 8881878315614254) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245573) (lf 29981968444) (lf 62245573) (lf 62245573)) (node (lf 199957) (lf 16240641865770) (lf 199957) (lf 199957)))) (node (node (node (lf 69127) (lf 212315) (lf 16793084132412) (lf 69127)) (node (lf 32124526251) (lf 14588963235864) (lf 32124526251) (lf 32124526251)) (node (lf 107089) (lf 15420039413832) (lf 107089) (lf 107089)) (node (lf 6597218146260130862) (lf 9019312169836552) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 39660179) (lf 13426107645976) (lf 39660179) (lf 39660179)) (node (lf 15986880039) (lf 14595394670622) (lf 15986880039) (lf 15986880039)) (node (lf 126615) (lf 15348102881294) (lf 126615) (lf 126615)) (node (lf 8883537143515348) (lf 8387368662370318) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 25443865) (lf 14594751899712) (lf 25443865) (lf 25443865)) (node (lf 17062196783) (lf 17340426131500) (lf 17062196783) (lf 17062196783)) (node (lf 115297) (lf 14525355555882) (lf 115297) (lf 115297)) (node (lf 6886012573489609790) (lf 8317827504185380) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 5372024290913567754) (lf 6767239608948760) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 52792967) (lf 13218600222774) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 14527776727102) (lf 61197991) (lf 61197991)) (node (lf 200999) (lf 9023165023965226) (lf 200999) (lf 200999)))) (node (node (node (lf 52761223) (lf 199017) (lf 16799258171452) (lf 52761223)) (node (lf 32128196239) (lf 23105394718) (lf 32128196239) (lf 32128196239)) (node (lf 25469513) (lf 8741145121177678) (lf 25469513) (lf 25469513)) (node (lf 15195755089) (lf 8316586795498504) (lf 15195755089) (lf 15195755089))) (node (node (lf 55915157) (lf 25007256606) (lf 55915157) (lf 55915157)) (node (lf 21449081646104) (lf 17070110579742) (lf 21449081646104) (lf 21449081646104)) (node (lf 56994457) (lf 15350788818964) (lf 56994457) (lf 56994457)) (node (lf 17345866297) (lf 11702189970452) (lf 17345866297) (lf 17345866297))) (node (node (lf 84517) (lf 28496930892) (lf 84517) (lf 84517)) (node (lf 25819966638) (lf 6556823522405422) (lf 25819966638) (lf 25819966638)) (node (lf 6381115388755739682) (lf 14523746509872) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17346912865) (lf 12254362756134) (lf 17346912865) (lf 17346912865))) (node (node (lf 8200149547) (lf 11977619430424) (lf 8200149547) (lf 8200149547)) (node (lf 28104298181) (lf 13219133423674) (lf 28104298181) (lf 28104298181)) (node (lf 61198025) (lf 16386432490600) (lf 61198025) (lf 61198025)) (node (lf 220463) (lf 15966568216624) (lf 220463) (lf 220463))))) (node (node (node (node (lf 75397) (lf 198981) (lf 8601228238968880) (lf 75397)) (node (lf 62218925) (lf 7050088977301528) (lf 62218925) (lf 62218925)) (node (lf 61710027) (lf 15418957797440) (lf 61710027) (lf 61710027)) (node (lf 61707947) (lf 8313700577454088) (lf 61707947) (lf 61707947))) (node (node (lf 73231) (lf 200053) (lf 8389851421921360) (lf 73231)) (node (lf 25816292524) (lf 12806265531422) (lf 25816292524) (lf 25816292524)) (node (lf 6128983214411523092) (lf 28364553770) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 30729779) (lf 7329638468569102) (lf 30729779) (lf 30729779))) (node (node (lf 14955029) (lf 26217584684) (lf 14955029) (lf 14955029)) (node (lf 33738815147) (lf 6767379732257836) (lf 33738815147) (lf 33738815147)) (node (lf 114331) (lf 15972892200996) (lf 114331) (lf 114331)) (node (lf 65922747) (lf 11704338502692) (lf 65922747) (lf 65922747))) (node (node (lf 60649127) (lf 17072546181216) (lf 60649127) (lf 60649127)) (node (lf 34410429616) (lf 13217526480942) (lf 34410429616) (lf 34410429616)) (node (lf 27576869) (lf 16247773780018) (lf 27576869) (lf 27576869)) (node (lf 205711) (lf 9019316733239338) (lf 205711) (lf 205711)))) (node (node (node (lf 9710085) (lf 216399) (lf 16793889441848) (lf 9710085)) (node (lf 14910510631) (lf 20430493720) (lf 14910510631) (lf 14910510631)) (node (lf 6020121941324106766) (lf 25802891328) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31871060140) (lf 6907837511914504) (lf 31871060140) (lf 31871060140))) (node (node (lf 21241353) (lf 219517) (lf 21241353) (lf 21241353)) (node (lf 64317077) (lf 17342305170462) (lf 64317077) (lf 64317077)) (node (lf 114393) (lf 15352396292104) (lf 114393) (lf 114393)) (node (lf 34022484723) (lf 7330600541250574) (lf 34022484723) (lf 34022484723))) (node (node (lf 79507) (lf 15417633194038) (lf 79507) (lf 79507)) (node (lf 8740697631) (lf 7050091661656108) (lf 8740697631) (lf 8740697631)) (node (lf 66437853) (lf 15350793537574) (lf 66437853) (lf 66437853)) (node (lf 34560400093) (lf 17614231334948) (lf 34560400093) (lf 34560400093))) (node (node (lf 23665920136) (lf 12802238987288) (lf 23665920136) (lf 23665920136)) (node (lf 28641168005) (lf 23386972206) (lf 28641168005) (lf 28641168005)) (node (lf 60132005) (lf 31703737916) (lf 60132005) (lf 60132005)) (node (lf 214297) (lf 6909216464862250) (lf 214297) (lf 214297)))) (node (node (node (lf 37556871) (lf 211297) (lf 16244131530812) (lf 37556871)) (node (lf 25682075279) (lf 15413596962840) (lf 25682075279) (lf 25682075279)) (node (lf 15187877449) (lf 27678252108) (lf 15187877449) (lf 15187877449)) (node (lf 32138698415) (lf 13487288905736) (lf 32138698415) (lf 32138698415))) (node (node (lf 18969802318852) (lf 14594741413912) (lf 18969802318852) (lf 18969802318852)) (node (lf 5588619561984085014) (lf 17344184225822) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 23374409) (lf 15349981936654) (lf 23374409) (lf 23374409)) (node (lf 33353331) (lf 9021511998414862) (lf 33353331) (lf 33353331))) (node (node (lf 33305) (lf 26222846016) (lf 33305) (lf 33305)) (node (lf 17062194719) (lf 8740315924047916) (lf 17062194719) (lf 17062194719)) (node (lf 34553049809) (lf 14527771484202) (lf 34553049809) (lf 34553049809)) (node (lf 17347443313) (lf 9023164218658852) (lf 17347443313) (lf 17347443313))) (node (node (lf 25144153739) (lf 7470927055968280) (lf 25144153739) (lf 25144153739)) (node (lf 14112034373) (lf 17341768308790) (lf 14112034373) (lf 14112034373)) (node (lf 8671741968485542) (lf 16385215880254) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 208167) (lf 9023989657692202) (lf 208167) (lf 208167)))) (node (node (node (lf 52769417) (lf 207209) (lf 17624968783932) (lf 52769417)) (node (lf 8386960926004366) (lf 23114831902) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 30119664840) (lf 15421646356564) (lf 30119664840) (lf 30119664840)) (node (lf 15195742769) (lf 8387367857063944) (lf 15195742769) (lf 15195742769))) (node (node (lf 55913093) (lf 25787400222) (lf 55913093) (lf 55913093)) (node (lf 95803) (lf 28483561502) (lf 95803) (lf 95803)) (node (lf 65385161) (lf 16247765915668) (lf 65385161) (lf 65385161)) (node (lf 6777925770117435480) (lf 12114507882516) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 20079518696452) (lf 42786892) (lf 20079518696452) (lf 20079518696452)) (node (lf 8740698673) (lf 8738254608165934) (lf 8740698673) (lf 8740698673)) (node (lf 117443) (lf 28366108720) (lf 117443) (lf 117443)) (node (lf 17345864257) (lf 14315952306214) (lf 17345864257) (lf 17345864257))) (node (node (lf 14645746219) (lf 6767926803721240) (lf 14645746219) (lf 14645746219)) (node (lf 29180138181) (lf 8739493169369146) (lf 29180138181) (lf 29180138181)) (node (lf 65393353) (lf 16799283079276) (lf 65393353) (lf 65393353)) (node (lf 197939) (lf 17615841949744) (lf 197939) (lf 197939))))) (node (node (node (node (lf 75399) (lf 209221) (lf 8316592432643122) (lf 75399)) (node (lf 6589011495) (lf 7894513913724952) (lf 6589011495) (lf 6589011495)) (node (lf 14651005509) (lf 7895481355115584) (lf 14651005509) (lf 14651005509)) (node (lf 15195231789) (lf 6907425195051016) (lf 15195231789) (lf 15195231789))) (node (node (lf 10615537167) (lf 213369) (lf 9023994757965904) (lf 10615537167)) (node (lf 10774259140674578) (lf 14592978742302) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 7755433910044820) (lf 15346490689544) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65923827) (lf 7329775907523598) (lf 65923827) (lf 65923827))) (node (node (lf 5047131659050690568) (lf 17065558470700) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17205419660442) (lf 11980303785004) (lf 17205419660442) (lf 17205419660442)) (node (lf 128715) (lf 16385209064484) (lf 128715) (lf 128715)) (node (lf 16809519677) (lf 8315216164049956) (lf 16809519677) (lf 16809519677))) (node (node (lf 31052353159) (lf 30115953760) (lf 31052353159) (lf 31052353159)) (node (lf 35395) (lf 7895478939196462) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 28369779768) (lf 30722629) (lf 30722629)) (node (lf 218023) (lf 15965762908202) (lf 218023) (lf 218023)))) (node (node (node (lf 39129733) (lf 212309) (lf 16386939738168) (lf 39129733)) (node (lf 8468057615) (lf 7895475986406424) (lf 8468057615) (lf 8468057615)) (node (lf 28105873039) (lf 15420031539272) (lf 28105873039) (lf 28105873039)) (node (lf 17075330667) (lf 8385581150655496) (lf 17075330667) (lf 17075330667))) (node (node (lf 25097) (lf 213375) (lf 25097) (lf 25097)) (node (lf 64054420) (lf 14182002491422) (lf 64054420) (lf 64054420)) (node (lf 108231) (lf 16385201724424) (lf 108231) (lf 108231)) (node (lf 34022484709) (lf 13075775780878) (lf 34022484709) (lf 34022484709))) (node (node (lf 49100427) (lf 13426116558906) (lf 49100427) (lf 49100427)) (node (lf 17062723127) (lf 7894516598079532) (lf 17062723127) (lf 17062723127)) (node (lf 129757) (lf 16385209588774) (lf 129757) (lf 129757)) (node (lf 17626208786652) (lf 15964957603876) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 31184735368) (lf 14176633764888) (lf 31184735368) (lf 31184735368)) (node (lf 8036632260609156) (lf 6768205708162102) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31248999) (lf 31999188028) (lf 31248999) (lf 31248999)) (node (lf 218399) (lf 7331841249937450) (lf 218399) (lf 218399)))) (node (node (node (lf 52240007) (lf 218465) (lf 16245742149692) (lf 52240007)) (node (lf 23533014671) (lf 8883524630278168) (lf 23533014671) (lf 23533014671)) (node (lf 29663823) (lf 17347405463628) (lf 29663823) (lf 29663823)) (node (lf 32139484334) (lf 13487288907784) (lf 32139484334) (lf 32139484334))) (node (node (lf 40184467) (lf 26212360216) (lf 40184467) (lf 40184467)) (node (lf 13081309170838) (lf 30089975838) (lf 13081309170838) (lf 13081309170838)) (node (lf 31769177) (lf 16247764342798) (lf 31769177) (lf 31769177)) (node (lf 65400503) (lf 9023436143777806) (lf 65400503) (lf 65400503))) (node (node (lf 18979) (lf 26894702664) (lf 18979) (lf 18979)) (node (lf 25954186935) (lf 8741140557774892) (lf 25954186935) (lf 25954186935)) (node (lf 17622443342032) (lf 16246161070122) (lf 17622443342032) (lf 17622443342032)) (node (lf 17347441249) (lf 6204154091426854) (lf 17347441249) (lf 17347441249))) (node (node (lf 31590274699) (lf 8878301950007320) (lf 31590274699) (lf 31590274699)) (node (lf 14116229701) (lf 15417619824694) (lf 14116229701) (lf 14116229701)) (node (lf 16270021193) (lf 16246167885892) (lf 16270021193) (lf 16270021193)) (node (lf 204075) (lf 13080339181616) (lf 204075) (lf 204075)))) (node (node (node (lf 11286027) (lf 197999) (lf 8319480261300286) (lf 11286027)) (node (lf 12869165) (lf 12530312829982) (lf 12869165) (lf 12869165)) (node (lf 58827464) (lf 17345794859092) (lf 58827464) (lf 58827464)) (node (lf 17343765073) (lf 8388192490790920) (lf 17343765073) (lf 17343765073))) (node (node (lf 14433815) (lf 27700010014) (lf 14433815) (lf 14433815)) (node (lf 16525326907) (lf 30094180382) (lf 16525326907) (lf 16525326907)) (node (lf 47691) (lf 15347303339044) (lf 47691) (lf 47691)) (node (lf 17625670871272) (lf 19879981076) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 117413) (lf 51182668) (lf 117413) (lf 117413)) (node (lf 17071673) (lf 7260785847333934) (lf 17071673) (lf 17071673)) (node (lf 118467) (lf 15350796159024) (lf 118467) (lf 118467)) (node (lf 34560406209) (lf 17614499772454) (lf 34560406209) (lf 34560406209))) (node (node (lf 14645746213) (lf 8738251655375896) (lf 14645746213) (lf 14645746213)) (node (lf 31325522569) (lf 15418156695610) (lf 31325522569) (lf 31325522569)) (node (lf 28628523) (lf 17624993693812) (lf 28628523) (lf 28628523)) (node (lf 214327) (lf 8386960908909616) (lf 214327) (lf 214327)))))) (node (node (node (node (node (lf 5639) (lf 212283) (lf 8177091625394224) (lf 5639)) (node (lf 46488235) (lf 12802243720216) (lf 46488235) (lf 46488235)) (node (lf 8177644761352328) (lf 8883529193680954) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 8172550771186696) (lf 65919723) (lf 65919723))) (node (node (lf 104075) (lf 213361) (lf 8317831799152708) (lf 104075)) (node (lf 29647405) (lf 14179586563102) (lf 29647405) (lf 29647405)) (node (lf 124627) (lf 8883534293954656) (lf 124627) (lf 124627)) (node (lf 15194169905) (lf 8601222870259720) (lf 15194169905) (lf 15194169905))) (node (node (lf 48049811) (lf 51175454) (lf 48049811) (lf 48049811)) (node (lf 7932237339) (lf 33855430686) (lf 7932237339) (lf 7932237339)) (node (lf 114397) (lf 29973573668) (lf 114397) (lf 114397)) (node (lf 128635) (lf 16237689075732) (lf 128635) (lf 128635))) (node (node (lf 10351220965000198) (lf 15421668114516) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 17331157561) (lf 12805209617454) (lf 17331157561) (lf 17331157561)) (node (lf 124611) (lf 16383601597488) (lf 124611) (lf 124611)) (node (lf 17694793515200) (lf 6697148158074922) (lf 17694793515200) (lf 17694793515200)))) (node (node (node (lf 99979) (lf 211277) (lf 31165806648) (lf 99979)) (node (lf 6589009423) (lf 13764316401688) (lf 6589009423) (lf 6589009423)) (node (lf 11688645606021706) (lf 14594331945024) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 16805829165) (lf 11425702497288) (lf 16805829165) (lf 16805829165))) (node (node (lf 27686409350) (lf 199555) (lf 9023586199198828) (lf 27686409350)) (node (lf 63794867) (lf 24460684318) (lf 63794867) (lf 63794867)) (node (lf 61017) (lf 29966233608) (lf 61017) (lf 61017)) (node (lf 125557) (lf 12113701527566) (lf 125557) (lf 125557))) (node (node (lf 29031214216) (lf 13217536180270) (lf 29031214216) (lf 29031214216)) (node (lf 16794286637) (lf 7893829403307052) (lf 16794286637) (lf 16794286637)) (node (lf 25475669) (lf 15347303863334) (lf 25475669) (lf 25475669)) (node (lf 6849983639570143324) (lf 7330466055086116) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 46485129) (lf 17350636927096) (lf 46485129) (lf 46485129)) (node (lf 100933) (lf 8740316192483374) (lf 100933) (lf 100933)) (node (lf 61196997) (lf 34418262072) (lf 61196997) (lf 61196997)) (node (lf 206095) (lf 13491852310570) (lf 206095) (lf 206095)))) (node (node (node (lf 43330181) (lf 214359) (lf 15968447265852) (lf 43330181)) (node (lf 23802500775) (lf 14588959565848) (lf 23802500775) (lf 23802500775)) (node (lf 8389164252632206) (lf 14595405686856) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074802255) (lf 7330462296989704) (lf 17074802255) (lf 17074802255))) (node (node (lf 75283) (lf 26212318232) (lf 75283) (lf 75283)) (node (lf 7664854567) (lf 17343110479902) (lf 7664854567) (lf 7664854567)) (node (lf 114327) (lf 14522663851022) (lf 114327) (lf 114327)) (node (lf 66448101) (lf 16374323247118) (lf 66448101) (lf 66448101))) (node (node (lf 5155429569463331854) (lf 13770118172736) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471211551) (lf 13767000756268) (lf 8471211551) (lf 8471211551)) (node (lf 48671) (lf 29975146538) (lf 48671) (lf 48671)) (node (lf 6886012574028586078) (lf 7331840444631076) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 5370334616419582986) (lf 17337741753368) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 20745735) (lf 7261199237939254) (lf 20745735) (lf 20745735)) (node (lf 62771943) (lf 34393341500) (lf 62771943) (lf 62771943)) (node (lf 207141) (lf 9021515756511274) (lf 207141) (lf 207141)))) (node (node (node (lf 9293625257364484) (lf 204131) (lf 16798721298492) (lf 9293625257364484)) (node (lf 25681546895) (lf 12804923349022) (lf 25681546895) (lf 25681546895)) (node (lf 25469517) (lf 17350626701388) (lf 25469517) (lf 25469517)) (node (lf 15195757137) (lf 16785836374024) (lf 15195757137) (lf 15195757137))) (node (node (lf 78485) (lf 24470383646) (lf 78485) (lf 78485)) (node (lf 16257413687) (lf 14596199980062) (lf 16257413687) (lf 16257413687)) (node (lf 59093717) (lf 15347299144724) (lf 59093717) (lf 59093717)) (node (lf 16271600185) (lf 8385170444404756) (lf 16271600185) (lf 16271600185))) (node (node (lf 85667) (lf 17344202864712) (lf 85667) (lf 85667)) (node (lf 13219823971502) (lf 8883527314632748) (lf 13219823971502) (lf 13219823971502)) (node (lf 54887) (lf 16797527500842) (lf 54887) (lf 54887)) (node (lf 17346916977) (lf 12116923801638) (lf 17346916977) (lf 17346916977))) (node (node (lf 8245948290253962) (lf 7259958260816920) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387393181747208) (lf 7261199774810170) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 12674635349149768) (lf 16385220598864) (lf 12674635349149768) (lf 12674635349149768)) (node (lf 219437) (lf 13080339183664) (lf 219437) (lf 219437))))) (node (node (node (node (lf 4650039322884967428) (lf 205119) (lf 8319478382252080) (lf 4650039322884967428)) (node (lf 62216875) (lf 8738526533284888) (lf 62216875) (lf 62216875)) (node (lf 20748875) (lf 8739493974675520) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 5991532002289672) (lf 62772939) (lf 62772939))) (node (node (lf 88715) (lf 219505) (lf 8601230923323460) (lf 88715)) (node (lf 25950510765) (lf 17065815596062) (lf 25950510765) (lf 25950510765)) (node (lf 15725791765) (lf 33319088240) (lf 15725791765) (lf 15725791765)) (node (lf 6633810031208865840) (lf 8384070127462414) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 7656975893) (lf 33874049054) (lf 7656975893) (lf 7656975893)) (node (lf 25684698779) (lf 33855961118) (lf 25684698779) (lf 25684698779)) (node (lf 113307) (lf 14527769911332) (lf 113307) (lf 113307)) (node (lf 66451187) (lf 11429460593700) (lf 66451187) (lf 66451187))) (node (node (lf 45960839) (lf 30107557984) (lf 45960839) (lf 45960839)) (node (lf 33849913) (lf 7894516866514990) (lf 33849913) (lf 33849913)) (node (lf 28627557) (lf 28366633010) (lf 28627557) (lf 28627557)) (node (lf 199555) (lf 8315629286219818) (lf 199555) (lf 199555)))) (node (node (node (lf 5509637) (lf 210255) (lf 34393323576) (lf 5509637)) (node (lf 14911036943) (lf 13764329508888) (lf 14911036943) (lf 14911036943)) (node (lf 14919441935) (lf 15418965672000) (lf 14919441935) (lf 14919441935)) (node (lf 34019330733) (lf 11700579357704) (lf 34019330733) (lf 34019330733))) (node (node (lf 14179603649670) (lf 213919) (lf 14179603649670) (lf 14179603649670)) (node (lf 8527424342803602) (lf 15418152481822) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 36375) (lf 14311926571016) (lf 36375) (lf 36375)) (node (lf 16808995413) (lf 8385994272825358) (lf 16808995413) (lf 16808995413))) (node (node (lf 15482395) (lf 26218134574) (lf 15482395) (lf 15482395)) (node (lf 97855) (lf 6768204365984812) (lf 97855) (lf 97855)) (node (lf 32815701) (lf 28363487270) (lf 32815701) (lf 32815701)) (node (lf 34560407277) (lf 22027464740) (lf 34560407277) (lf 34560407277))) (node (node (lf 61170341) (lf 11840162642968) (lf 61170341) (lf 61170341)) (node (lf 5840189336398889988) (lf 15416549752878) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245541) (lf 28374507580) (lf 62245541) (lf 62245541)) (node (lf 202005) (lf 16378081343530) (lf 202005) (lf 202005)))) (node (node (node (lf 10228231) (lf 215387) (lf 17617720998972) (lf 10228231)) (node (lf 25682075303) (lf 15413593292824) (lf 25682075303) (lf 25682075303)) (node (lf 10892384841) (lf 17069305290824) (lf 10892384841) (lf 10892384841)) (node (lf 6597710796860988462) (lf 12250336224264) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 47000211) (lf 13770107686936) (lf 47000211) (lf 47000211)) (node (lf 8470160935) (lf 15420031537182) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 29967806478) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 126583) (lf 8177087061991438) (lf 126583) (lf 126583))) (node (node (lf 33311) (lf 15418975371328) (lf 33311) (lf 33311)) (node (lf 17062196767) (lf 8739903607184428) (lf 17062196767) (lf 17062196767)) (node (lf 33866321) (lf 15349989276714) (lf 33866321) (lf 33866321)) (node (lf 6885977045520137278) (lf 8599302482993188) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5372024291182003210) (lf 7048714587756568) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 60661447) (lf 13768356040758) (lf 60661447) (lf 60661447)) (node (lf 62770887) (lf 15352410447934) (lf 62770887) (lf 62770887)) (node (lf 202023) (lf 8390121199556650) (lf 202023) (lf 202023)))) (node (node (node (lf 40178309) (lf 201065) (lf 17623895038012) (lf 40178309)) (node (lf 6697148857535630) (lf 14179318126622) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 29663817) (lf 17344989552718) (lf 29663817) (lf 29663817)) (node (lf 15195755057) (lf 8386955540200456) (lf 15195755057) (lf 15195755057))) (node (node (lf 76421) (lf 26221245470) (lf 76421) (lf 76421)) (node (lf 21456599675446) (lf 17344989535262) (lf 21456599675446) (lf 21456599675446)) (node (lf 59093705) (lf 15352399437844) (lf 59093705) (lf 59093705)) (node (lf 16271069753) (lf 11702191019028) (lf 16271069753) (lf 16271069753))) (node (node (lf 20072002503684) (lf 28505319500) (lf 20072002503684) (lf 20072002503684)) (node (lf 25684438190) (lf 6767929756511278) (lf 25684438190) (lf 25684438190)) (node (lf 118501) (lf 15348380230704) (lf 118501) (lf 118501)) (node (lf 17346912833) (lf 22295900198) (lf 17346912833) (lf 17346912833))) (node (node (lf 14642600491) (lf 8737701899557912) (lf 14642600491) (lf 14642600491)) (node (lf 27030030985) (lf 8738943413551162) (lf 27030030985) (lf 27030030985)) (node (lf 33481411273) (lf 16798749354088) (lf 33481411273) (lf 33481411273)) (node (lf 198961) (lf 16241447172144) (lf 198961) (lf 198961))))) (node (node (node (node (lf 83589) (lf 200005) (lf 9023440707180592) (lf 83589)) (node (lf 62216869) (lf 13214560583704) (lf 62216869) (lf 62216869)) (node (lf 54367883) (lf 25799202880) (lf 54367883) (lf 54367883)) (node (lf 8812479994762410) (lf 5992631513925640) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 12336655) (lf 205173) (lf 8390126299830352) (lf 12336655)) (node (lf 91699) (lf 13218583964702) (lf 91699) (lf 91699)) (node (lf 32940337861) (lf 29976733232) (lf 32940337861) (lf 32940337861)) (node (lf 31254067) (lf 8314800894396430) (lf 31254067) (lf 31254067))) (node (node (lf 7656974857) (lf 15416291016748) (lf 7656974857) (lf 7656974857)) (node (lf 13081846043802) (lf 11980294347820) (lf 13081846043802) (lf 13081846043802)) (node (lf 108235) (lf 16246159497252) (lf 108235) (lf 108235)) (node (lf 65918651) (lf 6696735035905060) (lf 65918651) (lf 65918651))) (node (node (lf 60640903) (lf 17347415701600) (lf 60640903) (lf 60640903)) (node (lf 67207870) (lf 8880229048160302) (lf 67207870) (lf 67207870)) (node (lf 30726757) (lf 16385212734514) (lf 30726757) (lf 30726757)) (node (lf 206083) (lf 8315766725174314) (lf 206083) (lf 206083)))) (node (node (node (lf 18098693) (lf 218447) (lf 17618526308408) (lf 18098693)) (node (lf 8468059663) (lf 17062862821400) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732878) (lf 17068233125952) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33885115564) (lf 7330049980126216) (lf 33885115564) (lf 33885115564))) (node (node (lf 25103) (lf 221565) (lf 25103) (lf 25103)) (node (lf 64309909) (lf 24997557278) (lf 64309909) (lf 64309909)) (node (lf 111303) (lf 15972884860936) (lf 111303) (lf 111303)) (node (lf 65399539) (lf 19074674702) (lf 65399539) (lf 65399539))) (node (node (lf 79499) (lf 15419383005238) (lf 79499) (lf 79499)) (node (lf 17062723131) (lf 13217244938284) (lf 17062723131) (lf 17062723131)) (node (lf 115421) (lf 15352404156454) (lf 115421) (lf 115421)) (node (lf 34021432029) (lf 13078728570916) (lf 34021432029) (lf 34021432029))) (node (node (lf 31184735396) (lf 13214557420568) (lf 31184735396) (lf 31184735396)) (node (lf 15696547384002) (lf 8883527583068206) (lf 15696547384002) (lf 15696547384002)) (node (lf 8601235784829092) (lf 31730751548) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 218393) (lf 7331428933073962) (lf 218393) (lf 218393)))) (node (node (node (lf 43848327) (lf 213345) (lf 16381571008572) (lf 43848327)) (node (lf 32128197295) (lf 17062862839832) (lf 32128197295) (lf 32128197295)) (node (lf 21274185) (lf 15421642156108) (lf 21274185) (lf 21274185)) (node (lf 32139496654) (lf 14311925772296) (lf 32139496654) (lf 32139496654))) (node (node (lf 9716662359303172) (lf 15413589067288) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25683650215) (lf 26876612638) (lf 25683650215) (lf 25683650215)) (node (lf 31765077) (lf 15350787246094) (lf 31765077) (lf 31765077)) (node (lf 33353271) (lf 8389842563551246) (lf 33353271) (lf 33353271))) (node (node (lf 49689) (lf 17068653080640) (lf 49689) (lf 49689)) (node (lf 17062190623) (lf 8881053413451820) (lf 17062190623) (lf 17062190623)) (node (lf 9022690991124688) (lf 15352405205034) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17347443297) (lf 8390120394250276) (lf 17347443297) (lf 17347443297))) (node (node (lf 31590275755) (lf 7893139524179992) (lf 31590275755) (lf 31590275755)) (node (lf 14114132551) (lf 24460695606) (lf 14114132551) (lf 14114132551)) (node (lf 119401) (lf 16797532743742) (lf 119401) (lf 119401)) (node (lf 197931) (lf 12255704933424) (lf 197931) (lf 197931)))) (node (node (node (lf 13764332424324) (lf 209257) (lf 8317006360119358) (lf 13764332424324)) (node (lf 8386960926002318) (lf 17065547159582) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 54893768) (lf 8741145926484052) (lf 54893768) (lf 54893768)) (node (lf 17343765097) (lf 9020686559381512) (lf 17343765097) (lf 17343765097))) (node (node (lf 77335) (lf 26222821406) (lf 77335) (lf 77335)) (node (lf 8471737907) (lf 17070915889182) (lf 8471737907) (lf 8471737907)) (node (lf 56988313) (lf 14522132745252) (lf 56988313) (lf 56988313)) (node (lf 6777925770117427256) (lf 6697145205284884) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 10280714512909316) (lf 51175500) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17071677) (lf 12530331708462) (lf 17071677) (lf 17071677)) (node (lf 117411) (lf 29976721456) (lf 117411) (lf 117411)) (node (lf 17345856065) (lf 15965226039334) (lf 17345856065) (lf 17345856065))) (node (node (lf 8200149541) (lf 7049401782529048) (lf 8200149541) (lf 8200149541)) (node (lf 31327621829) (lf 15418152491066) (lf 31327621829) (lf 31327621829)) (node (lf 17073763371208) (lf 16799286225004) (lf 17073763371208) (lf 17073763371208)) (node (lf 199987) (lf 6909217270168624) (lf 199987) (lf 199987))))) (node (node (node (node (lf 83591) (lf 213321) (lf 8601228507404338) (lf 83591)) (node (lf 8468586027) (lf 13214570020888) (lf 8468586027) (lf 8468586027)) (node (lf 14654151237) (lf 14182011411520) (lf 14654151237) (lf 14654151237)) (node (lf 15195228749) (lf 7329637663262728) (lf 15195228749) (lf 15195228749))) (node (node (lf 4866635143709463558) (lf 214393) (lf 8390129521055848) (lf 4866635143709463558)) (node (lf 10774259677545490) (lf 15417615608862) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8600134121530516) (lf 15346759126024) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349875) (lf 6204150870201358) (lf 64349875) (lf 64349875))) (node (node (lf 20574709896) (lf 17068647837740) (lf 20574709896) (lf 20574709896)) (node (lf 17205014647962) (lf 8737704583912492) (lf 17205014647962) (lf 17205014647962)) (node (lf 104091) (lf 16795915315236) (lf 104091) (lf 104091)) (node (lf 17346914877) (lf 8596691142857764) (lf 17346914877) (lf 17346914877))) (node (node (lf 8104935922943110) (lf 33337176176) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 36419) (lf 14179595492398) (lf 36419) (lf 36419)) (node (lf 30722597) (lf 29980392504) (lf 30722597) (lf 30722597)) (node (lf 220075) (lf 16240641863722) (lf 220075) (lf 220075)))) (node (node (node (lf 51712645) (lf 217429) (lf 16799258171448) (lf 51712645)) (node (lf 14914706983) (lf 14176642702360) (lf 14914706983) (lf 14914706983)) (node (lf 28105870991) (lf 26872944712) (lf 28105870991) (lf 28105870991)) (node (lf 17075330663) (lf 8596687384761352) (lf 17075330663) (lf 17075330663))) (node (node (lf 41481) (lf 215423) (lf 41481) (lf 41481)) (node (lf 32795871380) (lf 14594320924702) (lf 32795871380) (lf 32795871380)) (node (lf 126675) (lf 16797518587912) (lf 126675) (lf 126675)) (node (lf 34022484693) (lf 13488094214158) (lf 34022484693) (lf 34022484693))) (node (node (lf 79509) (lf 26221254714) (lf 79509) (lf 79509)) (node (lf 8740691487) (lf 13217254375468) (lf 8740691487) (lf 8740691487)) (node (lf 114271) (lf 14523476500522) (lf 114271) (lf 114271)) (node (lf 17419646130396) (lf 16239836559396) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 31184734344) (lf 14588952198168) (lf 31184734344) (lf 31184734344)) (node (lf 15696546595972) (lf 7894105623393334) (lf 15696546595972) (lf 15696546595972)) (node (lf 27577927) (lf 32002333756) (lf 27577927) (lf 27577927)) (node (lf 198949) (lf 8317003675764778) (lf 198949) (lf 198949)))) (node (node (node (lf 43855495) (lf 220075) (lf 16383181627452) (lf 43855495)) (node (lf 32123999911) (lf 17062864416792) (lf 32123999911) (lf 32123999911)) (node (lf 13040392777) (lf 30097850444) (lf 13040392777) (lf 13040392777)) (node (lf 32138435758) (lf 14311925774344) (lf 32138435758) (lf 32138435758))) (node (node (lf 40184467) (lf 17068642594840) (lf 40184467) (lf 40184467)) (node (lf 16930540709030) (lf 29399070) (lf 16930540709030) (lf 16930540709030)) (node (lf 25473561) (lf 16385203297294) (lf 25473561) (lf 25473561)) (node (lf 64874167) (lf 8601361114520590) (lf 64874167) (lf 64874167))) (node (node (lf 20003) (lf 14595423774792) (lf 20003) (lf 20003)) (node (lf 25954186927) (lf 8881878047178796) (lf 25954186927) (lf 25954186927)) (node (lf 17622443339984) (lf 16247771682858) (lf 17622443339984) (lf 17622443339984)) (node (lf 17347441217) (lf 6274522836128806) (lf 17347441217) (lf 17347441217))) (node (node (lf 6556273527833738) (lf 11840184145944) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14112033289) (lf 15417623494710) (lf 14112033289) (lf 14112033289)) (node (lf 12674635349150820) (lf 16247778498628) (lf 12674635349150820) (lf 12674635349150820)) (node (lf 207147) (lf 14317294481456) (lf 207147) (lf 207147)))) (node (node (node (lf 19682827) (lf 203119) (lf 8389849006002238) (lf 19682827)) (node (lf 17064495) (lf 12805191785502) (lf 17064495) (lf 17064495)) (node (lf 108115) (lf 8883532683341908) (lf 108115) (lf 108115)) (node (lf 17343765041) (lf 8599298724896776) (lf 17343765041) (lf 17343765041))) (node (node (lf 5009904806540354566) (lf 28505319454) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 8202774059) (lf 17072526508062) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 14523474927652) (lf 63069) (lf 63069)) (node (lf 17625670871256) (lf 16237689073684) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 60119717) (lf 15420862808142) (lf 60119717) (lf 60119717)) (node (lf 17331158585) (lf 7471892081439790) (lf 17331158585) (lf 17331158585)) (node (lf 118435) (lf 14527773057072) (lf 118435) (lf 118435)) (node (lf 34560393921) (lf 8601226896791590) (lf 34560393921) (lf 34560393921))) (node (node (lf 10562739784406052) (lf 8878989144779800) (lf 10562739784406052) (lf 10562739784406052)) (node (lf 31327621769) (lf 8741142436823098) (lf 31327621769) (lf 31327621769)) (node (lf 29152811) (lf 5991119685426184) (lf 29152811) (lf 29152811)) (node (lf 198969) (lf 8598067143015472) (lf 198969) (lf 198969)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e750d72b68f3243556af2fe8391419cc6240ccc0e3048a4540acf0a7404f433028cb13cddc6e723a18e10f85ae7354f2b2c580560ce8b160158dc208485c93c7cf9a359d1523ec459b0d0859920fc48e0f0459b1669cbd205c19614c45e31188f1e71b459b2059cd61669cfe20f85ee178483f20f8d6671b4f233ca8ff53c7c43611f847a61d4d67714842272b881673585921669cfe0afa20670982ca042835e1599cf27288b8206585323fb8f223e6830a10d847e0f18c2273e483f72b88167359c52164859a73f82be8819c2611885f20d7856673c9ca22e081960c2a21214c48171669cfe20f9cbe73d881671b83ea2fe9c520afa2067099cae1599ca2065858e17f85323fc8f263eda1f20e648171669cfe714a2061089cae0b28492021835e1599cf2728858e0429c2672881962e082be658996a0f183be2c18c2a30885ea1899cfa14c8fee3c88f9a0c28816120809a70280560688996221815d20fc83e72f4d2785a81a920fc59a73f8b6671482be8819c261089cae0b2996265a883e71b835e1599cf27288b82065858e17f85323fb8f223e6815a3499c0a1b887a9349c59a73f84221599ca217f9c520af9cae163a206709819614c8fee3c88f9a0d79cf22e08d263789d021c887aa6224d271669cfe71482be8819c2672b8566728819616385fe14c85de3fa914e3ff483f305849231983c20f18e6e398862645145e31599ca1166dc52178859a0d79cf1166c42272b85927359cbe0af8b821668e363918e3e73d9d022d787223198bf23028c1673e9c6e11a87aa70280f60568f9a3c88fb20e7864a0e547ab12a8529166dcae2e08dde2c8a206709902a2f187a68878d664498f1e3e59cae3778b228819c262e0902a2f187a68878d6644b8f2a40c8bbe166859616487ba1ea9ce11eec7420258b6a1dd47ab8819c261e9a21e1089cae3778b227358d4e659995e658873a1d3806e1ee87aa1d88962421908e3d08f3642a906645fa2165d38d2673d883e3128cee2a896ae7408ef65a84d2743e90c22e08b220af99662d78c6a2fc8c0a3058ada73e9c6e73a8d26335815a3a48ca620788695d3c4222e096aa0be8c4a73d8c6a3028c1671b9cea056974e12a9c09887c9162479ce2886c7420258b6a1de502b72b8dde2c8a20670990de3c8912a35989162479ce23d6c7420258b6a1df45e3714a2067099cae0d79cf22c88dde2e08f5a245891e73887420258b6a1de87a62f190e63ca90061784f5b714835e73c8b8272b8dde2c8a206709902a73887420258b6a3d68bc61e987753d6c2be43690de3c78f223e58f5a205800200481b140ae206709806e1d3873a0d79cf22e0842272b8dde2c882be40a8f1e3e5830a17890023c8902e44a875e8868d65178c5e272b621b1088e368869cf63919cbd886cb5e3198c0a3059ce940ac73a2c8902a43691261d88bbe3598c4238d8c6e73d621729d8945882d14e3eb45e385a85e1881c42272ba20a73d8b5e0d0835e158856e7149cf272f9ca273f82be2e0858e2c88d2a8818e363198c0a3059cfa71b846a17f830a14da2133e6a20f4548fed882c56215b9cbe7289cfe3918b2e881cd2a0b19cae0d0835e7149cf21638dde35891263c78f963fa88160048539880c97617261ff274a1fb29d893d87dc4920ef61f310880f281cc08604960633e58f1e3ff85dd812d1323e15c7b30a811a0f2588b0569c09432cf264328ad961ddc0a73e811230883c531cca662738ab131bcc6e2b88c71056c2c202884660c34157055803605646ff71e86fe61f88a662246ff23488ba61d46f31bfa06281286f281c46ff1bfa0c21b9a0f51bfc6fe1c3a08987bdcbe740870e72b5c7b23788c622b98a9701c09e2e0830d627cd061f0989d452c96a259826e451c11a291504734f8b4a3664f6f3db9046704846e71e504712184726ff4f6f7199c0611d9cdd3cfcba23028cc13ced1464528f3a3cf90463db87d2257823987ad146879d11a411618f7149c8e10e9c6d73ae18e11a9cfa1ec9ce9863dc6e1ec9c696beca968634cb712f8c2232d5af76be9af626761e3186855e2c083cd877c6da68661db8718cad350c99e2918d4237161d718f8e2b38b8e2a2c548172e08311202c81625b8809874c74224c8b621df61cf1d08b6a079877d872c43604ba1b9871cc1e3068a45870c82a2918c1a22561bf27b824986ed36204d937986dc26a09b805586cc9ee09361af42b8bcf45790792f2cbce2b08bc986ad15e42b61a72078845868c82e225619f0b282ce0dd506f3cf906d866c3a214684e9865ce26864c3a218e618f1e48891862c7922a488e622261873898e7d32fcc220f34cbb32f8af232e463327c824d094c3be0f182723098c2a291423f094897608f462f18c8a4218b61832dd8bfe326617f2d28bed85ecc5a3178b1585dc9ca1748ded85cccda333a0c585be16e0ad829e57f616f56282a2615616b709822a72b616773e9cf63349c8d858c1060438a45857c2c211c85f20e4615b0ae82e5) (ReplayFast.packedGroup 6 0xb5859a70f82ba3a09c6e58a9c52178a1ee896562b3a09c6e20f85ea1669c3e0ae835273c8b2a58a8436129a28273e562b1669c3e73c8b2a3a09c6e20f861e15185ea73582d61669c3e0ae962a0cf8ba273e8bfe11ca27d58adcd602d9c0a11b962a58886765314e8320f9cd61879cae72f86e60b78f7e151914e5928f968b4962a1a9968920fdcd61879cae0b59cbe1b986ce0b78f7e4538f9620f965e17c9c6e8b4962a1a594d120fc2d61b382de3e191324059cae1b9859a87c8376187883e73da2a63a09c6d20fc2d61b382de3e19132405883e71b85f28bb483f148859a87c837673c861e0b5883e0ef8c2289d811273e85867028cc612196518a9cc1620f61f30d49c5287c9cbd8a5c4b214a61f30b5861e1789cae164859a70f82ba1b382de3df914e3e5a2c60c29c6e2e2a1f273e8c220f061ef4538f7e0b759632e89c0a349c0b60cf46cf166a29670f461f187840e71b461f1b383d27149cbe0b78f7e45386ca73e861e740a1ee3e1913240583d210a9cf639086591b2cbfe709461f14983d272f9cae1669c3e1b39c520b78f8245490028bea2fe70284aa1b2821a658996a8a9870a17685e61618dca1878f163c28a6a87146cf1669c3e0f482ba0b78f7e4538fae1b38ba2349a28f73e9c0a890cbfe11d80f60e546cf1b2821a72f83d21669c3e0b78f8245490028908f7e4538fae14685260b582ba0cf80b670280f68a39cd68bc847673e86ce17a839a2fc8cb18bcc0f61669c3e0aea2f20e3628f03d865e11ba301890dcae16185ae17686e6735502b349833d1b2c2d68a39c521b280b6128840e71b83d272b9cbe0b78f8644c9016349833e16b9cd61b98e81349c0b60b78f8a4408f623df914e3eb8af62be832a2e89cfa2ffa2420b5859a70f82ba15785ea0e680f200580560208d251b2e28e714902a1039c6e70286ca10d84768c2dcfa8c1cba232c46cb1039c6e03da28e71483d21669c3e0ae9cbe8c0849e16b82de3df914e3eb838e17a85261b242df1669c3e0ae82dd8c0c3d21669c3e0ae9cd617c838e3ed91323e182e22cd842a73d628f1039c6e0f49cae1669c3e8bea28e702a2ff02884660aea2fe0c38ac22b382e28ada2f58bfc2ba3e58f9a45391523df8fb20b88ac68bd62fb1669c3e0f482ba735859272fa2c64538f7e0b7c2e289a82de2cd9cfe1df9cf58a9c4aa8be628f12a85260c0902a166a2a68a362fb88983758a9dcae1039c6e0f48bfe11a9c264538f7e8a993c21c29cbd8a9c59a70f82ba85a82e215aa2a5406d102406628f8a38375187c61e1b2628f8899cf940ac3d210a9cf672f902a161a28d8bdc0f611983958a3c59a70f82ba2cd9cae0b88f8644c90163e09152400870a176a16a15a9cfe391865940ac3d21039c6e40a9c5272b859a70f82ba10a9cf62cd9cbe0b88f7e4538f963eba28e7358f8644c9016149851a8bba2f317a86cd8bbdcae1c28651709c46a7096243063819e3495c272e2a241349c59a70f9c2601a8d258a3c5928a3502b1669c3e10a9cf62cd840e71b83d20ae82e272f8bf20f4859a70f82ba3df914e3eb902a0e685ea8ba502b3e191324058f82454900272b9cbe10a9cf62bc83d20b580f670280b6128833e149858616b9cd61b985f219585de38d8e4237290298bacbf21669c3e0ae839a0e585f210d9cd616ba2758b9c2ba0b762e3299893d8b7cdba8b6c9ea2fa8e018b5c2ba11f83098b4c48e1249c5287c9cd58abc1128ab62cf29e8e758b2d14e3df82e98b1cf963eba28d8b0c59a70f83e20aea15e0e39cfa03d84b270262bf2b383158aec3fa72f62b78828f7d8acc42a31b503742990358abc4960f162ab38d8c622b78cb18a9cb3e73f62a35d38f7d8a7c59a70f82ba10d84ae88d83918a6ca7a0a162970f883fa71b9cf60428c168a2629302883158a3c46217c83920e38ace00383158a2c40e0f26267331a2658a1c73a247875d8a0cbfe89fe27a0e4624f11080f6893627b3ed91323e182e189dc2d62bc8b020cf803a157615f2ffa15d89ccf8261d851589bc036011833e2bd855d1dfcb561669c3e016807201a9ce2709874224c877d89ac2ba2cf82e1899cbf631462631669c3e897c3ee72f625b3eb8f960e4838e2b3800e0c362573e19132894d016194624f0ae83d60e3624b274899d874c2ba2ca82ed382c0928744dfb37e897238250e344c90e109ec27a09d8055891c2f231a459b0bc859a81c62430b08f963eb830e003839588fdcfa1369c0988ecfb63c9815988dcbfe73e62332c08cb1166c102702859a05b9c8d594d63a0c6965188bc5ea194622b09d8635889cb8e32c62230af858e14d4f5f3d7a21f44c9015885ca7a39f62070af84360c2830e16780a273584c270261f310d82be164830a0c18b8a0289cfa1329c0973accde2ef596705b9c091d8c73a2ce891e1d84feb4538fe93a0c5f21944e7339c8a1a3a0595f02e899d622c7421df512f440912d61dd1523f850f773e9c0a0448cbd3cccf3243d574f4538f953c9cf26)) (q (ReplayFast.packedGroup 6 0x282e9116c39a72882ee73f8d2a1669c3e1159cd610d82ba1789c6e1169c5212886ce70280f60e78fb644c8ff214d858a72b445b1789c6e0e69ca20bb9cfe34a859a70f845673584360ae859e14d8ff64408fa23ee877e70284b273e8bfe2e284591dfc0f6028a2be0e745e30e69ca20bb9cfe34a859a70f845673584360ae8496123849a7029c5273e859e0288b8a14da2120c542ef1669c3e1df82ee2c68b3673d85e21048d273058c69178c77e0bb8456735839a728859a70f9c6e1818f9e70284a27148d261678fb644c85e1349c456735839a728860610d8d25178caca0ae85e13e7c4563e7859a70f877e0bb8b2a73c812a0d484f13e7c77e0bb8ac21159cd610d839a728859a70f82ba12684a612c9c6e7149c0a181859e02880f60c58f1e0e7477f1159cd610d839a728859a70f82ba2b386ce714859e1df9cfa12684b271b9c0a18180a20c58f9a4548fb2349e2c272f477f0e69ca21159cd620f84361669c3e0ae86ce7148ace0e69ca21159cd61678bfe71b849670280a20c58f9a4548fee2b585351b3c48e129a23671b42ef1159cd60e69ca20bb86ce1679c521299cfa2dd835273c46cf1159cd610d839a728859a70f82ba1b39cfa12684a612c9c6e7149c0a18180a203d839e3ed91323e783051b3cad21159cd610d839a728859a70f82ba2e29c5212384a271b9c0a18180f60e78fb644c85e33fc85350bbc5e273d845673584360e69ca21669c3e1b391523e08fb23fb877e71b82ee20fc5ee72f42ef1669c3e8ae839a7288456735848e714859e1669c3e0ae853200282ed1dfc2ba18183e65ab46cf3e685e273d9cae1159cd610d839a728859a70f82ba8b49c6e18183e689e96ad1b2c2ba0ba45e31df845673584360e69ca21669c3e0ae9cbe17883e271b84961239c0a71480a2167962a0c545e30e69ca21669c3e1159cd617b84360ae82ee3df914e3e58fae0e4883e71b9c52125859e8a49c09116c316003839d115c59a70f82ba1159c5212784b613484ce7239c6e73e9c0a0f586ce890445772f845a71b859a70f83e2116845671b445b0e69ca21669c3e12484c67239cfa2e2a2063e5914e3dfa25e0b744570b78f7e453859a70f86ca8bfa23d0e6c39a16685e20da443f02080550e6c39a11582de3df914e3eb85e20b5859a70f82ba10f9cd616b8d2689da21e11683ce7029c6e8909cfa889837d349c43e73584560b78f7e4538fae1669c3e0ae84b613484ce8a39c6d116cd260df4457178a262723443f72b85e272386f60e6859a70f82d60ae843e10d845671b84be3a09cf68598b360fc851611682e13a0cc16042841e0f2445710f85e2723859a70f83d60b78f7e4538fae11584d66594457723859a70f83d63a0443f1789c8e1669c3e1159c6e0f582de3df914e3eb843e3a0dcfa8579cbd10fce821669c3e1789c8e1159c6e10f83d60b78f7e4538fae0ae8f4273d8bfa0e580f67028f8702d81493d0cba23d04e831789c8e1159c6e10f859a70f83d60b78f7e4538fae0ae80f20e58bf22ffa309115dcae1789c8e1bd8456042839a1789c8e0b583be32f83ce0f48c16859a2720b7445b61d8f81115c39a1789c8e0b5845a11590f50e6dcae1669c3e1789c8e17a839a73586f672f83ee3a04f371648b8a8b54d272e68d251b3cfb644c8f860b7439b17a859a70f85e272382ba1869c6e0f582de3df914e3eb839a73e84462ff83910e6c59a70f85e27239c6e0f582de3df914e0ae839a10d84d28969c510e6dcae1669c3e72f85e27239c6e0f587060b78f8644c90161958f7e4538fae0e68bf22fea2aa73d439b1789c8e1669c3e71b83d60b582ba0e6839203da18e3cd9961187c11629145e30b5a1ee17886ce72f45e317882d6187a1ee7099c6e40a9cbd709c10a87d502b0b78f7e4538fae178902a12ba23689f502b85a9cf60b78f7e45385e20b5a26e8a09cfa2ff9c2671485ae02d90298a0c59a3028cb22e88b8e0dd626f85a9cf687b82de3df914e3eb85e218782d61669c3e0ae9c0a03da2fe71485ae8baa24273e8ba20cf803a1578ae631a621f0b5a26d85ac2de3df914e3eb85e20b5859a70f82ba2fea27e85a803603c8102887839589fc59a70f82ba10d84aa0e580f6702616b18782de3e191324059cae049808285a823e1c293a21968c424ec61f3008812587bc5e2187859a70f82ba17a861a71b9cbe0f882de3df914e3eba29e87b9cf62fea1f20e661ef178861a71b859a70f9cbe0f885ea0b78f7e4538fae8a7861e0aea1ee0e3a1f303c80f687c9c0987bc5e21869c6e18782d610da1ee00d8102887dc0a11d846673e9c522e885ae0cf61ef10da1f2702847687b8c0a73e61f3049802205261ef10d84761199cfa8c19c51738cb5639d45e3178859a70f9cbe0f89c6e178861e72b82d61669c3e0ae810a72f81260fe805a0229cf67388c162d083c68b4962b8b28f9520fc436123a2c271b45e317886e220f85ea58a56538878f8558adcbe3a0e2560b745e320f85ea735861e) (ReplayFast.packedGroup 6 0xb188152a8c2c25ab43070af8305150c2c6150453b0b1853914dc2c614d453f0b1853d14cc2c614c430f0af830d0c5c2be0c5430b0af83090e5c2c20e5438f0b0838d0e4c2c20e4439f0b0839d1d6c73a1d6475f1ce875d0b8c2ba0b8486b2a1886924ac90224a492324089212a0ca822a84e932a28e910a3ca8e0a34e972a28e953a3ca8a3a34e9f2a28e9d21cca8621c48672a1886521bca8621b4fd34098fd1425d0be425508b42f9089412d0be412509b4549099433d15244a502f454902d404d1524044f834548f81415d11a4154f534468f5134cd14234c49634508961431d14244f4c074578c05423d15e423505345790513f2d15e3f2509345d9091402d17640250234089105429d02243b503b40890393d3d0a63d34f4b4298f4907fd10207f501f440901d401d1024014f634408f61428d14e42850c345390f934cd12234c4c0743c8c052b6d0ce2b650a34308ad9427d0d22b6509b4318ad9282d09e28250974288a09424d096282508f4268a09258d08e258508b42489613d9d08a25841ff3d981fd8e1cb820c4c2be0c462c32a0a2c13a6ca8a3a66177369a1758b8c9f28e1445724184558abca928b8476301b8761890c2c289061a30b4a2ad32dcba232d5c3f2a5a1a132fc2d232f476f1d0876d1dec7421de4d4b2438d49068c912068433f0b3833d0efc2d20ef4abb2a48ab92acca922ac4aaf2a48aad251c906251493b2418939250c90625048331d288311dcc7421dc47771d08775222ca962224abf2a48abd0f3c2d20f343c30b483c10f2c2d20f243c70b483c5223ca9622348872a58885224ca9622448972a58895166c59a70f455f0b5855d18cc20a18c4e830b48e8171ec2d271e63c3015962a08082418efca6e2adca922778ab58eecea243d63b72a489e22ad493f275893d2f7ca7a27a8d8237f8dfa39d8db62f7a39524fca7624181e624f47cb1d487c924fcd8a24f63b38be8ded8ccca7624181e68cc63af26682458eaca961e4899d8e9c24608f899a0318e022eb87d58e8d16a416d0be416508342091693ebc78686987ca3eb90518e7c20a092639b16f8e518e5ce223878b158e4ca1e8e3ca4239f504345090418b5cdf244d917345d8a8a45c8e9144cca928b54ff344c8ff18e2cdba3608dfd403ce1a2a2869236b8e913e7cf9e403638736e8e058d9ca928d963833698df18dfcc3239e623f276a23d249c902249636729aa3658deca922ad63771e187d13f5d11a3f58489444cd2244f91424444f2f1d487c5007c01e4298f2d88fcd9288f637324081a624a636f2658241420d0be420636b2a4a3672798ab5417d1764176363389a1a98d7ca8a368a35d735c2d2735635f3218d1e3a6a35b7289109445d11a44563573638e7d8d4cafa015623f2418a7288f4fdb4098fd9456d11a3f545bf16f91598d3e32637b626f070843d07ac1ea89b634b265899217063472068a458bcc90629d81e68bc6343297907916fd15e44e45bb16e899a16f507b3848da224089ae35790798a7e29e37a633f074820a27682458ceca1a28786358cdc90235789298cccd9224f632f2ee8d1d8cac9e68aac20a8aa507b24a907a420915e42f913a45e916a37a8e8e3318e4d8c9cbce44e6323368877d87fc90687f631f457900d8c6c9021d489218c5ce12659631301d8125702ca76702630f1b7a30b073a30709ca2998c0c1c201562fb7289135421d176421896187ec90687e62f3276893d8bbc1ce8a662eb460906b44690698b8cefe8b5ca6a2ad62d32708bba37c596338a996185aca8a1aba1698b2c6ba1c962c7073823d8b0c9b62358aa1658c6c618d863a15699618afe16201562bb27c8dfe266a2ab07382458a9ce1e39d50f72a489e243d629f25687d18a4cdba37f628f4018ada44090cd8a0c9068b8627f1688ffb4508ff93dad1423da627b310a15189ccdb636c8b1589bc1c6015626329ea25f3898e75896c4767f86257241893d24dc90624d50bb42f90b988fc1d224f62371e6899d884cc763476207151862d87dce161918e5187bca7a39e61ab1518635863c9f2091616b3218e95859c9f23de5cff29b828573ecf9e41e5cf308082060154fef2a489e23fb5cd730583c572bd0aa728d17645c5c8f15185c1714c1ce0a15c0b0748285659ca8a36b86aa3a459630ed8b1561dcdae19e877d58ac1ca06e805520fca9220f50f729b8ab540ac7922044ff745791593fbca6e3c08ab53eec7d63ecd07a3ebd15e40f477f2a28e123ac877e3a4915a3e7d15e45e483f278883d3e5e1aa4564f7b082824535ecd6a35e8b1531cd0be3de483f29a8ef62ad477f3ac86cf3848e51178ca9231c42e701c82e5115c9d229d89390bbcf964538f450bacc2232c42df1669c3e0ba9c8e89782de1159cd60ba9c8e72f86ea0bba255116cb4631a42ef1159cd60e6883e72842eb1159cd610d839a728859a70f82ba0bb9cfe2cf8d2a116860671b8496123849a7029c5273e80a21678b8a0c58f963e6914e4548f7e3fb853a))) (q (q (ReplayFast.packedGroup 6 0x52765e70e8862d978ce2618d56af230881e1e196ad951cda695165df3858c4239565db2c08c6992fca5a1d4a4bd975c2ae4e3634f369a34d974cc4e39557cb3698da25f265cf0f583f20fb9f59085c3e20f99fdd066c19a08565cb972a5ce1ab869a54a65cf53e869e5b665cb97086921aa94fd971cbba44665c31a8868a1a9956d96fd4aa96ec29258165a726ea5a5500cda650065b70249889951ceb695165b33a6a5af72b8a8196aceb65fe65a726b89ca52265a32968929966e59a222659f2308fb926fd49226f98ed966c4da221659795995f5964d49e0a495f9500cda2500954d963c3fa95e65132d2a511962cee658465870f8a579960c2c20f582e595fc3e20fb9f2995ec2e2594865995dcdae45cd1722a065734fc829254f656f5578292505656b1d48925500c29250065670a49499958c6aa1ab96e18ecce128ec8e91500cda23699401957e55a4e282a2528655b0ab829257f65570a49601735c41e735655352ea54f0a496158d3c9ae3578a5e8d3654b29082858bee2fa403627f89f917d951e3b2403654303a820a86c41e31da81e211564ff93f880194fcd8e39c633b1ae85468ce653b1aa86ae588517345c90a994dc5d253265333578ded94bc02603b652b1b08729949cc863a665231418c86347651f0448055946c0da01565173608df9944cb4639c650f2eb84f6348650b310884d941ce1a1a68e91940c10a0f164ff01f988993ecb6636664f33ab96d193bcbd68e564371a6a435939c97625c86ba72364931aea32d8d8c0e6015632f09ca3615a2cbda2f98b155a0c31e0da567f3028b1559ec5221ca567716e834215d56733848da23938dea3318e8d59bcbea38143b70ed86394e6e15a40ed03a3e4509759e90963a8939a59ac9e6534565f2d68775425d39a42581d2425967a4e68a66279893a592e2562d8964a9398775592ca66279893a17887f208f54d329ba379425d676425967e4e681ce59e883e5a089ae59b8a5a240939a59e89e65a28a6a8f4965e386883e5a08da22a28ab2226a29a8ca825628f964a53481fa65986aa45e917e460918642389624458c7220787820a3967204a88e6225966a31d816e8cb509742594d15a1c076918509792490965a164bf248a3f6215512b44a884d8c9d05a461509759d966e29689024e6967a2798a6e8caa4ee2ac964a8c989aa59a88e659c968a20790958c9d39a59e89e629b8ab2226a32a5928a5a93e9672239966a59f875293c895a92f96823578bba248a32637a64bf5a2a31645e917e2f3904292f64fb2078a5a240939a59e8a6e8caa4ee592968a425ca8e38490968c564f359e939a8ca964a2a3890293c64f7413884d93cd68a07ea31636b896245f64ef095828593ac9da0748a7624ea2562d8823e0378775939ca76938c08a24e49932648811937c79222164db082824d915cc429158841935ca7a3538e75934c08a1dc64cf022a4cb2d887798fcca4e26988be1d4a3f1931ca7a8e3e38e8a664c386d828592fd39a24989220698d4e44864bb21c8166347636f25ba36d928cdae8f94be32f88b15884c12a059a212225424b27c824959ee4a259e64b72848285411c572411858192cd06a42d64af201881292acb4e929c08a62264a30a894d1927ca0221363c3081a3c1926c79223c64973028c69924c1ce4e6648f02b836d922c74e3538935921c90624ea483022a42191fc9ce8cc647b41a91823a64fbb1d48a5a3ee89258d3e34e24a6477020a4214e6d39a0a494d191cc1e624e646f022877591ad082393641f9079181919c8668ba8e8d918c102049645f2778ab1916c84e915ca0239364530ca8dc22ea644f01f80ed912cbea2f8877590fc272389a43d911c0aa03b64433b38e1290bcda290b623702ca23590fce7a39d8a462d58c1231a6373353a37190ecc3221564373218e9590cce123a3642f3208e8d90ac9923814d4b36f854e35264270ec8639908e162049641f41a886d906ce123688e8d8f7cb4a85f8af63664fb31f58fb2248420f083a3dd905c076049803603b6383174a381904c792222640f8e58e75902cbbe42690dd901c07e1dc64032eea29d44fc21244f63ff2788ef62ab63fb3848e4d86be1ae24863f7415907d8fcc9262f390ae2a05097425918541bd06e44763ef0798d998facda28f9ce123a463e33108d19873e1ce20363df15281a18f6cb621dd63d729b8ab18f4c2720a163cf2938ed23578a8286b89298f2c946427c7ba160401f007909d8f1ce1a3a463a72d387758d7c31a17262f78bd8de98d0cbba1f562f725687c58a2c81e2196267158834a17161e315185b9873c99238061c332186a63a65c270c685b95abcc8221951772fa8809457ce1285a515336e8e01453cd4e393514301e807e24e513f083805544ad05e413512327ca3a5446ceb68d7507b3ad90793cec9c63ce42530b48251441ceb68d051032a5a1c143ec08687350f30b5a1e10b9cb420b950ef2c7a265434c40e70950bf0b4a289409c2be8bd4817) (ReplayFast.packedGroup 6 0x152803a0c9855e9729ade17b970d152c65e262898e0cf85861709ae615286e6176805601d8082652822e6745af72a58b8a11f830e02680a205799993a1c65a0f48a963a19aee6a085f243b8f7e5d3a20a8579b1232e84360e4838e2b3800e03d830e66684d669550ef0ae8986262898e25a82e68b9a26a6bd806a6c58e0a6744e8719683d22a58e861469a2a3df8f925d3a20a3cc90a66ef90ee857a24205599a543bcb360f48a926a59bee6ad8cc62dd90ee2ef8e363908dca3c19ad56fbc3526a38f366935bbf0f4a6c6857842a6af5a2b0ae83d20b9a2e60b8806201a8b2a2cf8b369b8842a67ad97667a9bee6ef893292f5a0714783d22a58a926a5842a6af8b362fd82e23e48f326818c5233388f26ab5a072a48e363908f126b54e8719683d22a59a0668a8e866ad8b2a0b88f7e5d38cba12c999210d84a64389a4d993c0a20c34e870f4a64e04aa2fe11ba1de129842a3a18bfa69d664f2a5a64e10a99ba12c81559b8c42a6f566c710a9b75993c3d230c8bfa877843612984b23a161df2a58cb968ac3d22a59ac66f69b7e10a8b2a17c9be60b88bfa3dfa20a0e4843611b815666f5a0719683d26819ac66df842a17c9be62fe8b360b88f7e882a64e0d49a79681ca961468cb93a1ce8666e99a66628b3617ca64e8ad82e13a1c0f68bf839669d8fb62cda04a0b8465b0bc865a6819a2a3a19a3a87799f213d84319b0ca9261a98663ab985167ccb8e2a58c0a32b4e8768a8e8667ca1df1469a0167ccc762a584f613a84e204080b60534e8768a99fa0f48e8668099f2133816e66159f30f499fa68a8e866808c762a584e6040814e02a817a64e4e871278e862e299f168ae6c62a59a2a32e9a3968ada1667e8a96055a1de6619a2a11da6c21b596fa17c9a199b1c5269b166df2e2830d877d9fa2a58156661a6ca11b9a1a877a6d39b086d59b2ca969b45a070bc865a9ab9a0568aca2a289a1de1b6863a9725a0768a99fa28a8a262628a92283896a0a19a069b2863d5beca9653f81325be5a076859a2a28a898a2a48a0e25a828695b85fe681a6cb15a9a0e6908e02377a55d9abc1ce9ab50ff040814d3a1c49e12b84aa67c9a3a661815a3c7a241196c2f20f4841e1039a1668c9a0243fa6ca3a187121079a2a1039a020e984360f48659438c0a22e0830d196da3233d85163f990e22c79a162898a92283a6de2ef8dca1969a4639e8e42404ceba641465b33d85163f890122a48f0638d86599b7ca962dc8b7632b9a393a1c4369b799f212f84b668e9a1a33486ea3a185166918fe2404a6e2195869e1a4831a55066e32a48e363919a4237d8f059b7e6e29b799859b8c4360428a9613084ca6869a3a1ba8cd22e285163f98f260c3809a05366df2a58a92059817664e9a229b6c7fe23d66d72a5a6d99b2c40e9b1ca969b2816e68050ff0bc840e680841e68c810a2a5a6c643fa6a2661a6d668ea6db3088ba233066d72a5845e9b4d5265d2c1325d250ff68099f20dba6ce68e8bf6334845243f66cf2a58c222e38cc19b2c15666166c70bc840e680841e68c898a263a6c69b29a3a13184be68699f21729a0e164954d9b2ccd258466c710d9a0268c810a9b1a6ca68e50ff2a590fd9b1c4c6132a6c59b2ca962fd8cd29b299f243fcb8a32590fe3c9830e02680a205399859b2c4b612ea6c7686828a66166c328a8a26151863d9afc30e9aecbc29add0a63ea66b302a814d9abca2a28382859aadbe669d84d216b86dd9a9c56e0a166a32a5811202d815d9a7c9f2381669b1a686ae533669715d893215c6693018a1590a9c29a0a994359a3d2de4b680559a2cda23ad8e8d9a1c9e609166833028c6199fc9d629c8d7e24d63eb3a9a3e992fc7fa2d3807e1de61cf27aa1cd92cc9aa92f6437386a435219c8b2320a67e3a3894e2568a8292c886599fd182461906a42e88662528a8191ecc825ab8dae91e667b04283cd99dc07e2d387fa1dd441b3058b5e1068c6999cc51e32c666f12683c599ac1d224e666744590b5998cb5a2d88e71794de527d59e7a0f59fd9794de520f683ee78d5e5379483e27c6665f308a501996c582995c19e157665308980cd993c4620e4589f378989d7aadf9a0f89ea94b0d32a2ee92c1792df0e79283e27f3664b992a64e7a283f679b664f0fb83f2824664b7929ff60fe9fcd97dd3224b088aa4bf656f95b82ae97d66471268c220f0664303780d2015663f29989ce8de663b23388e251a63c7368a3c598dca522328a81169c2be0b185a598cca768f448432988841922ca0221948433848c422738a668de8ea2178889a207a44245e90523fda48a210662f7288e8d922e48a393662b2078c82213a3263a3662785e8e79988ca1a2878639987c3222ea661b20b8055985cc1220c66132bc8bed938c0829385dd77168226775660f0408151942c8d2942660b1b2a6072f0a6034298f9197fce1a45c654b29ea54a39d65fb25d899620365f70a8936943acf4a43a65f322088f197bc81e21b65eb52a8eb6)) (q (ReplayFast.packedGroup 6 0x1328b722e380fe33d99ba9939a7503fda7299399b503ec3d22a586e21c080fa1c49b766df9b522cd8c229b58cc21b682e26988b721618f7e5d3830903ec7021c49b7e1319b51002c54a19683d22a58e42002841e042817a18080fa14580fe055814e13080aa65686ea65540ff196854a39083d2002841e05e860203e851603f83a21c187022e18e8903eccd203e99753a2da6212d9b512e1c16e2e147071c1a2a217e4b8766e998a33484b614586ea66a470731d84f60c08b8a282830a13b99ba1618cd21b486e214540ff0f4865a1528e42002841e05e86021c180fa03f85161c48b8517ec2ba0b9a2e60b8a26a01a8b2a2cd85f92e1db766698b36282a2a20b84ac71c499a605d9b6103fc3d2152865a390800a107817a18080fe1c1d95665d8cd2145870665340ff0f4865a1528e42002841e05e860203e80fe14540fb2a58a923348cde03e88f61ff9bd503fc54a002816e03f460304282d228a8a0e10d845211780fe06c993266e99a666280762cd80ae0b88f8a406865217aa67a2c18056070828506cca9605540ff03f99a61c1999d03fe6a21c49a6103eccea3349bc9002c65a15284f60bc83d210c800a3df8f8e5d3a20a430903606c80fa03f8fe62a58a7e059818266c8102053809a02da6de69b453f2ff839503fc0c62a589862a4896a23c880503ec3d214f80722d08c3239080fe1e9953603e40ff0f486021d683d21808fe62a58a9229f80fe22b88da6294a7f2a58a9223a40ff2a580fd180cfe62a58a9223a80fe2a58a9223388a6231988503fdaae65a8bfe890839666c80f29ac40fb14f87a61d7875a2408a5a3f98a9629f8ac62ffa2420e4839603c800e03f80fa9b78b8633a884e413909218286026d499a669899561338e8702a81512e1ca7e3a1884e413905e4248e1a3278c962e188693a1ca962a488ce34cc8a66354ac76a599466ad87fe6ab8cea14587066a3453f34c8bfe6a941b3002808a2d6988a1dd87a606c953614f400b8b9800a0b8453f3f98b5a022877614f8bfe6228f7e3e2a20a3d883960018ac60798e8506cc7a654d853e2ff806206ca2b68b9453f6ad8e8a14f55372ca8cde2dda6060b841b31e98fe6018a2e63e28f923d890a606c8b2a474ccde43bcb762f04fe72a5843611184521179a4e66480b698341b306c9ab63a2c7ee0609aad06cc91606c818207999e21fb99dd34cca966a99b5a111a2420e5a15e66b80f20039b969b79a6a02d84ce0574ac7022988a1dd891614f844606c453f65187fa6ad41b30e5801606c400b2cf8b2a2d08aca2b18b1a0168006002806201a8d3211183963ed8ff23a29b5a6769bc215a9b2217f853d3a2c7763a18e0a6f7a67665f4e8764d87fa6784e430ae83d23f98fde812a20a0b9a2e60b88006018806a2c68ac62ca8b3e2cd85fa1078d32111839534cdaa66739ace24ca5b517ed9ea6f5454b17e840e1524a0b02884829b7454b19685fa68a8f7e882854a0f48a0a3908e8a34ca2fe3a199aa12c9ba93a1c4ae12a99bd34cc4363a18d313a2da9e12b9ac53a1c3d203d83960e38bfa17aa6c617f842a6caa6aa6e94e4310d9a2a3dfa20a5d383d26818bfe8908396003a6de34ccd3212a849e6624d3366a84a26994a0b19685fa68a8f7e882854a0f48a962829a9e8779baa890815666a4a0b1969a2a3e48f323dfa20a2a58c8e1b887220558a0a32e9bf66b19b7e10a9be62cd8e429614a0b0f48d322ffa24267199a610a99ba2cd8a0934cc3d26a59ad610a9abe2cd8bf62824c8f9b486d917ec54a19682f20f48a966bc85fa10c9a8243b8f7e5d3a20a3238d326c4a242666810205780b60269a5611aa6dd34cca963cf9a568bf81566664c8f3239b1213484da695a2fe6664c8f10d8bfe8908396666800e133a6de69545fb1529af219683d21079b0a2cd82e23df974e17e843613084b6131999a6959b12028a6dd282ccca3908c5117edb0a2cd82e23e2901a6bc9aee17e85861b686de1b8a22d17edaee17e88631c29ae517edb0a2cd82e23e2901a4019aee88ba67a2b88b026b985da1778dca95e8e363919b1608a8d9a07999d1152c65a0bc83d228a8a26197854a17a863a18d83a2151840e6bb841e6c28b360b88f8a40685fa21896ee53e86861c996dd218daee21886761944863197952619e872654045fb17e9ae61649a569a8a6d666684866c445fb2a585fa54d954e3249b129b3a6d60db45fb19f8651152ce86103854917dc68e5c3454b3a1865a0f49aee1079b0a2cd82e23df8f8a5d3900615285f669585fa1649ae517ec4360c283062e280a26c484ca66645f76bb83d21079b0a2cd82e23df974e3e290061528f923cc82ba2a584be12e9b12666831a65285f617e95e21a4953517eca961a7868e5ec45f7218828a64b9aee19783d217d954e198872656445f717e85ee17d8bf629f86923a28c8e32091d24288c563148a623918d32282594b2a5828a55b95563209561152c10a0b483ce32f8af22c08b066c49af6695a6a26668486) (ReplayFast.packedGroup 6 0x1c7898a2a4898e25a9baa6b19b7e32387220f89bf668e835a0d7a6ca5cf824e3818eb695756331c780fa0028a9642599ba1c8963204a8a96262896a8779a0611d998a6a39ad60d48e066ad8de25a78c925b45a076b1846669e83526d29bf62a5898a25a9bda3818de25a7813a53b59bb1c79a9e0028a9629f963358c81325314a7f2a5847632e9ba91c7c00a29f871d652da3a0d09a791c7c71e03e800a28a8a262838286079810a0ef8636158856a6529b526e99a1a6819af6963594b1c78a0e28a8286289800a04283be18d856215a8e7e06ca65e0738a9658999ba65299a66df84860a29526674d50e320951966eca9266e9be6121828a54599cf0ab9361652c3fa6619a3a690848639199d1589c00a67394c6591a53a1a7994a58959cf0029a6653d99ce652a699699c00a1ab86961a896666529659696c5f6970a5ca55359cf53d94c61a994c929fcc16940486304d95dd1c7c00a2a589862638a0e218835a0d081560308a7e1b7871e8f44a7f2189ace0b486ba434486321899ce21882d20028a96261898a263896a1c881564348a7e1868e0615c8366030871d621d9026468e433ab991d218c98a25a835221887223818a7f0b4800a2898a0e04290d273583c61868e7a2b88b0215ca3ee15d48630d38e4200298866e585721c7c2d204280820f18b068c040fb1b8871e3f99b126f0871e21880fa1b88a9269a9a6615d9b221518f160d983522fa9bd629f849212a9a5a655db6205f9955696c70a6969a0e6679b5a6a35b136c49b196f5ca2a28986da18e9bcb0429cd56f0c71e21886e20d79bc269d9a696f0c71e1b88fe56e5c98626380c26e583261b65bbf0b582d218f5baf0af9c056e5c986263831e0305b778a886c96cbc5461b65a179808bbd3a1c2d20f28b0601547070f59a1503ec6e21c186d21b58a92263896a0c69b2e2188e861c780fa3c49b220d783660939b7666981626555b772a4870a95b999e6969a8e68386428bf471f1c787161c29b4d1c7db361c79b916d6c3e28bf4fe73f980f96cbc6e21c186d612488616cadb766bb83f26855a772628a9225a9a75691db926b583e26915b232628a9225a8e666a95b1b6d486fa6cd47071b8898a2639b126d487066c5e35e2e15b131bb870a6cf5af72c68b422cfa4a66f05af30c685c56b7c10a0ef46eb6ec86ea6c65acf1248342673d9ce1b65abf5af8eca5b55aa73808f1569dcf163f98e011bac98a26386e969ccf4a3e35a6f2bc8c6969aca262838e7e699ca923c45a636488eca641593f64f8a9261698723b09865695d60e0a89905693c65e1c95a2b1b08725681dbae3919ba5218da061c48861681daee1c69b3567ac0ae02a84e5424d57e1d495712e1d09267a8f3e2e1959167ad09254b979a678c69e5de59df2b28539676cbfa0e559d32a4975a548829a4f859cf262898e17285c66218c8d66bd85a0a8958d637c42a39e56ef32097453a2cc92637470705796ee1c18e895dcd7725da999b3b9975d662d98a120846a664598b6628476693596b262898e17256ef65a815f05796ed65ace8a55497e71ab97e53a2d72a3a2994a65a593f38d8a92666993e9b08ee2642593f2a48ede64f599b38d8eaa3aca6c165ed97a5da597f320950d5cfca9654681325cf597b3ab8eaa5d4597704c971565bc40e18e596b653950219e94f9653c6861aa96dd5bbd6ee5c3868653f56ef19a866e54945f7972952617d96ed652ca2a289a1a964fceda617593764d99921219ac564dc47211b99bd64be2a2282588718686d55ecc2d60c6831e9958b0e01555372cf8d2a3585093424868619e866e54a5093424978a19a954d424c66219d956d3f9ca923998f113f8c3a218f433b0ce85c53cfc6aa1a495513a2d6f2540869e5ca4e8712a86d5390c4ba9a84cb7027a6dd2e1c68e5f947071a5869a56446eb1b586d212785c5196c5920c245fb11b80f60e5454b3bc8ec63b79915057c68219f866655b400b152817a00240ff027831103eca262a48a0e3c48f163608e7d002c00a15284f619682f22a580fa10c80fe10d85fa04084d2057994602d843a64f45fb10d8a9617e8f3e1ba999210e99891bac4421139a4d17edac611099bd03fc3d203f9ac66df997a0f484d266fa2fe69e8a962a483566f68b2a0b88f7e3e0a20a3f8a24e17a85fe17c9b2e6ea85ae1b486e21458d0e23c9bcd134ca961c140ff2a599f21349ab665b80fe1c199b503fd9f28bf80fe69c44d32a58b2a0b88f7e3e0a20a3f885fa65199561ba99328bfa24e64f85f23cf84d265646eb2a58a921ba8d0e32ea5f20b746eb2a585161ba995a2b1c4da05545fb2a580fe18085fa1c1c1029ac45fb2ca82e23e08fe22b185fa14546032a58a9223c45fb3439aae66ca2fe69b40ff3028a962e88cad03ec41e002854a19683d204285fa3e08fe203e8436180997a03f816e66f460310da1dd03fca963a140fb0f48a962a480fa14585fa3df974e03f997a6f98cf63409bda9b69bcd03fca963088cba32d8cae)))) (q (q (q (ReplayFast.packedGroup 6 0x15e52673fb8aea2be8bee4c08ece3108a621d09ace69a8a8e850a11e2ee931a4b48e120a481a6393919e9a191560829ca28c592654c0cfee69a91a61d08b0e2ba933e4d09ab60a48a6e366931246e8a5e26b8d5e2798ab24d2930223992c64bb87528478922313907648d9ca21499a4e8fa530329b829246e934a2798ab246993423fb933e6ad93123578aea2c38d9a69a8b060138afa010814e4c08cae04c9db676f8c924969ad64bb5aef1b084ed6b5cc4e23b92361479d6205e80ea7055acf2738a6624d5ac76a98d996adc7426a9c9ce299a4716a7c7426625a970bc858169acaea2c191a631852d34af92c64b491064b2589f357989d4b0c2a24ce51a74698efe4b09a39655ca7a0798d928e352c34698efe3a8995669a82a24b05a8f2a599a94b0c74229e998a4ca933a4c38da226b81ce8e3a3d208f8d4e4a0869e3868e9245f90c637a80ea4b05a8303a9a3169ee1268038cd284a5a77368a5fd69ad1a63998b062ba81ce8918581699c14a696ccb22255a470d68581469ca7a2c18aea469873607382862908e7a10a8c69469da3a469873568ec2a20a491b5469ca7a65580321d28b061d1804e2be80422ad91a6049851e99c814a22551a70a48afa2c18cae01380420538aea2fb91ba4719a3a4698c8204c9dad690ca4239e5a3b46f8bba467525f3228c8249752c34b0932168cc7421d189ee2035a1b97ea1b1683c2a24c859573be8b062ba8d826559a073be8d8239c842a1cd5a03147a52967eca428b359f31898a45671c8c692c59b73898e7966aca7a1d2890a667c2723898a45662c9da99a56fb3a88b1665196fa3b68ec24d68b164d5998a48959930d78575662cd8229e8e76290829a8a681ce47159870a8922565fc9f2242874636e820a267596b3f9863d656c2f2149837d5becb165be92a23b193395becb165be99464ca8ea24ce8eaa4cc8526360995731a8e7164fd93e46d59473b98eb64ce593f0a492054c6d2fa4b487524c650bf04290bd64ec5ba0c9832a09e8e2a18d59370bc857564cc82e22258db2698a81627ca5e91a8929610c8d28f8493b299893960ec31a1b185c924cc9321de4be32f58be15e3cb8e3068b155e2c9ba8f3573b72b900d5becea21cd569f0a882924eb5627272a2fa8e0470758987066a583ee67e47070f68705589daee68083e26a04fe70429cd61af8e81283c02200d812517ddb2a17d83ee0fe9b0917dda020fd9a3103ec0fa28a8a0e71485f529fc08a261cb5a62246eb60a88c660545f72a485f656082ae4db45f70a8829250e41b36bc86d5002c1b226184ae1248a7e03e800a2a5898a2a4896a148909617d86ea5be9a463f98f1638083662fa88f658999560f89a2205f9939589d94605f9aad1badb7e6b183e268e45f758981b2148898612b8a7e03e8a920d7973a3c585f66fd9bda37898623b0985517dca9206c85220d7973a3c59626261849229f85f613d80fa2a58a2a28996fa5a79be23779bfa159863e1ba573b262896a3818fe6380562700280fa06c8522425898612b849229f898a2a4896a6a39b366d283e25be9a0e6d3835e3f99aa5261c5f66cf800a03e96264258a7e17d81b22a5898a2a4896a2619baa5be9bb23f98f16380973a320983a2fa88f62389b9d5cec96a58985f629f800a06c80fa42589866ea96fa6ec8fe62628a923c58e022a5983e2a498522fa88f622d9b9d5bec0fa2a58a262a48a0e3a8993e39d8d825a78eba3ad98515a7d8623209841261db52261898a25a849a6a783ea0f89ba668699f20d6860269d9ba238188126569b9e6279bb1439ceb657e4a7f2a4a6ae29f963296f4a7f2a482a296f45f703e962617d8a921c7d85e0a8959117dd62617d865e06c80fa28a8a2643984a6128848e18e99926b18a7e1c750e758980fa439a6ae4db8a920ab9581439d62619781b203e898a26385ca1aa865e28a8a262e1863a12684965e586aa2a5978e32090e558cc2ae4e4562714881b1439c28a66f4c8f0ab938517dc65e06c8a2a289838218e85f529fca961a7957a32095851c7c28a55445f7197898a26385226c541b32a58a2a289871e29f865e589863a17d996a06c834232e993632390e666983e266150e72a58cba5cf96fa9b285f21a7997e6df4c8f2a58cba64d99926b1973e5bea6ca320869e54345f797285f6696a5c21a5978929fca7e4398c8e06c99c658c860266c8a9e87799be0d999c66678a962628a9225a99b63818de25d5991232498d958cc1b2671999e2a58a92263896a64c824e08c96322a788f266c56332a58a9296f93d651e8c9287799bd439c1b266a4a7f58c812a1c7898a25a969e29fa1de5ce84766629a8e6b5834267e90e60d48e05439c0fa2a483526ad8b763358de22ca8bbe4399006652e55a179573b6b19b7e11983e26524a7f1c78c8e29f9a9d323c71e1c88c8d5a7e1de5a7973a9b28c825cf573b2a58a2a2a48a0e543973a0a69c524f357735dc9a065d58eb65d45a073ae8ec25d859bb04c97395a7d632) (ReplayFast.packedGroup 6 0x213658f02182f204957c736897c5961c2ae52c649b203a49a2024f5f3d781a9695ce1245c477f1df98520a895851dfda568ff877e57e89ba483920a29881ce08f807693095ea35788be89b95a11dfce36372877e8cfa2aa27ba4d23c188fa0a898ea62488c6956c752844653b1c9834e172477f073823e01d8a620a893224c797ba642a4c28c598ea45e89ae3578bce24887521df9891930c1ce94e61af3fd8bce29889ae35789229309dbd22fc8be1d4a1ae2a0653b276a4ea7029be286d63cb22388961e488f9895e3ca89564c320d8e4d8f2c9d28f2645b3fd90522988c4e9165a57695a3fe93091a60a8931e927652b0b28571930d20e482a49f073a2ee91cc23e09a826e990643b29e81ce4229caf8bb823e09a826e72b570704b97058ffe3fe90e646b274a331919c386184643b4e182ae57e401f355801d8ffc2a296463e330c8d4e39f63cf048a4c141bc8d2322a3c241b98418f0cc8a97b4027008802605263af27788e640a51134448df13f8c2723898fe18e3dca265949ff442910e72890523a489fe927638309c86c6865635f1b1a1e18c0c8d23128856348a2fb416911d16fc5be39362eb20787866f062b779582167c75eb37e8a0da0f89eb189bc1ce1df624f5638292511619309ca191752dd8a74b83e2752624b0bc836980ec29247b5f2f7cb9f7680e85fe8245f2f8929f5a17b9f2d892c60617ca03588bdf3e3779fa1877cc4a346460f49989da8f6860d870c9768f041a315481a186ac9662608241068c202068609b25989820915fff25ca3ad7fbc2d60b385c577bddee1c086ee780dfd27f9891e77a5def78087127ff9dee2479fed780de02821891e8265fcb7f2870a1c69fe97f2dfca1c4a05d7eedfba1c286fa1c69fcd7eee1aa7ee871281061ab1c086ee7ed615f204880684acb4e622611f09b826a073823e72bc07672b611b09a82d61578b0e86d61170a782b65795dbf2408a5a4234adb3c88ad976dc8c22ee8fb9766cda2758cc82747ce9a735e2ea97b589f26b989d72bc126705c2f2701c58215c8d3e1575bfb0509c3d6fbd1ce47580556f9d21a48780556f8c2060358241422c2727144c070ec83a2049477f03a823d183c1d287e45ab90ea4c5169cda226b8dee35585a616a860e168473f19b86461df460f3688a8a24089ae296908a37c8dee1cf8b7e0298b223868a8a0c38f9a4268c3631e8822301860e4235bdf89ba2996f6ca7609c9bd707982856f0cda23868c829195ba78c180826e9477f3688a5a357877d6ecc9de2398ab16eacc4231394e96e9ce26865863a0ec81256e8c6c68cb5b9729b9b956e7c29e4e35b9727381e68955b5b0a7935d6d4ca5a95a5b4f0a782b64e048673b088656cdca629775b2b26aa59d3eec9aa3ee4f3f19e8f3d653c6ae6535b2336ba1c1085c3d608549bf96989bd457ceaa4575b1b272a3816bdcebe6bd58db29398d924ccb6224c42e7308a66d0aec2ba0b950d30b490d16c5ca8a441493b27389396c4c9e68ab5b0b29aa3fd6bdce1a19b9ac56bcc20a9a15ad7320a48a3a55ac73688e9169ac89222387a29865a674458d2164ec5460be82f664e5a0f241a249670c58215c8d3e366598b1d08a7691c535b4d68ee23b492ad4d6d2b23bb93514c6ce1a2195307191a5dd4bdcefe98f52d73be92d33608e71490df8a80483da82e52371af872548ad22a49092f6312934148ad22a3108c4e48d522b4bb8c4648a52c341e92c24c191a641e92d61d09a3a4998b062c48b0e2be8aea68396fa69a92d20a8930e4d6931a35793164ca531b4c6a15265f8f054d6cc424b9531b01380422a5814e4bf81326705317073a1654b4d30641e9a3a07385824b4823e0d687254b4d306469907a4b59a0e68e874a2c18b0e01487460138afa01081ce15e855e8f486be69992d14c1d07a4c19a0d4c2c50e7f7530768e8aea2c391a61d0926636692c227ca2aa35392d60a8930e2978e122c18b122c38afa2ba96fa49b92e68c58c424c0d17a4becff639352d70a893314b4ca4a0a88e122c18b122c38afa2ba96fa49b92e64bf8dae4aecc4249fc8a298a526729d998941ed1a61d08b0e2ba8fee6b1907a4c08fee69a8b062be8a6e4ae92d64998c422ad8cae013804205392fa4b493064d5813249f52fb76d828a05ba1061c8a0294b5c04e010907a05387426b393024698b062be93164c2829204c91c24d68cae3209dbe766891e0739d1d4aed1a64bd804e010907a05393022c18afa4ae92d24b581324be8cae3209dbd4aecfee4bc527f3209db141ed3023fb91a62be8aea6938bee49f92f64bc92d241e527f3fb8aea2be9a4e2fb87426b3930269a91a649993524b393160a48bba1d491c28458c4a49081ce6a5507b3b387426b38032014804e0108a8e29ba68e4ae8a5e26b8bba846931a368907a37a81a644da3d2728927e1a7a3e9499cfee00c804e499829246f81ce6a58125499d2d24995a4f27788e68f552d31d09ace2c38052357829246a81ce8ca8a6e8f4855e)) (q (ReplayFast.packedGroup 6 0x178889a29da28224e8b621c9865e91b9bb20a494c25218132766588f41488495edc27e291579f5309422516a2ea52157072d8a46d5bfc29252c4f9f0798f9d5b8c9fe877547f2b9a5d94eac3ee7ad49fb30583c9212c84a27e8855459d1661a7868e5ef516760086aa5df516370a9dfd3e7ca760168852364a255214c292529461725c8976171405b016885285d96fe18580823578d4e51f8c423e796765b8a6ce4588dde5ed97061c9862e148856295891668249e8a7dd85d20f893a95c1c65e1af916617493aa4f488d21439119458d16282056e314999360bc87261868431458c126040a71275d872205b9fc13e7c61617a8d5e353947e38d86e231ba2b210b83d28b2872619786be64d86223e78dde5ed916617491624f451675b89163234901714191193e7cc422988f9e384a3ea45e90523fd8e561949016812a26a68288d27864f9f357a565185cd5e353947e069970645885260bc872615d8432197852e0e08292504949a1858f9e8fa46170978e1618551633578c42298979e13d9162377829299e88d26999165458e0821c8916281982921a794115e7cd5e3108292504a6e64ea57073538e363728c6e9ba852604797061c956ff85da6de21456533c18735441e7262d68a4638b8c61412c7ee8e94853016a1769c78a6e51f8c420698a622a3904a594a07e5bf967621491064c0988e958485329888515bfcc42298979e4c0869e5bf988f19797c714887255e7cc424585653298947e310904a29b81a638d86e231b83d2149872619793025f185ea8b28a7e10b9652214d7b626ba336627907e2f38a02415913a214884e1d4889a917979d594de66816a06a19496520ae57c738d8c6e047a6ea372970707081de0bc85760b5a65616b836a0db8b463188af22c1a51a2fb56b326ba335412d47e0698e36372a6f65c181c2077856a15b988e29b8dca38d82729bd8c4229896b2149a6ce18f862e383865e1c893022ad904a82056b329b8dca38d82729bd8c4229887268b2865e1af93025ac811e10c82d218a97c60db995a8d4833d5f1d7062a48b4a3668af6243a17e2919bb220c56b309c8c429b3863e383989e5f196b15edd49a17497b5623ca62310a72e1978a623109302458e702385989e959504b3108a626278e4e623949a45a916208c904a431a29d9cbc72614985220f09f2e9c096ff2a391064c086ae5bf671f016947e3108a629c7672b7cba56d9c7ce363728f069c7a5bd85dc1e6016579f5e7a17651767272d68c12318672314987359c7d302197872d8a7c9c22ee88c28a767172d18bee8d1caf2318547f8d181e6069947d9b2c51e68a547f298947d8d1c1a6079829252d8e128d156771aea2ca151967551fc52651f87261978292523a6ca52d634752393b2313989d34ecd3a38c486b04c8869786ca6e2a4827e8d1884d016de1a01685820bc8582021a70f29b828609b81254c0ce124c0658f0a4948d74bc42e31b57c7143a2b55c1cae22c08d9951fc9ae272948d400cda65f1405b7868a6e372947e38d828609b826a9bda3d29638e361b88dca1498522049a70e008805a021807605299c241185720dd8ae62c6855e16185ae5c18c429c49c2a17690023e086ca711816274b5c2b08a823270a57079c58c4e7529706192828a824671b08a9e0d9c5c2924ec6713819828a75d658f3728e361c98a6e0a1826e09aa3d296399c241185720db8ae616b855d923c42631b595b923995981edfc281d8cde81e66e7143a6e59c3c10a9b383ca021a70b2b899c19b7cd5e99ac2925225e1b1b8877e310947e38da6de99a87368aca082786a15208a8d5e522666b3108e363728d4e9bda08278687361cb822a19788d214993ae916a66a52a6707103a6cd9bfcb6292966f79baa6c151fca769bd89ce178a28224ea6322268d4e1d38b6291b9bb251f8c429bf8e16384a7030a4942551fc29250694b61a7947d8c9c72614784221038cba15c8c2e0b58f2a157547f298947e52da1a68c9a3e99bfca62215a3a239345b72d88c6e9ba8c622c282868f3a2b210ba46e09a872615c879a15785b316d85b226766fb14193d59bdca768958d4e9b786e21df8c42298a6321cb865e95ba5be38593034c0a3e99bcc96a29166ef2d58b5a25166eb2b98b0231866e71929fdd77fddfe0899cb19b8c64a50566df3728e363c166db353a5a19b5cc160f0596b15a996a18d66d315a863d9b3c10a04966cb8fa9cfa8cd66c79b1869e1ab97019b1d8021a5975d3d7c65201b8f5d9b0cb5636645a31748da64318ffa85d85a2353852e15e5f2b7d99f2a0fb9e419abc7a222566ab29d8a459a8cc3292c669b357a4b19a3c146015667b504a5d24ea667310c812598ae62a0df666f0e19f6599ad17a8fa665f197a3e9974ce16974664f25ca20198ae48e03b420f09a820d88be22e7e4661b0ab937d980c69e8f165d3192a5d1977c54618b841615c6073151862e15c810a81c65c38309f8e0faa1318fecd5e313a3f996dc2a20ab9365967cc4e) (ReplayFast.packedGroup 6 0x6058856096a23e612875229681ce23189c261792c23869ac645e90522f3a06a248425b0168ffa5e4985a29888560868a8e6178e128c5917a2f38ff6183984a26b8d5e16da1ae5ac89228fe8259183c05a215860e4a8929e450c1e29304ffb215a5421834fd33f4916d16dc5b63fe9179183c05a6168a622159816270860e5e4a4ea6128752357892241d9ca28c5985d183c05a21581ce60589c26168a624a8929e183984a1d48d5e248907672891425f5854661785728fa865e64e514301685b6616460f29d89da074860e450a39d526c9c26cf54871b1a1914f3ca6287d48570168856521506304b9061456cd8e35c8b15215c29e215506304c93cd215c29251282926938da2215943220781322299d4e50d8a5a50f8c82758886e1aa869e1ab90624fa94064f090528e09499215c29229ba09a0a49d4e50d9a4e50f88d23688a6e2ee915a5018e261d48a5a26ba306069a56a41f8bce415913a215a3e237a515b1a79159826dbb250a5ee3934a11116ac1a635385a9766c31a0dc5d4f91f9a4d3cbc8c23cb4aaf27788e62ab5b3f248907e2f3a1e644ea2f5693c29e6935b3b30a88316cbc8a68695b1b38a8a45693c292511943e2349a4e50c881e04c944a9108c829075a4f6938292511943e31088d250a98969a69435696cbba6c65a47273a28163cc9de1e488e620158df0c6a35d625c1e65efca6e273a4e25bf579f2398792277a4fe8eb549b526909516ad03e41485a944fc11e44f56e30c68369526c8d2312884d525c956423548f0f59e85451d14609454870a4805a6d39439517c81e76f545b298a5d1508c68619d97bd4fcc5822d599c1394cd5e39445b716da3ea61753db18f9b2e18e53d35e486aa61752c316d97d61a1980116dc66a1a7985d016c05a16d923729ba32a073908a8479cfd46ccba20de51af2b7a345446caea2be8bed405c74a20b96291b3cafa1d18b061d29a5916dc05a16d8a7a8bb908a84781ce405a2ee8b19ffe372820a94e87221b350171cd8a7a08f8286826807628a8a42637a4211b3c23e01d80ea03486ce2bb8afe0b382ca2fb836d1b3c26e09a92c201545b701686e216d86ce40598f21df88d289ba4d262588fa956501701681ce1b387368b185b61b8877e4058d4e69150173108a621cb865e4c098f689b90152ecc1022ec4f5f5ef86a25d746cf3728f05096c6ce0968f5d405ca624c099c66264ffb2a3825e385a1ad301c41231b4bb302a814916dc05a074a63229d9a9e276926616da4ea01645b70789be2702a33e930a11a0b2a695169c1d2499823e03a807e183405b01685b61698bb20a48c0629b8efe2ae889a8ab89de9c888221cb84f6148865e3fe93c6517939e3218da231296e13fecbba3fe8a5a1d4a3024e5911a4ef4ffb4f4911a5264c0701685b616982922ec8a6e5308da23fe9bb252188d204c8c82766a5ee19786ae1a7906a4f8942246082728f48e8e383808230186393fec05a16d85a60a48bb25168bba52587522968ffa13d85268c093b93fed45a2ee94c223087261978ffa45694221af90164f8515b1d488c22ee89ae2a3825e3869ac645e917e460918676f90424458c7220687c61f58782257a2120a34ffb51688c2530979e521a2ca91e93fd3e7cc160f34bb329b8a922ec829252ca2ae3bf8966277876e52394521d48526148872e4eca43e4f690d250683867e04bb30a4882252c49031d494111dbe6621db48233bf8735169cf9e20882921698bb250545a7169829252a85b652288221b8877e9698a8e0978e1a1a79ac645e91822f39dbe445890214893d537bcc4a348490329684f632188d23fea521169c29252a85b652288223e786e21dfa5a623485a650585223898da24f58c861ab8e9a240917e1c890c69358ded169c4f6386869e1699ac64f59182321911687785264eb4bb32ed8e2609c8a7a1c8a3d22eca6d28974bb7389827218e8bb329ea3d2258c0829c14903389827229e863a042840e09c9b3a6cf825218e482316d86e21dfa5a60a4948a2ec94aa2ed882236888d229689022a3825e386869e6b1917a45f91824618bce76f911631c881a207947a68a93f207e828e258812a05b87822258c763478ffb3468dde20d89212edcda223493d69be812e32186ae4468e9a2eb91823d4915a12283020de80c60624bb31b8877e0a488d216d948a96994aa75385a6208d23650545a710d8da246c91ae2a3825e386869e6b1917a45f9dbe431882237c8dee2ec8bb635590d63ea85a64fc830a1b0831a7b845a71a78e1a6b1917e3fe90c6461917a07e85a5753d3d69be812e3219fbe7f1a5f2753606b35385a9812c10a0f25e679968575786c1020525dff2b88ae638c494729d894687fa6ee91b5c2b2bb8b0a31a5a6798a80da0df4f9f016885116dc05a3e79bda16d598b2ee9015656c1e65bfc9ce8a0a3da24e45b75bf81e698f8722273a2ae6628a9229d89068a0893a0a18b6216da4e291b8a3e290826a09b9bb29088d768c956ff07989ce8ab96fe))) (q (q (ReplayFast.packedGroup 6 0x7fe8cc67fd467719a8675592d64a291617393a8771591d6f2540868e5b7459f181846216796d958ec2028af5637871887620c562f58d8d7735d963a58ba4ba425562f58b964529cca7285ca0b6331a0b929ce0be8328cf2835421729ca5ce0859f0929cde4679f83de78a49d72758a729d2653b082a2aa8b1897294e678b545a78a5d587220a493d69d6c9f2073a75a7ff8e0565ad96a8c167939d38202157678f073a2c60d685719e2d5165d4975e3ad805a5cc6787368a17698067839e08de2376a0cd9e0e0ea377a0d19dfceaa5d6677b4e687593ebc8c61d48fad8cdc05e2c887be247875e8cd8bc503fc06203fa2a285667771148c999dccc8222e8e12610910a9dbd05e728a28a2568e8d5a9cc4e31096a59dac20a170567b1af96794aeca624ae67670ea80559d8c3421c9675f1ae872d9d6e2c60d9873565ac2723be8e26956996a8986467385864a9196757140a5c5723cdba7235cf39d381220479cf19d4c9e68f5674f073a18d9d2ce7637e8dfe2e4a39586cc206035a1b19d1e0de7a183e67d967433618b4637e673f3848eaa3a3673b0f186be0f2673712c888232e623b88e9025930e4c2614985e3aa98599cccb4e1de45fb2fe85f9935c83a1ed875964bc3d231a4eef2178ce260f98d63b298e13afe4d63af8eee3b98eb6617535b4d692a24cc8ed64ca4d1364b86c933fcce63448cfe84b672f0f284e59c7e71e01a8072781671f772806e79c4b3f2cf806a1b267132ca86c9979c58e97967033ea8fc2003c30e00383959beceb239566f73aa98419bac1d298c5d632289d619b9c2aa6d666df06581a9926e6d292688f96d3db4e4db82a250e66db1e5880d012c04e00c812500bc04a00b81259b4c9ea27888f99a6c0723e0902e0ae8c4a1d6669720a8895935e4d69a58ec63bc99119a5d9023b2991d3bbcebe61a8eba6144ebf3af8eea3bb9909935e4d6615668f1afa53199eceda585665b10c8e7e8618e220f365e75d38fea03f8ad214e625f3b48ea63b3990964ec1120ef41fb09781fa1a3828d4e5cb266eb875a40b8f99365cb428974d774e5829253143bb1ae993a151862e16e857215d832a0c981ea3658d760ee8b1564ec6ba64e65df58d82a25314c2730983c9976c2a248365d30a8956d95ac9e22af47a3221888e1e88149959c9f237f6563028844e0c343c330983c1956ca7a66d65331478725949c68294944732ff84720e463af1ef87590e3c0f60e34cbf1868cbd1bae3ae1ba652b18c83668b865230aa909592ec29e53163e330a83c57fbe3e215e5643093834e1c9563f67ea2ed58bd62e3fb963d58bdb125908eaa2a6962e01694c55fdc20a36e9fed5f3d7ce1a7866a61157cf5f386865fd63c300f804a05262772958eda844621f228a3c1846c27284653073b793056d4c9aa6d45be327b9be116bc5ae12d861a887a2760f356733a99671921c8ba92e643f29da48564ec2ca64e57b329ea43d3ecc19e5ec4faf26a8fb1227c89e3eb531b3b093194c1ca624c162038808e05946c9d63be8d7e8a4642b25ba4295d0c13204b9741653c63618f84c21b6579b653979a1a8972991ee47a530455b1568be193fcdb63814bd32f48e05395ce123955ad73a6895a6b564fb3848e95935d86e3b09861930e4c261c8eda61a64c33b08eae619647f91e94b63b694c191ecec23ab94b1915d4be3b094ad390e4563b68e41915d91a3b09925891cb5e89147d32ee87d18a0c08a8a063431d4a341909c086183641f0bc8571900c6965de63fb27ba3a98f8e4fa15c63af23688e26064d172ee8d158e9e0da7d883de7f9638308281b18d7c3328d763570b5a5298d4c912243855d844ce16311a11186fc0ea86f6073977a07110fc3b210f6347817a0820fa9f45050c1429a3633740b90dd37bc50e37b420f070820d8c9c0ca90063033578de98bdc6c259e494736481e62518e718b5e2d645e62bf26082068af427b09ea42601562d78c786118a7c2d60b2857215d81a69b6628362289868d5514709c9bbd08ec1a608e411745181160f149330188b361b247d303187d1024c09224c5ac70c980c119dc6766b1626b4088fa9503cda28b54903240940d068c1be068625f3e086c9513c05a51356b315196b14f9c67e1a193e5884c2d60b4862d87de66262261eb0798d9225199551f1c7c687aa2d1877c0c6069823d24dcb5a2d5893586bc6965ca61a70a6942d85dd17e4318de973ee3ea73e9499844c64a395609b02a805581ac9ae94c5d4f357885572bca629155b3f11d839d09dc0621b241a309d81a1037c0de075823d5d1c1325d141b306c85c16b1c67e5b64f573d581a9693ca6e42259e329ba3d15acc6c6979564b8588831526ca5e5ac4ffb4088f91215c8c23fe425b27981d24998a6e592405b215825a29b966a0168dca073a32a4229cae3c2529f1aa99e145bc2726e949231d489213feca5a1d48bba526425b0a78259248c9ae2968921183c4169b345b70f4a421096c85689b825a215a30a01697d6) (ReplayFast.packedGroup 6 0x49784765cf4f7721aa53a3dcd26e00c805201380420a89bed21ac66247e9be63fb91ee21a883e4ac486b2a4997e498813207e8f7641a8f720978e164a4881e2298a6221a5be71989be63fb91ed6f9c6623fb8292466508f0a491a1198c29e0ad920620f82b648182aa463805200c80420138a9265f9bee19885ea6f9864648386e247e8b062be922632b86d2320a095255c66e4bf486b2a1908e25588694bfce1a3208e954a5c2721b451fb4bf92960a791f9250cd8a25049db2a499a9250c9da25052ff4bf907a47e52ff4bf82a247e63b33998c61289ca32289899d690c31a14a58e3584813263858472879a41328d8463229729327cc9e2b38ca119ac66a60262fb36e8f1544acb221ef806d21bcc42298881e228a2fa44a886d8becc42298816e610a2fa2134ca72ff8ca58cbcc768f26303360a50d753cece75361f326a8bba8c0606f921a37577edc866eac16e7005ad7040a1f2983576b3ae8ee65da56cf3a9a3b1435c2be2e290d55a6c9a645c563f58f9dfa08c9c2158fc22a0899ca5503cc829db523b2ee940d150c8421e994f220f854229a8ed248e9b12425829e53b94ca53d923e27085ce19e940e386908a533523b53c854248e53b3148882148ee6e64258efe20f969a98f88421e98ed20a4963e538a4d2536875281b454353c923a15093b242545438ca85414ecdb124ef829253d523b53c93b248e56bf1e188aa320a48a9a253b38ca96be4ec96ce8ee90955b3e32a9b953b35af82964ec489f296889d5afe32a6e894ce386883e53b935e21089c61e98a9a3b4923e8cb940e17593b34258efe8bd4d4b35c8d4948ed4f248e93b25af9b1220f90960a794ed5afc83e4ed53b34ec90966c4969b8ee935d4ecca9a58ba32a4ec88425a4c8de5a3523b0aa94f22a6962e29a90963bf87361cb884220f8aba13d865e22696d697192395a3c6829d554f353c968e0a896bd250c1da250568f5a6968e5b38a9a3b4805a53c568f3fb90960a794f1537dca24178c8222e9ad54e9c8a23108e129be8c829db91554e7ce122988c42234939d210d3a689b8841525c29e53d53bb52591794e9d3a65a48a9a3b4968e01694d54e9cfee425829e535539f2078c829dba4f5210c8426ea939d210c8425379baa4e890963b48a6e6ec93a6144a49e4eea7724ef649f4e88a9a3b4883e4ed805a4d75bab210a5215a7e2a26eb54df21090960aa93b1210c8425a752fb298927d210c9de8ab8ed292794f25368a6e3fb8a626ec94ee53a9baa53794f6210a44238494e245e8d5e4be649f0a4a3bb2a68ed24e88fee01693b55a7d39e0a494d548ec29253a4ed348e8ed23a8966a5a793be3ad93b15a7c2925a756d31d494d95a7d23a53d8eb653a523b48e969d5b1cea28de569f53b96d25b18eaa5b38ed23b190966c482924ed563f53ba5364d7523f53a94ee2ee94d548ee3ba3b452330328fad48bc49664e4ff31ff88f93b4ced25a78ff248b8d8248e923e927522f3b48ea258f969d3fcd23248b8ed2927969d3b4ced23a8969e3fca75a425680b081824d5a7e8065a7a801a01d69e53968030ab935d2c9c0662c967ff0a494e59fec1ce8d55ecb7b39d521199f097aedeba7b385fe7b2523f4928eba48f67f78c186dd48ee7f648e64f30208285227c7522274faf2968fad5b5c29253b4ed393c8ed25b08ea65af4ed33b48eba5b564f35aea4f25b367f748b8eba4915abf29b8ab93fcdabe3b88eb25b045430aa93bd006c2c20e78fb63fc90ca00685411e8c7a205567f35c897523b297699fbcb4e91b67eb2e080a21199f799f9c22e01780cd9f8cb762f090da5d3846a6eb66b72e08bc29ad81599f7d0c232666bb17a855d8a1cb821ef80662cc93966eb8c4a9ae406f01ba285979c19697966bf2e080a29af67db1fca17203b67d72a48f1587fc08a1dda1fe6224d9736590dd9f4cb827de565f01f965d43acbc643a80cd9f3c7a603b67cb31b8c6a29e8e2285867c70a795c960ec20a60e67c31288f859efc9ea36e966d9eecb421d7903a0ae659f207a59d8eccd5e368a3b19eddae26b6858e6944d4b3878d499ebcea298f4a672999bb193bcbea9eb57bb3bf8ab95e5cf028ed55433608e728b3a74293b8df9307c9e23c2483330788314fdd3f65e5829e55057a73c296694fdd5425e982924fd57a75e995420a897b99ecc20286357c3870824d5eed7ba59a8fee3a8805a5f067af27a88118ebc2d60b385b92c9cb268eb4ad32b48311003cb8a2ff846a00350275d3a20a0568ace40967ab7d59eee1199d857dec30e9ad8bbd71bdf7a1ef9c6d9e9c7be7a367a32d18c619e7e0e67d9846a7be63232978d5e8c841bf08081be863427b0df837a0bd831e09e650f3be92d637e873630ca50d8cbc65e539a7a2532a32e533a79e19b94f59e8e7a219e94f59e8c65e9e7d0963bf872d9e6c752212679761885065c964bb13f97618afd82e5619ffb016986154ac1627254677298a59d19cc67619c952a19994f919cc66219c94fd7fcdff2)) (q (ReplayFast.packedGroup 6 0x15d59bf9f1983566ccade2b88cb166ac8da238987d661c9069aa5947010804e05258df26aa3195e5c8d223898795d1c11205240ff2e280fd0e4cbfe11a83915cfcbfe11a8cb63c7839518ac62a67c4df73c58f1237d8e7d5afc12e5d149233578921496c0ca73952531ef9cf513fc4fe4aa850649444ff14484fe49646571778656161a6b9054c10222080b6054564719c96454e5c0664e5566f2d0a6994a7c8c24a7527b3ad927941bc50641b51a701c91a522cca6222c51c33ad91c14e7c0729ee53572cca4d54c0cec694948bf29488bd01bcb3a01b52bf3a9a41932fc4c632f46cf1b38051046c11a6ce52b7046a3e14a8c9c28c945a307d85a13cae3ae3ca529f26ba3414a2c02269952833ad9bc149ec8a28ba506f04d906d37bc8d237b525f3a99301495c6864a751fb36d8b9a9a743370cd85c947de6068b951cb08b80cd471ca7662251a72d0a779464cb36856508f98e949e234946541ecb369a449db0899df122cc8a6967487327b80e209043cf08a85d90f1d58e55f8d5e562413b2c18b0e0138aea1aea33a1519a9e18b8d9a15198de64d83c5014c87201489da68e83ce27688b2014813a3728aea9ba803201381ce04999c210887363a882a2417c05a4b949db014813a37289da41e9669276c05204e8a9a00c804e276805a0498f733a8a721276d08e014487322c805204e887241792b24ad8ea621a48b3014829e22c80524698f7122cc9da0f3c05204e88b20f38dca41ed1a641e8f050f3c3ce49e905f0a7805122cc0520f388b20a8928122cc0520f3966a0a4919121cc2a2014486f47292bd219c5467fb405301491fa219920648388b22c1813a65189ba0f391de2be922632b8c826fd99aa4878a5696ba441014d1fa219813a014920e651920622c874249991fe63690aa728905e48996be89b91f1014c3ce47791fa219920e04e8dca47192263c58f06320a49266a918e00c805201380426fb85d26d248672a483ce477813a6ad8a6e66a91fe8f4921e06992266c5920d04ec87204e8fee21983ce477813a2a491fa48999aa487920e47b8ec6144a77247d48670a788664ad813a3fb8871219c13a29b829e04e887247e88664958ea23bd92b221b92a9495c8728ed8139219c8725e5813b219933a219920621c91fa2c1804e2be80424a28cae04e813205399be76586aa49b997e68e413b2c38b122ba8b062be88664c896fa49792a248183ce4a091fa19786be1ae925649b813a36b9d624b9530f1ab9d954a2c86647e8c824c8525f219966d48aceaa4e7486f320886e4a451c72c18afa32b486721c91fa21991c62a688f2010804e05391fa22d8b062bea5da32b9da63209985471c1320ad91ed219ca9a23c8042013814e47e8b062be91c632b922a04c91f64839226219921d48acaea2c18c6222d9da2769922a976925e334851e75551c72a688f2010804e05391fa22d83ce2c18b0e2c48afa2ba8efa47191de4a281325be9da9471cefa2a688f2010804e05391fa22d930e04c920e47192254c3c8b666c99a9219ca522078e12219495f1ae820a7234873485930e485829e41e92ad0f3c95e0f3921625783ce21c930f0a8932921cc95e21c83ce41e9215470ce1a90b511b386869245c495f470895e4469a39470c95e41e887146ad1aa35791c14b3d3123579341472cd5e4b3511b1d0926625788720f391fa2c18b0e2be8aea32b907a0a891a64c8933a4c393323668f066518c82357a1553dddf527c583ee78c495f47e895e483921e3b391f64e79225257d20e0f388722578a6e47e803201380426c48efe4638ab647c911a2ee882205380ee14880ca7038136472495f3dd895e4634f7747e920648388b23b989ba0f38742013804249991fe636814e42c904289b91f244688f62eea3760589d9d257c2ae4814873257973e0a7920625782aa21c829e47e89de29b8ab62ac8ea2226920e4639226144866e32094de4428d1e2eb9a81255cec625548ab0aa91bd21cc95e21c829e483487325783ce47e8f764b29356485878622a8ec62558c82460906a04c88713ddc95e47e8eea6f391f24899af6320917e460904241a91163dd5bcf0a7895d68cc29e463593f7d99fea0f7a0dd5cfc2b625751b70aa91b559bc29e48152633579299468c2ae4a8495f4aa91fa0f392ae4ad8c82386a68a460906a4618c7222e91a225791ee097869e04c828d468e28a4a44f7722e89c22ee878681b486b0169291198c9ea59b415313581510f3c3ce3dd86620ab91a1198cf7647e886a0f38662294881e4c682ae46e48bf26988bd471d1fa2c18b0e2c48afa2ba96fa3208cae23ca1353ddc3ce21a993d198d1c60ab93390f3c66217a80522c383ce161855e2c1804e2be804232b814e8b181ce15ca78e1c986de2c1804e0bc83469cb466321a86623304f730a892a10f3c86a19883ce330d2a20a891ed0f3c86a17a91fa2c1804e2be80423dd8f7265f86c205383ce330973e23d926222da5f55cfc0ea2fa9a31498dbce66c9aae) (ReplayFast.packedGroup 6 0x29f9aa22ce873a1589a8634a82c60b2890e242897e2598dca3808be2358834a14c8bf24499a4a6b08b8a42842230179a7e088801267d85ee0d883462614ad300499f617b856e6b29a920179a7e28c8a126ae8e7e0fd9b492b0cac200499f617b856e6b285626a18d2a6a28a3228d863e0179a7e0b2897e2608a122b483620d2a2666509a4a163a2225e18f2239f8fa214c85e66b04ad300499f617b9a8a15b9aca25f89662b44ac300499f617b9a8a15b9aca25f89662b08ad36ac8e02377801267d85ee6a28a3228d856218f9a8625f8982073941e08c99420d19a4a171858e5e04ac300499f617b856e6b289066a48e466ae8a7e6a88b3a1ce8b5e38d85626a18d2a0b19a8a0b2834a14c9a4a6b08c668888b8a2fc8ad9261dab26929a8a00499f625f8982259856e1589aca3809a861718dde1639655093c982259824d23fc90625e89663d6880d017c8fe650801267d898615b99ca01783420d79a4a6a29ab20278b822b09aa21ef91ca3d1974e0c4858e1599a852b0c09e00499f615b99ca017890688687a615991ca67c9a85261c8fe00499f62419aca26183420d79a4a6a29ab22c88dde3d69ab22e09942027801267d9aa21ef8bc6436974e0c4858e1589a85261da8a23f9942672805e00499f6241822e0d0835e6929ab20278b822c88dde8cd9aa288687a643a48ff004835a67d40130049a891d6cb82958465701f8985194cb2a2e08bc117bca3692d45e71148cb514ccb8e14c43cf3e68f829c442775a786c9026c90602640a71ef9395004c01269282760f380a514cc90e2428b4659f43cf69f82ce0f3998e05e85310f3c1660d59941029c27669f801269282ce0f380a665043cf09d82da031837d09dc01269282ce243890a09d9ac22e8834e650806217b86e20f38c0a2c58b1a2d18b561b29ab26b28f8a377900608c85e50f3c01269283520049a4a0d3994201885ee6a49a828b98f8a44b901a4019aba1b8890e2449ab20f39aa21949aca3778e4654d86566a14653241a6fd0f3c01269282766b0834e65080626a49a828b98f8e40d9aba4d583cd17bda921c2801269282766b0834e6508ba20b3890e242897a25f896617b8c0a2c58b462d58b5a6ac9aca3809aa22038dde1ef981d17bc01269282766b0834e6509a926a09aba0d49ab217b865233c83cf6aa81520f346530049a4a0d39942018a2e63e48f322cd875a2b38c5117bc97a6a49a820049a4a0d399420d49ab2018a2e63e390366ae89062598e466b285ee9bf9aa220387be60645ef2418c422c9a6fe6a8427709d85ee0049a4a0d383526ac8b761d68cc61d79ab909dc276194801269287226a6828a1b9998d09dc01209d9a491d7c42a14a46530049a4a0d399421948982259824e08c9391194c65217b9a920049a4a26089661c2834e650824e08c93c2321943d1d6cb2a2419942018a7123e490a62ef8bc237787a61ef9aca9339aa1194c01269286526a6872209ddad20d49ab22ca8de22dd8cd62ef90de0d38f8209d9941194cc7617b8a3628c865e18e86521a699d20049a4a28b897a22586e7040a7c1194d4fe321956117bc5226a48012692849e28d8a3218e890e24485ee0c6855d17bda9a1b9897e2609a8617085ee16297790f3c162663422305e9941029db3a05b998d026c7a61efa4d26a840132418ad22b08f8e3d28f8a406801224389122598fea6a8807202685861639a860b5855e17a9a920299b3a650809e08884aa1c2823205f80ce6aa87a619483d26a0852a31b872244c88f9088c09a1639a860b580a66ce994205e9a7d029c0a62b08fea6a880726638d126b0801202685866a48f8a401897e28489661c2816e69f83666ac82226b4a37a3818de2652422312b87221b640a76638162650409b6a48ac23fa9aa201c8f8a4018f7e5d3870a0f385de17699ca372821a08c8236088808265080a669f83ee95e875a0269ab11d6ce360b6890e1d69aca15d8e460b59aba6ce8b466f0998d1d6cb4a8fb40a702683666ac409b3e390363df974e64a88fe8e18dd202680a602880ee3d9998e1e98bce6ce875a8a7875d0f3c70a0f35bc3243890a0288d120c49ac22dc967d6d2ce4653c4feb3e490a63e38f4a241808a6d29aaa3fa9ab292fa73265087a6018809e08c80cd6d2c08a241904a6aca6fe1dc8b826b287a63778bc53fac90629f9aba0228b8233c8bc22ef87a6377a4ca6b24ac32418ac22418ad1004c9060048ad32d08b366a88a7e6ae40130048f9a3e089062b0c6ca0b880726a88a7e6a09a91004da9a16489060048fea3df8ad28e183126ac8ac21b280720189aa292f99412b4c906000809e1b2a7126508b426aca4be6a84537028847a0c140130049a9114cdb3a65040136a6859225f89820c085ca28d8a32243891218e855e6a185ee14c85360048ad16cec0762428912040a0996a7da8268b83ea67d5a830fe83e26ae59d7675822e6545a67259a6f168ecb8a2828c9b89a8c9967ce5e63d151f72dd80621f091f50bfc2fe))))) (q (ReplayFast.packedGroup 3 0x261dbd26fa8dde6d1453f114853d196d0063e8444b1128659242c8822b148ff2dd8b223779ce914fc58e088cb8a0c2409b1638309017c44614f401300499f60bc801267d85ee15b9aca1589a8634a9a8a6a4805e69f82ca2418ac22b48a7e6a88b3a088864a0269b3a0d883466639ab2692875a3778f9a4338d61026c90a00499f617b9a8a15b9aca65089866ac88fe377809a0738232515498700499f617b856e6b289062b48a7e6a88b3a1ce85626a18d2a0b1805e69f82ca0d285326929ac22e285e63e6909a2fca245242da922b08222192801267d85ee15b9aca2418ad2) (ReplayFast.packedGroup 2 0xadb11984767bd4ad36a3805119ed4964c5867a2b4829e5324ad335385426938d8a0a78ad25388a5e61d4ad319194cd19ec1ce19e829e85994c919ec1ce0a79a461508ed253d94e219ea4a29d4917e210889a41089aa5b491212b1c4c264e4ac31608e664fc42231148221)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114353),(3,10505161318356519),(4,55399466),(6,276136600306751655651071498),(7,76837957073283278588868813130756),(9,45686405),(11,88227),(18,100012),(20,105667),(22,8812358572575),(23,10492577332614666),(27,22280832846357),(36,32935873173),(38,10351222444547111),(41,3699591022661129),(55,78469),(62,114368),(63,2003120388528949769),(69,2310066204542032763051),(70,54105771),(78,4548367574918590105),(80,3735818307338051204),(84,32132910735),(85,54090895),(86,20217227660815),(87,25010143807),(102,12527385520774),(104,49099411),(108,8668574685947030),(111,65352339),(120,55939717),(122,7507624615810182),(126,19661703626254),(127,7189647026187674630),(131,93843),(133,8315629300906029),(136,20218438509095),(142,5049280108932901896),(143,40183944),(146,17131724417160),(147,55390856),(148,4006951485453719178),(150,59091609),(157,1895033447044616708),(158,605560291594842807409910920),(163,10066995192540174),(169,7472301448931359),(174,39209687077),(183,14317174956040),(184,39217813541),(185,16447756654218),(186,32138419371),(187,151305),(191,32809247917),(193,20210785996294),(194,20217230548007),(195,20217228447238),(196,20217230544390),(197,10351222040579590),(205,8671255282409110),(206,8671254341561479),(207,15829952974470),(227,10488934797694479),(228,10492578540574247),(229,10492233332577802),(230,14317711826952),(231,10492234943714826),(237,8812267649719962),(238,7507628786544290),(239,12805221734026),(240,17273598859435),(241,4548368742997065758),(242,16105367230090),(243,39621773828),(262,62215845),(271,1792709036709028111494),(274,10351223251427879),(277,28641167508),(278,31871062700),(284,10492579215333419),(308,58531465),(319,26222877745),(332,16455825729186),(333,20211996053007),(334,21043474884114),(335,10351840919839271),(336,30244141100),(338,17347406783041),(342,2300843217743479924386),(343,16655125669522),(358,14311925762056),(359,3357093644141876775),(360,7589277871910710809),(361,109209),(362,3039051165852604074005),(363,25682597543),(364,4006810751191576243),(365,8811378329061421),(366,25549431974),(367,6795940444041697372),(376,59091664),(377,20218437193225),(379,108180),(381,16247773284397),(382,10492441772709391),(384,114385),(387,44911236),(389,29173310630),(391,4511425704497862283),(394,4006951489216804523),(395,25550480554),(396,33468265096),(404,12674084645129765),(405,31865277065),(406,160551),(408,34425138377),(410,6552966912048671),(412,12806295945791),(413,11689812225725485),(414,8776393657975340),(434,39217809924),(435,51207310),(441,46485135),(442,15420056707648),(444,17620153180225),(447,54104145),(449,15348110280749),(455,30115167296),(463,2292234983700726331),(470,20217631886863),(471,31860023982),(472,22280833894933),(475,17626198806725),(476,28506688132),(477,30654171780),(478,15696547383940),(479,7890111710665280),(488,8388201365970570),(490,13219821607055),(494,52529829),(497,158749443360238033407196039224),(498,3026854291336740506632),(500,3027738265770321285702),(514,15970888681608),(517,21035958691349),(520,34016166576),(524,32132142730),(527,66450145),(528,30244114476),(530,22829382801988),(532,8881875362824223),(533,2310108304884669001),(536,8880634633927695),(537,4548370807284133524),(538,3519571921148608543),(539,4547101281371875912),(540,13833189533829),(545,16383207118022),(546,14321487285390),(547,16383207117966),(548,16383207115918),(549,16383071587470),(551,3102076522762760),(554,17068642594881),(556,22831664241197),(559,4511584128113225),(575,12674429056479793),(576,3825607232395179032),(578,32132923023),(584,11971292707461705),(585,11969020535539732),(586,11970670340647444),(588,39220169225),(589,16317309628629),(590,30254925972),(591,127701),(592,33476151449),(593,67238613),(597,13449172698825275),(599,17137102843545),(600,46487189),(609,8601235780072044),(612,8706511870202504),(623,8741145934869076),(629,2365749661964581569698),(630,3753197520692457993),(638,16311525660298),(639,3405734601147296029246),(642,39489129999),(643,88199),(649,17281662946454),(665,30254931657),(668,8390129546748476),(671,62236869),(672,12393708111573072),(680,10492441102145579),(683,17622442811081),(684,30256771280),(685,34418833609),(686,34418833616),(687,34418831568),(688,9059457922320532),(689,13150429730447),(692,66422459),(694,8385296055686671),(719,39222266389),(737,25818655807),(748,45686409),(749,34006988465),(754,24755147166280),(755,213845),(756,9024343482675401),(759,9024618755359906),(760,8777570231616674),(769,33885086379),(775,17694787482304),(777,17273598334602),(795,66181804),(796,219935),(803,20430504478),(806,5318195852086909998),(807,12886153900104750),(808,3717733466524409408),(809,6597710726926195755),(813,20218436406793),(814,62758062),(815,16449637537418),(816,30115987520),(831,8390126304813617),(836,3912342493732356),(837,3396511017660887113801),(841,31869458603),(844,7895470617698893),(846,17351061132474),(848,307566286018196595468779730070),(850,66447031),(857,201515),(861,15485281262636),(862,4566420599288202402),(869,48470706692),(891,12956660215618093),(893,4638512759087151296),(894,34425137384),(898,64326293),(906,8847113526539938),(912,17350628012129),(916,3507191623460580272700),(917,6849983777409644604),(924,34426185964),(928,62223531),(929,3356741605425482884),(930,4546885149085720111),(931,13449243308649582),(932,13449243308649534),(933,13449243308645438),(934,13449243307596862),(935,13449173917031486),(943,33344815233),(948,45154860),(955,4042486458257023503),(967,153383),(969,203559),(970,1144975072032787807147140),(971,3027305320353377849926),(972,208749),(973,10351841726713381),(974,3479087575113048270856),(975,13219137355319),(976,32140254375),(978,207625),(979,207631),(980,217873),(981,26666383713284),(982,55675557),(983,4041640795969715743),(984,204565),(985,7498148007314492438),(986,215833),(987,4294123577359228424),(988,50682497),(989,3753199043803634218),(990,29039080084),(992,201509),(993,23397736074),(997,195425),(999,16311526184586),(1003,4088545416614408),(1004,3356988173729469572),(1006,1876493624525727752),(1010,213805),(1012,195373),(1013,7659993914521963534),(1014,221999),(1016,17411173080749),(1017,31860293291),(1019,65389249),(1020,31331558025),(1021,213885),(1022,188197),(1024,24459406960),(1026,211771),(1027,26268053304887),(1028,4547518605628076656),(1029,7297136859622022),(1031,204607),(1032,208751),(1033,26737793322511),(1034,8177645703238280),(1035,201541),(1036,8354875116201114),(1038,166693),(1040,215881),(1041,8883535525005460),(1042,31327619716),(1044,213837),(1045,217933),(1046,219981),(1047,7894716857499679),(1048,7259958248484879),(1049,4547982818469323930),(1050,217935),(1051,4512204749314607),(1054,20080728492553),(1056,195413),(1057,7444104811786046486),(1058,57767577),(1059,30104658456),(1060,3826102562920366110),(1061,25814925356),(1062,7083676930625537058),(1063,32801655444),(1065,208745),(1070,220001),(1071,31455797931),(1072,199535),(1073,215929),(1074,7155734524663464994),(1076,25684435627),(1077,7335878853892539431),(1080,20217631100431),(1081,7890181237817374),(1083,12674085459118152),(1084,3447165995216348298),(1085,67236577),(1086,51726997),(1087,54075014),(1088,4241138670512977038),(1089,2328566991811276797594),(1092,310057506563106747073982512),(1093,217969),(1094,605636407174237379393079),(1098,11407790846519817),(1100,34426176216),(1103,6838367111687812),(1104,14664277247129),(1105,65631907),(1106,17209454057099),(1107,6854100417667192924),(1108,17143959761079),(1110,8918513877615778),(1111,13449174318341663),(1112,16237696440345),(1113,7894105623395871),(1115,34006988463),(1116,605636479971047367548990),(1117,17139119786120),(1124,20080728492548),(1128,15419385610265),(1129,5232362018853),(1130,4547100932003129880),(1131,66181863),(1132,16455154098312),(1133,15419375140929),(1136,13449173781487163),(1137,30659676804),(1140,12674015933009969),(1149,1035020967604187580937),(1150,17625666899609),(1162,8744180424269),(1163,12805624387215),(1164,4088545416614425),(1165,115353),(1166,605636480077699454630968),(1167,8739491286374430),(1168,4258728515105497133),(1172,2180467588098120782405),(1173,6768205724679711),(1174,4186245950955882521),(1175,2292234987869616190),(1176,3825926647516031552),(1177,55937177),(1182,2292093695651254843),(1183,605636479972149027708493),(1184,1173551972242430659643),(1186,15966583992455),(1189,25819966619),(1191,5912987796862439944),(1192,1778637373695379850170905),(1197,27291900075),(1198,1182883855774270135885),(1199,26267918594670),(1200,7894518477127199),(1203,8881056499690096),(1204,34426188524),(1205,34022480065),(1213,34016176833),(1214,605636534156426317176397),(1215,6886012572810378299),(1216,13449173378826799),(1217,13378666515169851),(1218,8315621635815469),(1219,2198590285411224665614),(1221,65367705),(1222,2291811122908271675),(1237,11407237869474308),(1238,8883534312603777),(1254,22347263265284),(1255,5782117832741),(1257,605636533837975690445372),(1258,2365440418530687476269),(1260,34016166575),(1262,6903813594524716570),(1267,6849983638754591291),(1268,4041993185411497503),(1270,8809312306156698),(1273,6132534844603928),(1276,8883536061876372),(1277,47767606),(1280,24467534455),(1283,3811562971044455161421),(1288,7893819194637855),(1299,1847417107871984270872),(1302,13378874284209709),(1303,7516303142908893722),(1311,63822508),(1313,17205015961261),(1315,4617465059608910379),(1318,23381431069204),(1332,67224280),(1335,14539958841024062),(1340,33868019756),(1354,8315624722817039),(1360,17626208502946),(1417,2310319753499799065),(1418,6836921314907270),(1419,11980299590700),(1420,20434174494),(1421,2208392868298450875530),(1422,2309849959598020439684),(1423,19899906073),(1424,7613112775422614),(1425,6768205737000494),(1426,4511848055746174106),(1428,17350652953264),(1431,31862131337),(1434,67224217),(1435,13835238180424229),(1436,925417295729187999923353688),(1437,32799815351),(1438,34410428079),(1440,12118159069319),(1441,45162121),(1442,8530729728574626),(1443,2292093695784419887),(1444,4476745497739823),(1446,605636479971047366762558),(1449,7470923438663757),(1451,11760322838567497),(1452,25146777261),(1455,8880641364999695),(1457,30256771201),(1459,2292234984105475128),(1461,17065547159577),(1464,12599332522120),(1467,2328006850205146471982),(1470,2236279510273802961521),(1471,15490523146372),(1473,64327877),(1486,24275188479543),(1487,3908494740427785),(1488,8739903875595791),(1489,23398784646),(1490,7259954762759695),(1491,199463),(1498,11974534808110),(1500,17072540680750),(1506,4406374609231892),(1507,4530145099213014178),(1509,15420035998280),(1510,6767929756515871),(1511,8178472619974345),(1513,17350653214873),(1516,9024615133836972),(1517,8811378329097365),(1518,17416284381377),(1519,30254928020),(1520,3897946999360131204),(1521,50691247),(1522,17341768331895),(1523,7261199774809631),(1529,3465313213546520095),(1533,33468270233),(1550,16930138054297),(1552,6633810856246811184),(1553,34426181787),(1569,8883534295265392),(1570,30657317508),(1571,28670538324548),(1573,59091656),(1575,2310249455769659924),(1590,24206461151824),(1591,11970670339856969),(1592,27681939471),(1596,15489718126728),(1611,31871060013),(1612,14321486208139),(1613,64054445),(1615,4620001647718856749),(1617,51207311),(1619,4510367901828068495),(1621,66443477),(1622,30254928004),(1623,4439367835568381575),(1624,2125489689980095513754),(1625,13449243308617247),(1626,34022458043),(1627,8809174867991194),(1629,3717733458185305615),(1630,7893273883762734),(1631,17140997254809),(1633,17209721459866),(1634,2292093695784418351),(1636,32810296497),(1638,4041356228623131182),(1639,8916931445363899),(1642,26869015116),(1643,17347423303744),(1644,62769838),(1645,17626205108411),(1646,4042485216860192271),(1647,50396236),(1648,8883534853916820),(1649,7985977137737),(1651,11977615498270),(1653,7434091262669337),(1654,10492439491008010),(1655,21041730053650),(1656,59078292),(1658,8385998717784711),(1662,34426185883),(1664,17618138128045),(1665,34022458029),(1667,8670639898856598),(1669,10317282419199076),(1670,15969947824776),(1674,25952084143),(1676,26212336152),(1678,2021525393109437967),(1680,13218747865255),(1681,32808217236),(1683,59078297),(1685,605636534014242895994942),(1686,6777925769435049497),(1688,8881872275824705),(1689,17209454072986),(1690,2198916836179791387780),(1691,31870273708),(1692,150281),(1693,605636461217432907840571),(1694,2199422119911302156368),(1701,64051860),(1703,8318034482592301),(1705,59091652),(1709,59091651),(1711,67224272),(1713,6979101507784839),(1715,32808217284),(1717,27694553231),(1719,25010198699),(1723,4294230028402379918),(1724,30247039636),(1725,26267917517371),(1726,16383207117454),(1730,34022474448),(1732,34016166553),(1733,4477021459884564),(1734,557184628139986178880128154),(1736,13449243306257967),(1738,2039292057778137096),(1739,22827235056196),(1741,6849983638351935547),(1742,28362481289),(1743,5372203513187933706),(1747,30115180568),(1748,23376050819604),(1750,11840168155160),(1757,39620463108),(1765,64078549),(1767,17337741771288),(1768,34006199983),(1769,17411578093210),(1770,9776435061256),(1771,20217631100425),(1772,30256766665),(1775,33603536538),(1778,62217387),(1781,57780890),(1782,109243),(1783,8914999500674182),(1784,27017947271),(1790,16383070527115),(1793,12806293366930),(1794,55915673),(1797,12806295726226),(1801,25549431983),(1802,62216355),(1807,16383070510219),(1812,57750681),(1819,1921998196476869644842),(1822,27295045803),(1827,17136700190358),(1832,211839),(1835,1797563733255743338486340),(1845,13483184410630670),(1848,9024618899032796),(1852,17137233380505),(1854,4477021452532756),(1855,59061396),(1863,605636407630808374082574),(1867,66181797),(1874,4257390680574286350),(1875,4406376756714057),(1880,1182883608859946286094),(1894,8175373657131144),(1901,2183723905202792456),(1903,7516303142908367898),(1909,3176525669672703001),(1915,4402422453604756033),(1918,12113722505224),(1919,33888783034),(1920,4402421487757457456),(1926,45686406),(1938,3428939870628241453),(1940,8174891812573229),(1945,16800081865892),(1962,2365368574519478876717),(1964,4403828452479785005),(1966,3212767088782106662),(1970,3176526907431739439),(1976,4619159425838522436),(1994,4617890172271352362),(1995,8316592448919611),(2014,1108825958437524884998),(2030,49897537),(2034,34405941313),(2044,2199422118674351553584),(2046,2290859540962918826015),(2047,64828052),(2062,26222821401),(2066,31455795371),(2072,20288368570934),(2074,6777926045398510136),(2076,25550483092),(2078,4295746323640277048),(2116,6849983638355867181),(2117,30120388673),(2118,12531010440324),(2119,25012287129),(2122,31328406148),(2134,20079520532996),(2135,3898583485611839620),(2136,17209723298955),(2137,33468265108),(2138,6886012574027243039),(2139,33344815224),(2140,26895266436),(2141,6904026559683809368),(2142,4566173758381447842),(2143,17075374771400),(2144,6597218146119605291),(2145,17418838718651),(2146,15489718391438),(2147,33460399252),(2148,17205419663021),(2149,8914727983733402),(2150,8386962402400910),(2151,60901000),(2152,16104159270543),(2153,6765857840594975),(2154,28360124552),(2155,3464895261824546335),(2156,52769415),(2157,13353362459780),(2158,7259958248222735),(2159,27017948308),(2160,3500503713500958852),(2161,8425243860378778),(2162,14176625635343),(2163,8777707393747080),(2164,20080191621636),(2165,2125489689979423114394),(2166,4313548934653516954),(2167,40118793),(2168,25550483110),(2169,217929),(2170,129749),(2171,34426189036),(2172,3470298135244044544585),(2173,17626198805124),(2174,32805857940),(2175,32808995476),(2176,4620463863257198246),(2177,25550483114),(2178,199467),(2179,201523),(2180,49903267),(2181,34022746348),(2182,28506688165),(2183,11759356201950734),(2185,32139498158),(2186,17205419664531),(2187,4403832713893959722),(2188,32677678254),(2189,4439367835581750919),(2190,3736558744915471),(2191,66431641),(2192,20493313791503),(2194,23667756168),(2195,17343117850688),(2196,27221518742572),(2197,32806906516),(2198,4293623424367744527),(2199,30098651769),(2200,34426185915),(2201,8671391777107093),(2203,103065),(2204,8777913827689634),(2205,13378666520409645),(2206,2365587066995849880141),(2207,6903670653176275990),(2208,17419639826629),(2209,1967268544432590345),(2211,5642525049866978338),(2212,17625670332599),(2213,16449771231375),(2214,66401428),(2216,151333),(2217,17626207217372),(2218,56716953),(2219,34016178369),(2220,66181809),(2221,4257602202076471341),(2222,34425137305),(2223,8738935626842176),(2224,12393710260369481),(2225,78472),(2226,25953136304),(2227,34426189044),(2228,6777925770116633144),(2229,6903811391202546714),(2230,33484826825),(2231,33484280503),(2232,17625667169945),(2233,39203129860),(2235,66401433),(2236,64072345),(2237,34410426031),(2238,17694116118711),(2239,3029438581263),(2240,6638217434715185744),(2241,66418324),(2242,66418329),(2243,17411710999705),(2244,45159561),(2245,13449243309403679),(2247,213819),(2248,2292234983697579068),(2250,59076249),(2251,15420998884463),(2252,66433237),(2255,55930521),(2257,9023439901847597),(2258,26759229106),(2259,2310249382204698132),(2260,28368792755),(2261,83604),(2262,196465),(2263,25146777223),(2264,3627731020778377862),(2265,34426176153),(2266,34418833561),(2267,26749511816),(2268,11979542804607061),(2270,34418833624),(2271,17626208778349),(2272,8668574685947033),(2274,17626208514231),(2275,14539958843371039),(2276,34021169307),(2277,8918925657080994),(2278,6795940444041689148),(2279,14868009003144),(2280,195405),(2281,4403828865601927213),(2282,8670227180917398),(2283,49901219),(2284,17693851112676),(2287,67224265),(2288,45696655),(2289,13449243308358715),(2290,16385354601614),(2291,7753916700240006),(2292,57767572),(2293,59093200),(2294,32935873156),(2295,8883537141147848),(2297,13449243309435966),(2298,26267918594622),(2300,4510276845343252),(2301,174925),(2302,8669814459806358),(2303,58798192),(2304,1774244517161117179423),(2305,28506688137),(2306,567737463705964634997794),(2307,2365749485080650286242),(2308,14321487286926),(2309,26888712329),(2311,46750356),(2312,8811378329081988),(2313,87717),(2314,34425131207),(2316,13449243309436014),(2317,13449243306260015),(2318,66415769),(2319,8811377792997524),(2321,13764333998724),(2322,33481394820),(2323,13770376155782),(2324,16386434632887),(2325,8736186984088088),(2326,7516516383606217261),(2327,30256767177),(2328,45162116),(2329,5660923447027194394),(2330,66431689),(2331,59871429),(2332,13353362469524),(2333,8811378329082005),(2334,8876924473491992),(2335,17337743098392),(2336,8811378329094828),(2339,33885086373),(2341,32140282028),(2342,8776881688381576),(2344,13449243309407287),(2345,59877573),(2346,61188293),(2347,7614420870335624),(2348,4088820295309897),(2350,8737697602503217),(2351,31328406153),(2352,17347423306304),(2353,34021169300),(2356,55677125),(2358,29039080072),(2359,16383207118025),(2360,29584632453),(2361,29175936695),(2362,55939225),(2363,17139119787144),(2364,57750661),(2366,13449243309431870),(2367,17625667194584),(2368,31452649643),(2369,13449243307570735),(2370,11689816658844234),(2372,34426180325),(2373,34426188520),(2374,17419503764151),(2375,3500820990655270020),(2378,17625654321817),(2379,13764332950150),(2380,25953918637),(2382,25953922713),(2383,34426181861),(2384,52784793),(2385,1173552080064493678647),(2386,34426185876),(2387,17350626701337),(2388,17350634043512),(2389,17347405463577),(2390,34426181819),(2391,33344794744),(2392,20217229233679),(2393,17625670871193),(2394,34425127632),(2395,30113607738),(2396,15417630310454),(2397,605636479231831417322551),(2399,4617890167421950501),(2400,20075361097253),(2401,17337741795425),(2402,8881755701790),(2403,14588959565855),(2404,30104674400),(2405,28494068820),(2406,7332601490144943),(2408,11970669802986004),(2409,15421656855129),(2410,4041778441222406202),(2412,605636407631978352910398),(2413,24467522102),(2414,30097850393),(2415,30104681568),(2416,4620003846742122541),(2418,12806295977535),(2419,16240626391589),(2420,24997577274),(2421,17337741787678),(2423,15416561785900),(2424,17411578094746),(2426,7891762054217752),(2427,11759150178277902),(2428,32136864399),(2430,15969947823752),(2431,605636407174237379394619),(2432,13449243308357151),(2434,2021314014958602756),(2435,27694538374),(2436,17074032593096),(2437,31863707274),(2438,14588955633694),(2439,8671741968485551),(2440,29712021162),(2441,1211263844870033907473058),(2442,8176541885345924),(2443,14539958843403374),(2444,55932564),(2445,12393710260367437),(2447,67224277),(2448,6836921314120841),(2449,16448965925035),(2450,8316592178887725),(2451,29175148198),(2452,9293624854711300),(2453,16655125669525),(2454,1197013482093740928878730),(2455,26276509055609),(2456,34426178245),(2457,189281),(2458,7895888303269919),(2459,4617676165844065837),(2460,8315629300946052),(2461,61180553),(2462,4548363029615788574),(2463,34022468292),(2464,33885641444),(2465,30239173780),(2466,13449173917819502),(2467,25953132205),(2468,20079520533001),(2469,16386830994574),(2471,17625670865049),(2472,8346679073872457),(2473,32941099674),(2475,16383071558791),(2476,27686409353),(2477,2021313873753951759),(2479,2021313873754738191),(2480,8883537143519956),(2481,7894104549654047),(2482,25952083629),(2483,45176452),(2484,65385169),(2485,16311526185131),(2486,8178677567555720),(2487,18973426985476),(2488,2069391371005626440216),(2489,23125328428),(2490,55932569),(2491,16317309627028),(2493,6633775671874722352),(2495,64334021),(2496,7317582353863300647),(2497,46487172),(2498,8883535793440916),(2499,30244153476),(2500,39219120644),(2501,17350656381640),(2502,8313696806793753),(2503,13491067975685),(2504,67207853),(2505,33885099717),(2506,2180757723800306004076),(2509,32132915855),(2510,8246431608559242),(2511,13449174319686254),(2512,34425133797),(2513,4620001234596689965),(2514,1211263826925866708993186),(2515,65352342),(2516,59089049),(2519,34410428087),(2520,25953914533),(2521,1792708966340283141252),(2522,16930540709017),(2525,3377775690885187002919),(2527,2328331109516158746670),(2528,9023997977327673),(2529,1182883714622579308063),(2530,4042028999159365678),(2531,46752409),(2532,8777563775788697),(2533,8738941802938417),(2534,11688644666497609),(2535,4620071603609303087),(2536,33885115625),(2537,1921997983236976035849),(2538,4185333223974271023),(2539,59091585),(2540,33460398227),(2541,7436158243466800),(2543,34425115319),(2544,23800389258),(2545,33069121),(2546,8354394077223051),(2547,10463783487561),(2548,2165675699790695942),(2549,34559082176),(2550,14388847512708),(2551,7011549311978216494),(2552,1035020967602979360265),(2553,9293629689696774),(2554,2165675699789909519),(2555,61182149),(2556,7894516875190318),(2557,17411710999700),(2558,83609),(2559,15416273426457),(2560,11840176543774),(2561,15416288133164),(2562,29031207047)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32526,get4 s32526 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32526 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b8a3aa267a7a25678c16146831a23084e621fa0c1891c0fe59a92c282786d288c805a85b8dba859967e15aa38188cc29e60a622b31b98ba83761f30a49465847c8f262988ba8305eff23e987a237a0c161ae0b25f7d3764df87524dc57db0a4942d464c6fe23ba0c1395d7de57d4abb424a0b11cfca62395467355d8c42563466b1cf867219a98691cfd586584866e55846731a1869e5f640ff8479efe03f9fea98f8a6e8ef8aba8de89e21cf91929c5a0d23378671464ca6e8ef91922ae473f888a1f25619612583960a558873e57a61f301698620a594ad464e0de7fa8cd219ce0e643385fb05b9d9103fdefe84780fe8aca0dd03fca6e98fa3be934a0b22ae98a22cc83d2047840e1089f667a1807214691921b58f7e827a20a19c85fa1619d924338bb29f0a0e673480fe7be611f7bfa11e841e106837611f98fa3be934a0b29c898a3847a2225a9875287c98a1888d46a0a495bd87ccc4e5a98752210611f84785426198c4a0a495c5847cc4231193a20a494d97bfd3967bfa1078ac8735825c16e07e5b375809b3656e5eff4e5a0de9c898b96b4d5fa31095b962edefe6419ad262e603f2c7a7d17bfe11e5ad8c425a557e31b5945e827459f7e8a03e841859e7bf57df82596194bfd56a4039549424d09255d4a873868a8645e92fd5f4d7d25f78d5e5f861d30f4a18639f8c26085615701da629847cc4631398b1846c72294a43373708335826c6a6928586761994b23139469619cc46312947160cd8663118c4a60c58676198c4e60b583f04b9d9154dd5366d4574b1189f095c5c12e5d24dbf3208dbd470c8a24704c933248c863209715324d83e3249721747cc922298136747609758796125729d4e56b60731c89fb537ccda61738df181bcc7670f5a7301880ce69c9355815cdde7f65fef353a6a1435d0d63ea5f7b2d086c94e9ca624e95c1f707a7957d0cb8a9dd563728b963569ada8e69a56cf26b96cd152c54a9305357018a1d1412c0664d54ee3022904909ecee209e5f2b047a7c9275cd7e27552a323792a1365c06a36553a73ac93a558ec98e58e56372859635795c2728475e3b3b3a1f1788cb2a9af5ddf17385d64d95ddb2179d6f1209a395d0d742547813657655b71d1874a56d58fb8159f3211d9d6d5a9d8fa5a994f13a2ce8a5d9493724189364195ceb22280516f0cc426f043af600975e0e196c10eadcea15d433b0eb83aa2c5805637083390bfcd8e0bf5dab36ea769767e2da7675da79a588ed767db52567583b32e81563249d955e0cdba60e54df22e8c82537978173dccba0559d5d73ae37215c5a6389c8e013b8c2ce0b28369152c54a6988ee23ac9909633cc4a31198cd735c7525695c1f144a4b9703e09e1bda05d6fdcb5a2025bef754a25a7c25be77bb8cee7bc5bcf8fc95056f0c8ca3465b4f32488a673592bd4c0cda24c051c33868a8a4704dbf228a5ed170cdbe17052df4b7a1856d2d2fa5735ad331294f127fc9fe61052fb3688c423848eaa4be5acb1418c861a989fe34658fb5a98c4a63e5ac38f288f16a6ca3a28f8635662ca1628e8e75590c6ba59058af23799892d4c3862d4567f36ea5652d4da4a7d948672d48b6638041d701581d621955b72258051518c13675752df15984314b6d5b64b682a262b52db56d8292518966a6a6967e2a9829251892de4b681ce9a182068f35a9b0a4946207398e78b180769c3567f0a4a752518443f1b1820e59fa07210fa2055eeca6a5ee56ef04686294bfc69e4bf53bb4ee98e632297754eecc865bb51c3470881e4ee92816a4c2d20b586be18b4a1f287863d3ddcf766a683e26a45a9b6a69e7534dcd363715abb72183e27165ab377a83d67775aab7d7845e7515aa3389863d6a6cf760f69e4d6a4df520f59fd5523df2a6a4948e7fa5a9395f83da7965a8f1d1874a2218051085c2166a39a920f683f678e5a9379583ea7885a8f085a5ce0fea2b56a2c55288a5a870429a833a08c2639e5a7f459953e55786925815a6f042a739637ca5a63749032409409692e6d60f08e7967dc0722d08d11517d9f69b195161a696052a1ca86517444f1139ec13a1c10a3a159f79b1955d67cc8c29e659d33b0a635672ca6a699a2ad663d98e089822a717598f7078232776596f26e8a81652cc0a889594336e85c964ec5261c9592b09182027015643939820a590a1e161dceda91e581b15c9c060a1803a84657872bda2315e0d10a346577b389996d5b4c9ee86c962a091569f8d6984159fc5460cc85b9307cab23078ab9591e64208f5537877929d525ca5e3848eb21758da2357a39a81a53976d393960ab829256053970aa9b4d19cc67259193961a286a25545397900952d472df427d18dd67ce512f29ea185449e3968b3512325fa1c689c50eb2f88df9433c88223b50a32b79a6d40dd8921d498e9406ca6a6ec500702c814926fc9be96989a626c94a13fadcb671886067274f971a295153d1cb8288e4f2324d8c61358cf963934b270288b821139f79) (ReplayFast.packedGroup 6 0x3b8a0b2019a5f28398c0602785e63e98f4a2f74c070d29ef908ddcd203f82364ec455b0599d910b9c18283042378379e8608d83e67d9810a0f482e68398b367348a9a15687a6301a0c29c180820229e1682c8d328348d963294d339c1808a82c87a604282e683987e223c885a34c92b6009889534ccbf610d84961239d927be9a3a282966e3e64c070f99f660f4889a301816a7644c0704282e6868849630aa4de6b5455b2a6855a23ea0c120bcf8224c455b04282e6156a0b2022a705156c55a839a0de333883a61f42377a18b367348a9a20ba0c241e8c063e48ee2429a0d234c87a608d4d338308c572a688f9301e0b28308b367348a9a0ae8f8e3e48f4a42988fa1e98c060209e16315a0d208dcca6839a5f208d4ca733190ed315c3527bea05e027a7e5301e0b28308a9a73488fa1e988f21e48c06834880e27ba0c22a68162764810297c82b60ab81268398526331943d301c2ba3e38f4a0188c060d49ef9301c09e2f7c2ae033482f7a18bde82c808a2cd9cd241e8f923cc88ce238a70620b8c552f7de862cd9cd2018939a4124b530d19ef927ee5f20d39d927be90263df82b9273c41230197b2991a6d66fe89f920bcbfa7d9482b31198811dbcb5a91b455b1f087b6834a7ee82c445f31a8c16523438f1e983660d387f28349efa8308cf219442370589d9107cdcd204981660409d9103fc38e03f845e59e81f28ef8235117cbde1cd838e8ef8bde7fa84fe03f838e29b82726e29b92464876e07c845e8848b5227389e236e8dfe3818b4a2f58e2a291863620a8559117d19213f8a6e09c9b8a6e4865e32989e295a8dba37f8e062d28bd61179d928f0887a6c6445f2d282726e29b921178a4618a8e2e38a9f6632c82ce2b6924d117c2726e48a3a20a882e58d914635ea0e69e8845e8378cd25c84ca770789ce55c950256198ae564476f34c876d2d4d5021419585273cb5214189cd2f7c0fe0e38a6e3298d322f78d3203f838e329823759a8a6e98fa37a93489e208da0b134cc1f20e34ca759a9b8a6e4a3be149a63e93497b282c8c6e628a0dd2f7caae055887e764476f1b6a09e5e6952e54086a656444732ae937107ce3be07c439360a984a1d498150e3c0fe40d838e7fa94564e584720e4a09e4059782703876d0e4dfea03f944e0e89f6610d8bde21683d217a8ca676484da133a0e67be8bfe0e48b8a9c08fb64088f267d085e633a9711329dfea05d81665c4447357e8512560438f51390360e89f6610d8bde21683d209c85ea147939634ca09e865838e12c84a28399efa2e284723f090223298fbe405868608299421db4fbf5809ad210aa0dd0e3d44e34ca19228e83a2827851e7d984362f7885a0f485ea764a3ca03d838e1298fbe7be8f4e028813e5ac901750893d134ccbde09c84aa12b9d928f28a3a4518a162f79c0a0a18162072901673480d634c5037515939609c9c0a5c99d92009a26e34cc8fa85ca0c282c8d3240d98b15c9d4564e5817205897138309cd203a88f9515e722513db8a6e497b288a53b305e9fe94e9c3d204952c3083805534cdefe23097952f7c8f28308bde34c98b12f7c8f283088d28474abb513945521fc87e04b997521fd57a04d95011dbd82a016985508dc76e42441f398fa4d282c966a0a782aa5f740ff03f887e07c939620f80fe21f81f24e582360a7876f0a4861108dcaba29aa63e2ad82361dba0b22f785d68174bdf5709cd657b4abb29aa63e2ad876e2ae4b537fe982d273d7120169725184d42e016944108dca6a98f8ab61db986907cc0fe07c883e03f81f221f82364ec82928ef94d2273a4d282c8902184a72229a8e362d48541184d3ca01693dd08de3be53489ce934a0b281797de08c9cd29c8a41507cc87e03fa59295b92c207ca2f608da5be95c900e46091160a4908e8c0423755795fa56e960654f9202481900e46091162f7a302230959d07cd2c2517a09e1b7a51a81787369e2823696fa56e9648e1a90d825e45e91868c78c7218483864e981f208c828e73484665e8c34e7be53a79c893ad08dd38255795fa56e9606579822a08da43645e8bce9689b52353959e27aa2914b0d2c2367938257f93a68bd953d4e9c5d281752c33678a7a55795164b09a4a99b94e54b0d5fa54585061499fe9367e1f2016a55d21fc0fe8d9887e03f8d9e27c93a64b0a09e8e286d1367d3a6367a16d4e9d582557960619ba09e1b4820a4e989728aa53a756e95fa6e288d283088fa8fe88f1367c05a88c487f03f9b8a6e4a72229ea2ee8b18a420c6c07690840ff367831a03f966a581960255795fa6cda22a6b49156837887e728a2b257fa65e1cc4d9f0c680fe59aa22a21f8d9e01699026438c428414d9f21f98be5fb98b27bf98b6980869e27b91868278c72367a2aa1b74d9f1b0851e5e8a0967fa487f1cd872e147a11a1b7431b89180fe6e29b9259a9606560960255795fa56e9b3688a97e238493a66b4866e45595d2837a09e72886d28fa8e963a4820a57f8c7636789f2)) (q (ReplayFast.packedGroup 6 0x33e8d068315457515a0be332a0b9515cce233ea0d513cc6d213c539b4e68eb1513c35a508e42a93b53d37a083e67d74dff37f9ee94ecdc4e7319cc272e9c027299c622cc8de29fa539f1efa6b53cccf3282a524f4e7a0a61f09cb9464d24e464539f1ec87b6730539b05c8ff94b0cb1e2ca9e7d40dd036831524f4939d361189d45493c47a11b9ec1469dc3673183e6718519375e9ee61199f4944ade2a78784667494eb33aca0b9404cada040901143be0ca7d58476761507b05881720b7504b7d29e6e0f9a091365cd967bc503779e83e67d550275af9521405ca1628f901393c81253fedd8a3f0dd260f99d453efcb2a68593553e1ca0e7864f474ad81121e84adb2b69ef67b0847674d4adb3d18ada11a9d8d3d1df5e1209d453ccde720f99f4d3acdf520f99e7537fe0be1209d81365de1e0f99ec12f2cbca3aa8ec65114c9b5a992d92f7c7360008bde3264d332e08bbd326cb520004c575be8ba9314c3de7cc4b671a486aa558443b0b28dfa10e8e05113c93e3d644435f3957910ecb66448417705d9d4610e9d3505dc44211341670598175301e1560df4c038b193952f7d2d21524bcb50f8eb252c4bab4aa934a3b293212dfceae9614b531cd8ebd02cc14e02c995d2b3cd823af49fb65e9765273c96e22549a35d8976a5d448eb35ea272381896e2ea485f39c856e8a640b302c814d20ed8868979012648400f882800d0ccc3324b0482705e9ba9111daaa11184427634177700817672f46531e988ed183cb762e29eed17ec16e762445f2e9833d0e5c3967f543cf1e98775060c18282e439705a9d51059c1820599d810e3c18e06a42ef2e28c9a32d41930589d5103fe5128e5a1ed029c10a12e8f85019c49a3088021017c0723444023103a501000c0fe0198022000805e0d69e85017db926e2800210a802201d8126029a0d2043810209ba7067d9805e83081928ac82364288a7a904a1d9064e0c2764a0e6336885e2ff847668e97a1029cb467ca405f000842a00880760498102764a7067d98a9a6e29b923fc81928aca0d2998a0b20d380727be8b820f38159000c022000842e2d780766e29b920294003008805e8309fea01d800204981022df4003008805e8309e867fa80760f4841e0479f660e3a0d234383961e982ee82c874229f8b5a47180021179ef9000c43a000445f0b380ae86d81ea0a140032ca8b8219490da437974e3e0830e000a1590e5d65e82c87b20bb438f0f482361e9a67682c82ef23391a5017de867fa807630c8a9a226838e9b381267d9948e03c81020179d92839844292588fa31ba6621e982ed0e3ca9a2268c320f4841e7d9805e839a5f223e9d921e987f211080f60bbe0b2960939e4698f7e29398da88290ae0e59052300884d017cff28348b2a01787a61fc91d282c90de3e0a581017c4463fca0d233788ea597885a82ca1823fea581008db8a6e4805e00880862d7819310a80a77ca8125008c022830817e73440237349e86018805e10a84f630c8a9a6e29b9222688fa23ca2b242887a61e489ce29e9f66064a0d22ca802231da5f2302a496764a66282c880e2688cb210d84a67bea6b60298d1a0b9e66698d402373480621e987926e49b8a273a2b229e8192834842a0088b56998a0ea39da0b228ea3ca04081260209e1607ccb3e40e9129008c79210a9b8a6e49f2a31a81269a58022020808a052a5fa21c85224e5419310a9b8a6e48b46925845a839903209f83527859efa9e782260278cb60bb80cd017c05e021842e07c9fe9017dcd27fa82e67349fea7a180622a6805e8348b2a23e87a61b28b2a3e490a605991d2764a5f2839405f7a19fea2d1805e0f4845d017cee282c8b422a688fa1e9889a30ca6924e791a63df8a4e636974e88290ae0599052764884e97c8826839805e1799f667be84ba6f2406703f8066064835a7a1a0de2a685fa34c85fa83080769c19f660f987a620ea0b22cd838e4378f820b845fb01da7067d983e62cd8ff283488fa1e987f282c89fa0aea0e63e490a6329419301980fe064a0de7fa8a9a17ea0c234080761839f6664f8bfa2b387a60d8a0d22c78bde2d44acf2a68d3217edfea01d860e64f88fa1e987fe30185f9064e0de7fa9e8601980fe31581922b34b7f05d9d912decba212f82e92b3dfea061a0c120ec83a46941931e983f22cd9b866e3889a1fc87fe82ca0d201c82ba4e78cf63e28f9226998da3d88f3242990aa42c8bc22f290c62b38b7a2df8c52421978a81a821e06481a9315cc5634ce0c208dc8ce66a406708d8066734a0de0d7a0d210880869c181267d981022fe9d9234c83427be84668a1a0b22da8086471812609b90fa0a14d330d08f467be406708d80fe02180660f4a6ce64f455b29ea55a6a140677fa9cd22a680660b99fea73488fa1e9855a301e0de8348b1e7fa8cf6021810204984167d98bfa2f79efa054a0e64748b7611188f2436885a9f74bdf10e8b822f090a69c040677fa9cd20b99fea734855a2a69cd223e87a6) (ReplayFast.packedGroup 6 0x1d1842e209836900fc54a20986620098176302a7429458b8e2fa8746107842e23e84de0da841200f8a7a3bc403f01d80ee00f8d091d1c1760098746198482705d8026302882612c8cb22bf8afa5e199b219888ea14990ea3608c65209c8ea198802605d882666c8c0a1498c6632c8afe1b3978636090e923ac0261d788271988176009851a1d1e74292546633af87363af802605d8c0a14985224288cb113be0b672f87be82844131d1874a73a417700981761078412198802605d8c1613b811220944ef3f984ee6f24663341841213c802605d8c160b48ebe1528baa23a44130098176198841123ae74223a44130098176104854a3058e8231a8b568984eef00da52d349ca7a66748eb23a8df9342cd7a4494d070098d061078175341c0262d18d2605d4ba76df9b623bb99a52e6c10a8c446631489bc913ccb9a2e9417713c86620d6873605d4663341837a19884f29238025198c6629458d0705d84f20d7873505dcd0605d802613c8ce70218ce5341c54a19884f20d7a515339c42e9184ba77f88cd67f64b9b3398d0a83246631988b512b6e5ea528466300984f210980869188ada3af85225dc44f319884f21cd46632e9866213c8b9a0da836e3fc81864c74ba7152802613c8ebe05d81023418c5e31684e20da836e2e980763fc8bea2f58a7a6a380ee3bcc9f23bc82d65fd8fe21b44d0704980760da49fb27e8d063b0a77d341d75e3b6977513cc4f234185263e184f23418ada5dc802656d852670a95428ac4d071d78025338cd06338a0c913cc4f2040851a3ef812601d83753efc10214685220d98126020823e4e54f476b08f462858a3a73844f31468fbe148854a4e58ffa8b8a69e13c897e26297b13fec3668b14fbf1488ebd3d1cc6a3049ac12dfda126ba83d6004485f21782ae156485f2df885d3cce4563b98eba52d4ef335ea74905dc17613986612e9c0aa67a81761984b9b7b39f0a11a9fe120ecd7a90346639fc883a3bc8ec65d744471119bed0e5cb9a2e991fa1988c05059c1660e59c85390e2e247e833d209e73a1cc419377e88260644e071e988f933ec17e82e417705d9ec9306cde23ef4bdf63098b23ae98c920ed72a3b0971d117c45e20e485f0ab94b51ffc2a24e1455b61d94a63aa94a9117c45e39099123aa990d117ceb63b98ece645443b6759b3103fe0c6332a0c9009cbde00983422f780260d6934610880860d782ca909804a283812686d8102043885e03f88f26b08a96117a6d2926843a2da91c5117c0025a19be65c4a7aa33b9f5a1199d8903fcbde0008cfa5a1944e90a87ba22293b21bf9eea82ea0a282d9f527608b1e4e740270008bde03f92d215688fa1178c1a009a5f20198ba21ff85260d48ed228390362688ffa0cf8de29ef971204ba67a57f4027306845e2f7855a23c88fa4b480fe00085260d480263b4903637fccd633ba0d5117cbde15688fa4b480fe0008c1a117a5f20198ba214983523b48a0e40d89a23fe833e378a7be5d8812e582445f3068bde15688fa4b480fe1498a0e37f96869ef845e1984dff29e8e7a3e18a3a6b04c1b2f7855a23c88fa1e492d203f851e12984a26b09bfa405455b03f80022f7855a0d48cf9156cbde00080fe4b48c1a15685260d4834e5088ed228390be0089ade2bca75e0cf455b2f7800203f92d2149834e20e80023b4855a4044c1b147848e128939a3b447ff29e87fd03fd2d22f7852603f47ff39e830f3068cb103fd3461ff8dca0008bde3b480fe01d802e0128a0e9c1812686d83663658102043903659b92c22e08dfe9b488fa23c87f26b08e061e98a9625f8db62f18cb243690de871974e3e082820c3a71e1b2912937fd0364b0a42a3658dca33e888a9f48cba2b640ff0008ed21ff8bde0dd8bea23ea7ee03f94560198eb24698f321ed979503fc04a00b8bde4d187fe0dd8bd603f8bea23e80023b490be01992b63d1888e27e86fe37f50bf23e9011268df3281483e679747ff4b480022f789a25a9972223e85225c485263b497669cd80663fe8d9642f84661ff9f5a33b9f555d9c52623c88fa0098ada04081260399765009c792008a706009a6955d9c52623e8ada0408376049975b2f981e25c9c08267057235a992d20008bde5158cfa01985260d990123b457135c497563b6976d5c4cee63b397595a9c9a25a1c83a00050bf46981623fe50133ac817e46949a34b480022f7a55a29e8e7a3888e1e42f89a2404852223e87a61498ed200b804a3e18d965a28ffa40d92c233b8b827d684660568faa4298bc63ad9999404d45633e8b8e1488cb1268cbde9568a7a39e8e2242f8e1e4b4800240488fa14889a21498ed200b804a3e18d965a28ffa40d84667cc837637880ea64082ae52b50132f7a55a29e8e7a38890be28e98464b480024d189a21498f864048cba32c8b9e22253472f785224b4531f7ba9f5211aa0bd3b2d31e4a98eca4d1567b23797954b4c00215292d23af800159bc09e02891a65a18ff933eccfa82e8cee82d4cfb))) (q (q (ReplayFast.packedGroup 6 0x2388ee5257c95e0a8961e4e3960e43a88e244692fe46190ba63685a657c511b36ba6ea9a395f245d95222699399257c2a24d1939e0ab8dae3ab893e295895e446a7fa4dca53273c865e47791fe07592d1446cdae4df93864da89a62389119257ce123ab8a56075a68e24f93724df895e5a6539f4d182a2488922673c96314e6cc861a9a5b14dcc1229d3a7fa06f811e08181da01553471499651358cc42358a6354c7d61e56a960e54898ae58552d3269a5fd2f5cbd693f52c3034a8094afc582067857536dd56a548a5065874bd336d89ea2f446ab8d6a6f51a8c6a21aa97751a3c68e557868e5c086a25df455b156949d3d7cf5e1a986aa5454f5f3d79605495c6de1c9524f86c959d48ecda2357a1768fa51fb96a980145dca5229392d9452c77e56f512b726816e706469707481e21a551275ff955e01697ed328cca20aba555328cca252950e70a49565400c2925514f970a494ad3ccc2925524ef30a48c693b0c8b25664ea70a8a5d51a5dbe286d41d723381d51a3c68e54f86965b9468f1a38f952b6cf322b64d8b31594bd35ed4a24e0805a5194ca30a8938d266c2a24e445bf3688e123a98d5e16fa069257d3661a99361250c29252f47472a68c561d197ca36990025538ef25eb47470a495ca5879526584906e22c87451b3d5fe43996050eecd7a3288ece3ad961d076d9461b3413b25081da8d5813a0ee49430768d8a250a1be266a2d9153e28e17643b33b0a58a58641d723895bd068c95e6a486be068820a04ea35e881854e0ec81d5448cda678e50ef3a5a4a232194f93b0ceba3b0960943ad0ca5878ec258343ab15186ba878a7620ea50cb3b68eae584509f81ca05d404cc869cf4ee7321a5b1250c1da362909e2504d5b0b582ca15d4d53331a01531fd0123b08ee66044c7b4af967231f8c7a3568d5243245c33608e1e3889e662f882fa698454f15385c125ae782817425325a825135fc8a25034c6b31a8d7d3cbc07e9f64ca726a8f2d2c7cb1e32950df0849ac5288ca2258d433b0b4833942fe3d26064f7b3de9929262c98a448501704d9b4d0edce2e0ed50136028eba601500b3b69bc1009c0267fa4e8b4ee8e8a6484ffb3a880253fcc29e5394fcf0a595b93efdf3608c9c653d1d412357941d1a6c66e1a64f4357e829e6144f3f0a894cd313ddf6802891e80a4a070a8955119dc38631384023f18fce402905a9198a0619d4f3b583954a69695a9094c96609483c24524ef33b380593b2c2aa4dc4ec71d494291ccceaa1cc489f26a889d35ad44235a94ad390ceea3904d7f35f94ad39bc9c603288c61f24e5336e820a1714e433b38eb661c4d7f31a94ba3aa94bd328cca25854d7b582960e3a9961135aceea3b194bd342cede5304d076088eb66074ce32f29449328d61a3aa960931acc6a5308eb652c4c6b3a98ece52d44f329784f1301cc0652e4c673118c4e56f4c5f32aa61d2a1c25e2a14c574e4805a51d4c074e3805a51c4bdf0a496192ead40640393e92e9d52a756469b1a7869a54044d7135986d2dfcae29844b533248ca12bfce1a8b549d70589d75209d25620948eb501869e4db48b32378bba0328f3a8b4483b2709239209cf3e54b475f0a793751d1d5ae6ec95e11bcc6f252b473f0a793851cccc421cf472b0a782aa4e146f34e1805a51a46e7583805a63146630a79369184d45a8e888b113cca624b644ef0aa9379137c2aa4df44db0a49589135d5920169835133c6124db44130aa9b9d0e5ca5e39440af0aa829e4e2403f224888e25b8a162ac4003000802702b80261b9803d0dacd2a902431b49384ed009c03e00980ae059c0b6786402702b803e0b3802613584ce0c881660d584f21ca84d201d9b3a3af8dfa1528baa35a8e6239ba17a90841670598ebe00f80ae13381660c6837e2fa88fa7ee86ea72f817a7f5431b02b8ce6009416700f80ae133873102bc03e059834e2d4803e05980ae0c6835639083460e58c069ef833d059c1920598026152852631b4167059831a00f80260da835210a8f423d19bca5dc90ee63e8de21bc99025dc8bde233960a04b9d810dac36a0c680266f2816611197710dac31a19841670da831a009875e059882600f82ce009a49a1d08b5a2758a7d0dac31a00f8026136883a37ea42a0df8d7e1498a7e0da91763d088921bf9cbe0589d810dac6ce1378f450c6c31a23a836a3af431b1488b5223a803e064a42a37e80269d083460c882ce1cd874656d854a104a39639b8d6a85e8c169a58ed23d18ba62df83191d1e7420b38c0a1d1854923ac83a3af882700f83560d48bea209483b00f83521cd482723e81651d1cdfa1048d6a31546f33388cd682f466300f8f4200944df0b38c0a2e899b25e18b15136c34a945441335e8df905dc41e2e6403f05d802600f994a20986621cd836b945854900fc8261cd803e152866200981761d18c5e0da8a7a945a5f2136854a0098c0a2e38bea99da67e104967a1bca0a20e482a242444131528eca2ea88390dac026) (ReplayFast.packedGroup 6 0x31548536c498bd1d1c6ba09c977a8b241fb04a81fa08dc52620841fb04a82a20a4a43a35e416f08d88b104ac16e3fb821207e812a05ba6ca29b8fee1d188526ec931e1979939214c12a1d181fa9b2960e58795223218506577815632e81361499d5d1d1c1fa04a816e3fb8a9a8ca829230146ab649805a63444570a493e107ec16e3fb81fa084cea20ee966a3bc41fb149812a05b8fee9b2812207e84568b28726197821229ba3ea45e8bce1aa9bb21d195be568892265695e91d1c7462988c424978d4e3579b965568852544474754298ae56546ab0558cba1aa951a56f901657546ab1aa92fa555885254346ab54295b21418c86518445729b961254995ca41b95e26ec995a39541fb0a4852605b812a8caa6ca3fb8a9a8b2872619786f236281fa2a68d8a1bc8a6e01693ca04b850632198ae2ae9bb273d42135479566570885258241fb4f7941e214946d05bc45607e816e585921e580921a73ca5d505bc1fa05b821257e8eaa581421305b81fa432416f07e812a1aa8dba05b920608486c21d1421307e816e1aa821255795fa56e9516214960505bc2ae1aa81fa05b812a9b281fa1aa812a07689fe4e193924dd9362321857a442911e72890ba90c894e6744a8b5429bce5444a87636937d1aac1fa115812a57f960a238a55e58295fe8cfa6ca57b951e63690aa728961a3c1a4369d7956507ec2920a886aa04a81fa3a89a02076855a27fd7f673c46ab11781fb0a886aa4cb933211581fa643495f09c863922cd67a62488c662c47478eb812204786e60cc85c91b9c12244f46ab0a4812a9b286e61aa82a21d1937250593d6519949e214e43632185065a7474708486a91b9c2a24b486ab0a8845604a93264ca94a208381ce0479645084c12a1aea3ae04a820e1ae9c8e88196b20768212048a7651a9c77e62c4457372934508ec2a24dd412b3dc86e604a823a3fb90021b9823a3cc812a08e93f61b98a9a11586a61d18a9a4fd86a629ba3d25ef86aa14787261978851115c12a08e93f61b98a9a1a984561d1c1a66c581e61d144572a693f61a98a6e2778ab2226a3d21aa851e1c9865e8fa917a4148ff62149a461158d4e1d39cae0a49531214c7466c5822a5b346e708e812a21492761b993fd214c12a08e93f63fb88523a88ece59a93f9214c12a08e8fee3d792724fe86e704881ce1b947474b6805a54e46e79a1820625746a7553805a5eb45a314185267f1425b31088d21a985063218dae27f423b3dc874604a8fee096a54e096874604a8a6e2a68da6174823a1b982923ce961e56a913622c9ca2069a3d24bf423b27285d236981f629b8a9a6ec86e60a4961e57195de2149522147a68e1c992fe197917e7588f6a168816208e48531a99d1d096c74604a811e3fb825a4d3935252e812227992c258a895d096c74604a811e214960e486921e4e3812227997c2571825a03195f22a195aa76d88560698db1214c74604a8fee2a6805a2148a8a2f78c061b998825fc89c22eea7860738db33539a952f7c7466344a8b2a6805a9a386a25cd98d21b998ae62048533fb8a9a2a18c051d1cf7204a88523fb87462a28bde3848db20a495c255995a65828a624038c4245e90523fd8e4e3539b9667c95ed36ccdae3fba68e0a495c2569960a54788de3109ac92f7cfee2f74a8b1d1812a2148a6e36c85d236981a68d382920798ec257a474704a885229b8fee6ec87462f78dae3848292570960a4ae95d91d1c12a29b9bb221485d21d18a8a069a34e0a481e64b69b4a57a4a8b04a885229b9bb21d190ee1748a6e2a6a3d2069a34e07992da01695ea48a95cd1d1c852174812a2a6874636f81a68d38a8936fca6e43b474721485d204a821a29ba68e8f481a61d14a8b07992da01695f5214c12a3fb885204a8a6e3fb8a9a2a28d8a1bc8e123d7938a51ba3162988c4245e91824148ff641a8e4e3539b965248dbe5209bb267c847136fc13236f50ef0a1826a7054f5f04a8a9a3fb8a8a1bc8d8a3d781a66c581e64b6805a4df4f5f04a8a6e36cc28609aa3d27054a8b073812a7959cfd2a1c12229b9bb286c8052073895f73fa35686d48533a8966a31a46ab149925515ec506321900904ac12a15ea5724d1812a15e926e49a9cf115ec12a4d182ae0a8936647391d673c412b257812a4cc932e4d1960207edcf2214412b4d1893e04a895e15e81fa38484f20a495fa57995ba3aa8c429a39a7e928917a2f38ff63938d4e0bc858279981a636c9d9d15ec12a2578f5e96e90ee0a4812907ec12a086895e96f412b25793461aa812a05bd2024819cf24e0412b4d1895e4b48e122a2851e24fa68e1cd8ea28c5917a46091863fd911631c857a519949e52294160978a8607e9dbe51e812a05b881a446457b24f84f2073a7fa06f9cf22c393224b9855e310914e15e52d352a933a4cd9cf11aac95e4d193723d793d6519949e52a855a1aaa4a1446e32e9bd50ef384951657e95ba3aa90ee1aac50632186a91a5dc0a1a5a4e9257c2ae2574ee7)) (q (ReplayFast.packedGroup 6 0x96d35e09689fe0748ed28cfa6ea0a894ca533900e46190ba53681d23b48a522338a8226e893e53b425b09690960ad81d10eac6c60cd99610a5c9a62938d61096c25a0ea829653581d2950a8010eac1d20a8854242a9ca217583aa3b4867a53ca4a2826865e5f194c519ec272074a2eea0045433b481d2636854207443ab0ea85d60748a4e2698dae3b4869297f854323382a253643ab3cf81d10a5c5420ea81d22938ed20a5a2c242a9ca2175900e3cf45d721081d1150c3aa0748a4e3b482968b090aa72885d619e85425f187d1210c2a253247d33b496228c594c519eced219786be928854258845d70ea81d22938ed20a5a2c242d911642b8bce42a9ca223589a653c996a8c181a624a8d4e44b8c3217586be2729b223218d1659545d709c94f2353912e389863a5f19bc90eac5d607489a62938ed20a5a2c20ea90ad175c1d22938ed20a5a2c242a85d609694c61b097c5175dca20748ed290d8f3d150ced24579b22532429753a825b0a881d309685420a590961758a2219e81a60749cfa6c5865e1c9852258b86ae53a41d35b2825a1758a22150867a069949a2f3913a41fa1e635781d22108ed223791224a89e3a59693be25689e61f4a4d919ec67a53d89220a493bd248c67a0968a6e0a19246492a47119ec25a0a5909629ba3d21758a2207488421e98fee1508ed219e94ce2489af248f94ca1a49239248c25a0a5909619e85421758a2235788421e98fee4d780ca48f8fae536467b1758ed2016825a29b8286041812601d82928b193a1175c25a0a590963fb85d64ed98e609682964258fee17581ce4ed45d709682964258fee5b541d3096829642588423fb89aa27089c627f81d24ed42970a7a6e6096829619e94ed0a5c5d6248829653d45d724885d6096854228894961bb96cd248c25a2489a4e6d6492309685422888d5e3b4829e2108a5e9f1966624890824f34a5f533854219b86462a1425ba0194e65b0a2c63b4825a59393162a3425b09696623b4900e45e8a5e2a3d6ba0169695297cff60739ffe27c8f7a0d88a5e380425b3b4a7fe4eb8a8e2ae964e2bf86be58b96c28c2969653c825a5ad4aff42280de9b3a6212aee7fe4eb96422a3cff24254a5f3538ed224f8d8227f94f23848a5e62e8e4d0eacbce0ea4a8b1a78afe8f14a572959a552a1c5428c88a2328889fd074c1d221087a65ef4a2321087a662549ff27f829e53849ff42594e227f96a23fb96aa3b4805a4b649ff0a894e1185c4f618588b1272cd7697749530fd83de7d59f623779f31250e7462509eb60fa9e41250c3e20fe9fa5249c926803a01e333a021249c92633c8cda8094927354a01122cda7a33a8d0284f46173378d0e84b432b0ca8615214c3ea748483766391620fa963d1d1dade08546cf36b89a696c46a7384a4a23a593f632196e51a5dd7275a858e74e45a304b99b904acf7204a45275068eb650943b329a97ba2ad88ed0dbcada0a483b21b3432747e97fd0a3e39698942375a2837e4a2a361062e2a6799412b0629a0604a41db95b9632323a43646190ba07582ae2a1418b062812a076828e08d95fd0a3c12a076828e08d86e21a9428f04a823604a818a076811e48192020a3a6ca1d19606545945e62b959e149820e04880560c980da892428f0a393822728a7a047953e174993a1499606168a68e44996269518bae35381220bc90be64d8fb20db45a35818a7a04795161b7850632182723899ae66b885a256e8a462348a227ef428f6c4828e9b28746581951651798ae950959d0a3db12047953e64e85a657996060a3a68e44995ba403917a45f8bce4109536147e26e567428f6c49606197920248195169fd98ae4939629076c18a04a8a7a076a6ca9a3828e147960a4859546559973a1a5451f04a818a29e81da147a6ca9a387260a381d61978836214a1ea45d485336889ba2a6a5fe95b483736889ba0758a7a047885297f81ce477828609a8835214c5a645d483747696450a3d63204881fb0bc81ce42f41db062812a0a381da07e951e582869642a9ca26c8a4365518746559469723892120ab98da4e2869657b41fb2a686e220d914a21488e21d18da226ea33e45d993a1978ee607e48372a686e24528836214d93a19782ae36889ba4d893762948ee520dcda226e811e64e865e9fd86de06981d209c8e2645d9bbe3b9962a86c8a890a3c18a586818a58488e20a381da58c9222584811e082a33e57d98da57290ae42c8bce41095365b495ad0a3c18a58c812a8c3993907ee5fe53f418b04a9a0604a81fa9b288520a8828e06299026c48f950a3d7566c482924f7418b04a81fa21488b20a8818a08da55d062cc8614186ae04b87462a39b128cf97fe63b825e90d8e1a62d917a46091862348a5a76f8bce3d4911631c8d1a0a38836254818a877892522cc2a26449b12250485304a81fa9b281da0a8885222c823636748b301687469b286e26c4820a9b186a65cc9b12016811e62b987a4b896d1214c2a2016812a2148292) (ReplayFast.packedGroup 6 0x5fe864a3fe83964fd820a94ea74e8b195fa1b08f062ec983e5d4413b0e593f63d080421ae813a151a20687881a26a6a34a0298b7a22586ad0e5c98e3d083961af97c50e5c0426418f4204a81d25fe864a3fe8e1657e990a659a59245e81ce1698ff61a598ea0e59901263d5fa2638292527498f3d0812a074975213e80428b18bb257e812e31b98ba2e69d4a0d69d591b3ca7a6a1a55a89890a251f8c162d58a5d010c04296446af57e975204b990a1ab983a63546979fea18e081823e01d8ad21a58a1a0a1469708fa18e0818076080812a3a18996263a1664fd9ffe07489f22f8805690f8a16292810231b8f7a0d8835a248a26e0d1872615988fa05b865e1b7a59a490869613998ba32698e231d86cd2d9c2828584a570a89165269d7a63c641bf48281be57e81d7073a2c60349cfe01d8ad106fc0425838a9a4828ea216981ce8b195ea01d89a65848f069d3931606f82064fd8ad20158dae0a1810a0758a1a295865e2578b6531ce2f24998c725c1463b09ca306389863a9789bca15a912d36ccc663804d9f0738d826a54d9b0048d9a0f683d66844d9b6ba83e267f4d8729a8e7d35ddee672da086823a2868244d63507864a52e4d53643864a5ff4527149941d345e052377a0c5343c3ea7c34c8f3438c8e8074d0f0f683f67e448672198d0e0faa3a68159fb5343df267c18dde7c64cf30fa9c59330e0fa7dc83ea8234c8f0fa9f191f4c6ba9d8a1e10c9c7d20c9400f5d3800d31fcffa8374a8b0a097b5097c25e2a243ab3088a5d00cc0320ea4c7300c914108dc03208d428f00c828d1b9c0321b9414300c8141170c032170433300c83310cec0320ce443f00c843d319c03289c498b00c8989318c032550427b00c8279315c0324564be300c96392f7c03287041eb00c81e92f3c0326f74b1700ca3cd2c4c0325e34b0f00c8be12c1c0325a24aff00ca3952bec03258a4aeb00c8f292b4c03286d4abb00c8e292a3c0328754a8700ca179297c0322c5405700c8055293d05267c4a23158862d27fc3da88b486780788667f0432731f8325273c9ce7a983e27e449cf0fe83ea78d49cb0f69c2d26bc12a69b49ab44b96511d1c12a1d181d124ac61a1c9469b1a6a1ae564492327c8e0122edfaa779891e7e048b73aa960122ae6e252948a795b864a3284843319884121bd3f63128c465ea455b91f855921ada1e6888a45210d60e31295c51f4c3865dc474b1f4874a22988b662c47d322e88d223898a51d2d8d623398a91d0d4d227383b11a1da662ac44332c28aee318421710c821607444ff7a69e9e3999ea1132cc467cb41fb3899145047c11e07440ef86481d1014c0320b4a51d013deaa834404b04a81d279a909e0f89f45010c0328bb81ce9fea47100cc04a00c87424999ab61f4403307e804e00c80423b78ed64cf404300c804e1a181fa4d48eea4d0403301488aa132966a00c804229b8aae03b8aea2be81fa2fb868613f886a210886e032874a74289224d4486f132805222a8a6e2ab868607e886e4b2474b13f88420328749210c4ca22a966a1a181fa46a91bd1d2c4fe01488aa132966a00c804229b8aae03b86862c18aea7348e463189d1113fc05222a84ca59a80320108a6e2ab80ee2ba8afa07e8bee0138b0e1a18d9a1d0a14a745a1221ef8841132c04e1b8868607e8f09013c04e1a1804a4ac404f012804e07e92624ab404f013804a4a4404f13f804e0128929013caea1a18b0631888aa014874200c874a01398f2239a18a5e79a8e12c84ca0d8a67113fcaea1a18b0631888aa2c381fa36680521d0804a4aa892a31098f25e784fe0d9a02924ac1fa4ab929a4a39d4e4aa48ab1a1804a22a92b207e92ae4a68d5e4a4935a2c38aea3668b063188f1a89e92a90b9c2e640248ab0ad81fa1a1804a4d688a9248c6862ee886d21ac68607e92ce4cf4867377a0291a1c9221a18a9a012886607e892a21a92ad24ac29e248c6860128ad221981fa014921647b91fe47792266bd89ae45f90c60aa901a463920e47ca32a2ee8df247548430aa919d1f4c7d221048d7250856e39c48ab07e932a4179205219c8664bb804a07e92f23ba9291219cea207e805200c8b062c38b120138afa2ba88665be8a6a2ab8bee59a88aa235812a04948ab2be8b122c38aea2c196fa3a8966a07e8eea22a48d700c804203b81fa1d092ae4a6928e4668bba1d49259219c8663a880524c8931229a8aae4b187522ba8afa07e8bee4cf8ea21d08032010966a03b91ba0329ce63789ca9219c1fa2c18b0e2c48afa2ba8a9a5be933e3ae93491c6c8661c4871a81448677f7870a7f041fb21981fa0129a32466486701282aa80e484346891991f4c2b646d47170fe9e59012c12a01241fb0148a9665f803201381261a18a6e07e46870138032049812a330829e0ad920519fc7163fe425b09694fe5c386865bc425b096867e5f9425b55b868255441d309681d20a894f519ecd862198581175ca766f5425b07482ae07482a2096454326e9a75)))) (q (q (q (ReplayFast.packedGroup 6 0x54195126ca95091a8dd4a4648fe211b816271d452b37288423128c4614a886e1aa86a262b97352e8d8968f7482b0a38dca2df80223cca7ee2a49ace41185760208e9616d447311c861e1c88a9a049812a3bf828e29ba3d209c8eda0f0862e2ee8dde14a856a7ac452b312882911cc12a1878a9a0498efe0a38ea23728a923db852a3cc83c22ee8a6e48d85260dd8ba232c8472871827e20d4f6f04a8ac604a861e2a681263bf828e1c88ea237283c22ee92362839e1a2a6852611c82324698f6e5cb864a5bd46272b18625405d71657881365494b8f0a38c122e3461f0ec861d2e3d98a12acb5664b43b304a828e29a94d21cb83b2259896e2e3901622584aa33f501726384ae66c500b12a9e192e3ca9228e89cf28f896b0f48285187c52218746270f08de2250461f189861d18ac6f218a8045189c12a29b94d2094872d187cdca04a894200b8a0e3788dda534a3be59a9abe98f896e23b9e1a0f0861e1899eb20fa83fa78f46278f7a17e6118bce2e39c3d187c12a14991a608c873e3ad861e0589d49187c73e04a8c4a51d43c32739035094ceda18982510e8c96a9e0a04e375a059011c6f20f0861e0e8402b011802a4e950035d29fcd3fcc3ee78b4fe33f883ea0f89e893f8de2e0fe9f751b3c12a1b387453eecad20a14fb33b6895d046c11a98582153ebdb528fd99f13b6c2863aec0821a54317435831536ccd5a36c42973b68295150ceba15042e73b682e533fcc6a04a483b3ad883933accfe33a4ec30b38ec10eac2d20ea42d70b58d3e297427b6a2827919dc64a19d481b87488190ccc2ce0cc4f972bf8e79287ca1a2874f876ae9c313dcc0123dc83da0fa9b053dcdaea0f79b6d3b9cee67224f6b8188309115c456548486321890253d7dc020fa9bfd218d6be2184f5387290624d84f4303080553cfdcb20fa9c5d268c9a23cf9e260fe9f3d3cfc3e20fa9e613cecf3a67f9a2e0fd9a113cecf3a0fb83fa6c14f3b6db83f26ba4f336a780126db83e66844ed33b4888501bd03a01b41df07781c20154f2b07a96fd3c6cf2a3cc8f1a70c4f330fc83f670d4f2b7259c460fb9cc53c6c3fa7214ef30fb9e913b9c3ee70e4ed70fb9e8d15fc55e15f4ed325ba3d53b3cbfe03d9b3d3b0c10202d80550eacb8e0ea4c271518c253a7cd821604d03151857121dcdba248483321d883133ace9e33a8d028534e9f84c8cd284d4e973518e31233ce9623388d20104e9760a88e260b4e87845957e0a89849240c7be24083864f14e57869982938ad5763129585343ce2625749272498d0e7fd83da7dd4d0f0fd8d0d249e0927d283de7f348b32c38df9185c9261858cf622c4df33fe9b89367db320f69ae11ffc2b6010473f1ff873e50f47ff1ff81251dfd82e1df9861074cd9e07443d30f4a47536fc3d26a04daf0f4a049326d48607446e71b981d104ac12a0744c6f0f4a461094c3d209447ab0f487a9283c3d22834b9b0f48b9931ac3d23e14c5b0f498b9309e41e07443af0f483ad0cec33a07442ff0bf81d12f8d2de0744b7b0f49a852c5c3d242841170f481152b1c3d26b74a870f4922d299c3d22b14a4b0f49a41280c3d26b5445b0f48459263c3d292549630f4a481213c3d28a548470f48c250f0c3d20f0481b99681d11bcc3d24ad402f0f4802d1b3c3d29b546bb0f4947d1abc3d270a46970f4a6cd184cfe207445bf2c581d114ac3d299145270f4a415146c3d271e442f86681d110aca86074442731681d1108c42e074441f10981d1105c416074440f10881d10f2c42a07443bf10781d1048c12207443bb10381d10e9c3a607442f30bc81d10e8c3d20ef43970f485290a3c3d231b422b0f483c9084c51a07441d70e881d106fc28e074413b2068a3a8df884d049c1260108fee0848139068cc6a0a483b904ec1260108a6e068813a4e181be8da413b3fb960a04a8c6e29b81d2583884258495be38481d617493f604e9562192a71a08a81e662795e904ee3d28b2896204e41d729885be57a81d66f69561075c12a07486125758a6662541a30108126068805a0a480423fb86f24ba81d5068cfee646991e06898066938f95068cfee0a494ae3fb812a07481a28ca93f5068ce12659917a3fd945a63041270108fee0499b121bc804204981a20a480ca3bfa3be4bd9b1204aa4d256f95ea1d4a41673b41a33bfa3be6c494520a495a1049c0423bfa3be6c483960498292514412701083964bd9b1296380420e59b123fb8f960e582920e586ae1ae9ca23bf9b1229b94b61a58da241f905651a97ba226a2ae25b89663bf9b1229b8fee04a8a921d483b25ec81a221185260a18a021a780823a78126918a06d1abc6ae0e546bb29682926c494691abd0763bf9b1229b82921a5c69635399fa0a181a66d494691a5d8de51a43975ee889a3bfa3be4bd9b123fb812a074a4d256f9386482960a57a95a21d480ca068a29a1b3a4160699c6a72e8fba0fa8dd692c41a36119fee67e413b1aea205010e59201099063d0812a074813a) (ReplayFast.packedGroup 6 0x7888360769361132ca0e786a2b213c8f320ec945e0a28842131a56e2299f5a0e199cd131c0de03a93a62d9823d11ec5220e6822a04180460bd87223a8847a3be8e5e396857604a8d5a3878a4228682860208a3a226a656067a53a175a55e26f84c666c84ca4e944c713c945e2688e1e3888e0e29785da1e7810270f83b245d8c762c4828a2a083c207690aa374a62e549447b2908a1a0a1812a0e6822a011872211e8b023038f061318536995a2de23e45370bd8575131ca42286828615a9c52131447b0e682f611e44cb040a3c9131e3fe32884ca95b447b3a58d3a15d439b08a810601182f61488722884a622343862e25782728f48d4628e8e2e0e6847a8f28f0666c898a14d88f911ec88a223879e32c439b0408bb29f08f062c3837508ac12a14881061bc80660118c6a8f2419b23c84c5041c0460bd85221c8812a066847a041808223c874a2148485041c722148819a11e8a7a32e80460bd812a08a8a3e290810609f826a16090be3998d8e35c8c2e2ba422b0028d0e29ea2ee0a185d61688e5e399822a29f83d215d8966260897e25e8012172834e0d488f21d2a15e0e69bc66ed9b4208c8901168ca020ec817223c848511ec12a18e8ac511bc86e121419b8ac80460bd85221c8812a06688f21d2861e121419b04a8a0223c874a12186aa0668b9a768a0f20a0916211b4137168951604d95d1011c2f614887223bf8f0201187e111bc28a86e404704aa2b229b8a0e011819a63384f278683b20a2951e058846e11e9c760d39ec5176cd4a2ba459f66c898d14dc56a8b644635c287d25ba43ff3cf9ca50c2dd0673083ea71c4307027823216485da19683050bdc2f69238e5e39a8efe3be8e660c2835a0d7812a021800a8b1a55e11883fe6cc85b5118c0866d985b50ffcdde6e085b50c2c2f604a8b5e64b8c129238e5e39a8efe26387220c280860028c6e16d89ae6b09b990c2c2f69238e5e39aa4260c2801204a808600285b50c2c2f69238efe0d6a4261c885f2343a2c695b42f70d0835a0d7a426148872204a82f620d856e02383fe0c283ea3ef84623cf8c6e0589d41118c12a1b8823271f9c727128dde31b85921779bfe3ff974e14d430b0c2a04208c9cb50c2c08e15b830a7b7a04e7299f32118a28643ea0450c2c2327309cce7139c622c88dde1648b82118830a3ea8c6e4299c0234c828a31295090ffc67604a859e0ff82327434677819823273643ff04a86e216782320ff9c761189c55167dcb231b89d50ffc2327419c5637785922e08f690bdc35a167823e90982ca1c8812a0bd83fe159862e2838ad20a1a29a29b8be50ffc2f620a835a167823e0ffa4260b285221c884f604aa4c62838ad20a18a6e988941642394664f594a61a3867520ac35a167823e0ff83420d782ca1c88ea204a85ba99382f6159915235e868b2838a6e3ee459f0d087222e8a4261c88a221c8a42604a85220d0856215b83fe0d68ea21a28efe3c0a2c66e598663019f2e3d1859d1a2c12a90987220ff835a3a8a2c635e8efa2f943ff0d0835a90982ca14887223a8812a2a683fe3be80863438a7a2838c6e4e98ad2043828615b8e7e3838e2215885ba1a2882a32c8cba2e7888a8b1a1ea226a55e26f899a500917645c482b26b9ac27dba0f20faa0891a2ca9a9728a56974954e1a295250ffe4261c8882a2a6835a1c884f604aa2c61cf98663a9a56e0ff8fd289d4be7619a7292e8c56216e49af226874a6be816d21bc1720ec48533998581102c1ce4fc43ff0b6812a0ff840a0e0864a95b882b9888a228f447e32a681251a8c98225e89123d0461f037a70513ccfe241243b37528fc20fe83b1131c74a121ceb212183ea0fe9e31121df8a0f89e9911cdc2e0fa9c450ecc852752422b0a08e663978d0e15da3520f44047372812a011822a3bf828e268869629b808a020893a8f4847108ac22a011812a1cb8a6e534a3be6af83b225b88ee12189a108ac22a1cd448704a819a26b84c6130a69508acdca04a8efe0a382161a5810a29b808a020893a8f4822a2b8812a0a382165c98695011c12a0118a6e20887260a382163b6819a09c826a09f86c270144739c28dad011c5222a6861e049812a3bf828e1c884720118a6e6ec8cba283a60e06683c213c9d4a21b828a14a8e8a1219526542922a543452b7e7a0d60f89ead13cccba3128c46331884263497365af930d066cac609c8ed9011c47204a861e2a681263bf87223a88be62f68a9229b852a0668eda28d8045066cbda2f98a6e14a89de2ac87e22269bb20d483662eb828e13d8dca2a48f3200b8a0e98386a24e98ad216d810e0a18e0e06981e68b1819a16e856a1aa9eb237384f11aac8420a4986513cdd4a348910a4439ca23fd886e0a28db613c989e8449559066c19a35046a3372975914ae21209c8aba3ec447304a861e2a681263bf87223a88dca11c8bae0d983522df8a6e283a7ee0088ba26b3882a8f49e1a06996760a38a9a14a9d4a1a886aa21bcfe282446ab0a28162)) (q (ReplayFast.packedGroup 6 0x1187261af804a29b812a08580863bf8a923dc80b22bc886738c85b51b0d24205f9c9516bc3f60f78cd27d740b301187261b0804a085812a2118a6e3c08a923dc861e2978dc616b834a2df84e66ec89de04080b116bc0461c986be012841a09f8a6e714821604a856e1f88efe3c0861e1f485ae077810263384e681e83461439fde7258232358484701280460be8215106c0460128216021861e10644fb13e9d3e13e8162716482b0619fdd208dfde8318cde83547d321987c625489fe345472f8e9872e80a47c78e983f60f69fa11d0cc4e7808e461cbc3ea7c946cf1b3a61a57946cf0a8a66916bc31e67a8379078c0460788726011812a042872e34f861a16b8a6632f86ce6bb87411cbc04a1cb474300a855d1cbc046085892a011821604a86ce36b8b0268a9e651a2dff21a28cf6334a0fd1a2c68a83e401b34a80191c8c2b658046a383b87be73643171ce83151a3cbde090468b337a10119dcbba27087c5196cbea3c5463733aa02e80c8cce806462f395957514dc6da14d44db3af862e3a884da59a8d69136c2aa136862f3a88dca3908eb63ba8ebe29a862e2ee8ab6608462f3ad8dca66f8eea18d984e3af8ea259a944a8ef862e3418d4e48c4637372a7ae3af462f3ad8eea3728ebe3a8966a5128e428efa54a34181a60329b29188df6a71987be7dc461f0b282d208545f3050a6ae01545ef296927d177cd4a10a45db0a1a4e22b445cb28197d5171c14269a45a30218c6d167ce26211447346984720fe83e271d4133609813255d44ff0fa9faa7e68dde13f453715a827e18d45337619d363d7852b8a19d7d13fc3ea39188ba63f44cb29f880111ed3d214a443b29ea55a36f441f0118395106c68a04a43a30e882f60fa91ca7e58dda7e642f70bda34681f8dd681d42f70bda152377a1450bdcde2376a141093cc223028215092c0aa015422f082824a1518d020d18e51030cd823568c61023c5ee030808e0d6824e1078b5e0e6804a263897a28489664e98c6e70f88ee2ac9395030c0c215885ed030c22e10380860b28a3628c891225e898218f834204280560d68c6e030422f103835e241839a886897e259843a004822e15b8e020bd83ea6d59b666e0841a0e1835a654a2860d09a5d106c40e10e80120fa9b320d79b6637789060e6a21a6d597ea1ef835a65442f725f89660d78e0228c8a1239f843a004840e2419b262619b6e6fa85fe603864e38f97d20bd9bf108bc43a004835e241839a886835a86a847a6ee9b466799b266f499721ef822e10685fe502447b10383ea106443b10380860b283420428a860d686a1106c35e241839a886897e2609b326d59b1e6d9835a0d0a1aa654843a1719a5e1ef858e4fb439b0e689063d6439b0bc839a106a4263dc441b25e8966106439b25e89660e6841b0d7835a203439b17b856215b82ca243839a6d59b826ba9b1e1ce8b3a34a841a0d885322c1834a6549b7a2fc9a5e43585e5106c5ee0e69b3215b9b8225fa2da2d782ca28b897a259880e6d99b3a0d1898e37799a2225a42613997410e6c04a2d782ca28b897a259839a2039b3a0d1898e225a42600484e60f68d9e1c2887e665439b17b85620b28a3628c897e260a26614c834a1068ce6004863e13983da6b69b0e694a7b666585fe12096d90b1c11e01542c30af82c20b19ebd0bac49a0ba418b3e183ee11e404f0e6818a013822611ec9ca70c439b0e6847a0899ab111edaba0f5c3d6718439b772822670d418b0fb83e2775404f77183da770404b04a847a356828e2c58a7a0138b5e0218afe012a29a28d846d012c4aa013847a04a828e3568b162d786ba297804a2088fe629e827e0628a96180874a1319b61062c4aa013847a04a828e3568b162d78afe09f86ba2978c12263808601288223f98a7a2918c1231b9ac226b84c66d7404f01284aa3f9847a0e68735012c12a12a828e29e847a1c899fa0a1808231b8d5a2c58e762bf8b5e9d08b462e384f63f9818a167874226b9ac2714a55e0db812a013804a377a139062ca7a1c8a2621b0818912ac726011872d11ec47a39984aa1cd44c713190326c083da6ab44c700483da6bf44ab11e8a7a12a828609a8a3e28da3060028e661cb8fe62d5812a2638e623538c3228385b6402808603780761d09ac200089ae95b8d82701a2f613183e20e1977213f44c77e3998e2b644ab002847a399872e3f98b5604a898e3988a7a020827e15b84aa30490326728df200483e231b89ae6b09a1d12ac4aa04a447b0a3812911bca2a16d41e304a81e20e68e660a3439b011812a078822a36687061c985820f48a42397839a77f862215d439b08a903264b422b39a828d078c04608541db0a099c1041c842619829a3164047011822a04182f6148812a0768a9611ba2b21678e5e29e81e222341db1488cfd011c47a04a85220e6822a0418a9601182f61c88ea228388fa78684ca29e85363cc84c607645371679ac2078ca2e27341db2839e1a13c8f320ec945e16d828a01d8082) (ReplayFast.packedGroup 6 0x67a03616383667f782223e6818288399dd0bbc09283180ce731974e0d59ef281480320bb856a80d853e0d99fdd11ac36608542ef35692be092409300c80ce731a0ba79f8bae2ca8b7633681823e490a62ef8bc23458092836418301e9e7e31b82e1024c7a61ec809282a40cf79f80ce060a0ba31da0c629c8b2a47d418303381827f79e7e0d49ef20bb84030ee9f590bbc0620038f7e8b940cf82e81827f7840203380321258c7604486f21e840cf79f83527bc80627d680ce08ca051033c46a32d8fa63d28bfe02780ce22b88de0bb440379f806282e8c768318a722ca8b761f0a6090b4df7a82a41ef4d582ba8318ee282a403300c85fa7f7403376286a673180320ee9f5a8908fb63c9834e135405f0d9a0c500ccc761a99cc613d9d8a79f9b6a6dc805e0d38366814a0ba29c9ef28319dda02884822ca8bf22ffa7d27889f5a10089c23748dde1ec87ae0b4802236b8fca3d9a0da82a827207b85962d880324fd405f1a99cc67629e7e0d9a0c60d38b2a7bc8a0e3cb805e82a46a70319d8a0589cc5135ca0a7bc42d72d282d5111c7ba3d6844668344c702c87350f4c70636683d10f6c90e36682d23058a5d04fde4a0f68ff103cdbca4f6404f29e8c0e109804a03c8a3628a826a09c827e16d8076021813e87a804e3a78c027018a4a2b0a64e8de404f29e80f228d8a2a303842616d807601286a63058a7a03c8a3628a8c0e10985b601d808609f804e0128c0201292361cf84da214948d04fcb0a1098a0e03c827e29e813e25b85da28d8a2a30385b601da36e021804a29e939620f8ac28de413f29e80f228d8a2a303842616d808601d827e131804a04f84d51a9c83e30044d709c86d65b8929504fe1ea0128c121098c0a1ea8e9e6b0a69623b8ac28ef40f329e82860208c0e3049a66131804a1098c0a30586020f493a631b998625e801216b80f270f9ac229f8d9a23b8a9a48d883e8de83963a8843619f86860f89a3667b99820288a0a3e68fa63598f4e3b38642135a2be1338c820a4813d1a1da126d599a26de99f6697467f0d4834e20345af25e8c0a339839a76944c730484263038a7a13185fe16b80862a48a7a2ac896616d45ff09f868516bc4c66c285e22b09abd131c4c6012a26e4e544c701284263038a7a03e816e16b80861319b5e16d44c716b8086303804a10980fa05b8a7a1318a3616d44c7305903202384c516bcc0e304804a1098c1603e816e29e85fe16b827e19f8a8916bcc0e0128a7a16b8ea22b38e7516bc426305816e21485ad19fc86a0f8801117fcc0e304804a03e816e3fea0c26d78e662a2858116bdea283083e27e3459b2a78485153c3a20bd8de20fa91c913ec0b237d447719f9fc90e4e16e3a18d5e77b99ad0a9c0824e9429b42483920a68ec60a9424b01d8102092446f36ea201118c12a4e5444725c8991106ddf677a83fa771438702286950deddce77883e2784432329a8f9509ec37a0c8837e0be8aba09e434b0d78df90c5e7a616641e31b19da902cc0b204a8eba0c581e215c431704a80b202186950b0c5d63d640b3011872602c804a085861e04a84628ff847695782fa11b844626a87d295b834a0d884fa3118ca229e995639f8e22387a4c62bf8b122c185622dca21a0b085ae011812a106823233c9c850b0c2c204a8c3a2cb80461b8850e1b39eba1068d560c583ea7c09f12163873a15343177c29fae7219fe27f48386163809e0c544fb04a804a011846202c847611ba3fe4c2812a085a55e1f4836226a82fa8ff861e2298a7a6558e7e3888e1e9318afe2c181c22e48b9627d8a260858086187850e1b08ba623d8102050900511bc12a011804a11880b211da3fe08580863dc856e17f84fa29e8e5a11ba299106c04604a841a0fa9f0517fe306594447702c84628ff804a011821604a8efa11d856e15984fa287a3d113ecca231188a64c24477011804a085893e3d6812a011804a08580b2118a3fe3be8ca2111893e31187261978ea21439fc27f7a00a2298e3a39286be8b286ce1d0891a1589fb211d84fa0ab88e296da57626644fb7f0a5724e0858e21983467b544778ff82a20a4a57296f86a64f5858e460812e3218fd5118c0b2011804a0858086187812a8b1a26e03488fa05b8ad2490a2ee31682a221044471f1872d106c12a8148c5281c40b304a804a0118216106827e158856e1f88a6e3bf8f0218780b22b98af62a39c5211187d21438462311a551118dfde7c79fb235885fe439444704a82162a48f720d28bee6ec85a287684e611144570f69c7502cc0460128216106856204a856e09f87e229b8efe3c09c5202c88461688447085812a14384467568ba68099fde7c79fb27f083620d185fe11d87d27b5858e118444704a8c46115850e08584460fa84fa7c883623318c8d219dc9608c9fc1211c0b2011804a106827e29b812a2119c522a48f721878cba8719bb2297a22614991b102cc0461c9804a0858086106812a09f8a6e3bf8a923dc86be02ca1c621940b3))) (q (q (ReplayFast.packedGroup 6 0x8f29ac2000812e0419ea20fea13104bdd2a0fe9da1049c00a04a89420ec89fa04b90ea58188b6049417365a818104dc22200c410721881363ab9015002c4c60d6800a012821e02c8fee04aa2c616886aa0689d120589db9002c18202c812a091a262023819612a812a05c8282041800a18a410702c835e0d6818204a82460d2845e060812a01281069ba8f5a68688fa05ba5c1041e55e04182f505cc0b204a8182091834a0d680020d7808608fa63201286963d68172957424709c8086159856e0a1869628742238348cc6839421f0be84aa06580b20b28a6a8ab804a0c88e7266d856606b40ff37f80fd07bc3f200c41af0ca86dd060c04a13181820d781ae01181ee04a8222087835a8b14223131818206b8046091835a0884247131804607b812a03180028b188a5088c12a0009c820fa9d11087c45e156835a37e856e20d418306b84c601181ee060812a250885e131818206b812a011894216681ce3de89ee23e41af06b84c507fc1fe1159c9507fc3ea0fd9c5907bc0b21cd804661181fe8a6812a01192d607381ed07fca7a0118b7a04a4183131818206bd0d212a4183060804204a84c601181fe06b821e0888d6e091a78e4c5a791091c12a131804607f821e25088a63fe42232508ffa8ae88a5087c12a010818207f81ae13180460d680028b188aa20d856e158999237e41ff13180464b5984604aa2ee8a681ef0db88d506bd90e3548c4600c4183060819714884c5060c04204a81961d1804606089423ad81ae39c8a7a2518d729bf8e7a0eb98f662f8e223129f7e1d4989a26893362c1862506bc1961d1804604a8dca060845e250419704a8ac61318dca010812a011835e00081968d181ae33b83267cf41af81d83ea7ce41970d6a2c604a8046000835e06b81960e841af04a8046000835e3788dde06b82f60fa9fa906bc35a8b18046000819715b8196611a299065c12a20d88a9060cac604a417315382f613fa345059c3f61c5415b75683ea74f415382d9f860f89e95044c1fa4a186424a940cf99f9ace3c5409b1e78c5d024c696020a30501ac162759405f4009ecd014c0b23c240330149fde17e805e00ca0d622080527f781029ac8091017c06a014c032835805204a80460178c7e6afa3be9cd9d8a0588526731405300ca0d60199f5a0149ef20af84f602680ce7628172058846673183660d68396831a05279f84ae2e08b2a824815a0a286fa1648f9a3e8901e1ac86b617a838a18291ea56188264268daa0448ea2346a35a3a34113837846e13640cf0268032213a0d5026c0527bc8032835809a73180ce82e817276284b22ec40cf103803283580667d680ce762a2fe79f40cf02a84b2220a60d026c032835817e058a0ba9cd9d89014c032835834e731805205486a5014c34e33e9cc500cc032731805205e9fdd00cc0527f7803217e405f02c966a31f403300c805e1688129017c0320bc80321688052017803202683467bc409b7629fde7d6803231d83022e2a5621398f9a3ea836235990a68318ece81485ea23fa0da15986d67cb405f00c84160e080320149fde31d836283188222dd83468149ef20179d8a026a0da23f90da5d3844a14fa09280d861a299409b00c83820d8a0c681483467bc805e762811202a84522dd856e783856680d809a16397469ac8f9a3ea84c2216a20e408a0927098c9e20586f61a7952d017c4522dd80320b69b6a6dc875a0288f9a3e88faa88390a640888fe836856e783856680d858e065881614e8aca2b58d2e2c991d275b8c963788de61e1825e01790863f18405017c21e07f405300c80860149cc60589d8a04093a610340530d6803300c818201481667bc405306080ce00c80522ec9cc5014c05e7f7805279f85e68a881ed060c0ce01782167f7805200c9e7e31d843612e84c27bca0921c081823e6974e3e08fde0ae851682a8ee220841837f78b8a112a051033c05e0859fde2e6809305e9cc5017c0920179cc6014803279f8c7604080ce04a81ee0ee8f7e3e49f5a429800e7bc82ce02d83528318b2a2dda052060a0de06b8bc63728f168378aa607785bd06bc1021e987be82a808a1dc8f2a23e418337f8c19033ccfe0e5409379f805e7318062014803210d84a27bc8cb63e68f8207b82d201ec08a31b405f017803201e810201d93a501ede7e2ca82e23df834e7bc800e100406b20aa0b9014c0320339cc681480aa79f807a783a35601a809206081ae2cf86ca8368b4282a87fa92f807e913892e014820209141af0339cc600c9e7e783806a3e28f629c6824a0e39e0d060c09279f807a783806a00c80ce73180aa82e8c768318a722ca8b769c48f8a3e485823d890a62f087a61eca0aa01f8b621dea44e0148916086818e06b409379f807a783806a8d580320339cc682e8c7601d824a063846a8318a722ca8b769c48f8a3e485823d890a62f087a61eca44682a821a2d8877a24581ad01ee0520339cc6024a0c60bb8f7e11a80ce731807a00c80aa0d580527bc818e) (ReplayFast.packedGroup 6 0x9b781aa7809fae0638b4a34f83aa7f88b8a32d831210d847e16190f299242b33c69ece02780327918062085810a1e993a60209dea24c8f8e3d2a65108ec62e0ac8239143c59e0e2450b29a8e6a000418b143850a05e8189108c38a000418b65481fa181818a3fe8421062c28e01381da64b8e822d78189181c0323c683de021869671844239268629103ca0e29b92361cf80ca43f8aae065439b10d8395017c05e1554007001839a103808e021822a00c8c464e9860603e8421181c6060b280861038a0e2b4808e08a80320e584362868e260a1855643e856218e84ae35d85ba12e46071038086023822a00c854a1038c46312829e57144232d985b629b8a7a08f8ca108ac28e08a860239785b50e6c006168840d017ccc67329ef68a1a0ad001c6de0dc841610880320e686e27219fda7b39f0a0278b822fea23a754890a0179fce6eb8f9a3e98d663d299da2a880061819fae1589dea43387a699446e31b78372108803233d817a73046df0dc867f16881910e6c39a7f88cf683244c772184c67f6462f18b9465132c97a24184c9109c67e7824187061842519fe0a6247a0cd100c73e1008c420fd462f3f384650acca9a0ac862d192c5e292b463b3319cca15fc1627634557730816276144c71ef9fd1109dfd605f9c85061c18605e9cbd0e6ccd23319fd90c6dcca82b87be83242370e2a0f507ec80a0c68195046c3f619283ad00fce6600f802a1ae857d03cde663878d85037c2160468e5e291403f48d8a6e2a4827200f89de40680de03c86120b4a5e103cc11e8c18e2607e8272067856a44b84260f28422592890e08d40df8c1808238985ea16d869631b897a241839a00485fe343a28236684ae19f86860f89a3666099ee2828f1e3b3403f09c8a6e8c180823898a9200f85b61a593a6259897a17f9aa23438ab215888ee36684ae6fe403f047a30629b80de03c85fe184856a44ba616131855600f45ff0b48639155ce2607e81d603b861232a84ae2f8855610a44c7047a30607e827220c853644b83be0f284226a88d0e06782d2050c1a267a968103cca6e8c180de38981fa09c8a922a285fe25e890e23b8536225912e10a8caa03c40df0208e2607e827229b84c6067856a44b83be0f2842234382d205088ee03785fd14dc27229e8286389856a18485351b6e46a06546d703681951b4c79206546c32ad819508bcc4608b46bf27781951adc0ca10046b308381a10fec3fa0a6c2920ca400b00282991aac00a1ba40cf00280cd044c00a04440f300280f10e4c00a0e4465b00286591a9c00a1c7469f0028ce1172c00a1724133002813118bc00a18b44db00284d914dc00a14d469b002a2bd1a3c00a89346730028e2919ac00a269462b002877d189c00a233461b0028699096c00a096460b00287a917ec00a20945e700288e9166c00a2ea44430028441165c00a2d444cf00284cd164c00a19a458f0028671156c00a2f243c700283c5153c00a5f6454b002983114fc00a324453b0028c1d06cc00a06c4523002a2f9145c00a29244ff002a7d5135c00a21344c7002994d12fc00a4f644bb0028b8512cc00a47a44ab00291e1120c00a4794397002839511bc00a465446b0029575119c00a60a445f0029431115c00a55e44530029435112c00a61244070029859100c00a50b43fb00294410fdc00a51143f300294390f5c00a4fa43bb00294490ebc00a50143a300297d50e3c00a3c3438b0028f110e0c00a3c5436f00286d50d9c00a5c64357002971d0d2c00a5b7434700293c10cac00a562432700295810c8c00a5614303002952d0bdc00a55f42f300295510bbc00a54042eb002958d0b8c00a56442db002936d0b4c00a1b642c700286d10aec00a618425f0029855094c00a61742470029791062cf8606283d670d40fb00280f908bc64e00c4183060880a06542230028b861b48925087c0ca06540eb03a819507be4de06540df0478119034dc528b180de03441af3108031034c0d22b4419706b829e06541db38982722a48a7a25a41af00281da06b82a255c41db002957248d829250a41cb073822d06bc00a605829e56741a304882c5065c1960ad959d065d2363b241833dd9e521f0818a0c6417336b8215059c4be085412b09c8a8d030e7fa27c868d012c00a3af804a3a880c100dc0364e941270029395041c00a66b40b307281ba04781429ab8af9012c00a1524047164858a7b6400b02c800a04a804a04181820118126250a55a117412712a800a04184c6124812601180222b8816629d81d9059c10606082723b68129049c04a041a55a0604107012812a0418a6a66d8b7a041804a39c8d8e29a99b66118e7a002812a085802e1488afe534a29a12a856a06b4107012800a041812a25094d227889e6068410704a94d229b84aa13184920944027009810607b9e85041c1664ea4027009816680b404701284c61488046002812a0418af22f58bd29b4816e0088485041c5220118172002812a2839e1a04986f20ba89ae)) (q (ReplayFast.packedGroup 6 0x13801600e8a4629b99862a281269ec840900eca9218084ba134804a26b82c608d400f085804e2b880c209f8282018803a03d80622c2821602981220478c1209385f23b0874a23c800d03dc0620858c1230380c2029801600281220938a922a2891203d40ff41e817a75540c32c0821602980fe29b804a0488ae24718a760478016013800a04680c219aa6c20b184ba0e4a109046c0fe29b80a6118403b00e891243f8a9641940ff0a1826a0298122005800a093806203dcec20b184e102ec07667a8ad1029c2163038ae22bc83da30487062a280160028b0200a855e15c4063005800a09382c613a401708581aa0858ae22bc8b0a04a804e304824e047801629b838a154804a04881a217c99ea23c874a740804a23c874a05ea019005caf22c28ae204a824e8f4819e050400b2b8821609381b604781220298b0a002820e092400b2b8821606d812203d804e2c28c0e304824e00281a21718ec202e800e1bf874a2778649003c2163038c1209382de05e9b026bfa0167c59e4e7b48a8a018973e00389da77c80163d5400b00e891209a90fe2a58ed293788862a29986012838a108819605b9ee28dba01a740871200286b503dc216013824e18080f603f84e6046814623c88ee277a3be88d8dba014411b2c2804e0a386b103fc216013828e048811e0cc40f72c28216013828e093891206899ea5b840a70cc84e501bc06e028a2c501bc06e04940a32e6821501bca0e085810a18781de29b92362a682868f48ad201d80023c6817a106822601ba1d210e8d823a880731338642198406f046864e6e740670e08025011c27218f402371b83ea494a10d006c15e1868259001e0021efa00d000c0068b1873e58f800215b8019001c06600880a6000818a0d781fa0d0800603f401b0008562006806600c80220298002062835e0d09cba7329ca67139cc27339c9e1ce8b321838bf633182be3778369006c00215880a6062835e0e5843601980320d0801a08c806e1828d7616e81ce01186fa0f5406f029818a000835e058806600c834201b852a1554067000805f2d781b5008c0020088b5e2634023029818a000835e07e839612b84369cd80660d0803214c802272e9c627299c4e7308bfa03d80a24388f9a359902e0e78fea15985627339c223778762312a03d008c0a6000818a0d781fa0d0a7360e5843601980320588531006e04e811a2867b74003029800200684a60e5401b0dd80a600080660068472135818d006cb462634003029801a00880021258395008c0a6006848e0088ac62bc86962838082340833d000c0a601c801a0e6817e0e584920008e8245b828d000c18a07e800201781379268381017c0a606281fa0e5849235d80320008aa60178eda09c8591017c18a0174003000827603fc0fe04d427729b92361cf80ca1b0417f0629cba70d9cca71399f67004073006818a029835205f9cba70d9cca71380722d0839612582c105fc0a60068396125857e0e5849605f8162749417f0d4839610d84960ac803201b8cb620b8f9901bc16274d401b0c482b2062801a82b83120c181fa0c6819606d810e2d5837a01ba0e1006c3120c1818a029817e72e9c622d08bfe09d9cc20a383962dd802a1ae81b610d8b567338386145849e1289ca672d8d0e700855e03d9c9e3fa858a006438705f830609d83750b0cd1270042770629cba01c8b4202983527299c4e34486ca7008f7e182974e3cd9cb505fc18a09d81fa0c180a60e18b420e5835210d817e01882c27ba438705fa0a109dc31206281b62d582760e19e060208c6e0589d7d0e1c1a616042770c183120ac81b62d58b1a0a3850a0188276069a6ee0e1806e8338b769c48f924298bc22f18cd63728ac283a438706d828e142a6ee2d582b206287a603287be23e842648d84520a7937d09dc2b209d81961ef9e0a0208c6e155427702982b2062810e78281b62c6839610d80620589d1a1288276774410f00a8a0e1ab82b2020805631b810e6b089de8ef880e25e822901bc06e2cf43130c180a600c847211e83e60c49f66107818e10d806200c8b3612882c2365431300c8cca3fe8ea2103818d0c1dc367a0831206383120e180a670d8352365839610d89a218284f21be83050e1c18a79c831200c8b3278a9c3602983c21ef8b76331a7e27878b1e436a20a4308bfe0e5851610d84a212793f632583b213c86923b343130629e7270d82b207e9e7a1ef819697e81622839d2631b808221c90fe23981250b0db7632d41f3042850d062c08a00b8a0e2b482c20228c6e1a5818a064c472063c1620ec410324f838d029c0a6040818b2d681b5061c80e065410306180a606382b20629fd202982b27f69e46721828e013992e2d59fe604093a602081f277a410304081910accb4606dd92e06ac04e0a3418f02980862d793a603e992e16b9f29029c67e3c6817a085818e0298191063c2160e182b206584c63c69ece0428eba06580ca77a809e7918062085803224c8f7e3e2974e3d881b6) (ReplayFast.packedGroup 6 0x4f814248d8131054c9b62a6804a22f875235387d62eb8875050ca9a0ad85c904fd36a0a783ad04ec7821f286d104cc13255741374e9821104cc29e0e8412f1b4889104ac0421b480cd046c0ce84a80ad045ca1604e411329d85d9043c0da2f3410b00085dd03ec00207440f30008549039c00218440e3000828d036c00204740d71e98771033c81206540bb200819502bc80606540a31da8195024c7ee065408f1fc819501fc7de065407b1f6819501cc766065406f1fa8195019c0d606540630388195017c9d2065404f1e68195011c796065404327a819500fc00206f402b00f923600a403f1ff80420a8832100ecd4a15180020bf833900bc1d618f40272fa8195008cd4e39c40170008afe10a8e7d004c29e0a484cd001c08601f80068f6a4060798581001ca7a01fa67602180061fc87f691a988a87d8d8e2b9a18679991522ac8381001c65691a965d000c002004800602880160088ef629e800600480020d88d8239fa18607c802621d8221009c01200180223608a7a39fa186000861e14989ea8b785c1008c0222e68001008c0160e084fe00992360084027000800600482160d880260118f7200580761878a7a1f48e5a8589236088820e01580da0658bba00a402732380327f683de7d54017004800629e984639e8e723888e269a98171001c00205d805e00b800201d8a0e2b48a7a0a193a600483d2397948e01292368ef8eed000c01229e80020138006009806239781b62d1801636683d2076803a00f401700580630138071009c04e0048a7a0098e7a085810a167402701380020048a7a0098b7a06d8b46018803b7668039009ca7a0194007013801229e804a001948e2de8026019ce2639d8b5606d4007013801201981b62d18b5a01b9bca04d800501bc1b62d68b4601e406701b804e0048f3a08585f60198c2a3494067013801208585f63ce806e29e8e26012811613e8962001a49a019406f013801201b8e22397817101bc04e004806e0ac804e0048a7a3a0870636685b6022807b04d8181013c002004a426168805e07f817a0134073004806d013c162056404729e8e26861856601140072028196000800601380721ed9c920fb9c4101ccef280140072028196000807201e87c23b5800501ecee600040731ec87be0b7404f7a583ee803402b1cf872a0a48321008c0ae0fe401300480222e68002039a42600a839612582de058812d00ac01204293a6020802210e8ea22e6802a146811a20f92362a6800201c91620aa869a19c8c4a153402b0248011008c012005c10a0058e81004c02a48d8a920048a7a008804e116805e01e807614993a627784ca8588e5e2af407b013845a00480e601e812a1db407b0008152202819671b83e20c5402300480e61218142057835a04f81961ee8022000402b29e802e0348125004c07a073812601e802a0ac81b6073808231b8b562d68b5e2c5804e2a6883e02388ee32b810e8ef834e3a8822a00486860f89a0a6899a3e1c28dde026c29a133408f29e802a01e808202681b60ac81ce4e98c6e2d783962399c3e149808d026c96e25e822a8de408f129837501ec02a06d8b562d7858100ac02a01e808743e8b6a3d68d9287f407b00a8a0e3cb807a064402b0448ea229e80863cc8a0e00a8a9220f81da2aa808e23b90fe0ec816211c80761f985b62688e0e396857603380f216c84f20a286fa16486720b881320ca82f61108da217b408f48d8a9a2398196149800211c80ca05883b21828fe21bb84cd00ac086283802e00a8f320448a7a23e819a2a587920e0865a9b4a49a01d824a2b485b64408e5a2db8db1021ca7a0218e7e3888112861a3920d6835e0b283960be8afe02383828738c6602688f5023c35a0d783962aa82869b68562065835a000835e02e808e1888cc20fa86a1023c35e12b82c6370a45226581b1021c086023811229e8e5a03e85b5044ca7a6118e72044804a05a411305b8112022a6621dd87ea534416f48da3be149411329e8e72611811205ae6a62504113000923620f8a7a39e8e2239c84da1cf8112315816a0d78bda087847105ac16a0328196277a6d905ac0020c283fe378870e0ae415f7e1a1260faa0b5050c35e12140e7039819623188da05086aa051c29e56e4143039819623188de48da22104fc35e202a46a3d6412b64b845a6fd40e70e5889a29e80e69178749039c89a0398146226813e04a879229e81421828d0e16484f1051c89a04f8146039c6ae1e4802a06d8b462d6880a039824a64c93a5051c8e2234889a04a879229e802a00b814201e824a182800263c862634386425fb41433cc8a96226888a0ec8a3a05a85b601d847104fc4961269af904ac7922a5812a0d6835e111897640a412b0d6835e202411b10788f2125849a8f240f72398195030c3a600240bb197801a70984b9029c1060a7872101ac17a01a40630b184ba04f403b006836e04f40170a9a305003c9ee065400b2c28216029824e00380ba30399ea0688912304800a))))) (q (q (q (ReplayFast.packedGroup 6 0x51ce1a0bc407305180720c241470cf830a48d81450cfc2b60c2415b9fe815a863430b11a830a48d854d0c2c33e119428f0a3805a06d8e360e384768aca0821c280310a3c2a229882020d3996e42b8ff606d8e360a38e160968e4e35383c629d81e6895428f29882020d3996e42d911642c90c642b8ff642a9ca226e8e360e3828e0ad8a6212a84b20b882fe0c2a2510a3c1b6038828e9168dde820434f0ad83290d0c2a20bd433f0a884690cec1b66714333004808a4e941ef43d8319042e35a09740b72d6a7269a081ed00fc70a7ef4017352810a005a53e00f4017352838214889f2360867a005402b02d80290cbe50a00a432319d80290c7cfae00a431b13680290a5c29600a42e70b980290c5ca4e00a431340480290c3c57a00a430b31e80290c1cd7e00a42ff1cc80290bec58e00a42f320e80290b7cca600a42d353780290b3d1c200a42cb4c080290b1c95600a42c375380290afd22a00a42bb5a480290acd68e00a42a79cf80290a6d29e00a428f37b80290a2c85600a42834a0802909fd27a00a427b41b802909dddb600a4273444802909ad31a00a425f6108029096d30600a424f9a28029092d27e00a423f5ab802908ee43600a423785a802908cc51200a422f321802908acc8200a422730f8029088cc3600a421f2288029085c8c200a4203232802907fc8d200a41fb346802907ccbba00a41eb3aa8029078cede00a41db3478029075c50200a41d31418029072cd2200a41c73ba8029058c02a038822d023c2ae016407f00081ce0218092058807e105808d057c1ce057418f35381ce160818e0d8823d068d9ea06841bf0a882d9016c05a0c941b34f993621a09391016c04a119805a09741af0a4832504cc2a20ab82d9013c04e061403b00e8131018c06204c402f00b813106ac43e04c419b14d8131065c5fe04c417f072813105ec1e204c416709e8131058cd0204c415f3098131055cc9a04c414f0ed8131052c5ea17e413f17a85e504bc5ea166411344b8131040e30a04c40ff8f4813103bd9e204c40e712f8131037d10604c40c3039813102fdba204c40a703b8131028e30604c409f8988131025dba604c40933898131023c63e04c408709c813101fc54604c407b17a836d01bc6c604c406b00a869e1568d09017c0a648d8191006c21201a801a138801201783be04f405f01a801a13880120efa4aa01785e20128382025405f022a449006c05e004801a929405f01a8012006811e017819a99d807e04f83be13999ea053a59a28f85d5017ca76004801a02180c201b8216066805e8cc8f2101bc01200684c2066812e178817a1d280fd01ac08a04782ce004801a622806a0c781e901ac012006988a066805e0b3831e044401b2d68b4e04f40130218196023809200a8012006806e01e82160759d9a0dc84b601a407b084801101bc0120848086004801a01b8196024808e0dc406f129816501ac4ba1a2401b065806a29b8b5a00480f62a4806e0218a7e0ef83ca047a63e00280de8ec827e87e4013065806a29b801201b96c5004c06a29b819600a80f60238086047809e00480be32e8596040807a028a3d2055801a05240a329b8e0a2068156028814b7658162737410329b890628ca28101ec06a29b819603d8a9201e806e0b4836e16c82725bb9aa102fc012027819601a810203d815600a8cba064814a0a49062100815e76c4013027819601b806a29ba37a047810200a80f62a48a9a021a61602f8f9e0f281aa037827e87e8e66064814a24f8011052c2ee11a906e11540df24180de24d40bf09c8a7e2418d2624d40b719181ad027c19601a810200a80f6024808e021807232e809e0aa8f51028c65e2ed8019027c15614482aa0a7937a4d8a21e322907276b9c1274c9d8e3f69a721bb809e12240730aa875d01ac06a24f819601a808e021809223c8a9686783760288072241807a01b80b609a827e2b48ec287f80be437832e34d899d02dc5d601ac1029298ade047a6fe01a81b2065807a023808606f81c6885816e23c83820c3889605280b605f41c70e281bf9298aee2b98ae29bf806a998804a08e86ce06488b29578d5e85481b73108029040c196023a2c501acb5a92981e601a8b5a929a1fe399810101aca7e0f28196028890623c8a962d68092023806e0218a7601a887a0dc8ec209a81c64199986398a1f901ac04a01a41b30218212065808e024837d06aca7e085419f28f826a17c41970658e05066c08a0f340d702280d5065c08a03583ce2d89b9501ac06a44a4193104868d025c63600a40873d680860b28c71021c44e3d68b6a02583ce01780864718126014a379063dffe248418b1f3894a1f541830a4845505fc0260dd417b1d288f20b7406315a802d015c06201541771af9131015c0660154173075813105bca1628e8e7d05ac42e04c415f1178c8a0d1415b0818202068403701d80369f3414329b86be2ac413f1858029001c0ba00180cd04cc13204f82f104cc29204c413f0aa8133) (ReplayFast.packedGroup 6 0x1b4800a02280ea046400b002805e1b6801300780120068a7a48d80320ad9202034401b002805d004c00a0648072007801207f8232000821200f9fd5004c01e00c81260049b0a0aa801e2a693624e281c60ae8d89004c192002c01e01c8e3606d81620138a9200281d600681fe29b802a021802e004a0126bf80dd00bc072007804e48d81e2002827a00b809500cc29e007402f01c802a023804d00ac01e002801a0758436191866601e9fcd006c072007804e29b9236078800a09e81b605883ca00a801a0a782aa03f937a0109aa64df401b007804e058801217880d6050400b01c81fe0158072007800a00b84f6006802a0138a6e48d81b600c81e203f86ee0a782aa4e49aa60b480760109379006c01e01c81e205881b61d3801a2128c76414910e097402f01c801e06d8719002ce36002804e29b8539002c05601a801e0138a6e1af805a058801238d811e026817203f9d2e8ac8432002a7a200b804e29b80fe0708081026c072007804e48d80f6298825a45a905a0cb881e025c29e13b4083007816238da2b20ef8432068406b194801e01c8162004823201a80821d4809619183ca7f4409700780720138162004808f01a808206d804203b804d020c04e48d8077007829e137406b6a9804d016c01e058801238d91ae0138c769a08c0a2d59ace01a805a48da59601c801e0788232097910e3fd910a728a4fa1bb82fd01ac04e03d8cad016c0720078c7607881b61d48232097988e4434057007804e48d82aa0a79361013c07200781e20a381620ad829e0aa804e4e040530ad801d013c1ce056404301c81a60c782f1007c042007825248d83ba0a482e1010ca9a00786a500ec00e01aa39d00bc04e07740271af8075007c01e010805201c8a9a010801e015845200d8026386813e133802e27883f6100803a0ce8316353903e45e812e3a491522568bae0b740570798a76010801e0a1826e0b682a20fc85e20cc8939010c5a601c81fe00d80260108082036805a0a898da42a90b27289042403a7fa023830201c863285980c606e8152015408f01c802600d81fe010805a63690aa728a7fa08e90ae414806e0a8808203680022969236386838211582ee0ca824e31d808e048819d023c07229e80020a1811602c405b48d808203e8059020c0720108a5a48d80360098e1a023840606d828e0208246403917a3fd818e393408301c92360208405023c07248d81fe00d80260a898da42a9ca240382ea0c08083073a1660a3404348d804101bc072294881e09a402f2a6802d009c082040805e021808248d9c0a00980430d08449009c072009808600781ea010808238d92360e2806e3848a6206d818e393829645582468e38325020c072009801e00d808e0fd840238480420b680820f5996645e918624f90ba114831600e83f208098d900ec01e0fd82f200e845d023c0c2028856a04c809e0fc8ef6133408311b81a9010c072010828d01bc20a01b817a59fa2e205383360b540432a6923613340270098102010406b0478055010c01e010805306f83f1010c0260078a9a48d803600bc83e133402701c8026085801e00b92360fd834601a8402384822e07481fa4429ca208d82d900bc07200982160258042381808e057402701c80260c6802e0bc8081009c02600bc072007802e48d83f60d1806a09e845d00bc04a0e2802d009c2f2009889a025817e010c09601280420148405010c0420a882e9010c07229481b638480420d2809a45e91863fd90ba39398da353a2f20d9409b8c582ed010c04201c409701c801e0fd83460fc804308b81d20c382e6442894e72882a5009c0720bc838a01286d2010801e009812a02e80b607fa13203a8401023c04a00080e203c838a84c40770338012061402330c8021014c0720918356074a09a08b810900bc07207f88f214f8cba84d401f01c8036007802e372805201d80830a3810501dc07229b829298fa37a0ba82f60b086bd00dcea207b804900bc02e00d818200ec2be01c4037007821a064402f0a4832a00b807200782ea06b821a0bc803a032821627882fa1d4833a0c58d4e40f917a01d8e6e062a7ce2568bae02a83128f982a645482ee197814a31d803605a403b01c801e0ba81ae0bc80ca271821627884820be893e0bd87520ce8316353903e45e8e6e04e818a2568bae0c4a3e60a991520bb865e0528c7603b81666fe808204d402f24f82f5007c0720238a9a0ab831a87a8a7a08681fe0c28a5a09d89b20bc809a0a48da212c84aa115881e00b8e1a0b382820c1824a0958266098878e1e2904e41d822208982866cb81a61d5801e968402f0ab831a0238a9a086800209d82f20268da20a4845608a8086024803a02f809600b8302197852e07d85d289f8e9900ec0a207080920218482000812206580e61b98039026c31a026427701ca1ea0ab831a023830a07f8a9a08680ca02680721d48a5a09d828a16a82990c2c2920bd42f303d8141023c08e0abc83e06bc2ae06b411b0038119)) (q (ReplayFast.packedGroup 4 0xa0822a01e878201381da2eb812200386d62b4810d005c00600c801600a9391005c01a00c8006004938a005937a4e4806e01e81764e0401700c80064e4800a226803200180124e28da201d917e46090c644580164e080561504017006800a226803200180124e280360bc81f2270804e37a80220724013006883e00c80060149381003c002009400700c801a014923688f95e600e800a5748006031809e0054007006800200f805248da23e579800654f803a00295d2003920207380da09081222f7400f014923601289f200395fe01787860048da60c8403b48d80524808e06019401748d80521474007006807e48d805248081ce013803e0128a7a00e9606005800a38695d201c808a08a910a46081da41a8bae01a800e011800500ec00208381ce48d8e0600e406700680020038a7a07385be081806609040030008019007c1b200740730c18071027c89e01c409b7478071025ddde007408f0b2801d022c2c600740830ac801d01ec27e01c40776bd801d01ac23e01c405f1d48071016c81e01c40572948071013c2320074043087807100fc1fe01c402f0aa801d00ac66e0074013173801d002c00a00482f2049400b00486d2003800a03a80ad002c012) (ReplayFast.packedGroup 3 0xd939200480a619782d20288c320188111004c03200180124e29392368800a4de80364d8801e026400b00c80064e4800a226803200180124e280360059362020808e0bc91864e090ba015996d005c002006800e024800600c80124e281560258da2002889a00d804e01493820bc81f2270827230c819a044400f000801a00c8006004938a00d918a00593920e08da201d802a45f91824319116003800a0bc889a07c8082270814601380da0728dea4d880960768c32353820e0488c7605b85f1003c002006803200180124e2939201d918244580160e08036462937a010805a))) (ReplayFast.packedGroup 1 0x2e000801a0138032001800a4de800e0218092)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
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
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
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
  have Z1629:=zu 31 0 [30,29,63] (by decide)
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
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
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
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3427:=zb 10 3 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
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
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3534:=zb 21 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  intro h8 h16 h70 h78 h79 h84 h90 h92 h94 h102 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32526 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 27 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z1119 u6 6),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1884,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1884,Z1884⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 3 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1210,(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),Z1210,Z1210⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [47,55,59] [] 0 0 (by decide)) u120 120),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2856,(zp false [3,39,63] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [14,47] [16] 1 0 (by decide)) u79 79),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1475,(R (zp true [14,47,61] [] 0 0 (by decide)) u79 79),Z1475,Z1475⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3102 u92 92),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z936,(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),Z936,Z936⟩,⟨(R u16 Z1633 16),(zp true [22,28,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3309,(zp false [20,23,24] [] 0 0 (by decide)),Z3309,Z3309⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 35 2 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.1.1⟩,⟨Z1151,(zp true [11,31,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1964,(zp true [31,38,59] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2748,(zp false [3,17,51] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z342,(m.conC 8 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z342⟩,⟨Z1280,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u79 79) u120 120),Z1280,Z1280⟩,⟨Z2205,(zp false [3,20] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z613 u80 80),(zp true [21,61] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1521,(zp true [21,22,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.2.1.2.1.1,(zp false [17,57] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3173,(zp false [17,20,63] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R u84 Z1016 84),(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3341,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 4 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1167,(zp true [11,38,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2032,(R (zp true [35,37,61] [] 0 0 (by decide)) u102 102),Z2032,Z2032⟩,⟨Z2795,(zp false [3,20,63] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z372 8),(zb 62 3 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.1,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u90 Z2985 90),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1581,(zp true [21,31,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3210 u94 94),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1042,(R (zp true [11,14,47] [] 0 0 (by decide)) u79 79),Z1042,Z1042⟩,⟨Z1784,(zp true [26,28,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3489,(zp false [20,33,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,(zb 48 0 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z139⟩,⟨Z1188,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1188,Z1188⟩,⟨Z2061,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u120 120),Z2061,Z2061⟩,⟨(R Z2839 u127 127),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [11,61] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,37,59] [] 0 0 (by decide)) u79 79) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,57] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1603,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1603,Z1603⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3272,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3272,Z3272⟩⟩,⟨⟨Z1090,(zp true [11,22,31] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1856,(R (zp true [26,55,59] [] 0 0 (by decide)) u120 120),Z1856,Z1856⟩,⟨(R Z2651 u20 20),(zp false [33,57] [46] 0 1 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3525,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 29 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1125,(zp true [11,28,41] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1888,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 55 2 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u8 Z1221 8),(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2860,(zp false [3,53,63] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,59] [16] 1 0 (by decide)) u79 79),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1490,(R (R (R (zp true [14,55,62] [] 0 0 (by decide)) u79 79) u120 120) u127 127),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1639 16),(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R (R Z3314 u120 120) u127 127),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 1 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.2.1.1.1⟩,⟨Z1155,(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),Z1155,Z1155⟩,⟨(R Z1968 u6 6),(R (zp true [31,47,55] [] 0 0 (by decide)) u120 120),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2756,(zp false [3,18,39] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R Z349 u72 72),(m.conC 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨(R u90 Z1286 90),(R (zp true [14,28,31] [] 0 0 (by decide)) u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2947,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [22,31] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (zp true [21,26,55] [] 0 0 (by decide)) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.2.2.1.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3181,(zp false [17,23,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u84 Z1022 84),(zp true [59,61] [32] 0 1 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1742,(R (zp true [22,47,55] [] 0 0 (by decide)) u120 120),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3395,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 4 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1176,(zp true [11,41,59] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z2047,(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),Z2047,Z2047⟩,⟨Z2807,(zp false [3,23,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1365,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u79 79) u127 127),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u90 Z2991 90),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1585,(zp true [21,35,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3234,(zp false [17,33,51] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1064,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u79 79) u127 127),Z1064,Z1064⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,31,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3496,(zp false [20,51,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 48 4 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u84 Z175 84)⟩,⟨Z1192,(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79),Z1192,Z1192⟩,⟨(R u8 Z2065 8),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u102 102) u127 127),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2844,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [14,26] [32] 0 0 (by decide)) u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1423,(R (zp true [14,38,47] [] 0 0 (by decide)) u79 79),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3061,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3276,(zp false [18,23,39] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨Z1095,(zp true [11,22,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1862,(zp true [28,31,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2662,(zp false [51,53] [40] 1 0 (by decide)),Z2662,Z2662⟩,⟨Z3534,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 5 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u70 Z1133 70),(zp true [11,28,61] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 56 2 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u84 Z1232 84),(R (zp true [14,22,61] [] 0 0 (by decide)) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2176,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u120 120) u127 127),Z2176,Z2176⟩,⟨Z2866,(zp false [6,17,20] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z571 16),(R (R (zp true [14,62] [16] 1 0 (by decide)) u79 79) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1505,(zp true [21,22,26] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.2.1.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z969 84),(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1660,(R (zp true [22,31,55] [] 0 0 (by decide)) u120 120),Z1660,Z1660⟩,⟨bk49.1.2.2.1.1,(zp false [24,33] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3320,(zp false [20,23,54] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 1 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z1159,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨Z2012,(R (zp true [31,55,59] [] 0 0 (by decide)) u120 120),Z2012,Z2012⟩,⟨(R (R Z2781 u102 102) u120 120),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 61 2 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1341 90),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2225 43),(zp false [3,39] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2968 u26 26),(zp false [6,23,57] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1573,(zp true [21,28,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3189,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1031 84),(R (zp true [11,14,22] [] 0 0 (by decide)) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1756,(R (zp true [22,55,59] [] 0 0 (by decide)) u120 120),Z1756,Z1756⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3417,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 4 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1180,(zp true [11,47,59] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2052,(R (zp true [35,55,61] [] 0 0 (by decide)) u120 120),Z2052,Z2052⟩,⟨Z2812,(zp false [3,24,39] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨Z455,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z455,Z455⟩,⟨Z1383,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u79 79) u120 120),Z1383,Z1383⟩,⟨Z2242,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,39,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [31,47] [32] 0 1 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1589,(zp true [21,41,47] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2456,(zp false [20,33] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3264,(zp false [17,39,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z1070,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1070,Z1070⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3503,(zp false [20,53,57] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,(zb 51 2 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z182⟩,⟨Z1196,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1196,Z1196⟩,⟨(R u8 Z2069 8),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2848,(zp false [3,33,39] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,31] [16] 0 0 (by decide)) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R (zp true [14,38,62] [] 0 0 (by decide)) u79 79) u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,51] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3070,(zp false [9,20,54] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1625,(zp true [22,26,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3280,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3280,Z3280⟩⟩,⟨⟨Z1100,(zp true [11,22,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1869,(zp true [28,31,61] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u84 Z2669 84),(zp false [51,63] [46] 0 1 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3546,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 3 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z1143 u94 94),(zp true [11,31,38] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1939 u102 102),(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(zp false [3,17,23] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),(m.conC 2 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨(R Z1275 u26 26),(R (R (zp true [14,26,37] [] 0 0 (by decide)) u79 79) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,(zp false [3,6] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2916,(zp false [6,17,54] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z582 16),(zp true [21,47] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1514 u94 94),(zp true [21,22,38] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3153 u127 127),(zp false [17,20,39] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z979,(zp true [47,61] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3328,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 5 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z1163,(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),Z1163,Z1163⟩,⟨Z2021,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),Z2021,Z2021⟩,⟨(R (R Z2786 u102 102) u120 120),(zp false [3,20,51] [] 0 0 (by decide)),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 62 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.1.1,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u90 Z2979 90),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,59] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1577,(zp true [21,31,38] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.2.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R Z3206 u94 94),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u84 Z1038 84),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1779 u102 102),(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2575,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3462,(zp false [20,30,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 2 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1184,(R (zp true [11,55,61] [] 0 0 (by decide)) u120 120),Z1184,Z1184⟩,⟨Z2057,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u102 102) u120 120),Z2057,Z2057⟩,⟨(R (R Z2835 u120 120) u127 127),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,47] [32] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1398,(R (R (zp true [14,37,38] [] 0 0 (by decide)) u79 79) u102 102),Z1398,Z1398⟩,⟨bk43.2.1.2.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [6,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z796 16),(zp true [31,61] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1593,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1593,Z1593⟩,⟨(R Z2483 u80 80),(zp false [20,51] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3268,(zp false [17,53,57] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨Z1082,(R (zp true [11,21,55] [] 0 0 (by decide)) u120 120),Z1082,Z1082⟩,⟨Z1849,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1849,Z1849⟩,⟨Z2633,(zp false [30,63] [46] 0 1 (by decide)),Z2633,Z2633⟩,⟨Z3519,(zp false [23,24,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,(zb 52 1 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),Z194⟩,⟨Z1200,(R (zp true [14,21,61] [] 0 0 (by decide)) u79 79),Z1200,Z1200⟩,⟨(R (R (R Z2099 u72 72) u102 102) u120 120),(zp true [41,47,61] [] 0 0 (by decide)),(R (R (R Z2099 u72 72) u102 102) u120 120),(R (R (R Z2099 u72 72) u102 102) u120 120)⟩,⟨Z2852,(zp false [3,39,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1468,(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),Z1468,Z1468⟩,⟨bk107.2.2.1.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3077,(zp false [9,23,39] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1629,(zp true [22,28,31] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.1.2.1.2.2,(zp false [23,30] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3284,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3284,Z3284⟩⟩,⟨⟨Z1108,(zp true [11,26,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1876,(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),Z1876,Z1876⟩,⟨Z2681,(zp false [53,63] [40] 1 0 (by decide)),Z2681,Z2681⟩,⟨Z3557,(zp false [23,30,51] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 27 3 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z1120 u6 6),(zp true [11,28,31] [] 0 0 (by decide)),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1885,(R (zp true [28,55,59] [] 0 0 (by decide)) u120 120),Z1885,Z1885⟩,⟨Z2705,(zp false [3,6,30] [] 0 0 (by decide)),Z2705,Z2705⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 54 5 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u8 Z1211 8),(R (zp true [14,22,35] [] 0 0 (by decide)) u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [47,55,61] [] 0 0 (by decide)) u120 120),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2857,(zp false [3,51,53] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,47] [32] 0 1 (by decide)) u79 79),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1477,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u127 127),Z1477,Z1477⟩,⟨bk45.1.2.1.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3103 u92 92),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z957 u20 20),(zp true [38,59] [32] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1636,(R (zp true [22,28,55] [] 0 0 (by decide)) u120 120),Z1636,Z1636⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R (R Z3311 u120 120) u127 127),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 3 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z1152,(zp true [11,31,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z1965 u6 6),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2749,(zp false [3,17,53] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z345,(zb 59 3 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z345⟩,⟨(R u90 Z1281 90),(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2206,(zp false [3,20] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1523,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨(R u109 Z2328 109),(zp false [17,63] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3176,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (zp true [55,62] [16] 1 0 (by decide)) u120 120) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,38,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3351,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 42 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1168,(zp true [11,38,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2043,(zp true [35,38,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2796,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 62 4 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1360,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u79 79) u120 120),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u90 Z2987 90),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [28,55] [16] 1 0 (by decide)) u120 120),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(zp true [21,31,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3220,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1044,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u79 79) u120 120),Z1044,Z1044⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,28,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3491,(zp false [20,39,51] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,(zb 48 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z141⟩,⟨Z1189,(R (zp true [14,21,22] [] 0 0 (by decide)) u79 79),Z1189,Z1189⟩,⟨(R u8 Z2062 8),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u102 102) u120 120),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2841,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1410 u92 92),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,63] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3047 u127 127),(zp false [9,17,23] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1609,(R (zp true [21,55,59] [] 0 0 (by decide)) u120 120),Z1609,Z1609⟩,⟨bk49.1.1.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3273,(zp false [18,20,53] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨Z1091,(zp true [11,22,35] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1858,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1858,Z1858⟩,⟨(R Z2652 u20 20),(zp false [39,51] [40] 1 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3527,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 29 2 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u70 Z1127 70),(zp true [11,28,47] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1889,(zp true [31,35,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(zp false [3,6,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 55 3 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R Z1223 u20 20),(R (zp true [14,22,47] [] 0 0 (by decide)) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2155,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z2155,Z2155⟩,⟨Z2861,(zp false [3,57,63] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R Z559 u79 79),(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1492,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),Z1492,Z1492⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z962,(zp true [41,61] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u16 Z1641 16),(zp true [22,31,38] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2521 113),(zp false [23,57] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u120 120) u127 127),(zp false [20,23,39] [] 0 0 (by decide)),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 3 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R u65 Z34 65)⟩,⟨Z1156,(zp true [11,35,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R Z1969 u6 6),(zp true [31,47,59] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2757,(zp false [3,18,53] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(zb 61 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),(R (R Z350 u72 72) u79 79)⟩,⟨(R u90 Z1287 90),(R (zp true [14,28,38] [] 0 0 (by decide)) u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2949,(zp false [6,23,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z618,(zp true [22,47] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1541 u26 26),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk45.2.2.1.1.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3182,(zp false [17,23,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u84 Z1025 84),(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1749,(zp true [22,47,59] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3412,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z1177,(zp true [11,41,61] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2048,(zp true [35,47,61] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2809,(zp false [3,23,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,31] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1368,(R (R (zp true [14,35,37] [] 0 0 (by decide)) u79 79) u102 102),Z1368,Z1368⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u90 Z2992 90),(zp false [6,30,54] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [31,38] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1586,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3235,(zp false [17,39,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1065,(zp true [11,21,22] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,31,55] [] 0 0 (by decide)) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3498,(zp false [20,51,57] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z176,(zb 48 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z1193,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1193,Z1193⟩,⟨Z2066,(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),Z2066,Z2066⟩,⟨Z2845,(zp false [3,30,39] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1432,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u79 79) u120 120),Z1432,Z1432⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3063,(zp false [9,20,23] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1622 u79 79) u127 127),(R (zp true [21,61,62] [] 0 0 (by decide)) u127 127),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3277,(zp false [18,23,53] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨Z1096,(zp true [11,22,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1863,(zp true [28,31,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u84 Z2663 84),(zp false [51,53] [46] 0 1 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3540,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 11 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1134,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1134,Z1134⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(zb 57 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u84 Z1238 84),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2177,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Z2177,Z2177⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [14,62] [32] 0 1 (by decide)) u79 79) u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1506,(zp true [21,22,28] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z970 84),(zp true [47,59] [16] 1 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [22,31,59] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.1.2.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3322,(zp false [20,23,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 2 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z1160,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1160,Z1160⟩,⟨Z2017,(R (zp true [31,55,61] [] 0 0 (by decide)) u120 120),Z2017,Z2017⟩,⟨(R Z2782 u120 120),(zp false [3,20,30] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z359 8),(zb 61 3 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1342 90),(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z2972 u26 26),(zp false [6,23,63] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1574,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1574,Z1574⟩,⟨bk109.2.2.1.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3195,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1034 84),(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1771,(R (zp true [22,55,61] [] 0 0 (by decide)) u120 120),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3427,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 4 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1181,(zp true [11,47,61] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u8 Z2053 8),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2813,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2813,Z2813⟩⟩,⟨⟨Z459,(zp true [11,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1384,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z1384,Z1384⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [31,55] [16] 1 0 (by decide)) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1590,(R (zp true [21,41,55] [] 0 0 (by decide)) u120 120),Z1590,Z1590⟩,⟨Z2475,(zp false [20,33] [46] 0 1 (by decide)),Z2475,Z2475⟩,⟨Z3265,(zp false [17,51,53] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨Z1072,(zp true [11,21,38] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1837,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3505,(zp false [20,53,63] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(zb 51 3 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R u84 Z183 84)⟩,⟨Z1197,(R (zp true [14,21,47] [] 0 0 (by decide)) u79 79),Z1197,Z1197⟩,⟨Z2080,(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),Z2080,Z2080⟩,⟨Z2849,(zp false [3,33,51] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [14,31] [16] 1 0 (by decide)) u79 79),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (zp true [14,41,47] [] 0 0 (by decide)) u79 79),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3072,(zp false [9,20,63] [] 0 0 (by decide)),Z3072,Z3072⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1626,(zp true [22,26,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3281,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3281,Z3281⟩⟩,⟨⟨Z1102,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z1102,Z1102⟩,⟨Z1870,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1870,Z1870⟩,⟨(R u84 Z2670 84),(zp false [53,54] [46] 0 1 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3547,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 4 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1148,(zp true [11,31,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1949,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1949,Z1949⟩,⟨Z2737,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z310 8),(zb 59 0 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨(R Z1276 u26 26),(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2202,(zp false [3,9] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z584 16),(R (zp true [21,55] [32] 0 1 (by decide)) u120 120),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1515 u94 94),(zp true [21,22,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3158,(zp false [17,20,51] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z980,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),Z980,Z980⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (zp true [22,37,61] [] 0 0 (by decide)) u102 102),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3333,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 41 0 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1164,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1164,Z1164⟩,⟨Z2025,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z2025,Z2025⟩,⟨Z2787,(zp false [3,20,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z363 8),(m.conC 6 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u79 79) u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u90 Z2982 90),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1578,(zp true [21,31,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [18,53] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3207 u94 94),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u79 79) u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1780 u102 102),(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3464,(zp false [20,30,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 3 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1185,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1185,Z1185⟩,⟨(R u8 Z2058 8),(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2836 u120 120),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,47] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1399,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u79 79) u102 102),Z1399,Z1399⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1597,(R (zp true [21,47,55] [] 0 0 (by decide)) u120 120),Z1597,Z1597⟩,⟨(R Z2484 u80 80),(zp false [20,51] [46] 0 1 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3269,(zp false [17,53,63] [] 0 0 (by decide)),Z3269,Z3269⟩⟩,⟨⟨Z1083,(zp true [11,21,59] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1850,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1850,Z1850⟩,⟨Z2639,(zp false [33,39] [40] 1 0 (by decide)),Z2639,Z2639⟩,⟨Z3521,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 53 5 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1201,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u79 79) u127 127),Z1201,Z1201⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2853,(zp false [3,39,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [14,37] [32] 0 1 (by decide)) u79 79) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1469,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u79 79) u127 127),Z1469,Z1469⟩,⟨Z2294,(zp false [17,20] [40] 1 0 (by decide)),Z2294,Z2294⟩,⟨Z3089,(zp false [9,23,53] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1630,(zp true [22,28,35] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3302,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3302,Z3302⟩⟩,⟨⟨Z1110,(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),Z1110,Z1110⟩,⟨Z1878,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1878,Z1878⟩,⟨bk49.2.2.1.1.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3559,(zp false [23,30,53] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 28 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z1121 u6 6),(zp true [11,28,35] [] 0 0 (by decide)),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1886,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 55 0 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u8 Z1215 8),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u79 79) u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2858,(zp false [3,51,63] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [14,55] [16] 1 0 (by decide)) u79 79) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1481,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u79 79) u120 120),Z1481,Z1481⟩,⟨(R u45 Z2312 45),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u92 92),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z958 u20 20),(zp true [38,61] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1637 16),(zp true [22,28,59] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R (R Z3312 u120 120) u127 127),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 4 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1153,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1153,Z1153⟩,⟨(R Z1966 u6 6),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2750,(zp false [3,18,20] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(zb 59 4 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R (R Z347 u72 72) u79 79)⟩,⟨(R u90 Z1283 90),(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2942,(zp false [6,20,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1528,(zp true [21,26,31] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨Z2329,(zp false [18,20] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3177,(zp false [17,23,30] [] 0 0 (by decide)),Z3177,Z3177⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (zp true [55,62] [32] 0 1 (by decide)) u120 120) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3357,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 42 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1173,(zp true [11,41,47] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2044,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),Z2044,Z2044⟩,⟨Z2797,(zp false [3,23,33] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [11,14] [16] 1 0 (by decide)) u79 79),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1361,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Z1361,Z1361⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u90 Z2988 90),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1583,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3229,(zp false [17,30,53] [] 0 0 (by decide)),Z3229,Z3229⟩⟩,⟨⟨Z1051,(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),Z1051,Z1051⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3493,(zp false [20,39,53] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 48 2 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u8 Z159 8)⟩,⟨Z1190,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1190,Z1190⟩,⟨Z2063,(R (R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u120 120) u127 127),Z2063,Z2063⟩,⟨Z2842,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [14,22] [32] 0 1 (by decide)) u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u79 79) u102 102) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.2.1.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3052,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1619 u79 79),(R (R (zp true [21,55,62] [] 0 0 (by decide)) u120 120) u127 127),(R Z1619 u79 79),(R Z1619 u79 79)⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3274,(zp false [18,23,24] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z1093,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1093,Z1093⟩,⟨Z1859,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1859,Z1859⟩,⟨(R Z2653 u20 20),(zp false [39,53] [46] 0 1 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3528,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 29 3 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1128,(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),Z1128,Z1128⟩,⟨Z1890,(R (zp true [31,35,55] [] 0 0 (by decide)) u120 120),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(zp false [3,6,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 9 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u84 Z1228 84),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2169,(R (zp true [55,59,61] [] 0 0 (by decide)) u120 120),Z2169,Z2169⟩,⟨Z2864,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2864,Z2864⟩⟩,⟨⟨Z565,(R (zp true [14,61] [16] 1 0 (by decide)) u79 79),Z565,Z565⟩,⟨Z1503,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u79 79) u127 127),Z1503,Z1503⟩,⟨bk109.2.1.1.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u84 Z967 84),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1642 16),(zp true [22,31,41] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,(zp false [23,63] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨(R Z3316 u120 120),(zp false [20,23,51] [] 0 0 (by decide)),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,(zb 37 4 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z35⟩,⟨Z1157,(zp true [11,35,61] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1996,(zp true [31,47,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2769,(zp false [3,20,23] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(zb 61 1 (by decide)),(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,⟨Z1293,(R (zp true [14,28,41] [] 0 0 (by decide)) u79 79),Z1293,Z1293⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2957,(zp false [6,23,53] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [22,55] [32] 0 1 (by decide)) u120 120),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk45.2.1.2.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3185,(zp false [17,23,63] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨(R u84 Z1027 84),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1754,(zp true [22,47,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3413,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,(zb 44 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1178,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1178,Z1178⟩,⟨Z2049,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z2049,Z2049⟩,⟨Z2810,(zp false [3,23,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1369,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1369,Z1369⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,23] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2993,(zp false [6,33,54] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u16 Z784 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1587,(R (zp true [21,37,61] [] 0 0 (by decide)) u102 102),Z1587,Z1587⟩,⟨Z2435,(zp false [20,30] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3236,(zp false [17,39,53] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z1067,(zp true [11,21,31] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [30,39] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3500,(zp false [20,51,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 51 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u84 Z177 84)⟩,⟨Z1194,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u79 79) u102 102),Z1194,Z1194⟩,⟨(R u8 Z2067 8),(zp true [38,47,59] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2846,(zp false [3,30,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [14,28] [16] 1 0 (by decide)) u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.2.1.2.1.1,(zp false [9,33] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3065,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨Z883,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z883,Z883⟩,⟨(R (R Z1623 u79 79) u127 127),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨(R u49 Z2505 49),(zp false [23,24] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3278,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3278,Z3278⟩⟩,⟨⟨Z1097,(R (zp true [11,22,55] [] 0 0 (by decide)) u120 120),Z1097,Z1097⟩,⟨Z1864,(R (zp true [28,31,55] [] 0 0 (by decide)) u120 120),Z1864,Z1864⟩,⟨(R u84 Z2664 84),(zp false [51,54] [46] 0 1 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3543,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u70 Z1137 70),(zp true [11,31,35] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 57 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z300⟩,⟨(R (R Z1251 u72 72) u120 120),(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2178,(zp false [20] [40,46] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk49.2.2.2.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1507,(zp true [21,22,31] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.1.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z971 84),(zp true [47,59] [32] 0 1 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1673 u92 92) u94 94),(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨bk49.1.2.1.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3324,(zp false [20,23,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 3 (by decide)),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨Z1161,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1161,Z1161⟩,⟨Z2018,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z2018,Z2018⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [3,20,33] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u8 Z360 8),(zb 61 4 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1343 90),(R (zp true [14,28,61] [] 0 0 (by decide)) u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2973,(zp false [6,24,39] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [26,47] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(zp true [21,31,35] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.2.1.1.2,(zp false [18,33] [46] 0 1 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3198,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (zp true [11,14,28] [] 0 0 (by decide)) u79 79),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1772,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u120 120) u127 127),Z1772,Z1772⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3434,(zp false [20,30,33] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1182,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1182,Z1182⟩,⟨Z2055,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u102 102) u120 120),Z2055,Z2055⟩,⟨Z2832,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1385,(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),Z1385,Z1385⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.1,(zp false [6,39,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [31,55] [32] 0 1 (by decide)) u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1591,(zp true [21,41,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2478,(zp false [20,39] [40] 1 0 (by decide)),Z2478,Z2478⟩,⟨Z3266,(zp false [17,51,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z1076,(zp true [11,21,41] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1840,(R (zp true [26,37,61] [] 0 0 (by decide)) u102 102),Z1840,Z1840⟩,⟨Z2626,(zp false [30,54] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3506,(zp false [20,57,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(zb 51 4 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R u84 Z187 84)⟩,⟨Z1198,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u79 79) u120 120),Z1198,Z1198⟩,⟨(R (R Z2097 u72 72) u102 102),(R (zp true [41,47,55] [] 0 0 (by decide)) u120 120),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2850,(zp false [3,33,54] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [14,31] [32] 0 0 (by decide)) u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1466,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u79 79) u120 120),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3073,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (zp true [37,55] [16] 1 0 (by decide)) u102 102) u120 120),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1627,(zp true [22,26,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3282,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3282,Z3282⟩⟩,⟨⟨Z1104,(zp true [11,26,31] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1874,(zp true [28,35,59] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R u84 Z2674 84),(zp false [53,57] [40] 1 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3553,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 5 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1149,(zp true [11,31,47] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1955,(zp true [31,38,47] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2738,(zp false [3,17,33] [] 0 0 (by decide)),Z2738,Z2738⟩⟩,⟨⟨Z320,(zb 59 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z320⟩,⟨(R Z1278 u26 26),(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,(zp false [3,17] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,18,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z589,(zp true [21,59] [16] 1 0 (by decide)),Z589,Z589⟩,⟨(R Z1516 u94 94),(R (zp true [21,22,55] [] 0 0 (by decide)) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3165,(zp false [17,20,53] [] 0 0 (by decide)),Z3165,Z3165⟩⟩,⟨⟨Z982,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z982,Z982⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,38,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3335,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 1 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z1165,(zp true [11,38,47] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2026,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z2026,Z2026⟩,⟨Z2789,(zp false [3,20,54] [] 0 0 (by decide)),Z2789,Z2789⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 62 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2983,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2983,Z2983⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1579,(zp true [21,31,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [18,54] [46] 0 1 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3208 u94 94),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1781,(zp true [26,28,31] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,⟨Z3465,(zp false [20,33,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1186,(zp true [11,59,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R u8 Z2059 8),(R (zp true [37,47,61] [] 0 0 (by decide)) u102 102),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2837 u120 120) u127 127),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1407 u92 92),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1599,(zp true [21,47,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R Z2485 u80 80),(zp false [20,53] [40] 1 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3270,(zp false [18,20,23] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z1088,(zp true [11,21,61] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1851,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z1851,Z1851⟩,⟨Z2645,(zp false [33,53] [40] 1 0 (by decide)),Z2645,Z2645⟩,⟨Z3522,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk1.2.1.2.2.2.2,(zb 54 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk1.2.1.2.2.2.2⟩,⟨(R u8 Z1204 8),(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u120 120),(R (zp true [41,55,61] [] 0 0 (by decide)) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120)⟩,⟨Z2854,(zp false [3,39,54] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1470,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u120 120),Z1470,Z1470⟩,⟨bk45.1.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3100 u92 92),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u16 Z1631 16),(zp true [22,28,38] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3303,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3303,Z3303⟩⟩,⟨⟨Z1113,(zp true [11,26,59] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1879,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.2,(zp false [57,63] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3575,(zp false [23,30,54] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 28 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u70 Z1124 70),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1887,(zp true [28,59,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 55 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u8 Z1217 8),(R (zp true [14,22,38] [] 0 0 (by decide)) u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [47,59,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2859,(zp false [3,53,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [14,55] [32] 0 1 (by decide)) u79 79) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1483,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u120 120),Z1483,Z1483⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3105,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z959 u20 20),(zp true [41,47] [32] 0 1 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1638,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1638,Z1638⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R Z3313 u127 127),(zp false [20,23,30] [] 0 0 (by decide)),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 0 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1154,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1154,Z1154⟩,⟨(R Z1967 u6 6),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2754,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(m.conC 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1284 90),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u79 79) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2946,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [22,31] [16] 1 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1534,(zp true [21,26,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3179,(zp false [17,23,39] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u84 Z1021 84),(zp true [59,61] [16] 1 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1731,(zp true [22,41,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3388,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 2 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1175,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z1175,Z1175⟩,⟨Z2046,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z2046,Z2046⟩,⟨Z2804,(zp false [3,23,39] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z406,(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),Z406,Z406⟩,⟨Z1362,(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u90 Z2990 90),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z750,(zp true [31,35] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1584,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3232,(zp false [17,33,39] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1063,(R (zp true [11,14,61] [] 0 0 (by decide)) u79 79),Z1063,Z1063⟩,⟨bk43.1.1.2.2.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3495,(zp false [20,39,63] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 48 3 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z165 u20 20)⟩,⟨Z1191,(R (zp true [14,21,28] [] 0 0 (by decide)) u79 79),Z1191,Z1191⟩,⟨(R u8 Z2064 8),(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2843,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1420,(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,20] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3056,(zp false [9,17,54] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1620 u127 127),(zp true [21,59,61] [] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3275,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3275,Z3275⟩⟩,⟨⟨Z1094,(zp true [11,22,38] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1860,(zp true [28,31,38] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨(R Z2654 u20 20),(zp false [39,54] [46] 0 1 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3533,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 30 3 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u70 Z1131 70),(zp true [11,28,59] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk45.1.1.2.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,9,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 55 4 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1229,(R (zp true [14,22,59] [] 0 0 (by decide)) u79 79),Z1229,Z1229⟩,⟨Z2175,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u120 120) u127 127),Z2175,Z2175⟩,⟨Z2865,(zp false [6,9,54] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z568,(R (zp true [14,61] [32] 0 1 (by decide)) u79 79),Z568,Z568⟩,⟨Z1504,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u127 127),Z1504,Z1504⟩,⟨bk109.1.2.2.1.2,(zp false [17,39] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z968 84),(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u16 Z1644 16),(zp true [22,31,47] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3318,(zp false [20,23,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 0 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1158,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1158,Z1158⟩,⟨Z2006,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z2006,Z2006⟩,⟨Z2778,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u79 79),(m.conC 7 (by decide)),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1306,(R (zp true [14,28,47] [] 0 0 (by decide)) u79 79),Z1306,Z1306⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2958,(zp false [6,23,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1572,(zp true [21,28,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3186,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u84 Z1028 84),(R (zp true [11,14,21] [] 0 0 (by decide)) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1755,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3415,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 2 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1179,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z1179,Z1179⟩,⟨Z2050,(R (zp true [35,55,59] [] 0 0 (by decide)) u120 120),Z2050,Z2050⟩,⟨Z2811,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2811,Z2811⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1371,(R (zp true [14,35,47] [] 0 0 (by decide)) u79 79),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(zp false [6,39,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [31,47] [16] 1 0 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1588,(zp true [21,38,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u16 Z2455 16),(zp false [20,30] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3237,(zp false [17,39,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1068,(zp true [11,21,35] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3501,(zp false [20,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(zb 51 1 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R u84 Z181 84)⟩,⟨Z1195,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1195,Z1195⟩,⟨(R u8 Z2068 8),(R (zp true [38,55,61] [] 0 0 (by decide)) u120 120),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2847,(zp false [3,30,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,39] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3067,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1624 u79 79) u127 127),(zp true [22,26,31] [] 0 0 (by decide)),(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨bk113.1.1.1.2.1,(zp false [23,24] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3279,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3279,Z3279⟩⟩,⟨⟨Z1099,(zp true [11,22,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1867,(zp true [28,31,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2668,(zp false [51,57] [46] 0 1 (by decide)),Z2668,Z2668⟩,⟨Z3545,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 1 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u70 Z1140 70),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u102 102) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2731,(zp false [3,17,20] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),(zb 57 3 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1254,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z1254,Z1254⟩,⟨Z2195,(zp false [23] [40,46] 0 1 (by decide)),Z2195,Z2195⟩,⟨bk49.2.2.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z579,(zp true [21,47] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R Z1513 u94 94),(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z972 84),(zp true [47,61] [16] 1 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [22,35,61] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.1.2.2.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3325,(zp false [20,24,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 4 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1162,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1162,Z1162⟩,⟨Z2020,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z2020,Z2020⟩,⟨(R (R Z2784 u102 102) u120 120),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 61 5 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1353 90),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u90 Z2976 90),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [26,47] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [18,39] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3201,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1778 u102 102),(zp true [22,59,61] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2574,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2574,Z2574⟩,⟨Z3437,(zp false [20,30,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1183,(R (zp true [11,55,59] [] 0 0 (by decide)) u120 120),Z1183,Z1183⟩,⟨(R u8 Z2056 8),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2834 u120 120) u127 127),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [11,47] [16] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1397,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u79 79) u127 127),Z1397,Z1397⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,33] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [31,59] [32] 0 1 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1592,(zp true [21,41,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2482,(zp false [20,39] [46] 0 1 (by decide)),Z2482,Z2482⟩,⟨Z3267,(zp false [17,53,54] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z1077,(zp true [11,21,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1843,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1843,Z1843⟩,⟨Z2628,(zp false [30,57] [46] 0 1 (by decide)),Z2628,Z2628⟩,⟨Z3517,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 51 5 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨Z1199,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1199,Z1199⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),(zp true [41,47,59] [] 0 0 (by decide)),(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨Z2851,(zp false [3,33,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z512,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),Z512,Z512⟩,⟨Z1467,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3075,(zp false [9,23,30] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R Z908 u26 26),(R (R (zp true [37,55] [32] 0 1 (by decide)) u102 102) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1628 16),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3283,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3283,Z3283⟩⟩,⟨⟨Z1106,(zp true [11,26,35] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1875,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1875,Z1875⟩,⟨(R Z2675 u120 120),(zp false [53,57] [46] 0 1 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3555,(zp false [23,30,33] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1150,(R (zp true [11,31,55] [] 0 0 (by decide)) u120 120),Z1150,Z1150⟩,⟨Z1960,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),Z1960,Z1960⟩,⟨Z2746,(zp false [3,17,39] [] 0 0 (by decide)),Z2746,Z2746⟩⟩,⟨⟨Z326,(zb 59 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z326⟩,⟨(R Z1279 u26 26),(R (zp true [14,26,47] [] 0 0 (by decide)) u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2204,(zp false [3,18] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [21,59] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),(zp true [21,22,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.1.2,(zp false [17,57] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3171,(zp false [17,20,57] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z988,(R (zp true [55,59] [32] 0 1 (by decide)) u120 120),Z988,Z988⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,38,55] [] 0 0 (by decide)) u120 120),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3337,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 3 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.1⟩,⟨Z1166,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Z1166,Z1166⟩,⟨Z2029,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z2029,Z2029⟩,⟨Z2792,(zp false [3,20,57] [] 0 0 (by decide)),Z2792,Z2792⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 62 2 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,57] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2984,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R (zp true [21,31,55] [] 0 0 (by decide)) u120 120),Z1580,Z1580⟩,⟨Z2382,(zp false [20,23] [40] 1 0 (by decide)),Z2382,Z2382⟩,⟨(R Z3209 u94 94),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1782 u102 102),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk49.2.1.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3488,(zp false [20,33,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 10 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z1187,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1187,Z1187⟩,⟨Z2060,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),Z2060,Z2060⟩,⟨(R (R Z2838 u120 120) u127 127),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,59] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1408 u92 92),(R (R (R (zp true [14,37,55] [] 0 0 (by decide)) u79 79) u102 102) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,54] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,54,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1600,(zp true [21,47,61] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R Z2486 u80 80),(zp false [20,53] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3271,(zp false [18,20,24] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z1089,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),Z1089,Z1089⟩,⟨Z1853,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1853,Z1853⟩,⟨(R Z2650 u20 20),(zp false [33,53] [46] 0 1 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3524,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.1,(zb 54 2 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R u8 Z1209 8),(R (zp true [14,22,28] [] 0 0 (by decide)) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2102,(zp true [41,59,61] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z2855,(zp false [3,39,57] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨Z533,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),Z533,Z533⟩,⟨Z1471,(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3101 u92 92),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1632,(zp true [22,28,41] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk113.1.1.2.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3306,(zp false [18,53,57] [] 0 0 (by decide)),Z3306,Z3306⟩⟩,⟨⟨(R Z1118 u6 6),(zp true [11,26,61] [] 0 0 (by decide)),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1882,(zp true [28,47,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.2.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3581,(zp false [23,30,57] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
