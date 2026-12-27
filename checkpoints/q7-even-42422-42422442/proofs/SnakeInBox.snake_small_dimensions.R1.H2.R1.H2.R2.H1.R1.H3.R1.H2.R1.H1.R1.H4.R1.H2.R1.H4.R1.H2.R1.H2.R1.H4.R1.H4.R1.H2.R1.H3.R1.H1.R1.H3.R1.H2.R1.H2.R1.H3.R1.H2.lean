import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s15833 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138552693194836) (lf 90119) (lf 90119)) (lf 175926223028280) (lf 17114718415) (lf 13423370312)) (node (node (lf 24740957921293) (lf 1152999579327774732) (lf 24740957921293) (lf 24740957921293)) (lf 8707854109071898132620) (lf 139104664527037) (lf 139646432804880)) (node (node (lf 7969714099905612644488) (lf 936853188714823742) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1777753) (lf 3326251) (lf 900806791724777500)) (node (lf 10994736881380117200906) (lf 1585320401457315920) (lf 3187075) (lf 1144001175226941470))) (node (node (node (lf 1409359877) (lf 1144026463994478656) (lf 1409359877) (lf 1409359877)) (lf 125908377247941) (lf 9224480056519836713138) (lf 954870335869190202)) (node (node (lf 927828394254614662) (lf 1153025967607234572) (lf 927828394254614662) (lf 927828394254614662)) (lf 53331750412361) (lf 9445881521099733975230) (lf 711652306021744664)) (node (lf 1279038238836817932) (lf 14564270233) (lf 3195205) (lf 13690830876)) (node (lf 1378164162030886946) (lf 1925351) (lf 107212987154448) (lf 138546787123240))) (node (node (node (lf 2617368583) (lf 134155385176180) (lf 2617368583) (lf 2617368583)) (lf 57729259987013) (lf 974951) (lf 1135019269370642508)) (node (node (lf 117108257235091) (lf 9002947938064399990804) (lf 117108257235091) (lf 117108257235091)) (lf 1745107) (lf 3514795) (lf 10200875032)) (node (lf 123705863954585) (lf 1663131) (lf 3375445) (lf 954873077803057180)) (node (lf 3825541145) (lf 16443547845) (lf 954870333587488792) (lf 1144027563506122796))) (node (node (node (lf 900803497552822404) (lf 7674674271766769500168) (lf 900803497552822404) (lf 900803497552822404)) (lf 13758980235) (lf 8523833451) (lf 1134990677302771728)) (node (node (lf 1253527) (lf 140751448309840) (lf 1253527) (lf 1253527)) (lf 974937) (lf 3490077) (lf 9297996766251510611992)) (node (lf 15302172834) (lf 16980386013) (lf 3514795) (lf 918821190502809630)) (node (lf 16912982202) (lf 16846282987) (lf 139651063988252) (lf 16912449600)))) (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (lf 565315) (lf 2105581) (lf 13826023502)) (node (node (lf 9463480452) (lf 1153011673955860492) (lf 9463480452) (lf 9463480452)) (lf 100949364644900102929465414) (lf 9445872513900345000124) (lf 13690830864)) (node (node (lf 1269787) (lf 140750643232836) (lf 1269787) (lf 1269787)) (lf 5973385241) (lf 3309875) (lf 1134993975837704220)) (node (lf 59926403964965) (lf 9445746397716005191888) (lf 3416479) (lf 9298167906335885885470))) (node (node (node (lf 4630814725) (lf 1008922871206674496) (lf 4630814725) (lf 4630814725)) (lf 7822338331541218279556) (lf 8389566565) (lf 112163272884288)) (node (node (lf 1225023080250851340) (lf 1098966279539032078) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 53331750395921) (lf 17249067261) (lf 900803493189877784)) (node (lf 1279072873654419468) (lf 680011) (lf 3293511) (lf 16912449564)) (node (lf 1089973376418857106) (lf 1990819) (lf 10939269136) (lf 15033172012))) (node (node (node (lf 13355835527) (lf 1152998479547695112) (lf 13355835527) (lf 13355835527)) (lf 114912455598217) (lf 7986815033) (lf 1144030866671910996)) (node (node (lf 116558434312338) (lf 127555966599272) (lf 116558434312338) (lf 116558434312338)) (lf 1744981) (lf 3457297) (lf 1008889885857513496)) (node (lf 15033704600) (lf 6510321749) (lf 3490133) (lf 1144026463994478620)) (node (lf 11585104751532957843482) (lf 7449927719) (lf 107212987154460) (lf 109963645616186))) (node (node (node (lf 2885787659) (lf 1044938476770623496) (lf 2885787659) (lf 2885787659)) (lf 59928551710733) (lf 17114816755) (lf 4295196688)) (node (node (lf 1237127) (lf 846770199440212004) (lf 1237127) (lf 1237127)) (lf 778263) (lf 3440927) (lf 7822320290746845429784)) (node (lf 1368199) (lf 794719) (lf 3244397) (lf 109961766567966)) (node (lf 35738356244511) (lf 68726792233005) (lf 1008913529518686238) (lf 138551887888456)))) (node (node (node (node (lf 1204359) (lf 9298113878533520130106) (lf 1204359) (lf 1204359)) (lf 1663171) (lf 1908945) (lf 15033983072)) (node (node (lf 13691363460) (lf 846777894411108364) (lf 13691363460) (lf 13691363460)) (lf 8191291231262545068174) (lf 14093884496544902529118) (lf 17046683664)) (node (node (lf 2080595979) (lf 9002947964452679057476) (lf 2080595979) (lf 2080595979)) (lf 729161) (lf 3375425) (lf 138546786926620)) (node (lf 1564843) (lf 9445746397715736690848) (lf 3383707) (lf 13690830888))) (node (node (node (lf 10000375941) (lf 9372081019704308629600) (lf 10000375941) (lf 10000375941)) (lf 1630279) (lf 139104664461525) (lf 139648916504640)) (node (node (lf 10403094675) (lf 1153055654555844622) (lf 10403094675) (lf 10403094675)) (lf 123709085573321) (lf 141304291885280) (lf 1134990677302804504)) (node (lf 10551960982613777399830) (lf 1007643) (lf 3539273) (lf 954865381221548060)) (node (lf 1107989974287270054) (lf 7315693637) (lf 123158389325840) (lf 918836583665713196))) (node (node (node (lf 22541666230281) (lf 140748226887688) (lf 22541666230281) (lf 22541666230281)) (lf 8560262138234951729288) (lf 1693418338862694456) (lf 83564762955792)) (node (node (lf 1677910035) (lf 1044939577892864062) (lf 1677910035) (lf 1677910035)) (lf 102762974726248130400632852) (lf 3375385) (lf 109961363914776)) (node (lf 417827) (lf 6241820749) (lf 3359067) (lf 1135023662652096540)) (node (lf 103916399583387) (lf 1908841) (lf 107214866432028) (lf 123157785346106))) (node (node (node (lf 13624254603) (lf 1153029265873731592) (lf 13624254603) (lf 13624254603)) (lf 100344237589254090412032012) (lf 16846250171) (lf 86864371630096)) (node (node (lf 10330428896601853558792) (lf 1062952877159186468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1777875) (lf 3178789) (lf 8265096191712208519192)) (node (lf 31338833158153) (lf 1843423) (lf 3482023) (lf 123155906297886)) (node (lf 1564859) (lf 16980484301) (lf 123158389325864) (lf 123158993305676)))) (node (node (node (node (lf 1335443) (lf 1135017065582231616) (lf 1335443) (lf 1335443)) (lf 97926681115943859833552900) (lf 7986896947) (lf 17046683683)) (node (node (lf 113810124955787) (lf 936852085981970444) (lf 113810124955787) (lf 113810124955787)) (lf 1712209) (lf 141304358985975) (lf 112155286831120)) (node (lf 12550660251) (lf 14564368585) (lf 3506497) (lf 139646432804892)) (node (lf 1958055) (lf 1925349) (lf 3506559) (lf 16912449576))) (node (node (node (lf 13221666949) (lf 140746884276236) (lf 13221666949) (lf 13221666949)) (lf 13490512007) (lf 138554908639444) (lf 1135017070347386952)) (node (node (lf 46731190542357) (lf 936852086518841364) (lf 46731190542357) (lf 46731190542357)) (lf 14027432137) (lf 3293443) (lf 86871619387416)) (node (lf 8191210140627843104918) (lf 1810635) (lf 3408207) (lf 116553870213148)) (node (lf 1515577) (lf 15638241445) (lf 878288798956634136) (lf 927851479636181036))) (node (node (node (lf 110511187370119) (lf 7674611221371986198536) (lf 110511187370119) (lf 110511187370119)) (lf 5302231115) (lf 8523849851) (lf 10200743952)) (node (node (lf 2080563207) (lf 140750240350270) (lf 2080563207) (lf 2080563207)) (lf 9003002018649834406036) (lf 3375389) (lf 138548666662936)) (node (lf 1466531) (lf 6241755165) (lf 3375457) (lf 86865713889310)) (node (lf 9224227824150620029082) (lf 7315742795) (lf 116559171977244) (lf 13690830912))) (node (node (node (lf 1155085) (lf 9002947931467330224136) (lf 1155085) (lf 1155085)) (lf 130306960629901) (lf 1711436586065690716) (lf 4295294992)) (node (node (lf 10330573028832560971784) (lf 1044938479991849016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 2023623) (lf 3260711) (lf 9371954879332323426328)) (node (lf 10994520700901422022666) (lf 1843297) (lf 3424633) (lf 900806791725056030)) (node (lf 1564831) (lf 16040911055) (lf 13087752250) (lf 123159127523406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139652204838996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 21475369022) (lf 17248936169) (lf 13690830883)) (node (node (lf 42333143965709) (lf 1153002877862707212) (lf 42333143965709) (lf 42333143965709)) (lf 8707854107422429315212) (lf 139104127525053) (lf 12482723856)) (node (node (lf 7969822190145161576596) (lf 1098982775300456510) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 6510288981) (lf 3195187) (lf 918821190502694940)) (node (lf 15772115115) (lf 123709622460577) (lf 3219847) (lf 9371846796239801221150))) (node (node (node (lf 1409392645) (lf 954876376337989696) (lf 1409392645) (lf 1409392645)) (lf 117111747289221) (lf 2007157) (lf 1008913531397734458)) (node (node (lf 9346855575561) (lf 1153029266142167052) (lf 9346855575561) (lf 9346855575561)) (lf 44535523123217) (lf 9445881521099197104318) (lf 83565836730392)) (node (lf 10478164980977407000588) (lf 761931) (lf 3227973) (lf 13825064988)) (node (lf 1378164161560985618) (lf 1990887) (lf 13086556176) (lf 139646432968744))) (node (node (node (lf 9597689991) (lf 846753704886501384) (lf 9597689991) (lf 9597689991)) (lf 57729259970569) (lf 2023667) (lf 1144026468625399884)) (node (node (lf 117108257235077) (lf 1153055654958497812) (lf 117108257235077) (lf 117108257235077)) (lf 1728707) (lf 3375377) (lf 83567179005976)) (node (lf 10805821592) (lf 2056347) (lf 3391829) (lf 1135017065582231580)) (node (lf 1515672) (lf 16443547813) (lf 1008913529116033048) (lf 1144030862041055276))) (node (node (node (lf 109961364447366) (lf 9002839845076273135624) (lf 109961364447366) (lf 109961364447366)) (lf 8634004080183119200394) (lf 8523833403) (lf 1143997876691730448)) (node (node (lf 10671546515) (lf 140753864228980) (lf 10671546515) (lf 10671546515)) (lf 729111) (lf 3522845) (lf 9371783742546483036184)) (node (lf 125355399856260) (lf 14832804045) (lf 3539297) (lf 927828389891768350)) (node (lf 16912982202) (lf 16040943819) (lf 13087522846) (lf 17046683712)))) (node (node (node (node (lf 1335429) (lf 900822184887844922) (lf 1335429) (lf 1335429)) (lf 581699) (lf 1941713) (lf 14227767331)) (node (node (lf 112159649513604) (lf 6789167508031340363788) (lf 112159649513604) (lf 112159649513604)) (lf 100948774286038799349235726) (lf 9445872513899808129212) (lf 14227767312)) (node (node (lf 2080612379) (lf 140751448539216) (lf 2080612379) (lf 2080612379)) (lf 6510288969) (lf 3359035) (lf 1144001175226662940)) (node (lf 59926403964941) (lf 8302034753247350751392) (lf 3506557) (lf 360488))) (node (node (node (lf 9463472261) (lf 9371900862525073948744) (lf 9463472261) (lf 9463472261)) (lf 8412634141899923931268) (lf 8389566549) (lf 116561319460928)) (node (node (lf 1225023080250851336) (lf 7010591488410552565774) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 53331750363153) (lf 141304359002337) (lf 918817891967795224)) (node (lf 1302559) (lf 679963) (lf 3408201) (lf 17046683676)) (node (lf 12416606375) (lf 8929278100447367282850) (lf 13086752784) (lf 16912449580))) (node (node (node (lf 13356032135) (lf 7674485120582419595272) (lf 13356032135) (lf 13356032135)) (lf 8560262142083443769540) (lf 7852597305) (lf 1135030264486920288)) (node (node (lf 116558232961156) (lf 134153036365940) (lf 116558232961156) (lf 116558232961156)) (lf 64327135043605) (lf 3522833) (lf 1143997876691894296)) (node (lf 303139) (lf 6510321741) (lf 3539285) (lf 954876376337989660)) (node (lf 103916399648939) (lf 16040911047) (lf 13086556188) (lf 112162668904506))) (node (node (node (lf 2885804043) (lf 140750105935880) (lf 2885804043) (lf 2885804043)) (lf 59928820162629) (lf 17114816747) (lf 109955994845200)) (node (node (lf 1253401) (lf 846777896021721124) (lf 1253401) (lf 1253401)) (lf 581655) (lf 3473695) (lf 9298059816646293913624)) (node (lf 1892519) (lf 778319) (lf 3342701) (lf 112160789856286)) (node (lf 69823350956091) (lf 110016824868412175078228012) (lf 1144021518340046878) (lf 139651399532616)))) (node (node (node (node (lf 1597575) (lf 9298167921729048674362) (lf 1597575) (lf 1597575)) (lf 1613893) (lf 2105553) (lf 16912449571)) (node (node (lf 1171471) (lf 7010591487311040937996) (lf 1171471) (lf 1171471)) (lf 8781650092566125297806) (lf 14093884496544902398014) (lf 102258876825616)) (node (node (lf 3959676955) (lf 1153035866970128452) (lf 3959676955) (lf 3959676955)) (lf 5973286937) (lf 3408193) (lf 139646432772124)) (node (lf 1400975) (lf 876647) (lf 3408255) (lf 13825065000))) (node (node (node (lf 11074117765) (lf 950373879711924232) (lf 11074117765) (lf 11074117765)) (lf 5302198343) (lf 1135041812513980628) (lf 139651063988288)) (node (node (lf 12013707411) (lf 828750302298963988) (lf 12013707411) (lf 12013707411)) (lf 14027448521) (lf 3162371) (lf 1143997876691763224)) (node (lf 10551960982613777399822) (lf 104576584825608356753915930) (lf 3391821) (lf 1135009369000722460)) (node (lf 1107989974287270038) (lf 7315693605) (lf 138551552344080) (lf 954865381221548076))) (node (node (node (lf 40133852274697) (lf 846766899026231304) (lf 40133852274697) (lf 40133852274697)) (lf 8560262142083443769480) (lf 1693418338057388088) (lf 711652306021711888)) (node (node (lf 2080579607) (lf 1062953976402378814) (lf 2080579607) (lf 2080579607)) (lf 134704470204565) (lf 3408153) (lf 112160387203096)) (node (lf 1351843) (lf 8389369941) (lf 3391835) (lf 1144030862041055260)) (node (lf 138001394393259) (lf 7047028777) (lf 13086752796) (lf 138550948364346))) (node (node (node (lf 10403045515) (lf 8560226073697495678984) (lf 10403045515) (lf 10403045515)) (lf 100344827939107644646129676) (lf 2072701) (lf 10603446288)) (node (node (lf 10330573028832560988180) (lf 846777896155938854) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1827033) (lf 3227941) (lf 9298113859841822457880)) (node (lf 57728185999397) (lf 1827023) (lf 3252619) (lf 138549069316126)) (node (lf 12819325087) (lf 1957999) (lf 139651063988264) (lf 138552156323916)))) (node (node (node (node (lf 1597587) (lf 1144024264971190336) (lf 1597587) (lf 1597587)) (lf 117111747322053) (lf 16577896691) (lf 17047249022)) (node (node (lf 10671480967) (lf 1062952875548573708) (lf 10671480967) (lf 10671480967)) (lf 44535523156041) (lf 141304358985967) (lf 113254932676624)) (node (lf 12550627475) (lf 14564368537) (lf 3522881) (lf 12482723868)) (node (lf 1564815) (lf 1990885) (lf 3539327) (lf 17046683688))) (node (node (node (lf 13221798021) (lf 12617777235) (lf 13221798021) (lf 13221798021)) (lf 15503843527) (lf 2023543) (lf 1144024269602144328)) (node (node (lf 46731190509573) (lf 1098981673104474132) (lf 46731190509573) (lf 46731190509573)) (lf 15101206733) (lf 3318163) (lf 6862900447727854010392)) (node (lf 8191210140627843104910) (lf 2056413) (lf 3440975) (lf 138546787123228)) (node (lf 35737953443865) (lf 16443613413) (lf 107212584779800) (lf 1008916274136809516))) (node (node (node (lf 110511187370117) (lf 7674647250169005228040) (lf 110511187370117) (lf 110511187370117)) (lf 7181279307) (lf 8389615723) (lf 837753097467133968)) (node (node (lf 10268893331) (lf 1098986071956291652) (lf 10268893331) (lf 10268893331)) (lf 9002984002601856041108) (lf 3391773) (lf 139648178307096)) (node (lf 88255274378863047984037892) (lf 8389369885) (lf 3408225) (lf 10603560990)) (node (lf 9224227824150619963546) (lf 7315742763) (lf 116561319460892) (lf 13825065024))) (node (node (node (lf 15944059559947) (lf 1153035862943596552) (lf 15944059559947) (lf 15944059559947)) (lf 8707854109071898132676) (lf 1711436585663037532) (lf 360464)) (node (node (lf 88520954912905) (lf 1062952878501363768) (lf 88520954912905) (lf 88520954912905)) (lf 1630359) (lf 3162411) (lf 9372080980121890029592)) (node (lf 10994736881380184383522) (lf 12986944728738600517712) (lf 3449251) (lf 918821190502973470)) (node (lf 2089151) (lf 17114718415) (lf 1335360) (lf 138552290541646))))) (node (node (node (node (node (lf 1106053) (lf 138553498501216) (lf 1106053) (lf 1106053)) (lf 175926223028280) (lf 2105583) (lf 13691543628)) (node (node (lf 42334217707533) (lf 6789140486433576091660) (lf 42334217707533) (lf 42334217707533)) (lf 8707854109071898083468) (lf 9445872513900345131228) (lf 524304)) (node (node (lf 7969822186296669536392) (lf 140750240579646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5973385289) (lf 3227955) (lf 927828389891653660)) (node (lf 1053944578863022218) (lf 141302345441441) (lf 3375485) (lf 9371873817837565493278))) (node (node (node (lf 2483134469) (lf 1135020364117164096) (lf 2483134469) (lf 2483134469)) (lf 125907840311429) (lf 8389566579) (lf 1135014320964337722)) (node (node (lf 1224988445433233416) (lf 1153035863212032012) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 53331750412305) (lf 9445881518900173848766) (lf 10200776728)) (node (lf 1279072873654468628) (lf 1007709) (lf 3293509) (lf 14227767324)) (node (lf 12550824083) (lf 1990891) (lf 1597456) (lf 524332))) (node (node (node (lf 11208302727) (lf 7674476113383164837896) (lf 11208302727) (lf 11208302727)) (lf 99135164195684672269221896) (lf 2089207) (lf 1008922877850550356)) (node (node (lf 83572884127876) (lf 855774099891798052) (lf 83572884127876) (lf 83572884127876)) (lf 1990867) (lf 3408145) (lf 837753097467297816)) (node (lf 123156108132504) (lf 9224371956932425629850) (lf 3424597) (lf 1144024264971190300)) (node (lf 1531963) (lf 15369543845) (lf 1135014318682636312) (lf 1144037459110920236))) (node (node (node (lf 109961364447364) (lf 1153022668803866632) (lf 109961364447364) (lf 109961364447364)) (lf 1679437) (lf 17114833147) (lf 2684583952)) (node (node (lf 1237139) (lf 846768000416923684) (lf 1237139) (lf 1237139)) (lf 974931) (lf 3359007) (lf 900803493190172696)) (node (lf 125355399856260) (lf 16980353237) (lf 3309923) (lf 102265185058846)) (node (lf 2064573) (lf 15772246187) (lf 900827138461597726) (lf 116561655005256)))) (node (node (node (node (lf 1597573) (lf 927843783054721082) (lf 1597573) (lf 1597573)) (lf 1614019) (lf 17248886993) (lf 15033172003)) (node (node (lf 13691363466) (lf 846770197829599244) (lf 13691363466) (lf 13691363466)) (lf 100949364644900102929465358) (lf 9445872510601273245884) (lf 15033171984)) (node (node (lf 3959660571) (lf 7674728344649111994430) (lf 3959660571) (lf 3959660571)) (lf 794713) (lf 3391803) (lf 327708)) (node (lf 59926403915789) (lf 9445746397716005191840) (lf 3539325) (lf 12482723880))) (node (node (node (lf 10000343173) (lf 9298167936022699835476) (lf 10000343173) (lf 10000343173)) (lf 8412670170696942895236) (lf 7852564565) (lf 123158389325888)) (node (node (lf 1225023080250834952) (lf 936852086116188174) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 123709085573325) (lf 17249067233) (lf 927825091356753944)) (node (lf 34636696870935) (lf 1007691) (lf 3424585) (lf 900822184887795740)) (node (lf 16577405107) (lf 1876069) (lf 109964249595920) (lf 17046683692))) (node (node (node (lf 1122313) (lf 7674512142180183867400) (lf 1122313) (lf 1122313)) (lf 7969930299079227113608) (lf 1693418338862825560) (lf 1144037463741677664)) (node (node (lf 116558434312324) (lf 17181409440) (lf 116558434312324) (lf 116558434312324)) (lf 102762974726248130400632900) (lf 3178773) (lf 102264782405656)) (node (lf 319523) (lf 8389402717) (lf 3359063) (lf 1135020364117164060)) (node (lf 103916399648923) (lf 16577781927) (lf 1335324) (lf 113262180548666))) (node (node (node (lf 9597722763) (lf 7674701293364533772296) (lf 9597722763) (lf 9597722763)) (lf 59928551661581) (lf 17114816699) (lf 138546786828304)) (node (node (lf 13745439023113) (lf 8707691955289546227748) (lf 13745439023113) (lf 13745439023113)) (lf 974871) (lf 3490079) (lf 9298077831044803428376)) (node (lf 57727112241189) (lf 1040479) (lf 3211631) (lf 113260301500446)) (node (lf 69823350956063) (lf 16980484325) (lf 1597480) (lf 113263388508236)))) (node (node (node (node (lf 1204363) (lf 918844280247222336) (lf 1204363) (lf 1204363)) (lf 46734412161093) (lf 1153052362330144976) (lf 16912449603)) (node (node (lf 43432789811215) (lf 8707691942095406694412) (lf 43432789811215) (lf 43432789811215)) (lf 8781650092566125265038) (lf 14093884496544365527102) (lf 1135009369000722448)) (node (node (lf 10671579283) (lf 1153055658179723332) (lf 10671579283) (lf 10671579283)) (lf 729113) (lf 3440961) (lf 360476)) (node (lf 1958059) (lf 106994141370981130044981282) (lf 3441023) (lf 14227767336))) (node (node (node (lf 13221601413) (lf 1004417075240370184) (lf 13221601413) (lf 13221601413)) (lf 98531217785703672605851654) (lf 138554908754148) (lf 918844288233209928)) (node (node (lf 7748434236364146507923) (lf 1098966279941685268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15101206735) (lf 3187075) (lf 711652306692849688)) (node (lf 10551960982613777367054) (lf 1827037) (lf 3457357) (lf 109955995140124)) (node (lf 1107989974287171734) (lf 7852564517) (lf 139651063988240) (lf 1008908577555300396))) (node (node (node (lf 40134926016521) (lf 7674584199774221926408) (lf 40134926016521) (lf 40134926016521)) (lf 8560262142083443753096) (lf 1693417238545760312) (lf 83565568262160)) (node (node (lf 1677910023) (lf 1071961175657136190) (lf 1677910023) (lf 1677910023)) (lf 9003002018649834406084) (lf 3424537) (lf 116558433779736)) (node (lf 1368227) (lf 6241820701) (lf 3490139) (lf 1144052852273938460)) (node (lf 7010609527555859234970) (lf 13282128667113555558440) (lf 109964249595932) (lf 139650460008506))) (node (node (node (lf 13624270987) (lf 8707800026287440527368) (lf 13624270987) (lf 13624270987)) (lf 130305886871693) (lf 1711436586065756268) (lf 86865713807376)) (node (node (lf 84628054252196339615170568) (lf 8707691958588081111082) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1777863) (lf 3162407) (lf 9371900836136794882072)) (node (lf 57727112224777) (lf 2089183) (lf 3375481) (lf 139648580960286)) (node (lf 17114325179) (lf 1648386740300103782) (lf 12482723875) (lf 139651667968076)))) (node (node (node (node (lf 7158066364012550996100) (lf 927853678659469376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 112713432342661) (lf 16846332147) (lf 900827140340645946)) (node (node (lf 13892706439) (lf 1098981672567603212) (lf 13892706439) (lf 13892706439)) (lf 53331750412365) (lf 140204578824383) (lf 138546787123216)) (node (lf 12550627467) (lf 15101272265) (lf 3547567) (lf 524316)) (node (lf 1958031) (lf 1876163) (lf 107212584452112) (lf 109955995140136))) (node (node (node (lf 7231862348606289805445) (lf 104464342736958) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 13893165191) (lf 974963) (lf 954875284275494988)) (node (node (lf 10182981044251920580612) (lf 140750106034196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 15101206729) (lf 3326211) (lf 8264852997332330070040)) (node (lf 8191210140627843072142) (lf 1810587) (lf 3457359) (lf 139646432968732)) (node (lf 4362543145) (lf 15906676933) (lf 900827138058944536) (lf 1144024264971190316))) (node (node (node (lf 83572078723204) (lf 846777894142672904) (lf 83572078723204) (lf 83572078723204)) (lf 5167996939) (lf 8389615675) (lf 83567178874896)) (node (node (lf 10671562903) (lf 140750643003460) (lf 10671562903) (lf 10671562903)) (lf 9003002017000365523092) (lf 3440925) (lf 7822257240352062128152)) (node (lf 10773348923200854310916) (lf 15101305045) (lf 3440993) (lf 837756396002181150)) (node (lf 9224227823600260169882) (lf 7449960491) (lf 123158389325852) (lf 14227767360))) (node (node (node (lf 42333143932939) (lf 720654015100207116) (lf 42333143932939) (lf 42333143932939)) (lf 8117504253868195217548) (lf 139105067180221) (lf 102258474057744)) (node (node (lf 101715631349909) (lf 140750106329144) (lf 101715631349909) (lf 101715631349909)) (lf 2023575) (lf 3244331) (lf 10603446300)) (node (lf 10994736873683535806474) (lf 1585320401457348696) (lf 3473785) (lf 954849988058808350)) (node (lf 17114325151) (lf 2089199) (lf 1597504) (lf 139651802185806))))) (node (node (node (node (node (lf 1138821) (lf 139653010145376) (lf 1138821) (lf 1138821)) (lf 21475369016) (lf 1941737) (lf 13691805772)) (node (node (lf 42334217805837) (lf 846766899294666764) (lf 42334217805837) (lf 42334217805837)) (lf 61028331806791) (lf 9445872513900345131196) (lf 13422362640)) (node (node (lf 7969822190145161576584) (lf 936856487249707076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 729173) (lf 3277107) (lf 954849988058529820)) (node (lf 24741897609229) (lf 141302345375905) (lf 3391869) (lf 9371900839435329765406))) (node (node (node (lf 2483200005) (lf 1144027563506122816) (lf 2483200005) (lf 2483200005)) (lf 8412670172896167502018) (lf 7852679253) (lf 1144021520219095098)) (node (node (lf 10035389073414974177288) (lf 1153051256375050252) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 44535388905489) (lf 9408965512754617893054) (lf 837753097467166744)) (node (lf 1279072873654468620) (lf 761883) (lf 3342661) (lf 15033171996)) (node (lf 16308986035) (lf 1990851) (lf 107214866432016) (lf 14227767340))) (node (node (node (lf 13355786375) (lf 8559919828922833928200) (lf 13355786375) (lf 13355786375)) (lf 99135754527527676485877768) (lf 2023655) (lf 1135023667417153620)) (node (node (lf 954846693886673028) (lf 104466222415934) (lf 954846693886673028) (lf 954846693886673028)) (lf 1728659) (lf 3440913) (lf 900803493190008856)) (node (lf 15033704606) (lf 1810525) (lf 3473749) (lf 1135019264605519900)) (node (lf 11585104751532957909018) (lf 7449944167) (lf 1144021517937393688) (lf 12482773050))) (node (node (node (lf 1006739467) (lf 936852085713534984) (lf 1006739467) (lf 1006739467)) (lf 59928820162635) (lf 16980598971) (lf 229392)) (node (node (lf 1302679) (lf 6789167521225479897124) (lf 1302679) (lf 1302679)) (lf 679959) (lf 3408159) (lf 954846689523925016)) (node (lf 1324114368157466630) (lf 16980353229) (lf 3309929) (lf 10603724830)) (node (lf 1564735) (lf 1941613) (lf 954870333990141982) (lf 123158724870216)))) (node (node (node (node (lf 1138823) (lf 8265096210403906191418) (lf 1138823) (lf 1138823)) (lf 1630403) (lf 2105577) (lf 15033172035)) (node (node (lf 112159649513604) (lf 1153014972490792972) (lf 112159649513604) (lf 112159649513604)) (lf 8781650092566125297862) (lf 2089087) (lf 16912449552)) (node (node (lf 2080595987) (lf 1153035866567475262) (lf 2080595987) (lf 2080595987)) (lf 6510288921) (lf 3350935) (lf 4295295004)) (node (lf 1400999) (lf 9445746397716005126304) (lf 3359103) (lf 524328))) (node (node (node (lf 13221568645) (lf 9371954912317672259668) (lf 13221568645) (lf 13221568645)) (lf 8412670172895966150788) (lf 139104664576213) (lf 138551552344128)) (node (node (lf 3422724115) (lf 9002947934765865107470) (lf 3422724115) (lf 3422724115)) (lf 14027448525) (lf 17249050849) (lf 954846689523630104)) (node (lf 10551960965571011592206) (lf 614427) (lf 3457353) (lf 918836583665713180)) (node (lf 855785096216887446) (lf 7852597349) (lf 112163272884240) (lf 900822184887795756))) (node (node (node (lf 13745036271623) (lf 1153002877594271752) (lf 13745036271623) (lf 13745036271623)) (lf 8560226109437932765320) (lf 1693418338862825528) (lf 1144052856904466556)) (node (node (lf 1237015) (lf 882809991307231294) (lf 1237015) (lf 1237015)) (lf 102762089264516544363790356) (lf 3293461) (lf 10201071640)) (node (lf 352291) (lf 6510321693) (lf 3424599) (lf 1144027563506122780)) (node (lf 138001394393267) (lf 15503777959) (lf 1597468) (lf 116560715481146))) (node (node (node (lf 10403029131) (lf 7674728314962298044424) (lf 10403029131) (lf 10403029131)) (lf 100344827939109294114947140) (lf 16846315707) (lf 139646432673808)) (node (node (lf 31337759301653) (lf 1044938478649671716) (lf 31337759301653) (lf 31337759301653)) (lf 103367511432038938879508502) (lf 3522847) (lf 9298086838244058185752)) (node (lf 57728185999399) (lf 778271) (lf 3285391) (lf 116558836432926)) (node (lf 69823216705567) (lf 15906676941) (lf 112163272884264) (lf 116561923440716)))) (node (node (node (node (lf 1597579) (lf 927851479636181056) (lf 1597579) (lf 1597579)) (lf 97926681079912863791333380) (lf 7852679219) (lf 16913031292)) (node (node (lf 10671480971) (lf 1153022669072302092) (lf 10671480971) (lf 10671480971)) (lf 8781650092016033906830) (lf 14093884494345342271550) (lf 109955995140112)) (node (node (lf 10671579275) (lf 1153055658985029712) (lf 10671579275) (lf 10671579275)) (lf 15101272277) (lf 3473729) (lf 116553870049308)) (node (lf 1368207) (lf 1892581) (lf 3473791) (lf 15033172008))) (node (node (node (lf 11074183301) (lf 103363488931852) (lf 11074183301) (lf 11074183301)) (lf 13893181639) (lf 138554908754132) (lf 954873085252239432)) (node (node (lf 1220629) (lf 140748226986004) (lf 1220629) (lf 1220629)) (lf 123709085556937) (lf 3252619) (lf 711652306961285144)) (node (lf 8191075032088930599054) (lf 1810643) (lf 3359055) (lf 112155286831132)) (node (lf 1107989973884518550) (lf 16443580645) (lf 107212584484888) (lf 1144016568389681196))) (node (node (node (lf 40134926082057) (lf 7674593206973476683784) (lf 40134926082057) (lf 40134926082057)) (lf 1663051) (lf 2056315) (lf 83565836697616)) (node (node (lf 2080563219) (lf 1098982773421408318) (lf 2080563219) (lf 2080563219)) (lf 8117540287063797563540) (lf 3490073) (lf 123155503644696)) (node (lf 1400995) (lf 8389369933) (lf 3318163) (lf 10603528222)) (node (lf 9224227824150620029098) (lf 7449976939) (lf 112163272884252) (lf 13422362688))) (node (node (node (lf 13624500363) (lf 8781587002582412951560) (lf 13624500363) (lf 13624500363)) (lf 114912724033677) (lf 1711436586065756252) (lf 327696)) (node (node (lf 10330573028832560988168) (lf 1062952877561839658) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 2023641) (lf 3211559) (lf 9298167903037351002136)) (node (lf 57728185999369) (lf 1826975) (lf 3408249) (lf 9371783745845017919518)) (node (lf 12819325087) (lf 17114718439) (lf 12483584058) (lf 116562057658446)))) (node (node (node (node (lf 1089541) (lf 1135019264605519936) (lf 1089541) (lf 1089541)) (lf 117111478853765) (lf 16443662515) (lf 918841538850160698)) (node (node (lf 13892837519) (lf 140750105968652) (lf 13892837519) (lf 13892837519)) (lf 44535523155985) (lf 9445881521099734106334) (lf 139646432968720)) (node (lf 837756402512576650) (lf 15101272217) (lf 3178821) (lf 13422362652)) (node (lf 1466419) (lf 1876131) (lf 13086457872) (lf 112155286831144))) (node (node (node (lf 1006706695) (lf 134154579869812) (lf 1006706695) (lf 1006706695)) (lf 8486430125394151096454) (lf 1040503) (lf 1008918479804039244)) (node (node (lf 10182981046450943836164) (lf 7674728321559367811092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 696403) (lf 3482023) (lf 9371657641756916432920)) (node (lf 8191210140077751713934) (lf 2056395) (lf 3539279) (lf 918844280247222300)) (node (lf 4362543129) (lf 15906676901) (lf 918841536568459288) (lf 1144026463994478636))) (node (node (node (lf 900803497552822404) (lf 7010591485112017682440) (lf 900803497552822404) (lf 900803497552822404)) (lf 13893214411) (lf 8523833459) (lf 1008889885857349648)) (node (node (lf 10268893319) (lf 1098992669026058320) (lf 10268893319) (lf 10268893319)) (lf 729159) (lf 3473693) (lf 8264979098121896673304)) (node (lf 11074289796) (lf 15101305037) (lf 3490145) (lf 900806791724892190)) (node (lf 1548474) (lf 15906726091) (lf 138551552344092) (lf 15033172032))) (node (node (node (lf 15944059559941) (lf 7674485122781442850828) (lf 15944059559941) (lf 15944059559941)) (lf 8707800064226900869260) (lf 141304224719037) (lf 109955994976272)) (node (node (lf 119309428072601) (lf 1153025970560024632) (lf 119309428072601) (lf 119309428072601)) (lf 9076798002143725928598) (lf 3260715) (lf 86865713807388)) (node (lf 90068884532266470469812234) (lf 1585320401457348688) (lf 3506553) (lf 1134993975837982750)) (node (lf 17114325151) (lf 1958095) (lf 13422362659) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p15833 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc6c0814925857e10ac168491983ea009227ac35b062a10ac27a4879887e07ac2034507862a0d5405c850690ef12bc1c6417b82f6080a43ac46d07fa129a439c3f1050513b60418126866b0cf419a84ec90df24e42bb4867887e0e4a0e7c369061a0d340e7450d8b121432430c57708a1216e25a85748a9b16442a682ee90b30dc415e831d0711146e28e851a8a7b15c429e4857923221561978126909b014c07b484b817203ca422c30d069e0df241ac3610719060e12a818290670b141a2418383e207640ed81a7030515f6029800084db0d7c15d838882bb04940ae826c8ae70d3c18744fb8a2214642c8856109ca157c27d813080d30b04034456f861e034c2b1813109df1474277456b8af613522b4c5110a3216442b084e50abe04c4193837c832b0654098417b82f6163a2a2c37703ee246a2a1c1f7029513c627884e488d711ac23483aa85b30b041b182d88a570b0416c42d584360b52292c2c105a9148e2b0855e8a3f0434092450781e614160928503833a134a0b3c10b01a6059c0984501924a03ca032c0d30799018e031800500c913fe1ba81ff094113f627285910a22080a27dc2e306f913e61fe849e89ef115c23b44f58172078e15f81e289e7117423b44cf86da133a278c5910ab109b61b6826c89db039c09c44cf86fa15642c8826d89ca163c136427586b609d2142c309057e0a1225dc2010abe158428c43838706150a25bc559096b16442c7448386ce0fc4245447d83e60ddc23e447f832607520c1c183075511f6073891a84eb07b413a416b82d606da187c30f06f9101e249858f07d716441edc51104010f3e2c48586879b0dbc0f4811302610f262a183b58b1214aa1d9c57b0a890e4e1b6845902f2124c2c383838b12164a142c2d101e609fe2a1858909a509d61b6845902f2161c2c484e70b2609b609882ed0925078e16885450af6137409241cf88ee0df44988586839b0cc423b41ab884611da0d0c56109d906762c484da8333157c2b0857e832b08040c0c4e502f71644288417988b211da0b3c12509ca05762c884d88297037448d409186e215f2035c36304360b5a020c1bf062a03da013c3cf079a0bfa012c46d003f11142504001800207141da4001804a216c0488879082e007c42a814b02ce21640008857032e0574425806b030213f42b981788003059c42c802510b6024443c8417003e21540a581a10a0e15bc27c84ff004e212c0ce887707ba0f24000402780d60104013818082cf009442d809110f2105c00f88550296064c0c781951096215c43b8041079206840f1816682f314140d0415d831e06642418858812321ec433847f03c900060b38001030100961da802504ea211400f8855106620d443381cb039e073442c818910ea05ec046c08d000e0242012c02510c21e940de878a81970564065415b878210d20a6c2f505ee0e0a065c0b3029901a61ae82d8804b009443340278726059a012c1ab10ae0ed40d281c5003e21540a58833106a0ecc0e581cf039a2164142802710ea0f6c13f84fd0a0215cc28784f30ad60094422806902b600c40f2808f01960d94037415b803e21540a58941109901a613283eb08e60792012c01f10aa052c42b827f09fa15cc279802502b605b41364027803e21540a58833106a009c0ae8845004a01a40bc84fd0ae613cc0ad816d080e21ca0aec17b08f9009e00f8855109a009c0ae4285876a072c42c81cd039e007c42a8833106a09d40c4884510ea05ec142808c88fb00c4047828588fa079213cc5570a4909d600f8855030e0a12034c06900ce21640c9884a82f709d413c834482bb007c42a814b02ba13c42c084fb02f605e41ee806b10ee067442543b583be219a11cc23900390ece00f8855076a21e420f801f10aa0eb41d98875090210d2259c31905fd123608e811b0039120e1ee887682cb12cc001415382a6059223ec48308fa01ba243c5050ae613f21dcc48706761232117c20d045d057e034817d09fa12dc28281a28067054c019815e82c3054c0b04285927e216213fc3db02f502f605e84bb099d09b6439840f10f5078e27b85830a0505fe142833904fd053620f81a8803f054c0b1886f1286058401b884d0066211400f8209075a0ee41df83c310e621d443c826d0596086428f8523096a12dc27a84fb0ad2053442c814f07b601a40c5817f07d6071423981e310cd05360ca8193031e21dc4258857078e01040a681669287054c0af416382a600ec1e2816292830ecc013815c830b0f9403b8184927f072c433457d86ba0c5c1c5452f8b221392260c3bd090912fe21f8453070b08142bc857b0a290e0e1b883850706127c19f828e81eb15f42bf84bf098214bc26b824705d603d249ec5710a5d11c61b882c1062e0bfa148c371055a097c14843e386e624b212ac47108de0eaa08bc91d027e045c00e424f84aa0bd412743e187c60f841a2493b8642041249cc5890a8524de1aa82cf024624d62a2857b09b924ce26d89318b12156a497c25904e10ba617682e9092524b611b8294925708dc1b882b1052124a61b882b706be0e22493c25f04f52496272859109a1248e1b7811308c604cc490c49309da15842cc491f821a071a0ebc3e5068907560eb834303a924760718115027d246e08c813886070da4181834906f924661a582a904e101be03780710689) (q (ReplayFast.packedGroup 6 0xdc41c6438b86e20e2a1c4c37107110b7616082dc85af0b0416b42db85820b6a131c21104c508a6106822884570834115439186e20e4211fc20f047d0a4e1b98292851f0dcc147429586e60a5214bc373052d129e1ba84a6893f0dd424f44a386ea128a0d4c159035104f61bb813c826f0ddc09b413986ee04e209dc377027512861ba84a0894b0dd425242b7863a0ada3e0c1f312a106160ab81848f7b0c7449447bb86ee24723dbc0e703f204fe1bb813e8f6b04bc197828a8f67097c14047b190b611423d7c02b00b91d861b9823705fd1d760f980e703650ade1b8835f056e0e2a340c35b0abd19f61ad851e8aff15242c5426d86e209b21dac233125e09141da85328abf042c09244d588b20d6c23b430f86d20c3c2af855d0ac215ec2bf84d50b0d15ce1b485728b0f0c540e0805707a61f021bec36906f914c622e81ce8a0b1414078452d8282040a0a5c3710282052a28ec43f08b20d6c271c307085611442bb85890b0e11da226c577089912fe1b780d3026110461aa80b90a3d0bce05b852a833302dc081415f8af614b207cc7a501f21e2c20882f305ee250c1808199063a0c8418c81bd097e14c41b4834f02be1b2c3e188450172158c28f84d78a3a138a25fc1bd0d8a1ed43d980b9060615742bd84d501e2014433e4199897e066426b88ff062e06f426386cb0f7a1f0c02b84e586aa02e407885030a3d135e0cc81bd06021edc36287af0f6a10fc02b83d3062e114c3d9857f0172158426b80f0897f0c7c4b784be88231e9407c878b0822252c340441986c225da208c78b0f4a106407c8411129606643b081990eba23fc1b084e48ebb1edc36283eb0eb910464a284190f4a03e43c5819908221d8625784bf897e1eea208c78b01f21e9420c819906ee06f43d888ff06c20e2415d8063011a131c36587bd0ec2015c1e98411108d23fe4bd87ba8f631e2c0cc83770d8a1ebc3da805706c20e2415d80630cfa02344b987b0833306f40cc8369061a21140af855f0aba1b2c3de85610af6015c1e9857f09aa1f063dc80f6833306643d744198f4a03e420c894b0f161a063e081bd095e1a0243cc3ff11fd1f063e087c586c221623e0c1bd0d0325bc3da8531898e1f1220cc94b0f1603e43d2896f08321ef43d781bd098f0db426344198f4a03e43c58419095e12fe4bd87b488331e2c07c87a5083225ec1b8836107121eb414c82b50a620dbc0de84bf098f118c43c44bf8d021f0404a84c688331edc20c81bd07a60c440f684be90ef0dc41b0887692f71f141e98311037a10fc23181eb106b114c2ba858f8b220db42c7849289b70dc441a44198f6a1d741eec4af0f59057e086834f06d2118c0f5837d0ab2156c2c885890a16163c26d81c70392124c24a851f024e0544057841907ba057a0ccc30b06d21edc0de884507a610fc0cc845292f313742b580f092e7020c424495f869e118c08681ef099f133c17182e11241251623284a9003d13b62c484db09d9131e02a84c689f311941ba844509f124661bb8918925b119400fc37703fa007a48cc1ff027123fe1bb809f12590b3e15f82ce8f5b0ddc1b0831f02820e323b1c973040d03e607c89470f5903e63c587a5037a03e2272c37102860e3207cc763095e139407c87a5038607b40f888fe89cb1d8c25784e48f730bb4229467b833a144a272c0f902161e9433d84e5062225e2272c2e306de1e2c0f6813109ca1644288895e8cf71d8c18f837106c20e2433d82990ec60ad43b1836110b203e41b8878b0f72251402a8919012a131e4b380ab0a5a15ec26349798ec60d8442c8945928e1ef248cc9190f811ee64a386808cf703e43d287630f160d841b883890216216415a81ed06de06f433d84bf040a0f4c28887b90b2225124adc35512b52506119824683c70d540f147638ec61ea21f5c1ed087e06f41b780d307d6250225cc0030aae12e24b8c34f021615be1b7856e92bf06f43dfc1ed04011d8e3d280f906de21142af85610a321e2c0de82068ec31a0404187be8ebf0dd448c46c78ab619fe2c484db024d19c607082fe8caf15e42bd895e81f325c407c875a8a9315842a4453186e21e2c18f83890ce20a6442c82b505761d7c3b1876100aa259c0418531015a132e28e84ca8a6f164429b40f98f4a1e2c0de83610a86070c32b84af01f21e2a32bc1c306c212bc42c86570f16018c33f805710c903e642c806310ca014402a86c681e303e417180f092ef12bc42c454386e205042a1497586620c94092497381e615ac28a49718f4a1e2c3d4896f837a25b61b4884512d7157c2b08519040d0b5616082d492d3020c14f80a880d70b04035496787a60c4402a82330546091a4b2c51b040d258e1b383f1090925861b3848492bb0da44ae495f8a2a081a48dc1f301ce0ddc0a4891a90970c24425495d897621124adc0b9024906561b7819492b305e40d8c4510362161a0c0c1e901a608040c083cc92af12b44824955879e144a012c37103ea12b4012492186da24824a9c86f08a1101e1b6840692a30ddc0738119027d253e17d82f9036521d6222837510e9253612f834490eb07d443a494b888a25261ba894388ca07ec4a1494786ea07d42548024928b139404a8132928712a4250494189ca163c0988331092506c62c48576835f06bc17e81b0927f13842b0858a92432484098493181c2) (ReplayFast.packedGroup 6 0xd5c10a8952935f0bd41c5448386a226ba11ac4af0905082e105823484eb042c13a44c186be1302374c3150dd12466073891888f70c5c23d49db88c607ac43044cf88b207b426744b3858212ca4ecc52f06de11741e6811305ce12f24acc43f12b1275e12c888c93ab0c5c1ae852493a7021c2d749d1841a0e9c1ce831b086a14924e7c493139b0bb409849cb801a005c044499b86ea0b0c1078671888a19c247bc467068903361068211019921ce106821106ce21ca321c6430c76085432448f1837e272223dc35d05ad11d623a832508f515be19283310add23a61bf817d06460b7c145489b861a05f2363c6c706fd0e3618f838c8acb025415285650265223611982a105150fe604f87c084770fe411d828e910f0d8c12f82af07de088413d4857853e266a039c0b100e60072278c30b02f90dee16f82eb06f613c40984567877a0f041dc44318ace10c44468189110d10c60c584308acf226c478818711ed13ae2658562815b020c05644c1855a0e22218c18d11d10fb61b28431098214921eac6c706f50efe0378031011105861df816082530d7418b838c82430484193812882cb0d941f68431090904461a5837a821f156c293819d069e215a05fc56707a900de01b803b05ad00fe1cf800b0752031421a852a8043008425f81350656042c088810f007e0bbc05f820b02c913a61a6834b0fe50ca6275853d09d20dbc04a823305de0ca414549c9862a03ca4e3c3bb0869270629289c10a550b761b182dc938b10d41e082d6938714ac29280b3138300e406249bf852a0a4c17d8341027d01ae18c806a82770f442294031806200d416b4115823204ea071c27b067e258a03fc11501c5000e03f800289470cfc251424184820b32374c30706221ba24a9c42b12a526a61af89a8937b14a422949bb81060d6409349b9863a0af41c84915842a10ac48a495392a60b324dbc3e908f126d621587fe936700dc0a9c3c302a514060698501097d26c6192837c935f0854167457f8afe05e23d8c4590f62124a4d6c3150a5215ac22982ed01e51f0e10a87c293570ad41c749a985760e3a4d3c10d06b6049a2afc34f0abe068a4d2c083112d24a60868126890710641b082bb07e224a4241450f87e20f6210bc1c100a203c2066c36707e209ea064c0cd0012032203dc42b08ed000e041807b042e143c001455f8ab606742af49a388160e224d0c33907111ebe1578292808b01143d7499f84220d124cec3fd09490bf617e813e872b10fc2284279872a09e410b499b812a029a097c095025d08ae2958525090a030c1de822a93330aec0484997847e0bfa4cac09510b51f0e1a8892f0f860b324c9c35f13130aec1c542478a52057c1778453048e033c0dc8988932314fc2778132925b136429785370cff24b4097409d847a027414845398cfe14e2024c049047d0e8e1d18434931f0f04113498d8a460df220ec41d086901b60368088931711b42534989809a041a11bc237051d16460ce83cf0b21261e12c84bc930b00d4114428984660a22116c22d077a0a02493c13f0137025c04d801c908f0abc12f884687b30abc49343c587b212f2162c1a7058908be1e2822e925b0bac14541238246134a255c4ab1259248e18c836507e20ae4035821b1245260e17c82968247020c0914981812a0e024bfc95305a125f610980b705ad03de17580f692f714cc26f44ff88ca13fa4bbc05f00230044062497383fe11b425049518a7a13aa4a1c2ed08a124de1e8825092530cfc140832f84f600d4116412386b206742938123065e09c2491c27b02fe098448ec031011123fe198849289f312ac27c4553862e154a43cc459087e1242437c119027d153e00a80c48a7713a429d854e90c310fc24942f388460bca42dc23305151546017822881d303a42a8484787fe0a4a422c4b706f91f0e2998546851b024c14647b9866616623dac43f0ebf1164249459192ea11da2c4c3c1045510e643782cc886f097c147439b88720e6c21b4583861210ac1a982d1050a24e417688608b030964145457b865e0a2a071c0e301690f261e482448af3079c09f427f86b202e4425821504fd12e625c83948ae312ac3af45698ad614a418a87b9109513361ad84f282cb059426645658a5e15640be428984b20a22137c26f065a11e22b0c0390455155e12b83e7050109fe13f82ce80c301842aac02d005e0b5a023c0e9008e0bfa2a9c35d07111546072801c8a9f0dac3da436986d215a20b3c36f02cd13ee1b484fa81eb0c4c07a411786ee045a29ac2bf126d0e060f7892283470da4422413386de04ca0bec369070105460a881a2829f053c0be42178412085a10cc20904310a2e1b5828a85a30afc16842cd857e0b321bfc36906fd124e1b68492825f0dbc097413586de04d224ac36d092912461b6849085130dac144428d86d60a32199c561066513862b084e08a43160c29045338ae214d2264c57109910bbe2bd82ee8a5315ec2bc44978b12125a293c5890a6512f62c884bc8a171644285450f8a1e149a11ac557046905962c08164872b15941ca43338aaa0cca25ec5510665125e2a9833285df153c17742358a5208d2001c4bd000504c61b7813086f70da41bd42d586320d8c16a442186da125a163c2b310f1089e1068226845b083411642c5858a108205ac2c701690e3e1b8838e871b))) (q (q (ReplayFast.packedGroup 6 0x9ea12ec34d06f9096e1fe89fe848f1454294844e83930d141f08262834311144d5415b895a056a0a7c2e3128500e61338194805f00e40a787d303d200bc404846310c2164c0ce81130d1e26ec394414f805e00e40a784b102b5053e0d0802f807200bc160836f029e1f4c347811303d20994402830d06960df4154856506f615642ae87fb0a5e28841e6831b019e0b9c17684450ec21fa43cc83d3048d04060f08100829f09941ab82690e4e0c341be85590ab614bc28583cf04de044c0f4845d13b20f342798575038e072412d825d01ae10940a88487029d09be13480390e3509a601c81e104ca040401c81e11076042c1ab802f06de1f44186837d0abe11142ac855b0ac602dc0ce83cf0a36049c1348457045225c410086cd037224c2134c357097a09a423c41f585da26f20adc1e1119901f616b815b0a5500e603e835710ea07d425883cb06ae042c01c830d06fa133c2ad84ed0d2107d643a807d034300bc048831706ba0a642ec82b503ea1cac33381a10e4507d61ab836f021607d421f81ed08b22814490859305ce0674137849704d2049a0fac10b0d221fac0fa87fc87971c9c186837d0ab212d4502872a807300e4403426584ca00ba137c527079e09bc4f4847484df0d5c13743a3927e049a1c0c09504b224b409342678a2a0b8c501407d80fa00bc402872901220c5c1ae810b04ce20242ec82b50d1e07b43f489910ff5099e017880504cb12b409441f5810614e44ca402f805e07d4132835704ce0c341be85630a361f3c13fca171439099e0fa802f03c21ffc4668a170f9e131c256880284cb07d4400422983ce03ca0fac02f073607840fa842b119507d601781e106a20afc1cd87d3119a232c0808809087e131c1d183810896095c12c809311921fec2068403052504060f481fb118d00be0178a1f005e01f61bc8875008f12c4404803983da07c446c402f805e0f6c01c872502161ffc3f28a250622182c1ab836f087e00840f68459140a0e4c51186d51242164c2ca844b063e0b9c17583cf092e091c133847880732004017c3db073600bc06480390856238c45a8a29007210ac5134039860e1ca43f486d9037e034c13f402f860e0f6c1cd802f0856238c01c810b04ea078c05b8a19063e01f4420883f01c207d4222810113160bfc02383cb080208fa03ec2650fd6085407088db0aa2040201cc39b005e10ac47183db0e3e1c9c10a8a130a8212d4502892a805f0f6c39488051436042c0178025101207b421f842d084e184c30a8351060e27b4203820101ae036423085110a26145425a819d0a521084092812708a60f1c05d807d097100be3f48215063e0e6c13288e311b6284c25682290a82202401780390a5e07b408080cf02610f6e1ed88b310021ffc36a860b00422892459c3db019222cc215839b11c622d45138a29817209d436b84ad0db5289e47186a50e4e06a4495c4ad0e5522ce39486d9017206fc0e188b287b724ac1ed87ff142e288c512c0251005288e21f81ed08b2101a495c80107b70f6c1cd842b11c6286421588e306420af4256838b11be0ce449581ed13c21ff414f8690925710ac51143db873628945088799037a26e4256880903da24ac4f383da92570c8415e838b0672024c49587fb012a1a3a512c8e3100a28942568808944b07b4511c1f111ad288636c80650fa5287e1a5830d06fa156425a8a050736287c43a897e943f0de450c88e2943b07a41004581853a160250dc1bd0f31286643a84b0942f06f43ca4a15842a284e1838351059928464da88048517025412c828a941f11140fa898a844f0ef4113418f8856063a4dbc357136d28361768134941712bc15a855287470dbc08983a2932302544c88994851704d44a8828a941311140fd89aa870b0e1422841a1812a09640f68a050b2e166429e81a105160bac09a43e587ca098a497c29f125d281e12a8344940b07b43da4a038a52250a145c29f051509ce4f48272932b0a9c12c899480d30c5c0344239841e08e2500c317006227da4ffc44503f6129a4cec44503f626720d4c1bf062a10fc0f681a8935712b44ce414d895a0fec15a89ab029a0e224fec445093d27ce256885893d3084c3dcc42313a915d61ab89f281e70ff42534021837e034c18a836f087e07b422c84930f7216542cc857509a20684228804101e610ac01047b98a5e12d44f443a388c61ee44ed439f873e0ea421a4397872e0e8a4fdc1bf030127e61ce83a7086925fe215880290a30c1c4bf422f936a238a01dc03b045d159e0298850897f159c11341a988a215d429784b511fe12fa059c0b3035127de18b80690b1211ea492c4b510c10e96183892487330e641d2843493eb025414543e381a604ba105c29d0221063e1e98351042a063a05fc20b017d0ace15983e293e711744db49e1856627824f8c1bf0da125564aa820693df07b44f789eb8a5e12d44f549ef837e0f6a4f6c43f040b07b410281950a220cc42c749eb83da27a64308331097d279e29784b502660cc443049e5862a06fc22944398fc210ac3ee41b5841e0b0c17f418f860e10e206dc191031e06d205ac0db0169278e0f681eb0ec9176615e838a88ab17642ed801c889f113c170845493c30ffc11b44398872115208ac1f70229277e0f589dc872710fc0f6839287c70ffc1f149dd887e0d44215839292a7) (ReplayFast.packedGroup 6 0x11d41968272889f0d5422744a3837e053c478449589461252210c0830842130c42b4599821626ea2c7c0b7024116261ac8083125d15ee1b28344894b042c2524565927e13521c0c0dd03ee21ba199c31108561f0a083c10706fd040622e82bf08560ccc2c5810082b3042c041829f0701010e06e804282ab05640aa81ae894f07b4069828a84f70d8c10d827a852f07fc04f84a7067e0d0c14b82fb027d15561a9842b10cd05ee22c817b10c112ee25d85728a7302dc034415782b2055c0ee44fb8ed208543b7444986ea19c2201c1ed0216116420382ed03290e460a0839087730c44151815f0ad62504224843486d3117448f419f8806080a089c5590a5e044c0f483cd019e067a09ec2671231010e0a0831f008604f20d0c1fd0341010e021813885fb0c3442289da85c314441b484fb096a0b8447f42eb85fa129a11ac2bb07e212bc1b0848b077208d419f82ea8a1706fc26344fd83e207b4450440d8aaa1032275c35d0aaa27da25bc0e7082d044614e81110aca156220bc149027109e6104827887230c7c1c84151882e0542235c0e70a720d0c09f44358626213202cc3210472007402c824c884314dc297810b08d500a61ac806913aa02dc109802902410ede1db8434816302c408f41ab833a156c1bf410789d602a2081c1ab00d101ce183830d0ffd010e0838103008600b403941c7913612dc4ed419f8ab2158c285851b038e08040cf84fc81e711640f6810b01e6080c17684208aeb0c540df845087c30d6c0ce83cf0cfa13cc05b83e085b30c6c1b189c505b115be013899688a714dc29784528adb0d2c154837e8acb0dac1a589868a731114253413d81ba050409e44f181721402267c11303d204ca1a6c34d06fd0b7e15281350ab20b7a05ac11b01690b1622182c489070c1424143bf85820efa115c365045512961a684ce86530a8c19443b585360ed224ac98309490c8e04a88ac85bf0254152849502fa0c9c19182df026625444fa42ab855613c224ac2a506fe04d42ac44218b1e14421e0c52f096a1254210833113990da60f685110a320da425a852313620ba2141c211041a0a0a175c3c104f504d629b852f012a04d409982eb0af514860df86d28a1306fc36d44fd837206ca27bc093111913b6161899e89d31a5c152881689a30aac150869a834b0d340bc40b5834a02d224fc05912750abe12f82af05010dce12f87ae84770b041b9825f055e08ec24f44a186e62532111c22305ad127e4438a06890f0eac12a883288d70964229c0950cfd05ae0f8816a889f02e4168444b80f20482217c1e7085d023e0058019018901be037808e885f12a425044278d9e07043c743ef880e0fbc100442583da201a20ec1ed0e55103616b85890a5507d60fa82008807263428c41f5832a07d428a43fb887e20d2144c1ed051208021fac1bd037e1b02144c30d051100f619080c300790a262888519096a148c14443ef8a2606744ba43e1884601a21edc42f058907560ac815703a90f5e119829b04890ef625888cc87770ef41dd852484df0d6c1f4826f127e11e21e5c33b04b50e0e21182da82b71ed41c1815a878710ac29843ad8622254a1d2c2030cf6049a1bec1ed06f705ec4ed42b78ea21d0c10a8746851f131c370428993622182116c22d04f909fe191812684df0d64043812684cf0d0c12d425d885613ca01cc039040108be2948423029d02f605780bd0a11087e1a9821988560e4a0a6c081024d04c6018808a807b087c2aa8031006e00f2079c4fd0261011e0a683fb056a0ce419d828f05f2127a017c29b051100a612c897b04e100860108029005e1ca4402880912be011c3e94041861a07b421f80d313d615bc2ac8267124100be01780210fe60d7c02082190db10106010802f0fe600a44cc8801101206fc06989eb09a2212c39440218052010450285990a4603cc258822900420e6c1174021940a166429182290c1a008436b8593033a288c0dc89310e4e02dc3404229861a0972079c041005e03cc18f8993063e28142c9819d144606e40708103016e1a04390415b86a60e92079c02f01e626640ad842b04ea06a4352415b8c16008436a40f38c0600843694041805200bc3fa869102b612c44038229061a09742ae856b00821b6c13781b9126203cc395426f8052056c403830d12d60972020c1bf01a601044e48053016e01ac3f5415b80521a4401787f5056e26643f5839b12fe0aec46f82a302b61ff2114c39b12fe238a10cc31f1311056e1ff826e82030d4c2794029805221d408087d28053056c014839b043207a4089837b085626d41a684fb04fd0866014839b10ea056c22287d10f9e0c341a6825d0856156c1e784f704520dea014c02903d221d410c40f3816e157a014c87502b60f0c3e8830d04ba15740af85f70bf200bc1be8445091e07ec07983fd067e11a446a802907590f0e43a815b0fa20c3412e855d02be17dc2fc802f06fa11141148457067e073c21183ad85aa1f241d687cd110e0abc11d846a875b1a0c4b3878c86fb1fc43e584e9022607a427d8a1d037a1e421bdc1fb11ad09be1af82ad135e10da0adc87502b508660fd81e1118d00a61cd843505920eb41f7822107860edc46988cf118a23441eb8029078e0fd410c85210ad900fe00c803e84d308844ea4267864e0df2132c39b067e0cec20e82210776)) (q (ReplayFast.packedGroup 6 0xe9c1ce843305860e1c0b381790d1618f431b829f0af905e611685d702f21752116c42b0b0602e411688c085cb17142d985df0c8e190431c8833053e08cc10a869a85870034009805f0036031c1d3839d08660b0c2ce85b70b82059c2df85bd05321a02161c00d002e022c161868b0bb618f431b808300a62122161c42b118602e42e741b58bc606d42a181c5858618420dac5e301ba0b0c1bb801f0c460c7c0da8445003e0c7c0a086090c4e21dc4c986250b32187c31082e507160a6415e85a70c3a071419942e5866a079c2aa41998372066214ec2a5053a16ba106c20d001a006c06289f905b50b7600f85f8858717f42e7896f0bd90ac61b284ec850718cc324864f0bc2160c2e3424d885611d20d8c43f03621352116c629053e0a6c2d6420f86e20844161836111ed07162e880830c3d04563058114830319fc2d84179841a0a6c10a8911117e10ac05c85de82cf08342df85bd0b8a170414d842b042a2442032c5c10856171200fc01f0bfa0194304410188561132067c35d13e501960808167019e0bdc18c8065069e0bf40bc85c70b820f0c4a481c482f301940d1855b033a0d3c17e8379037e060420885e704ce1922032c379001a006c00b80130b6e11541a4806509c20bf42e4858b0bc2251412e85de819f033c2db8283088a14d44fd85c8819f083408681a3069e15642ad855d05fa14bc0ce8529024a02dc06781bf045a06040bc8535087611142ba83830c9105e610685eb0bce0f2c16b40cf8b8e0dd422281b50a6a033c1e685b882cf05e41588445021a01742e1820f063219140b384f5049a17a2107c1bf0a6a06042f4405d841a0034107801300b90ac6106800d041e004c02e864d0a16170a0bcc20d001a083c00985dd00bb0c7415e805c82030b0c107832108920ac408085dd0bc210640be85df02f2175a080c2b1021a04044ed8593033a043426381bd0be2168c4dd817d0bdd0406158836b0c9a10640be85990c9e1fd4080864885630a0c1a782fd12de17ca141c59f0bee1782116c20d041e06fc20880b909ca13744d6804d126d0716161820f0c9e20fc2e2411f86b619f426b858d09e500be106800d0036031423d401f8bfa1824017811f045a007a080c35104b2040200fc59f003e17844ed859502be259c2e5401f82fa0dc40e284ad05060d84232801e8507175c28782828543014c43542838bbe08341d3839d0bb610cc48a417993b6164c1e7820d001a006c00b801313be0d5c0bc87b908a908b6504817d0c0e0d6412c817d021a0dac11685b508c607ac4ed850b0562164c2ce85a1092e05040fc883c845b0d64086820d1376056426c84df096a14cc4ed85890bd6190c23d8317016e082c2e386150b31082e0df80530a0905f6106800d0422005c41a411f805e17f4304811f06f618ea08fc5d50b5a04341b5800d002e12b41168635011609641ac89bb0106056426c85e5023e251431c411f88ba20e425e402f8c0217f43048611061605f4141810d0542186c185820b0ab214dc4eb8093005e0fcc08f830b0416156c0ce810d13761684185820b0ac6146c0f482028543082c2ac84b508c607ac24982e502210a0e308817d0c1217f4185820b0ab214dc01783f313ae024c25a834b04b2276c2f0899d096a276c2f084a90bbe276408f85c882fb1824308817d0b5e0aac2ae815f12ce17ba0bec6090bfa1844150830b0b9e04341a7817d0ab606741e7851f024e02dc03c887305ba020443981c70f560d3c22e83c308f20f9c141833b06c6096c32442dd841a16cc29883c308460b74345464b86c62742126c9450c95017602e824c907f0c84224483b88f626cc4ea446b86f2051208fc1fd08d5007e00f811e889b11dc1e7844c906b0d7c15d808904f9143e2cc850e845b0034108801706be09b43de82bb062e022411648338b8a014c31c42df8c22169416f85e282a702540a94817939621ca3f4c4df0a6616221ebc93d07ad0ac60f582e90562125a032c0650a5e15640b387e889c3148c27084110fd30c0c2ee44ed88ce13b23e1c1450041033615d80cc89db0ddc08c84ec8b330d744e8453586ee039c0da4525833a16621c4c8851116062444a425386ca1492127c361071108e60868313042a020c05c8534843b094c127821d04711ec63d587af81f21c523ccc09f108d19ee257867a8f2312bc13647618382219220bc0d30409099e0fe80e704ce105a023c4ad008d07760ee856c8daf020c2b6893302411b1e18f81411325108614f842086f707ac1bd4583837e160a34dc35506260f24167432986520bbc195812e894f08cc253468181060cca0a9c08310f900de01b815289e306fc278408f8016023c4fb450f8036003406289f683bb24cc4dd41d783ae07721b3c3670a1d00b60168976876b08541da44f182160c24278423b86c608ea08fc0170036047c276467f86b2056233dc143025119c615e8552805700ac036456f810a1a2a229c0870d1109fe04a810b010202a426184c508a6067413f416982d215ba30ac14110ed160e05c8582878307b41e044e7869e043404086c685630b9c1728920846f0c7415889a1046d0ba62c984e708c60ba41e6460b8292051c06e886e82cf0d5405c81e902cd180e0f6817a8bef0a940e345d9860e10ac21f87b0865b0d3c0408106859f02e4167427389be135c299858d08f2) (ReplayFast.packedGroup 6 0x14c028804f05de0a1c05f40af8fba0c2c37a80af0de50c2e1ac87dc80830d241a58041067e0da4185891b0db90da6020891b06920d2c1acc7cf0a16200a19fc6f112360cfa1a5c26700830d2c3ee876f0daa0d64020880286b327bc417434b86920ff4507894b0ede0cdc37989fb10210d2613f8828867f203c285882e815f1b740f589db0b26067428680ae866f04ac0a180208667155c23c432f8ada14942ad4001854e0002196c33f06820762191c2a306450ca604083a4863b004c12d4319821a0532057c3cf015d0c3e049811686170d3c37382fd0de909fe392827f0fb906ee0dd820685e7020409042f187fe08da175c09501a60dbc1898053054608cc29d83b9065102be1b484cd015e19f2173c879037e25942cd42e5886a20aa170c1d105bf01dc1a2401986be1282005c019001603f4062427788f609dc2a9416d82da23ca0c5c1f907fe26fa0c3c18b11ea0e240c388ec85bb0c6c037c2c1006201ba129c2c10af500de1b28163006e094a00ac34f0299002600a800901110b3e1528792858b013405640df81be127a14ec34f029a080c196810905390b0e22d83c508f10a760498578852f0d4c22c81bf087e138a0c5c38903160634473428381ce07e4493425d86b61642122c9d50ac201a20afc935090503de189815f0ad603dc12241ab869e06ac0904223821a0d6c1d184cc83fb0c5c4e04011800a0042003c0070a9d02ce0b481b6802707f40598223021a004c4ce829705060c6c115855b095a0972141c465095a0a0a14bc99d095a0a5a013c027036d0a5e00981fd0166088c08686cf09ea1f741ad87df04ba156c11583190fae0c3c3c74283887214c43ef425d84521f7a111c01308da1f1a0fec0130e39073e21c88ba816711943f0801388ca02cc34781fb08ca02cc23687d303c2004c3b981e9118e255c0a34013933a11940598013095a2012009c46501660d0c00987fb0e5211b43e982a509ce1eaa0d0c1bf0db102f60a0838c8167088c1ad8343017a24640fe844508da11942348457067606840a080b3045a09740e7842b04ff25bc3ca425d8fa21ffc3cb825d037a25520d0c0bd04ce068405e4223817a11140fe89ab0676115c236846508d2111405e8343123207f4133814101661c9c11681cf08561c9205ec46d08ca078419f828304fe02f437e802104460a5c28885190a5e148c267822901261c9c33380950e4607ec149838709290a5e1008151837a1c3205ec27f06b60a0c22b8297033a14341e7836904ba11dc14e80eb0a3e02be4d380af004602f40a8429d86b60f3c12e829d0d721dbc0df84bb07c21dc214ec35b079e097401089fb028a0f8436a429788ca11b40f08283053a156c0d1844503f60a5c01089ab02890a762ad81a30a261114234846508da0cec0fd8297004202cc100822d037a0e6c3ca842b12050a5e4d5877084ff0a0c236846908ca115c19d871b0eca09fc08582970a2608040de878c850711140f389ab05050a5e1ad819d079e049423b80b7084610ac03487ce850711b4232846908ae0cec13f81e90dfa1dc408683c303461dbc2ad855d045614a42b5831b06321ae43b485870ead09fe38d87650fa200842af81cf028a02dc215822d0f9d092618b807c8167038405980fd036508b618d807c827303740a0813884570d6c22b833b033a0f3c09282f308ed088e24e849b1209083e156825f065e1eca021c1f900850826124855083ff0cdc17884091345071621587a6836b10ac48b41a58a5215ac2c34181818e051a0bec42b142905e60f682e082d70c241674167862e13aa0acc309089d054e20d83b6825f11bc097402188e6008203bc07707c9000e104800282670c6c115412f88860f6a088c44702d503361fa842681430d74500406581060d5c0ce83cf1376048419880b70205017e085814c80bb1b6c05c872a803f11bc162401b86c6088a00bc401052d004e0ff8401013e125414b849905d5003600f8617002e0b9c304801b003e173c085800d03461564297801305ba21d402e84a50c35017643a81a30ab60f3c186863308b20444314864b0c5610ac0d240178b9e003400d8609003e0de4095810b03461564297812f028e00842d54013825611ac01085bb07c616aa006c01b003e173c085800d0026005c31785c501a606fc02e85070c8d005e2fe801b003e173c006801305ba005c0128283080609d40df8064802f006c00f800d00ba004e09587c30c59003630886090036007c2e7812b074e005c1ce80130b3210cc050800d0c5e18ac2d5842b012a22a44588387115e0a7c0be8628801b16942cc831f001a0d6c0ac817d0c7a10ac4cd82750fe900360be8095001a005c045805f0c820a7c0418881070e21fa02fc00d002e022c2d981530c81007e02f801f0f49017e02f801f003618242e98817019a060431f40cd8266042c186834f053a0f5202fc01b0256007c3048017002602842e989cb08e61ec406684af026616ac04a8880803f0b74239801b0256182400f84af00be031c14c87b104fe1692099c08113a5031e1b0838f049e0c7c0a1405f883203342eb85d50b3e083c0848095132a14fc27781330ae207b42f0401f8036182400f861b03da04ac16f401f928e0b7200dc01f0bf207142f18119036a083c23e801b00bb0c5c106401b8c1205f402e82e5001a004c02f801b018e)))) (q (q (q (ReplayFast.packedGroup 6 0x2443b586050c0e010a002c00f005e030c09580cb000a1a42065c317001e00bc06187910256282c00280188187003c01784af0f5a00143ba40b381661d92002c465000902ce25780bc8163003c20c809d001e119c0178473062e0d741608371095e282c09987b1006e0b7405080af8102114a050c467113e222424088a703120b84447409d801e024618b8790811f014c153812301e101d60f683fa80931f2426387ea805f0fd4007867b09560c5c1ae84af04da2164017808f006201d4024808b8d06131c348407586ba0c5c00784af10b209b433d84ab006200bc0478049038626943fa84c70f9501260738a0b062e12bc136835d10b211cc16083710232119c3e081f3025e0d140b287b1006e01d4013807704c60e841ef8187035a012417f402d805a059a018c31706ba00c40458007014101fe1aa816a80cb0c6c061404b86ae09ca014c1ef05d100761ad805e803719840108652801f003c008c091082604a2007c00f0022006c50d801c8023006c00881410ee5006e007815d00220504339800f02ba00440a0801b003f06f43ab401b801e11640ae80110282006c3ad400f863a202418e801f001e0c7401482690fa900fe20f822c805300440a0831d0ee9003e18e800f003f06f43cd40198fea19fc3fe400f863a081c289800f0fea0194348400f8a2606740f8835b002205042cc831d062e0b040618775021608ac09280b700d201ac1cf8019001d00760f6843f040a0fbc10080b70a2a08bc034401b840e02041a54011863a007c008801b03420074014850b0fa500a618e8011003e006c404401d851e1bea00dc029003a006c01f843f08b2278c203403f8faa27ec3ba4029809606fc18a803f087e116428581b1080e1f2c341842303ce020c13a80290f9900fe3ea87f50d220f84041803f0446079c13a842300521ff2025c6db009607ac366404b807e0f84366401f863a007c0d0804b00fe20243b98315021606a40f684230a72140203fc01f0db1012e1ae807f0846012a03fc31d0022007c03f8315034220241ca85770a4e06740fb827506ba0c5c34787f30ff6020c1a4858880ff07dc13a801f00220d7418b86ed0cc21bbc041829f0f82025c09881e511320e1c44f401f803e050a00dc01b0db5007e1ae801f00970c5c4e181f30f82079423f401f803e02dc008831d084609742bb84d30946012c284852105e61962025c423003e02dc12e8513040d00fe2c985130161007e08c801106ba0c740348249084611bc20f841b007e007c0f381d8803f007c100403f83721d7200fc35b0a22144c25a819d079e1ed423b87f5066226ec34840118022050a00ec1bf0a12006e0ae86b880230c5c1ae81f9007e0c5c00f801b016e00740fc80e700220aec1b882c105a6032c3cc807f019a012a03fc1c3129e06cc0a9824a80970e5c211823f05fe10ec221809d138e15dc0eb817e803b006c00f8317016e07e41ae801d084600fe4e181fd0f76070c0cb81ae803b047c12e857709a6128c366401b86ba0c5c01f820d06e20b040348249003601ac20f841b00fe039c23881f901ce06dc0258169003a026408b409d8aea114418886ea803f050c15d8317041a0d7401f801f05aa09941cb821b0139007e15d835d062e00fc1068143023207cc11d800f003e0e5c1698265013b046415d835d062e0dc40f283bf03060eec0bf400f86ba0dc423d8069001e08841cb8399015d009e04e8447004d02c610087b50a1102be08e8261090d007e1ae81fd0236039400f400f86ba0c5c1b882c100d2092400d8443083e03a40594005819e011c18b80af095a0d741b882c1004a11244fe83f7047e001400789f701620722134c3e103d20ca2062c163107500a614f8028801300c413b80090189007e1ae831705820dc413489c3003d0d660c981da802f111400b434b8206144a13ac09f07fe0ad44df415d86b6042c0f6827508b2108c03480b702b90d264be8120867f030405a410386b606741e7858f02050a0e3f489ba84f70fc415c805904f5095609b800d0f82046418d809b016a006c141405984c201ac10d82b901820162088c259067d007e00f81f1022202720ebc19d0895027612a81d70755006604e848d00310cae330832b0d290cfe14d885a8187030c00d432b83d225c20e6c19d079e07344dd41dd823207dc195410f8ada1b5c0ee810f0ab602dc1988213079e0e0c23b410f8106043c2b6432b82ae249a04dc0c10186026a194c5130401089613f882c841f0fc413682f50f7a0aec1af836705221ecc107822500d90b9625f82e48617062445342f381061594090415f82be04820ecc1e503b1038e21180e285df140c0e242e7821607b415642e5842a2422168c4fb0ed5083e1af820e855b0ca43d84287855a10da0e2c2f30f6104de04f83808213026c1c040ed821207e425b40bf8afe0b42057c4ad04d902b619e8136815702f419e8138809f014c15180aa8083010450486d510061f7402781bf087e105c3b7404f8daa1f740df8041009e1a2c20c86e90616081c28a85170a5215ac26480ad08460e540a782e4815b119c20c84af12c61f943f78053054e02b2027c6d50fba02bc400868b0f82024c401804f037e0c540e281b0809f06fc18a81b1085210fc1b6835b040e020428985150a2e0b9c0ce85290992049c09089e50152029419583c701da) (ReplayFast.packedGroup 6 0x6e001800501d6006c409883113de246c3c4401b800a03ac00187d1100e03cc005c91b0ee10016005834f061a001400d81e9033d006e005801b000a1e340de81a30ac6146c18e87bf0fa9006e00d80050016042c0d1855b033a0d3c3d7896f029a19da00dc0050016007c43a801a803f03cc0f68a1b12b9006e012800a800b001400f896d0017002c00d8003008607b4085843f0006101c100820507de00e4192846108be144428982e301ae03641e089e7033a07d41e38127075e008c033860f0c1a12e2005c00500061dc2002c0050052002c4b7805b069e0bf43c6405b80b6068c2b1851b040e06f433b405b826e03744b781a30ac6146c2ad819d0f160b3c14e400b80520014001800b008706f43cb400b898e000c3e8843f00ba000c005879700061a341038517099214542948513033a04640fc846702ae0e0404b8093026e003406e85450006020409080a5015202dc0268055053202d402180ff00be016c3f380730276087202fc11903f2119c0ab8381012604dc12a805a8087081c289819d0102048405b85170992000c02187e680bb000c3d4400b8016081c0018a110a2614541e7852909aa0e541838224801703742a2811903f201741d4815502ae002c19d822c80bb0e04049813704aa081c001851709921a3402dc0030ff225a43f8404381ba037c49d804d00b60c3c052402980360c74012c96f0f35006e18e8003100d00660468363077d0016002801b003200944b78654804b068c2ad819d069e00940a6810b0d71009635b80f301f21eaa00dc01900061b2432f86bd0102042c0f683a504060c9402e40198006006c1a781a305fa156c0ce80190d8a196c076814c8037000c0a4837b08fa1b7a002c00302920094021834f0346156c0ce805f000a198c4a5801a800b00a44a580050d760c6435b405f8086068c2ad819d069e00940018149016621d4365805f0d7d02ce33189470035010e01280030df21af42228949000900960018149004a0d3c0d1855b033a010c09e86628087000c0a4847d04ce00a636583190dc5009613386f88033000c48d4005800604ac0a280210dee1bec0d1887504b607ec22286e108ae044a001c0290032000c1bd8682800700a4001801903da001434584f10cb2010c18f868b0f22106434480250d0d027625782b5018d00a604e8019000604ac0218473000a12bc06382e7056a0d54014409d800604ac021800f895e003a00cc04309f21a4402184f9003100a63fb867f0fdd0066001812b008612bc06382b505760062012c2150159000e0598029063e010c3c884af049e0ad420c8025000600143b28673021a0272059c029063e00940018043000a1e4420c82d1015a1daa014c029004a000c02184190ed100a60148025000602cc28584c7037a1ad2059c02500061d92014c00500820094001804308e61ec401480b3010e057c05c86b881670094001876a8053010c2578467000a0104012800312c61ae421180288007010c1ee800280bb2494288400380ba010c20c800500821b4434385ff0005023e489898511490176021800500820d54239805d021a142c0f582ad0cb101760218005008201740678215015a1a0c36680b9037e023a056c419095e0d8423984670f62023404388a3131e02b202ec043095e0014020843f041e017405986830d9a1f3402980b9037e279415180f48167010c257846712c6108c05980ba819f0014020804308e61a24369852100a602e417780f080bb0f4c00280410176017434140bb80860014257804108ce258c21180290d8102b61138484804b010c27c8024813b1db416882830ed5017636685f500050096348805d004a0014021809d06aa0c7c25784190f221eb412787f50eee1e0c15a8083042a1e143f4892880bb1a44012800500820d5402184190fd61f5436d805d021a082a04ec3dd0f0d00a61aa80ac804b010c2b8809d0052010c0128419008611cc36d869100ba14243f581c500a625e2014c043000a00a40204043808602ec079868f008602ec0f6810b019e0d5407982ac819f010c05d80f3000a200205dc0bb0ee6033c002804101761a3c30980030db102ee02180bb019e007c002851d0edd033e18f814103f20cd405e80cb88260e2a061c307085602fa05dc043000a0104066851c808728240218690813b150c3ba4043941220245048043013a042c19b831f01c202ec183842b03c602dc1aa81cd1376144c26284dd09ae081c1d9858d03720b34126810504d60b1205dc043013a042c1b786190f3610ac0de80b3060e10ac0f180bb06aa0afc10380b10a22144c220843d12720f3c166824d05860ec413c40b3837a0f4c1238206815b02e40df80ac813b282404e40ad850a0bb4428409d90120274021842b015a1dd2058c65708a102b618f814113261fd404182230a861f5204ec043013a2022001c1bf01720d541838763040e0bb406880d50a261454428819d127215ac2b4842d024201fc0788243000502762c186da808728240028802805f02b405e4029800a12bc3d689470f0d003e15d80c6800b02c40028029001e0df4341400f801e00bc01484af0f5a19ca014c005008607b4085843f0162003c04e80b3005226040ce89bb14161fb2059c35d0f9612bc42c8a0b0f9226443e64043800a02c4007802f06ba02cc08689db098e164c0dc819d1376)) (q (ReplayFast.packedGroup 6 0x1e0438007009e0c7c02180410f5a093c02b804f00861eb404e8043063e136c21f800301be022638d89810e45015e2398003004e010c233808d0f62015c06a80d709f9015e1b08049010a015c205848480af000c4c788a3042a1c7a024c0030e4101060f0804f01ca01cc001855503da0362003c419000e010c42c82bd0672278402180030ea61d5421580270fea1d3c14f8048800f10640018725004e013c021800700060af41c8839b05e2015c14f804080af000c044821f0e09001e001831f0e8e1fbc050842b0186015c1c980b70372001c381404f801e01a402781bf00061cac263871a809f013c007c379001e1c72027c04f0006010c045872b0006038c2a980a5856a1c8a04cc0a5040d022e1fa8003004e010c04687b101321c82027c08b00061a940df82070a2e02cc26487c10126013a071c00300d20a5c392408b8006009c021808b08e61ec404687c50e7e27c404cc0850386225a045c0270086022c42c82bd06ba026414f80990006023445280d7010a1a8c38c82970f55026600187470d561d2414b87ee8117000c38f40278086009c18f826c81131d34001882480ff1dfc001870880930e6c48b4041836a1ca2013c1e506be010c3c883f1057626a417a8181004e0d9c1578291006a026404440278086079415d8791062e0d7c3de802700821c7402486cf07e202e403f854b09ae256c090810d00f2202c406817f04261a4c119805305461a6a03fc3f100fe056410980e2809301041f884670f4a258421186cf017205642a584d70242020434240278006010c4d481e5057606043c882f70f7a009c02486a70ca21aa435682a3011613fc359408b83d607e448740498086079401389a9057606040df80490956022a024c04303ca26a415d81810f220bdc27f81bf0086009c0018791062e021c26387310f7a06fc02482bb040e014c0df800307e2144428a84b50a5215ac21a80f105da053c4f2842305960f444b180f7082a115c15183f309221d3a013c00313520aec0c0879106020bdc1f8897308ce258421186a5037e000c013872a800b0de400240a186a60282052c0a50a250396001872481c30de4256800481bf000c0a086fc81b3150c37e40d78fde15bc38b40d58efa000c38340978ef2000c380405f8d2e000c3354009857e0d4c02b842b012e017c00480ef0b0a162c2a685490481034e1e7805e81a3017c39240cf941e1f041f9828c818b28343af40bf83a60b7a05dc4c70e5d02ce00180b30df902d6263872c8167000c4f7872a8163001438e40af86a20ed2056c0030df902961e789b681430d5c3f74097860e10ac1a980be80e3054422c843f000601c4203408780061caa03ec0030ccd01ee257807380061ca2038c1ed0df901a600186a480cf000c35883370d410106020873880bf0d4c03d405d852a0a4c17a83390715015e1a9842b060e2562021c4af03c900fe0c88900805f00bc477885302ee23aa017c02f02e205cc434402f91f205d442e402b850e0bd426040238282008a013c43f0161008e06e802e8043197437280550d85007e2ec8710803b17643a340118e061c0410a8706801310fc22c8100800f03742964005800a002c00184af0fbd001600780050036000c3ef80eb00061a140038081117a227c05c808d0fba0d7c004400781920c5c003891d113e09b4057400b80360014007800b000603ac00e80c90fba02e4008401d80061f8c3f084590d0a020408184d3003a02dc10b878e803b000c18a87e30fc2116404081030aee0c5c1ae806900fa108c02e8223072a008c3e381b9004100461cd81ce801f0014075801b000607943ef81df095e003c06487dd017200440a188b68023000c3e08685083202043eb888300a600ac427400f8252050c0ef8467062e0fb4062812f05820d841b880030bf617f40f980e70232009c34283bf0396270c0408889111e12041854005800a002a004c3170011001600f801b00220014007812b003a10642578003011a02bc04e889f03be00fc02d80ad0fb100fe001868b0fde19fc411401d895e031404680af113e010c0ef400f8256003c002c1e50006001400e84390736015a00ec005015e000c02587e10fb200fc00e40058006001421c868500061f8402ec5650039001615d8005063e09b41af81e506e2000c032804b00ba0064036808900e2099416a840505261f6c19187d680bb02040f28003106e1f84085836d06b6116400e84d909ae12f42c683328097000c3424011800a0c7c008804b10ed016e3ec82150fad0046008800303ca10e41cd804b1195015e001808d113a0204043869880230044025c1410045010e18b846707da0b041b083710832282c0508244807f0fa40254039863600fc2954029805219e402b86968053014c028879c804b00b401888488047000c3b340218886069c3ae401f80061f8a00dc0030f49002e00187de800b1b3c001c0050006068c0df896a8007000c222801b08ca001400580d3021606fc21781948007000c002800b01a6042c0df84250329006e0058003000a03ac09581450042042c3d5801b069e068c2ad801f033a053443a832a803f002c001800501d604ac0a2801e8017002c0d185630a3600140df8206803f07941de400b863a002c0028003003e201a005c00501d6000c005401f8a161f4200dc00500060c7400d850b100d) (ReplayFast.packedGroup 6 0x1c74504872b003a02540f6806500090076504803d00161c8a002c03d00e600f439d8a090009006619b80ac8027001c00e801b00261a9438681c1038623ac47e840f081200bc47c88fb014206340228890802700f415d80e10386154c3de801300c6000c33386a500321c3200ec2bb02c600cc0b0817e802703341cd80630872218c0148020801f17640cc815a80030ad41ff8193052a0a4c17d83410002064409f40018072000c37e83ff03260dcc02382b3056a017414a82930672024c25780010072003c0098003009a095c11880070e42000c00e87450e8207b44ee401d800600743378753054e0c4410a83c902f900760f6801d054e00fa00ec05f0d15004e0c982b307fe0dcc0008047056a01741498339012612bc01c800f0aa2000c00387470e860adc33682a7120d003e007801d002500e600082b507fe064c04984af00ba0a4c12b8339052a08f411882f506e60acc02380390e6e1cf439a873b00821bfc02f8739001e018202fc311087e11641b68357057e05f42a084b5097a153409687b480830ad40c54039808e001200ec003037a02b400e86a90d661ac418883d308b201d200ec00307d61d140d285150375004e05680030d4a000c4f7871280030ad41ff8193052a00040dc82f905f6036a000c2b507fe064c04984af05260d041b982b3008e004c3db801d008200043d187a10f3e00e43ac4041812e205440d8039103100063ec80010cea1a7c34e803982161164137801a803b19a439b873500021c3a009c2b507fe064c04984af06e60acc023800300720b2400981e704ea010403f801a8027004c02f80a5003a000602a800080ff000c040807f0fea1c4c0c7874480ff000c0f6845901320072020c00300fe1d543a38711056e1d0c33681ed054e0154020403980060ad41ff8193012612bc1b98047011a00e40f382750036021c03f81ed0ea9021e001841d0103021c0488459013100e615a83ff0326024c2578293067201741598047000e017c0c8818504ea0cb40a1809b0072020442f403981fa00e202fc05f0cca19bc336831107a611641fd401d803a1fd2052c0a50e89024e14a829305ea2682045c29b1225007e00f80070115020645580a31125007e00f8059003e1c7400f8685069e042c0d1855b033a049c040801a80b302a4006871c803f07940578003000e02cc05b801f098e02240fb8667022a024c04f820700b21c8a05bc945016702bc00180a90512252c39540af837a000c38640a9815a1d9a044c0890e35029e08c8358813712b439c87530ea2180c06a4085810a026a052c5d90e850286050817302d90286472816f11d502463bd80030e05022e3ef80030e4d02162e780030bf901ae218801a80b30a9402c40658406144429784b50189006e00d871480b3144428c85370a4623a2028c5fb00061732025c40b091500f60488064803f1cac0068806803301443b0400b86f2002a009c01f0e250036050808b026e022c1a7804b001a0214152837f0ab214dc0678085011602a4006801302320b041bb800304ae09641a283630fb10036025808b02320284054831b001a0ddc0018631014e209c0d1836508ce094c15285590ab6095c29b852700b2206c00c88210106162410982d7016e06aa006c0a101ba0ddc1a7808b0232029419080a9001a01ac23382b106ca094c01e8257015e15b415480830ab6149c138821305ae03040ee40af81160294054800d00d6000c0508923069e0e0416387a50126207404082a5020d003605480a1014a022c24780030b5200341b2803d05620cfc2d481088153022c050813704fe012c181808b0ac6132c0508003015e0e043d28093010202a2057c2a50109029e00185fb0019029604580a1026e012c001808b014a1e941a7837f010202841c080930ab214dc2ad819d010a02bc42a888c810b000c3ed406b8116123c00681f703ca075202cc4f70701003600187e30096028406e83770006021418d808b02320e0409b8093001a026c02c882503460a942ac855b0ac614dc29384cb01662064035881f010616042c480a70462084c02684b304a2054c16d40b38582044444680b3103d01660508381026e003404d809302320c6c1bb80030452156429b87db01721f5c03580590fb102e61608111111a1f64059c25706c60b6423783448117022c044c0030f8d021600187e100061f7422c808480b30d3c08740198642022415c836304360b5402c827d04ca0062045c003069e012c0d1855b033a022a057c0030fad029626884e88143000c36785730ab60674342837902920d3c23e87c701170c643d24085810a068a007c31b001d010e14f804280b3084402c4089902e0222032c0070469016603280588113019413d406f83da01ba043c70b00061e02042c0d30ab501be101851102f214bc25a8327064a273a003ca09000d015e33f8766809f0c140574043812a04d42618085015101064368551121900de00180b90d9d001e00280070ccd009e1198995051614f417685970ebd003e07d840c800f003c043804f0086001c094814100ae010401380df013a10fc0018088804f11cc021835d05820c7c013837108ce04cc03780370f62120402480851112229c0c4888f03a2282c05f4057809e001c0208043025205042a98003004e01cc02480ad140a165c29e871f132a0292020c0430ce1))) (q (q (ReplayFast.packedGroup 5 0x2e001872b0006000403786fc800f000c007892a8003000c000831d0e5500060fc801f0006001c3938009000a003c03e871f01561a94000802d0541001e00180070e4600443338379054a052423e800a80230de42478003000e1c8c0088667054a002c25887c1003e04640fc846706b1004600881f9003e000c00981eb005e1c6a008c003000e1c8c0fc80e70676115c1a1813f0cce0a940088729069a156c1e7801303d61c6c23780d100a20214116401383f2007c482401188ce002e0e38088800f07e400180170e56001c0058726800f003c05580068017000c163871f0cce0aac2ac84b507f2276c0444009801e19c40144007801e0ad42a98001805201f40078003000a001c00482b50002002c35786ab0d520854153808f122601e411380388017002415a800f00060014008801300161d1a009c07d056a00a4007800300261d0c005c00b018d004e02982a700c621ea008c009001e0064005c2b5013e002a004c02900fa000c002802b0022004c00e873f00121fba00ec0030e3e000c21f81bf075a1c92009c6af0d561aa410a8305004205f2008c02b00fa000c00280130286004403386ab003a1a82008c02900fa000c00280110e7e0bac3814011805201f40078003000a00443a18097003b1ebc0f6804280230a7c47080030ace129c104801111b9004e014800f000600140038013003a00cc35586a905ca1ac2019c003037e00cc2638732806706fc014800f0006001400384bf017601f40df800f000602d410a805300c621c200ec0030d5e142c39840138006046400987510d5e0c540df8032802700ac014800f0006001400380350d561aa43588361097e119c009801c806b0c2408c8003037e1ca4019c43f001e0014003837106c2119c245848908460e140f381db00ee07fc1a2402b80061c8a014c003005600cc01a80290e960a5c3564039807601aa01ac00f13720504019802b10b20d1c19c89e100061d2c10c87048067003c15e807d000a001c485829f009100be05387c08057003c15e841900fa000c00280070e8e00a43a6829f121500a600782f08043151c1eb85470a66150429b821506a224bc0518110803b08540454013800e012a007c01d0026000c03d8357004200a4072842b0e36003c1c986fc801f0c7c0a080dd0296079c0074029803a0c7c1ae80cb003a050403d800300e1008603d81eb02f5007625780030e52004c03481bf08b2026400d401380060014390400b87fe024a002c0050016199a002c0050d8e004a002c00504be0d7c15d884707fe00ac20483d9050200d40364009887e11641b6831300110016002800b941200f400540058dfa) (ReplayFast.packedGroup 3 0x20c00382b507fe154c11b87dd0fae016c153808e800f000400287d90e3a000c3ed8009000e015c19e80010fae1c7400180050fb2020c00f80bd02321b3c3e3805304721f74018802d1085002600080050fb2000c14f871d003e216415e835d0fba19fc3b38391019200dc45c400780021f6c00287d90e3a1f5c00380090ece04e40cd80228013000c000842100aa1e3a003c0010fae1f6c38e8003000a1f6404186cf00a6013c01287dc80071a14000c31d0006000437e872b03da002c393800500fa1c84003809d0f5e010c391400780fa000c004871f000a1c8415380010dfa001c0f6801f0e52009c39182b51215)) (q (ReplayFast.packedGroup 1 0x1d9c0858014800f000400380090fbe12b4058400980020164000871d065e000a003c0010e3a001c3ef800d028e007c466400780021c7400180050fb2) (ReplayFast.packedGroup 0 0x6c00080070fb200143ef871d0346156c0ce8003001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15833 : (runProg 6 (evenMask 217) (s15833,get4 s15833 0) p15833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h78 h87 h88 h90 h91 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s15833 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5641 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u87 Z2833 87),(R (R Z4436 u26 26) u90 90)⟩,⟨⟨Z261,(R Z6900 u64 64),Z261,Z261⟩,Z1993,Z3202,(R (R Z4812 u72 72) u86 86)⟩,⟨⟨Z613,(R Z7770 u30 30),Z613,Z613⟩,Z2242,Z3525,(R Z5064 u78 78)⟩,⟨(R Z1068 u23 23),(R (R Z2460 u16 16) u64 64),Z3866,(R Z5276 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5767 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1774,Z2942,Z4532⟩,⟨⟨(R Z348 u72 72),(R Z7015 u64 64),(R Z348 u72 72),(R Z348 u72 72)⟩,Z2054,Z3260,(R Z4904 u78 78)⟩,⟨(R (R Z692 u16 16) u30 30),(R u107 Z2277 107),Z3633,(R (R (R Z5119 u26 26) u78 78) u90 90)⟩,⟨(R (R Z1276 u26 26) u27 27),(R u113 Z2511 113),(R Z3984 u72 72),(R (R Z5380 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6288 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1840,(R u60 (R u43 Z3007 43) 60),Z4644⟩,⟨⟨Z489,Z7281,Z489,Z489⟩,(R u109 (R u107 Z2129 107) 109),Z3337,(R (R (R Z4939 u26 26) u84 84) u90 90)⟩,⟨Z810,(R u109 Z2326 109),Z3707,(R Z5159 u78 78)⟩,⟨(R u60 Z1433 60),(R u113 Z2556 113),Z4100,(R Z5493 u86 86)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6842,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u109 Z1925 109),(R u45 Z3119 45),(R Z4749 u72 72)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z7387 u16 16) u64 64),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u43 Z2213 43),Z3456,Z5010⟩,⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R u109 Z2358 109),Z3763,(R Z5214 u86 86)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R u113 Z2718 113),(R Z4188 u78 78),(R (R (R Z5615 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5652 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u120 (R u88 Z2881 88) 120),(R (R Z4444 u26 26) u90 90)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z6945 u64 64),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z2017,Z3207,(R (R (R Z4830 u26 26) u72 72) u90 90)⟩,⟨⟨Z618,(R (R Z7781 u30 30) u64 64),Z618,Z618⟩,(R u43 Z2246 43),Z3560,(R Z5071 u78 78)⟩,⟨Z1102,Z2482,Z3875,Z5305⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5774 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1779,(R u60 Z2957 60),(R Z4560 u96 96)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z7066 u16 16),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z2064,(R u120 Z3292 120),(R Z4912 u78 78)⟩,⟨(R (R Z697 u16 16) u30 30),(R u45 Z2306 45),Z3649,(R (R (R Z5125 u26 26) u78 78) u90 90)⟩,⟨(R Z1305 u90 90),(R u113 Z2519 113),(R (R Z4010 u72 72) u96 96),(R (R (R Z5438 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6730 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1876,(R u60 Z3061 60),Z4692⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z7365 u16 16) u30 30),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z2155,Z3395,(R Z4961 u86 86)⟩,⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R u45 Z2330 45),Z3713,(R Z5171 u78 78)⟩,⟨(R Z1490 u30 30),(R u49 Z2588 49),(R Z4124 u78 78),(R (R Z5599 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6851 u30 30),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1953,(R u109 Z3143 109),(R (R (R Z4758 u72 72) u78 78) u96 96)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z7414 u30 30),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u43 Z2221 43),Z3463,Z5023⟩,⟨(R u91 (R u87 Z979 87) 91),(R u45 (R u43 Z2383 43) 45),Z3813,(R (R Z5238 u26 26) u90 90)⟩,⟨Z1575,Z2754,Z4236,(R (R Z5623 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5741,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u113 (R u65 Z1723 65) 113),(R u120 (R u88 Z2885 88) 120),(R (R Z4452 u26 26) u90 90)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z6992 u30 30),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z2044,(R Z3232 u64 64),(R (R (R Z4837 u26 26) u72 72) u90 90)⟩,⟨⟨(R u45 Z633 45),Z7821,(R u45 Z633 45),(R u45 Z633 45)⟩,(R u60 (R u43 Z2250 43) 60),Z3614,(R (R Z5086 u78 78) u84 84)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z2486,Z3881,(R (R (R Z5344 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1784,Z2989,(R Z4586 u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z7172 u64 64),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2080,(R (R Z3313 u96 96) u124 124),(R Z4919 u78 78)⟩,⟨(R Z747 u16 16),(R u45 Z2311 45),Z3660,(R Z5142 u78 78)⟩,⟨(R u91 Z1408 91),(R u49 Z2528 49),(R Z4032 u72 72),(R Z5456 u86 86)⟩⟩,⟨⟨⟨Z158,(R (R Z6778 u16 16) u64 64),Z158,Z158⟩,Z1887,(R (R u60 Z3075 60) u64 64),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R u43 Z516 43),(R Z7372 u16 16),(R u43 Z516 43),(R u43 Z516 43)⟩,Z2178,Z3432,(R (R Z4982 u26 26) u90 90)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2334 45),Z3733,(R Z5181 u78 78)⟩,⟨Z1500,Z2628,(R Z4148 u78 78),(R (R Z5603 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6868 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1965,(R u109 Z3151 109),(R (R Z4769 u72 72) u86 86)⟩,⟨⟨(R Z586 u16 16),(R Z7457 u30 30),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u107 Z2226 107),Z3488,Z5042⟩,⟨Z1003,(R u109 (R u107 Z2409 107) 109),Z3830,(R (R Z5242 u26 26) u90 90)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R u120 Z2774 120),(R Z4296 u84 84),(R (R Z5627 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5759 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1756,(R u49 Z2908 49),(R (R Z4465 u26 26) u90 90)⟩,⟨⟨Z341,(R Z7003 u30 30),Z341,Z341⟩,Z2049,Z3238,(R (R Z4860 u72 72) u96 96)⟩,⟨(R u109 Z660 109),(R u107 Z2270 107),Z3618,(R (R Z5101 u78 78) u86 86)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R u113 Z2507 113),Z3885,(R (R (R Z5350 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6097 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u107 Z1819 107),(R (R Z2998 u90 90) u124 124),Z4616⟩,⟨⟨Z472,(R Z7259 u30 30),Z472,Z472⟩,(R u120 Z2087 120),Z3325,(R (R Z4924 u26 26) u90 90)⟩,⟨Z773,(R u109 Z2315 109),Z3682,(R (R Z5151 u78 78) u96 96)⟩,⟨Z1413,(R u113 Z2552 113),Z4056,(R Z5474 u86 86)⟩⟩,⟨⟨⟨Z176,Z6812,Z176,Z176⟩,(R u45 Z1892 45),(R u45 Z3108 45),(R (R (R Z4738 u26 26) u72 72) u90 90)⟩,⟨⟨(R u43 Z530 43),(R (R Z7376 u16 16) u64 64),(R u43 Z530 43),(R u43 Z530 43)⟩,Z2204,Z3451,(R (R Z4989 u26 26) u90 90)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2338 45),Z3758,(R (R Z5198 u84 84) u96 96)⟩,⟨Z1515,(R u49 Z2687 49),(R Z4166 u78 78),(R (R (R Z5609 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨Z247,Z6872,Z247,Z247⟩,Z1989,(R (R Z3182 u30 30) u64 64),(R (R (R Z4789 u72 72) u84 84) u96 96)⟩,⟨⟨(R Z591 u16 16),(R Z7736 u30 30),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u107 Z2238 107),Z3503,Z5050⟩,⟨(R Z1063 u23 23),Z2435,Z3860,(R Z5268 u96 96)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R u120 Z2819 120),(R (R Z4428 u26 26) u90 90),(R (R Z5633 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5642 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R u120 Z2871 120),(R (R Z4437 u26 26) u90 90)⟩,⟨⟨Z262,(R Z6916 u64 64),Z262,Z262⟩,Z1994,Z3204,(R (R (R Z4827 u26 26) u72 72) u90 90)⟩,⟨⟨Z614,(R Z7774 u30 30),Z614,Z614⟩,(R u43 Z2243 43),Z3555,(R Z5065 u78 78)⟩,⟨(R u87 Z1083 87),Z2479,Z3868,Z5284⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5768 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1775,Z2946,Z4536⟩,⟨⟨Z354,(R Z7021 u64 64),Z354,Z354⟩,Z2056,Z3261,(R (R Z4906 u78 78) u86 86)⟩,⟨(R Z693 u16 16),(R u45 Z2299 45),Z3635,(R (R (R Z5120 u26 26) u78 78) u90 90)⟩,⟨(R (R Z1278 u26 26) u27 27),(R u113 Z2512 113),(R (R Z3988 u72 72) u84 84),(R (R Z5381 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6722 u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1853,(R u107 (R u91 Z3041 91) 107),Z4648⟩,⟨⟨Z500,(R Z7292 u64 64),Z500,Z500⟩,(R u109 (R u107 Z2139 107) 109),Z3392,(R (R Z4942 u84 84) u96 96)⟩,⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R u109 Z2327 109),Z3708,(R Z5163 u78 78)⟩,⟨(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R u113 Z2557 113),Z4104,(R Z5498 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z6846,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,Z1939,(R u45 Z3121 45),(R Z4750 u72 72)⟩,⟨⟨(R u107 Z551 107),(R (R Z7397 u16 16) u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u43 Z2214 43),Z3458,Z5011⟩,⟨(R (R Z932 u84 84) u86 86),(R u109 Z2360 109),Z3764,(R Z5215 u86 86)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R u113 Z2719 113),(R (R Z4204 u26 26) u90 90),(R (R (R Z5616 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5708 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u120 (R u88 Z2882 88) 120),(R (R Z4445 u26 26) u90 90)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6961,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z2018,Z3208,(R (R (R Z4832 u26 26) u72 72) u90 90)⟩,⟨⟨(R u45 Z622 45),(R (R Z7786 u30 30) u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u43 Z2247 43),Z3589,(R Z5072 u78 78)⟩,⟨Z1105,Z2483,Z3878,(R (R (R (R Z5314 u26 26) u84 84) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5806,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1780,(R u60 Z2958 60),(R Z4568 u96 96)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z7129,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z2067,Z3293,(R Z4913 u78 78)⟩,⟨Z724,(R u45 Z2308 45),Z3653,(R (R (R Z5126 u26 26) u78 78) u90 90)⟩,⟨(R u91 Z1388 91),(R u113 Z2521 113),(R (R Z4012 u72 72) u96 96),(R (R (R Z5441 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6742,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1884,(R u60 Z3067 60),Z4704⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z7368 u16 16) u30 30),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z2175,Z3399,(R Z4965 u86 86)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2331 45),Z3715,(R Z5172 u78 78)⟩,⟨Z1497,(R u113 Z2613 113),(R (R Z4128 u78 78) u84 84),(R (R Z5600 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6855 u30 30) u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1955,(R u109 Z3145 109),(R (R Z4759 u72 72) u78 78)⟩,⟨⟨Z565,(R Z7444 u30 30),Z565,Z565⟩,(R u43 Z2223 43),Z3464,Z5027⟩,⟨(R u91 (R u87 Z980 87) 91),(R u45 (R u43 Z2393 43) 45),Z3817,(R (R Z5239 u26 26) u90 90)⟩,⟨Z1576,Z2759,Z4252,(R (R Z5624 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5745,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1731,(R u120 (R u88 Z2886 88) 120),(R (R Z4461 u26 26) u90 90)⟩,⟨⟨Z300,Z6993,Z300,Z300⟩,Z2046,(R Z3234 u64 64),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u45 Z634 45),(R Z7822 u64 64),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z2251 43),Z3615,(R (R Z5087 u78 78) u84 84)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u49 Z2495 49),Z3882,(R (R (R Z5345 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u43 Z1789 43),(R Z2993 u124 124),(R Z4588 u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z7178 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z2081 120),Z3317,(R Z4920 u78 78)⟩,⟨(R Z748 u16 16),(R u45 Z2312 45),Z3672,(R Z5146 u78 78)⟩,⟨(R u91 Z1409 91),(R u49 Z2529 49),(R Z4044 u72 72),(R Z5458 u86 86)⟩⟩,⟨⟨⟨Z159,(R Z6784 u30 30),Z159,Z159⟩,Z1888,(R (R u60 Z3077 60) u64 64),(R Z4734 u72 72)⟩,⟨⟨(R u43 Z519 43),(R Z7373 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2201,Z3433,(R (R Z4983 u26 26) u90 90)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2335 45),Z3735,(R Z5182 u78 78)⟩,⟨Z1501,(R u60 Z2648 60),(R (R Z4152 u78 78) u96 96),(R (R Z5606 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6869,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1968,Z3158,(R (R (R Z4771 u26 26) u72 72) u90 90)⟩,⟨⟨(R Z588 u16 16),(R Z7522 u30 30),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u107 Z2227 107),Z3491,Z5045⟩,⟨Z1004,(R u109 (R u107 Z2419 107) 109),Z3854,(R (R Z5245 u26 26) u90 90)⟩,⟨(R u91 Z1610 91),Z2787,(R Z4312 u84 84),(R (R Z5630 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5760 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1768,(R u113 Z2921 113),(R (R Z4468 u26 26) u90 90)⟩,⟨⟨(R u87 Z343 87),(R Z7005 u30 30),(R u87 Z343 87),(R u87 Z343 87)⟩,Z2050,Z3239,(R (R Z4861 u72 72) u96 96)⟩,⟨(R u109 Z663 109),(R u107 Z2272 107),Z3619,(R (R (R Z5116 u26 26) u78 78) u90 90)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R u113 Z2508 113),Z3886,(R (R (R Z5351 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6257 u16 16) u30 30),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u107 Z1827 107),Z2999,Z4620⟩,⟨⟨Z477,(R Z7263 u30 30),Z477,Z477⟩,(R u120 Z2089 120),Z3326,Z4926⟩,⟨Z774,(R u109 Z2316 109),Z3683,(R (R Z5155 u78 78) u96 96)⟩,⟨Z1430,(R u113 Z2553 113),(R Z4084 u96 96),(R Z5476 u86 86)⟩⟩,⟨⟨⟨Z182,Z6833,Z182,Z182⟩,(R u45 Z1898 45),(R u45 Z3113 45),(R Z4740 u72 72)⟩,⟨⟨(R u107 Z542 107),(R Z7381 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,Z2205,Z3452,(R (R Z4990 u26 26) u90 90)⟩,⟨Z906,(R u45 Z2339 45),Z3759,(R (R (R Z5209 u26 26) u86 86) u90 90)⟩,⟨Z1516,(R u49 Z2688 49),(R Z4168 u78 78),(R (R (R Z5610 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨Z249,(R Z6873 u64 64),Z249,Z249⟩,Z1990,(R (R Z3184 u30 30) u64 64),(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90)⟩,⟨⟨Z602,(R Z7737 u30 30),Z602,Z602⟩,(R u107 Z2239 107),Z3517,Z5056⟩,⟨(R Z1064 u23 23),(R Z2457 u16 16),Z3861,(R Z5269 u96 96)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R u120 Z2821 120),(R (R (R Z4430 u26 26) u90 90) u96 96),(R (R Z5636 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5645 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u120 (R u88 Z2875 88) 120),(R (R Z4438 u26 26) u90 90)⟩,⟨⟨Z263,Z6936,Z263,Z263⟩,Z1995,Z3205,(R (R (R (R Z4828 u26 26) u72 72) u90 90) u96 96)⟩,⟨⟨Z615,(R (R Z7775 u30 30) u64 64),Z615,Z615⟩,(R u43 Z2244 43),Z3557,(R Z5066 u78 78)⟩,⟨(R Z1093 u86 86),Z2480,Z3873,Z5297⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5772 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1776,(R u60 Z2947 60),Z4548⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z7026 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z2058,Z3262,(R (R (R Z4908 u26 26) u78 78) u90 90)⟩,⟨(R (R Z694 u16 16) u30 30),(R u45 Z2300 45),Z3639,(R (R (R Z5121 u26 26) u78 78) u90 90)⟩,⟨(R u91 Z1292 91),(R u113 Z2515 113),(R (R (R Z4000 u26 26) u72 72) u90 90),(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6725,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1859,(R u107 (R u91 Z3044 91) 107),Z4676⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z7299 u16 16),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u109 (R u107 Z2140 107) 109),Z3393,(R Z4955 u86 86)⟩,⟨(R (R Z826 u78 78) u96 96),(R u109 Z2328 109),Z3710,(R Z5164 u78 78)⟩,⟨Z1466,(R u113 Z2558 113),Z4116,(R Z5502 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z6847 u64 64),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1943,(R u109 Z3134 109),(R (R (R Z4752 u72 72) u78 78) u84 84)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z7402 u30 30),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u43 Z2217 43),Z3460,(R Z5012 u96 96)⟩,⟨(R (R Z934 u86 86) u90 90),(R u109 Z2361 109),Z3773,(R (R Z5236 u26 26) u90 90)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u90 90) u96 96),(R u113 Z2726 113),Z4220,(R (R Z5619 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5710 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u120 Z2883 120),(R (R Z4449 u26 26) u90 90)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z6962 u30 30),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z2020,Z3210,(R (R (R Z4833 u26 26) u72 72) u90 90)⟩,⟨⟨(R u45 Z628 45),Z7797,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u60 (R u43 Z2248 43) 60),Z3591,(R (R (R (R Z5075 u26 26) u78 78) u84 84) u90 90)⟩,⟨Z1114,Z2484,Z3879,(R (R (R Z5341 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5855,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1781,(R u60 Z2960 60),(R Z4572 u96 96)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z7139 u30 30),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z2077,(R u120 Z3298 120),(R Z4914 u78 78)⟩,⟨Z736,(R u45 Z2309 45),Z3654,(R Z5139 u78 78)⟩,⟨(R u91 Z1390 91),Z2522,(R Z4016 u72 72),(R (R (R Z5442 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z141,Z6758,Z141,Z141⟩,Z1885,(R (R u60 Z3073 60) u64 64),Z4708⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z7369 u16 16) u30 30) u64 64),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z2176,Z3412,(R (R Z4980 u26 26) u90 90)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2332 45),Z3716,(R Z5176 u78 78)⟩,⟨Z1498,(R u113 Z2616 113),(R (R (R Z4138 u26 26) u78 78) u90 90),(R (R Z5601 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6857,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1962,(R u109 Z3147 109),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z567,Z7449,Z567,Z567⟩,(R u43 Z2224 43),Z3465,Z5034⟩,⟨Z993,(R u45 (R u43 Z2394 43) 45),Z3820,(R (R Z5240 u26 26) u90 90)⟩,⟨Z1582,(R u120 Z2771 120),(R (R (R Z4264 u26 26) u84 84) u90 90),(R (R Z5625 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5753 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1742,(R u120 Z2887 120),(R (R Z4463 u26 26) u90 90)⟩,⟨⟨Z309,Z6997,Z309,Z309⟩,Z2047,(R Z3235 u64 64),(R Z4857 u72 72)⟩,⟨⟨(R u109 Z657 109),(R Z7832 u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u60 (R u43 Z2252 43) 60),Z3616,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u49 Z2505 49),Z3883,(R (R (R Z5346 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6008,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1807,(R (R Z2994 u90 90) u124 124),Z4592⟩,⟨⟨Z455,(R Z7186 u16 16),Z455,Z455⟩,(R u120 Z2083 120),Z3318,(R Z4921 u84 84)⟩,⟨(R Z749 u16 16),(R u109 Z2313 109),Z3675,(R (R Z5148 u78 78) u96 96)⟩,⟨(R u91 Z1411 91),(R u49 Z2531 49),(R Z4048 u72 72),(R Z5459 u86 86)⟩⟩,⟨⟨⟨Z160,Z6787,Z160,Z160⟩,Z1889,(R (R u60 Z3078 60) u64 64),(R (R Z4735 u72 72) u84 84)⟩,⟨⟨(R u43 Z521 43),(R Z7374 u16 16),(R u43 Z521 43),(R u43 Z521 43)⟩,Z2202,Z3434,(R (R Z4985 u26 26) u90 90)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2336 45),Z3739,(R Z5192 u78 78)⟩,⟨Z1513,(R Z2651 u56 56),(R Z4156 u78 78),(R (R Z5607 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6870,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1979,(R (R Z3180 u30 30) u64 64),(R (R Z4774 u72 72) u96 96)⟩,⟨⟨Z589,Z7593,Z589,Z589⟩,(R u107 Z2228 107),Z3498,Z5046⟩,⟨Z1005,(R u109 (R u107 Z2420 107) 109),Z3858,(R (R Z5246 u26 26) u90 90)⟩,⟨(R u91 Z1611 91),(R (R Z2809 u23 23) u56 56),(R (R Z4425 u26 26) u90 90),(R (R Z5631 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5761 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1770,(R u113 Z2924 113),Z4520⟩,⟨⟨(R u87 Z345 87),(R Z7007 u30 30),(R u87 Z345 87),(R u87 Z345 87)⟩,Z2051,Z3252,(R (R Z4866 u72 72) u96 96)⟩,⟨(R u109 Z664 109),(R u107 Z2273 107),Z3620,(R (R (R (R Z5117 u26 26) u78 78) u90 90) u96 96)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R u113 Z2509 113),(R Z3976 u72 72),(R (R Z5373 u84 84) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z6261 u16 16),Z87,Z87⟩,(R u107 Z1828 107),(R u60 (R u43 Z3002 43) 60),Z4628⟩,⟨⟨(R Z483 u26 26),(R (R Z7264 u30 30) u64 64),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u120 Z2092 120),Z3327,Z4932⟩,⟨Z775,(R u109 Z2317 109),Z3684,(R (R Z5156 u78 78) u96 96)⟩,⟨(R u60 Z1431 60),(R u113 Z2554 113),Z4088,(R Z5480 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z6839 u30 30),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u45 Z1899 45),(R u45 Z3115 45),(R (R Z4741 u72 72) u96 96)⟩,⟨⟨(R u107 Z545 107),(R (R Z7382 u16 16) u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,Z2206,Z3454,Z5006⟩,⟨(R Z908 u26 26),(R u109 Z2356 109),Z3760,(R Z5211 u86 86)⟩,⟨Z1518,(R u49 Z2694 49),(R Z4172 u78 78),(R (R (R Z5611 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨Z256,(R Z6885 u16 16),Z256,Z256⟩,Z1991,Z3193,(R (R Z4802 u72 72) u86 86)⟩,⟨⟨Z603,(R (R Z7740 u30 30) u64 64),Z603,Z603⟩,(R u107 Z2240 107),Z3521,(R (R (R Z5060 u26 26) u78 78) u90 90)⟩,⟨(R Z1065 u23 23),(R (R Z2458 u16 16) u64 64),Z3862,(R Z5271 u96 96)⟩,⟨(R u91 Z1617 91),(R u120 (R u87 Z2822 87) 120),(R (R (R Z4432 u26 26) u90 90) u96 96),(R (R Z5637 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5646 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R u120 (R u88 Z2879 88) 120),(R (R Z4440 u26 26) u90 90)⟩,⟨⟨Z267,(R Z6937 u30 30),Z267,Z267⟩,Z2002,Z3206,(R (R (R Z4829 u26 26) u72 72) u90 90)⟩,⟨⟨Z616,(R Z7776 u30 30),Z616,Z616⟩,(R u60 (R u43 Z2245 43) 60),Z3559,(R Z5067 u78 78)⟩,⟨Z1101,Z2481,Z3874,Z5302⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5773 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1778,(R u60 Z2949 60),Z4552⟩,⟨⟨(R Z375 u16 16),(R Z7033 u64 64),(R Z375 u16 16),(R Z375 u16 16)⟩,Z2062,Z3263,(R Z4910 u78 78)⟩,⟨(R (R Z695 u16 16) u30 30),(R u45 Z2301 45),Z3641,(R (R (R Z5122 u26 26) u78 78) u90 90)⟩,⟨(R u91 Z1293 91),(R u113 Z2518 113),(R Z4008 u72 72),(R (R (R Z5437 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6726,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1862,(R u107 (R u91 Z3045 91) 107),Z4688⟩,⟨⟨(R Z507 u78 78),(R (R Z7362 u16 16) u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u109 (R u107 Z2141 107) 109),Z3394,(R Z4957 u86 86)⟩,⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z2329,Z3712,(R Z5170 u78 78)⟩,⟨(R Z1489 u30 30),(R u49 Z2576 49),Z4120,(R (R (R Z5598 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6850 u30 30),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1946,(R u109 Z3141 109),(R (R (R (R Z4755 u26 26) u72 72) u78 78) u90 90)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z7413,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u43 Z2218 43),Z3462,(R Z5015 u96 96)⟩,⟨(R (R Z962 u23 23) u27 27),(R u109 Z2363 109),Z3799,(R (R (R Z5237 u26 26) u90 90) u96 96)⟩,⟨Z1572,Z2734,Z4232,(R (R Z5620 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5738,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u120 (R u88 Z2884 88) 120),(R (R Z4451 u26 26) u90 90)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z6970 u64 64),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z2043,Z3211,(R (R (R Z4836 u26 26) u72 72) u90 90)⟩,⟨⟨(R u45 Z631 45),(R Z7807 u64 64),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u43 Z2249 43),Z3613,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z2485,Z3880,(R (R (R (R Z5342 u26 26) u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5856,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1782,Z2978,(R Z4584 u96 96)⟩,⟨⟨(R u1 Z414 1),Z7161,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z2078 120),(R u120 Z3304 120),(R Z4915 u78 78)⟩,⟨(R Z746 u16 16),(R u45 Z2310 45),Z3656,(R Z5140 u78 78)⟩,⟨(R u91 Z1407 91),(R u49 Z2524 49),(R Z4020 u72 72),(R Z5455 u86 86)⟩⟩,⟨⟨⟨Z146,(R Z6763 u64 64),Z146,Z146⟩,Z1886,(R (R u60 Z3074 60) u64 64),Z4732⟩,⟨⟨Z512,(R Z7370 u16 16),Z512,Z512⟩,Z2177,Z3418,(R (R (R Z4981 u26 26) u90 90) u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2333 45),Z3719,(R Z5177 u78 78)⟩,⟨Z1499,(R u113 Z2617 113),(R (R (R Z4140 u26 26) u78 78) u90 90),(R (R Z5602 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6863,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1964,(R u109 Z3150 109),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨Z568,(R Z7456 u30 30),Z568,Z568⟩,(R u43 Z2225 43),Z3467,Z5040⟩,⟨Z998,(R u45 (R u43 Z2395 43) 45),Z3823,(R (R Z5241 u26 26) u90 90)⟩,⟨Z1588,(R u120 Z2772 120),(R Z4284 u84 84),(R (R Z5626 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5754 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1754,(R u49 Z2902 49),(R (R Z4464 u26 26) u90 90)⟩,⟨⟨(R u87 Z340 87),(R Z7000 u64 64),(R u87 Z340 87),(R u87 Z340 87)⟩,Z2048,(R Z3236 u64 64),(R (R Z4859 u72 72) u96 96)⟩,⟨⟨(R u109 Z659 109),(R Z7842 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z2269 107),Z3617,(R (R Z5096 u78 78) u86 86)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R u113 Z2506 113),Z3884,(R (R (R Z5347 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6065 u30 30),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u107 Z1815 107),(R (R Z2995 u90 90) u124 124),Z4600⟩,⟨⟨Z459,(R (R Z7187 u16 16) u64 64),Z459,Z459⟩,Z2086,Z3322,(R Z4922 u86 86)⟩,⟨Z772,(R u109 Z2314 109),Z3680,(R (R Z5149 u78 78) u96 96)⟩,⟨(R u91 Z1412 91),(R u113 Z2550 113),(R Z4052 u78 78),(R Z5463 u86 86)⟩⟩,⟨⟨⟨Z161,Z6800,Z161,Z161⟩,Z1890,Z3105,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R u43 Z525 43),(R Z7375 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,Z2203,Z3437,(R (R Z4986 u26 26) u90 90)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2337 45),Z3756,(R (R (R Z5195 u26 26) u84 84) u90 90)⟩,⟨Z1514,(R u49 Z2682 49),(R Z4160 u78 78),(R (R (R Z5608 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6871,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1982,(R (R Z3181 u30 30) u64 64),(R (R (R (R Z4786 u26 26) u72 72) u84 84) u90 90)⟩,⟨⟨(R Z590 u16 16),(R Z7601 u30 30),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u107 Z2229 107),Z3500,Z5049⟩,⟨Z1009,(R u109 (R u107 Z2421 107) 109),Z3859,Z5267⟩,⟨(R u87 Z1612 87),(R u120 Z2818 120),(R (R Z4426 u26 26) u90 90),(R (R Z5632 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5766 u96 96),Z35,Z35⟩,Z1772,(R u113 Z2928 113),Z4524⟩,⟨⟨(R u87 Z346 87),(R (R Z7008 u30 30) u64 64),(R u87 Z346 87),(R u87 Z346 87)⟩,Z2053,Z3258,(R (R Z4867 u72 72) u96 96)⟩,⟨(R Z665 u78 78),(R u107 Z2275 107),Z3632,(R (R (R Z5118 u26 26) u78 78) u90 90)⟩,⟨Z1254,(R u113 Z2510 113),(R (R Z3980 u72 72) u78 78),(R (R Z5374 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6286 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1833,(R u60 (R u43 Z3005 43) 60),Z4632⟩,⟨⟨(R Z484 u26 26),Z7272,(R Z484 u26 26),(R Z484 u26 26)⟩,(R u45 (R u43 Z2103 43) 45),Z3335,Z4936⟩,⟨Z776,(R u109 Z2325 109),Z3688,(R Z5157 u78 78)⟩,⟨(R u60 Z1432 60),(R u113 Z2555 113),Z4092,(R Z5487 u86 86)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6840,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u109 Z1918 109),(R u45 Z3117 45),(R Z4746 u72 72)⟩,⟨⟨(R u107 Z547 107),(R Z7386 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u43 Z2212 43),Z3455,Z5007⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R u109 Z2357 109),Z3762,(R Z5213 u86 86)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R u113 Z2713 113),(R Z4184 u78 78),(R (R (R Z5612 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨Z258,Z6895,Z258,Z258⟩,Z1992,Z3197,(R (R Z4804 u72 72) u86 86)⟩,⟨⟨Z610,(R Z7747 u64 64),Z610,Z610⟩,(R u107 Z2241 107),Z3522,(R (R Z5063 u78 78) u96 96)⟩,⟨Z1067,(R (R Z2459 u16 16) u64 64),Z3863,(R Z5275 u96 96)⟩,⟨(R u87 Z1618 87),(R u120 (R u87 Z2823 87) 120),(R (R Z4433 u26 26) u90 90),(R (R Z5638 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15833 ok15833)
