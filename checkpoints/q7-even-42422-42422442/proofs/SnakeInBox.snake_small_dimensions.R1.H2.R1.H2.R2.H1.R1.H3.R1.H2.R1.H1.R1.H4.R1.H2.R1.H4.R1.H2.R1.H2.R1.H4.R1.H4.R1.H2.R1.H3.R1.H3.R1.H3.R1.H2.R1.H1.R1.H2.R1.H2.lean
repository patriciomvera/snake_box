import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 7600959373956556062766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 7010528434717234380808) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 7674692304856976687146) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105872015) (lf 918844281589432392) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 6936723446222775697420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1908945) (lf 9445669822222513602628) (lf 1908945) (lf 1908945))) (node (node (lf 1140973577) (lf 1144052856904466556) (lf 1140973577) (lf 1140973577)) (node (lf 12819292327) (lf 1153037513016737812) (lf 12819292327) (lf 12819292327)) (node (lf 1728663) (lf 7674692289463813898254) (lf 1728663) (lf 1728663)) (lf 16846315707)) (node (node (lf 10268893321) (lf 12080021532) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672799) (lf 1004417078864248894) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321745) (lf 8707664933691781955620) (lf 6510321745) (lf 6510321745)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 138550545711156) (lf 3959808043) (lf 3959808043)) (node (lf 8634004080183119200394) (lf 8781496930589865377800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 9445777894319919530026) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 9663963152) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 1044951121154342920) (lf 102816485367955) (lf 102816485367955)) (node (lf 12396644407632502259728) (lf 6936777489418304241676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 66528305913909) (lf 9445804950002544263272) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14026940553) (lf 113259361976336) (lf 14026940553) (lf 14026940553)) (node (lf 94902964506261946789871642) (lf 1044957720103157796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 8560027921910960783380) (lf 14564368537) (lf 14564368537)) (lf 139105067245757)) (node (node (lf 1946329101) (lf 1135019264605519900) (lf 1946329101) (lf 1946329101)) (node (lf 1144019320927797406) (lf 1099008066416705644) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892515) (lf 8707745998485074772004) (lf 1892515) (lf 1892515)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 4093943821) (lf 12483231802) (lf 4093943821) (lf 4093943821)) (node (lf 114912724082829) (lf 8781695088973470040072) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 9445795913116475555890) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112709673787525) (lf 13087653934) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661720085) (lf 950363984375562252) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990867) (lf 9445588726642895208460) (lf 1990867) (lf 1990867)) (lf 2023543)) (node (node (lf 46732801187861) (lf 86871619387416) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010609527555859234970) (lf 1004406082405629994) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 8560136008302017871892) (lf 1827019) (lf 1827019)) (lf 70927023726655)) (node (node (lf 2080612377) (lf 139648580960286) (lf 2080612377) (lf 2080612377)) (node (lf 125908377247941) (lf 6124958618387998687240) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 9445831934216913190948) (lf 6778560549) (lf 6778560549)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 139651667968076) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854107422429315212) (lf 8707529812508821061644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372022478413690945710) (lf 9445777904215524180028) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113809185431687) (lf 1335392) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154581) (lf 950362884998135822) (lf 16443154581) (lf 16443154581)) (node (lf 729159) (lf 6051198666989325418510) (lf 729159) (lf 729159)) (lf 13872528070710125199448)) (node (node (lf 3691192343) (lf 783713199668314140) (lf 3691192343) (lf 3691192343)) (node (lf 8389107741) (lf 1153037515030003762) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 7674593222366639472676) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 1368227) (lf 17046683688) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 6272631650169745866760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8560172046994641551398) (lf 16040927463) (lf 16040927463)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 1144009971320225838) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 8707628889501600137224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 9002857878166480322602) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433745) (lf 139646433427552) (lf 1433745) (lf 1433745)) (node (lf 44535523156041) (lf 8781397853597086302220) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 9445804930211334963268) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 86871082516496) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388711) (lf 1004396186398179364) (lf 16577388711) (lf 16577388711)) (node (lf 2023623) (lf 9445579720543152078862) (lf 2023623) (lf 2023623)) (lf 70926889558125)) (node (node (lf 14563877001) (lf 13422362652) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866551) (lf 950373883738456132) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 7231970443788607258660) (lf 876647) (lf 876647)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 112162400469046) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 8560145008904202862600) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 9445804915917683802154) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 10939990040) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 1153037512211431432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858316945) (lf 9002812825677532119052) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576213) (lf 9445831974898843418734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422740499) (lf 138548129792016) (lf 3422740499) (lf 3422740499)) (node (lf 105016045559987) (lf 1099000915631702052) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 6936723450620822208532) (lf 1007709) (lf 1007709)) (lf 141304224653501)) (node (node (lf 85837127663780156267462668) (lf 10603528222) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 1153055659186454644) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 8781587017975575740452) (lf 1990851) (lf 1990851)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 1351112876378849292) (lf 112163608428616) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 130306155323589) (lf 9445804897225986129928) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 9445588753031174275132) (lf 17114718443) (lf 17114718443))) (node (node (lf 112159649513604) (lf 13087719478) (lf 112159649513604) (lf 112159649513604)) (node (lf 11363716799950764670996) (lf 1044951121422778380) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762974726248130400632900) (lf 8560226075896518934540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783987)) (node (node (lf 83418980840616371454885892) (lf 102264782405656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224218816401005428890) (lf 950373881993625642) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 9445588731040941719572) (lf 2056403) (lf 2056403)) (lf 115457138711701987074490430)) (node (node (lf 6509813785) (lf 927837185984806952) (lf 6509813785) (lf 6509813785)) (node (lf 8412634141899923931268) (lf 7231763262812585050120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8560054953404329705510) (lf 15638241445) (lf 15638241445)) (lf 3457327))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 138552290541646) (lf 11745452175) (lf 11745452175)) (node (lf 61028331806735) (lf 6272631652368769122316) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936169) (lf 9445804925813288452156) (lf 17248936169) (lf 17248936169))) (node (node (lf 96217938911371) (lf 1335416) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 1062972117136277518) (lf 134702322458773) (lf 134702322458773)) (node (lf 974931) (lf 6936714440123032567822) (lf 974931) (lf 974931)) (lf 8523833459)) (node (node (lf 10671562903) (lf 927828389891653660) (lf 10671562903) (lf 10671562903)) (node (lf 138551150198964) (lf 936852082156765244) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369885) (lf 6567806592340562624548) (lf 8389369885) (lf 8389369885)) (lf 70926889590881)) (node (node (lf 3557105701) (lf 98967723868206) (lf 3557105701) (lf 3557105701)) (node (lf 44535120437257) (lf 7674584199774221926408) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 8707908129171172032550) (lf 16040911047) (lf 16040911047)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 8560090965708674318344) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 7674728333653995716650) (lf 7181262891) (lf 7181262891))) (node (node (lf 900803497552822404) (lf 3506557) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284424723) (lf 1004392885984198664) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523123217) (lf 7010528436916257636364) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 9445777915210640457808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 95667175669776) (lf 9731956877) (lf 9731956877)) (node (lf 1491124) (lf 1004406082002976804) (lf 1491124) (lf 1491124)) (node (lf 6510288981) (lf 8707800029585975410702) (lf 6510288981) (lf 6510288981)) (lf 114852675792889672658419772)) (node (node (lf 3959660571) (lf 786460) (lf 3959660571) (lf 3959660571)) (node (lf 105015642808479) (lf 1153037516237963332) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892581) (lf 8781496945983028166692) (lf 1892581) (lf 1892581)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 12214796342) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 8707745983091911983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 9002857882564526833714) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 548892) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 950349690724188172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027432137) (lf 7674692288364302270476) (lf 14027432137) (lf 14027432137)) (lf 139104664330421)) (node (node (lf 12013723795) (lf 954842293893496848) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 1004396186532397094) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007643) (lf 6936741465019331723284) (lf 1007643) (lf 1007643)) (lf 139104127525053)) (node (node (lf 4228112399) (lf 102265185058846) (lf 4228112399) (lf 4228112399)) (node (lf 97926681079912863791333380) (lf 6272523563778688778248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 8781695104366632828964) (lf 7315726437) (lf 7315726437)) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 13422755912) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 6936615359831718608908) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 9445615774628938547260) (lf 16040911055) (lf 16040911055))) (node (node (lf 43433863536651) (lf 13423370312) (lf 43433863536651) (lf 43433863536651)) (node (lf 16443154611) (lf 1153037512479866892) (lf 16443154611) (lf 16443154611)) (node (lf 119311307415701) (lf 8707908114877520871436) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064504349) (lf 1071972721200316458) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056347) (lf 9445669795834234535956) (lf 2056347) (lf 2056347)) (lf 140204578889919)) (node (node (lf 6509797393) (lf 12482723880) (lf 6509797393) (lf 6509797393)) (node (lf 5302198343) (lf 9445372551661757775880) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 8560090982201348735014) (lf 16443547845) (lf 16443547845)) (lf 3277107))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465358) (lf 7231862344203410636812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2105583) (lf 9445615775728450175038) (lf 2105583) (lf 2105583))) (node (node (lf 113811198828687) (lf 16913031292) (lf 113811198828687) (lf 113811198828687)) (node (lf 30239992635415) (lf 1004392886789505044) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038938879508502) (lf 9445471634152094990350) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8255266875)) (node (node (lf 12282159251) (lf 327708) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 1062972120223285308) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553297895628) (lf 8560054952304818077732) (lf 138553297895628) (lf 138553297895628)) (lf 3187075)) (node (node (lf 125906229436549) (lf 109962840309806) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 9002749773083725561864) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 9445795906519405789222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 113261777895476) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 7231970428395444469768) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 8707800044979138199594) (lf 16846282987) (lf 16846282987))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 1004406080123928584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 8707628891700623392780) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 9445831958406169002064) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14026940559) (lf 100065222246416) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 936838888017231908) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 6272631656766815633428) (lf 8120967257) (lf 8120967257)) (lf 114852675792886373586534460)) (node (node (lf 12550660251) (lf 918844280247222300) (lf 12550660251) (lf 12550660251)) (node (lf 860289795624386718) (lf 1153037517043269712) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876131) (lf 9002866882067200196644) (lf 1876131) (lf 1876131)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 7315218469) (lf 112162668904506) (lf 7315218469) (lf 7315218469)) (node (lf 100344237589254090412032012) (lf 8781587002582412951560) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 9002947954557074407474) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167489029) (lf 13087522846) (lf 5167489029) (lf 5167489029)) (node (lf 64325524299827) (lf 1004396184787566604) (lf 64325524299827) (lf 64325524299827)) (node (lf 941365585509941392) (lf 9002857861673805905932) (lf 941365585509941392) (lf 941365585509941392)) (lf 1135041812513849524)) (node (node (lf 46731190509587) (lf 819738698689249304) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911211163) (lf 1153044111294464038) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 7674647256766074994708) (lf 1810635) (lf 1810635)) (lf 9445872513899808129212)) (node (node (lf 999903581552459926) (lf 116558836432926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840344261) (lf 8559919828922833928200) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 9003074047650059616292) (lf 7315693637) (lf 7315693637)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3260777) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 116561923440716) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 6124985642184786214924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 9002947960054632546364) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 13826023502) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685058197) (lf 1004393985898496014) (lf 12685058197) (lf 12685058197)) (node (lf 9003002018649834406036) (lf 9003074034455920082956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872528070710259515496)) (node (node (lf 954862087250813074) (lf 139648178307096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860061) (lf 950362887414054962) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321741) (lf 9445795896623801139220) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 319523) (lf 14227767336) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 7674512142180183867400) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 8560136018197622521894) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 17046683744) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 8781388846397831544844) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941737) (lf 9445795919713545322558) (lf 1941737) (lf 1941737))) (node (node (lf 1187857) (lf 1135017070347386952) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 950373880517230612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023641) (lf 6936741461720796839950) (lf 2023641) (lf 2023641)) (lf 16980598971)) (node (node (lf 1253401) (lf 837765192095219740) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 1098981670956818492) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 9445498667844487168036) (lf 778271) (lf 778271)) (lf 3318163)) (node (node (lf 1026919682161262724) (lf 11677728814) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 7674593206973476683784) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738601) (lf 9002812842170206535722) (lf 66527500738601) (lf 66527500738601)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3539273) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 7600977388355065577518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 7231889363602151653384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 8560136020396645777450) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458746023) (lf 1144026463994839116) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 7010510422517748121612) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105553) (lf 8707908145663846449220) (lf 2105553) (lf 2105553))) (node (node (lf 44531361898505) (lf 83572547584016) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292311) (lf 1153044110086504468) (lf 12819292311) (lf 12819292311)) (node (lf 1827015) (lf 8560136005003482988558) (lf 1827015) (lf 1827015)) (lf 16846250171)) (node (node (lf 10268876937) (lf 12214255644) (lf 10268876937) (lf 10268876937)) (node (lf 69823216607263) (lf 1062972120357503038) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510288977) (lf 9002812838871671652388) (lf 6510288977) (lf 6510288977)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 139650057355316) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 9445579717244617195528) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 8781713122063677227050) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 1044957718224109576) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396644407632368042000) (lf 7674647252368028483596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329169461) (lf 9445831971600308535400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 116557896908816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550665770) (lf 1062965521542905892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564270233) (lf 8707601874500905631764) (lf 14564270233) (lf 14564270233)) (lf 139105067180221)) (node (node (lf 4093878293) (lf 113256140750876) (lf 4093878293) (lf 4093878293)) (node (lf 9371806279240076607646) (lf 1153051261945249900) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990891) (lf 9445615761434799013924) (lf 1990891) (lf 1990891)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 7315365925) (lf 138550948364346) (lf 7315365925) (lf 7315365925)) (node (lf 130305886871749) (lf 9445777875628221857800) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538450182222) (lf 9445831941913494585394) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 79174300680324) (lf 12080930868) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299813) (lf 1004407179904008204) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728659) (lf 7674728317161321299980) (lf 1728659) (lf 1728659)) (lf 8523817079)) (node (node (lf 83417800140907063963435012) (lf 10200875032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 950363986388828202) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 8707709960891962720276) (lf 2056415) (lf 2056415)) (lf 115457138711704186634747998)) (node (node (lf 2080612369) (lf 7600959365160463040542) (lf 2080612369) (lf 2080612369)) (node (lf 117111747289221) (lf 6272532570977943535624) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 6936741474914936373286) (lf 15906709733) (lf 15906709733)) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 116562057658446) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 9002677717688710758412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960233) (lf 8781713131959281877052) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938927759) (lf 786499) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996881045) (lf 1004406080526581774) (lf 103915996881045) (lf 103915996881045)) (node (lf 974937) (lf 6125057700878335901710) (lf 974937) (lf 974937)) (lf 2056315)) (node (node (lf 3691241495) (lf 10603446300) (lf 3691241495) (lf 3691241495)) (node (lf 139100906021045) (lf 1153044112099770418) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820701) (lf 8707610890496253411364) (lf 6241820701) (lf 6241820701)) (lf 70927023841401)) (node (node (lf 1400995) (lf 954873077803057192) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 6567779555349635563528) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8707745999584586399782) (lf 16577798375) (lf 16577798375)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1135002771931463726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443769480) (lf 8781415865796572561416) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 9445579735936314867754) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 1425552) (lf 950336496316022792) (lf 1425552) (lf 1425552)) (node (lf 53331750412365) (lf 9445480640251838119948) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 9445831951809099235396) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957261) (lf 9664004112) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 950357388916310052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 7674728318260832927758) (lf 1630359) (lf 1630359)) (lf 70926889558077)) (node (node (lf 972861642219094152) (lf 13690830876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911243935) (lf 1044951125180874820) (lf 105015911243935) (lf 105015911243935)) (node (lf 942187) (lf 7674692301558441803812) (lf 942187) (lf 942187)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 113261912113206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710789) (lf 8781505937789120135176) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 9445831937515448074282) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 13087473688) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 1153044109281198088) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448521) (lf 9445534683447366664204) (lf 14027448521) (lf 14027448521)) (lf 139104664576181)) (node (node (lf 10134659219) (lf 139647641436176) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 1153037514090479652) (lf 105016045559979) (lf 105016045559979)) (node (lf 680011) (lf 7010510426915794632724) (lf 680011) (lf 680011)) (lf 141304224522429)) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1153055659991761012) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 9002947946860493013028) (lf 1990819) (lf 1990819)) (lf 3244321))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 1351139265865924620) (lf 113263120072776) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 114912724033677) (lf 9445831918823750402056) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943823) (lf 7674728343549600366652) (lf 16040943823) (lf 16040943823))) (node (node (lf 112159850864772) (lf 12483584058) (lf 112159850864772) (lf 112159850864772)) (node (lf 12685058227) (lf 1062965519932293132) (lf 12685058227) (lf 12685058227)) (node (lf 102762089264516544363790356) (lf 8707800028486463782924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227823600260169882) (lf 1044951123436044330) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 8707745989688981749780) (lf 1728667) (lf 1728667)) (lf 115457101795695841518534718)) (node (node (lf 6509813777) (lf 95663954444328) (lf 6509813777) (lf 6509813777)) (node (lf 8412670170696942895236) (lf 7674485120582419595272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 8707628905994274553894) (lf 16443613413) (lf 16443613413)) (lf 3162419))) (node (node (node (lf 40134925950983) (lf 3342703) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040452267) (lf 139651802185806) (lf 16040452267) (lf 16040452267)) (node (lf 61028197556239) (lf 6567779557548658819084) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040927441) (lf 9445831947411052724284) (lf 16040927441) (lf 16040927441))) (node (node (lf 113810124955787) (lf 983107) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857884217955877012) (lf 1071979316391034894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974919) (lf 8560027918612425900046) (lf 974919) (lf 974919)) (lf 8523833451)) (node (node (lf 10268893319) (lf 954849988058529820) (lf 10268893319) (lf 10268893319)) (node (lf 16912982202) (lf 950373883201585212) (lf 16912982202) (lf 16912982202)) (node (lf 14832804045) (lf 6936741473815424745508) (lf 14832804045) (lf 14832804045)) (lf 17249067261)) (node (node (lf 3557072901) (lf 7822230230848925761582) (lf 3557072901) (lf 3557072901)) (node (lf 57729259970569) (lf 8560027915313891016712) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8781695105466144456742) (lf 16040911015) (lf 16040911015)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 102266661453876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181279307) (lf 8707664918298619166728) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 8560172049193664806954) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803498022609030) (lf 3539325) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 63225878470707) (lf 1004393985495842824) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412305) (lf 7231889365801174908940) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 8781713142954398154832) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 98965710602256) (lf 114908697059469) (lf 114908697059469)) (node (lf 12215287960) (lf 950363985986175012) (lf 12215287960) (lf 12215287960)) (node (lf 5973385289) (lf 8707908115977032499214) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 3959676955) (lf 983068) (lf 3959676955) (lf 3959676955)) (node (lf 140200551833775) (lf 1044951125986181200) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925349) (lf 9002857874867945439268) (lf 1925349) (lf 1925349)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 138550679928886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162573) (lf 9445615746041636225032) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 9445579740334361378866) (lf 15906676941) (lf 15906676941))) (node (node (lf 1946296333) (lf 1597468) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 1004392886252634124) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 8560136003903971360780) (lf 114912724066449) (lf 114912724066449)) (lf 134705544077493)) (node (node (lf 12013756563) (lf 1134986279257047056) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1004406082137194534) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608356753915930) (lf 9002776801278559600660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345131228)) (node (node (lf 86441664369572064459407374) (lf 109961766567966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 6936606350433440595976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9003056033251550101540) (lf 7852597349) (lf 7852597349)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 138551887888456) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 7674485122781442850828) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 8560226102284798001212) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863536647) (lf 13691543628) (lf 43433863536647) (lf 43433863536647)) (node (lf 103915996995749) (lf 1153044109549633548) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 9003056020057410568204) (lf 134704470204565) (lf 134704470204565)) (lf 1144050111280365750)) (node (node (lf 117110136316053) (lf 10201333784) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570860085) (lf 1098994318964588586) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956932425629850) (lf 8707908119275567382548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578824383)) (node (node (lf 6509764625) (lf 13422362664) (lf 6509764625) (lf 6509764625)) (node (lf 5302181895) (lf 6051198663690790535176) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 8707664934791293583398) (lf 16443547813) (lf 16443547813)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226767) (lf 139652204838996) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644900102929432590) (lf 7674584201973245181964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958097) (lf 8560226103384309628990) (lf 1958097) (lf 1958097))) (node (node (lf 6420178585566483398790) (lf 17046986878) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579116744491030) (lf 950352989795991572) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777875) (lf 6936723447322287325198) (lf 1777875) (lf 1777875)) (lf 17114833147)) (node (node (lf 10671546503) (lf 109955994943516) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 1071979319478042684) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 8707628904894762926116) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 98967120789636) (lf 112161863598126) (lf 98967120789636) (lf 98967120789636)) (node (lf 99135754527523827993837576) (lf 9445471630853560107016) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 9445831935316424818726) (lf 1908841) (lf 1908841)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 116560312827956) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 7674692286165279014920) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8781587021274110623786) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 950367282642059272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750363153) (lf 8781415867995595816972) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867061) (lf 8781713156148537688168) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 102264245534736) (lf 9731940489) (lf 9731940489)) (node (lf 34638710399027) (lf 950373881590972452) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 6567779561946705330196) (lf 8120901705) (lf 8120901705)) (lf 141304224768245)) (node (node (lf 12550627475) (lf 954873077803057180) (lf 12550627475) (lf 12550627475)) (node (lf 1144019321196298414) (lf 1062977069569114216) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1925351) (lf 9445588739837034741796) (lf 1925351) (lf 1925351)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 4093992973) (lf 113262180548666) (lf 4093992973) (lf 4093992973)) (node (lf 100344827885064449117683724) (lf 9002947931467330224136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 9445669812326908952626) (lf 1957999) (lf 1957999))) (node (node (lf 5167620109) (lf 1335336) (lf 5167620109) (lf 5167620109)) (node (lf 29140480991253) (lf 950357387305697292) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 9445579719443640451084) (lf 696403) (lf 696403)) (lf 1103514964915290292)) (node (node (lf 29139004497941) (lf 10200776728) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 950357389318963242) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 8707664924895688933396) (lf 2056413) (lf 2056413)) (lf 9335178535360133824700)) (node (node (lf 999903581552459918) (lf 10603986974) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 112713432342661) (lf 8707493781512778776584) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 9445795905419894161444) (lf 7315693605) (lf 7315693605)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 34637770711055) (lf 13690994764) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 6936642381429482881036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 9445669817824467091516) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87420906365067) (lf 14228414548) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443220149) (lf 950352989393338382) (lf 16443220149) (lf 16443220149)) (node (lf 9002984002601856041108) (lf 9445795892225754628108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13872528070710259515480)) (node (node (lf 7822230218758660702340) (lf 7527172385566955733016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074909) (lf 950367285460631602) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 9445831925420820168724) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318)) (node (node (lf 352291) (lf 786472) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 8707529810309797806088) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 8707709970787567370278) (lf 7449944167) (lf 7449944167)) (lf 3408183))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403384971431) (lf 16912449656) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 9002749775282748817420) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105581) (lf 9445831948510564352062) (lf 2105581) (lf 2105581))) (node (node (lf 9346855575561) (lf 116554675683395) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292339) (lf 1062965520469164052) (lf 12819292339) (lf 12819292339)) (node (lf 1777815) (lf 8707628892800135020558) (lf 1777815) (lf 1777815)) (lf 17114816755)) (node (node (lf 1677893641) (lf 11677319196) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705567) (lf 1153024867290472508) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 6936777502612443775012) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 30239724216359) (lf 11677925422) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 8707610875103090622472) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 9445534699940041080874) (lf 66527500509225) (lf 66527500509225)) (lf 3375433))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 95665565466670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7969930299079227113608) (lf 7674611221371986198536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241481) (lf 8707709972986590625834) (lf 15638241481) (lf 15638241481))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 1135020364117311566) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 7674593209172499939340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153052362330144976) (lf 9003074065242245660740) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5435957263) (lf 9663905808) (lf 5435957263) (lf 5435957263)) (node (lf 16577454263) (lf 1004393987374891044) (lf 16577454263) (lf 16577454263)) (node (lf 2023647) (lf 8707709957593427836942) (lf 2023647) (lf 2023647)) (lf 9372081034555501134010)) (node (node (lf 119307280490633) (lf 12482723868) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911309487) (lf 1071979319612260414) (lf 105015911309487) (lf 105015911309487)) (node (lf 8657838161) (lf 9445534696641506197540) (lf 8657838161) (lf 8657838161)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 102266795671606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 7231979435594699227144) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 9003074050948594499626) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 1062965519663857672) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858317001) (lf 8560090967907697573900) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676557187077582389300) (lf 9445804952201567518828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 9664462864) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 1062972118612672548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761939) (lf 9002749779680795328532) (lf 761939) (lf 761939)) (lf 141304224719085)) (node (node (lf 4093878285) (lf 113257751363612) (lf 4093878285) (lf 4093878285)) (node (lf 565315) (lf 1099009165928333422) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8560226089090658467876) (lf 1925315) (lf 1925315)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 7315169293) (lf 139650460008506) (lf 7315169293) (lf 7315169293)) (node (lf 112713566560397) (lf 9003074032256896827400) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538450182190) (lf 8560145037491505184828) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 918813498284261508) (lf 13087703092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299797) (lf 950367282910494732) (lf 64325524299797) (lf 64325524299797)) (node (lf 1744981) (lf 8560172032700990390284) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 83418980732527781374738436) (lf 95667712540696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 1004407181917274154) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 9002857866071852417044) (lf 1826971) (lf 1826971)) (lf 115457138711704186634616894)) (node (node (lf 6509813789) (lf 1134993975838244894) (lf 6509813789) (lf 6509813789)) (node (lf 8412670172896167502018) (lf 6936615357632695353352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 7010528451209908797478) (lf 16443580645) (lf 16443580645)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 13825212494) (lf 11745452199) (lf 11745452199)) (node (lf 44535523139655) (lf 9445399575458545303564) (lf 44535523139655) (lf 44535523139655)) (node (lf 17248936173) (lf 9003074060844199149628) (lf 17248936173) (lf 17248936173))) (node (node (lf 113810124972175) (lf 1597536) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460773) (lf 1004407180038225934) (lf 134702859460773) (lf 134702859460773)) (node (lf 729111) (lf 6272631653468280750094) (lf 729111) (lf 729111)) (lf 8523849851)) (node (node (lf 3691175943) (lf 900806791724777500) (lf 3691175943) (lf 3691175943)) (node (lf 12685099188) (lf 1004407183125233724) (lf 12685099188) (lf 12685099188)) (node (lf 8389369933) (lf 8781397866791225835556) (lf 8389369933) (lf 8389369933)) (lf 70927023841377)) (node (node (lf 1466531) (lf 109957605818408) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 6936714436824497684488) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 8560226090190170095654) (lf 15638257863) (lf 15638257863)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 1144009971320422446) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560262142083443753096) (lf 9445498652451324379144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 7674701312056231444522) (lf 7315742763) (lf 7315742763))) (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 1004379691844468744) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 6567806579146423091212) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 8707908152260916215888) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 900799095143464976) (lf 5435957257) (lf 5435957257)) (node (lf 12282405017) (lf 1004400584444756004) (lf 12282405017) (lf 12282405017)) (node (lf 2023575) (lf 8781532962685419290638) (lf 2023575) (lf 2023575)) (lf 68727329366077)) (node (node (lf 1269787) (lf 13825064988) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 1062965523690389572) (lf 140200551866543) (lf 140200551866543)) (node (lf 876611) (lf 8560136017098110894116) (lf 876611) (lf 876611)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 9445588724443871952904) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484331) (lf 7674692309255023198258) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 286748) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 1004380791624548364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858284177) (lf 7010609501709550452748) (lf 114912858284177) (lf 114912858284177)) (lf 139104664461525)) (node (node (lf 10403094675) (lf 7527172381168909221904) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 1153044111160246308) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007699) (lf 8707610881700160389140) (lf 1007699) (lf 1007699)) (lf 139104664527037)) (node (node (lf 2080563215) (lf 98966650126366) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 9445669804630327558180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 6051171644292049518604) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 8560172059089269456956) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (node (lf 12148170917) (lf 1062972117002059788) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632852) (lf 8781587004781436207116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 117108257235091) (lf 112160387203096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 1062965521945559082) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 9445615752638705991700) (lf 2056395) (lf 2056395)) (lf 141304358985919)) (node (node (lf 1946361873) (lf 12080021544) (lf 1946361873) (lf 1946361873)) (node (lf 8412670172895966150788) (lf 8559928836122088685576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9445498668943998795814) (lf 15906676933) (lf 15906676933)) (lf 3195187))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 14227865684) (lf 12819226791) (lf 12819226791)) (node (lf 100949364644900102929465414) (lf 6936714439023520940044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958121) (lf 7674728344649111994430) (lf 1958121) (lf 1958121))) (node (node (lf 96217938911367) (lf 1597560) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 1153044109683851278) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 8707601871202370748430) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 12282175639) (lf 86869471903772) (lf 12282175639) (lf 12282175639)) (node (lf 16912982196) (lf 1044951124644003900) (lf 16912982196) (lf 16912982196)) (node (lf 16980353237) (lf 7010528450110397169700) (lf 16980353237) (lf 16980353237)) (lf 17249059068)) (node (node (lf 6778429477) (lf 100067235512366) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874249) (lf 8707601867903835865096) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8781713119864653971494) (lf 16577781927) (lf 16577781927)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 9002812823478508863496) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 9445615764733333897258) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803498022609028) (lf 3359103) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 92484965266054652776169490) (lf 950352988990685192) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 7674611223571009454092) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 9003074071839315427408) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 810727105817378832) (lf 9731956873) (lf 9731956873)) (node (lf 1491096) (lf 1004407181514620964) (lf 1491096) (lf 1491096)) (node (lf 8120901717) (lf 8781695092272004923406) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672121417788)) (node (node (lf 10671579283) (lf 16912449564) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 1062965524495695952) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 9445579732637779984420) (lf 1990885) (lf 1990885)) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 4093992997) (lf 139650191573046) (lf 4093992997) (lf 4093992997)) (node (lf 59928551661581) (lf 8560226073697495678984) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 8707746006181656166450) (lf 16980484301) (lf 16980484301))) (node (node (lf 42333143965709) (lf 112155286593564) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 950350790235832332) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 8707709956493916209164) (lf 14027432081) (lf 14027432081)) (lf 1135041812513980628)) (node (node (lf 7748434236364146507923) (lf 9372080975723843518480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 1044957720237375526) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827037) (lf 9445498659048394145812) (lf 1827037) (lf 1827037)) (lf 9445872513900345131196)) (node (node (lf 87421577519247) (lf 112160789856286) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115943859833552900) (lf 7231754255613330292744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 9445777891021384646692) (lf 7047258181) (lf 7047258181)) (lf 3227943))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743823) (lf 139651399532616) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886822541) (lf 8707502790911056789516) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 8707800054874742849596) (lf 17114718415) (lf 17114718415))) (node (node (lf 43433863667727) (lf 13691805772) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460787) (lf 950349690858405902) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406084) (lf 9445777877827245113356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70926621122665)) (node (node (lf 810731505810817156) (lf 10201530392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124061) (lf 1153037514493132842) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 9445777882225291624468) (lf 1810525) (lf 1810525)) (lf 140204310388927)) (node (node (lf 1297053187236364304) (lf 13690830888) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 13893181639) (lf 6567707497755597504520) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 7231970444888118886438) (lf 15369543845) (lf 15369543845)) (lf 3424565))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 983136) (lf 16040583343) (lf 16040583343)) (node (lf 100949364644899552838074382) (lf 8560027917512914272268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248919785) (lf 9445669818923978719294) (lf 17248919785) (lf 17248919785))) (node (node (lf 7600842263877932630150) (lf 17047249022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503578662) (lf 950362885400789012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827033) (lf 7231871352502177021966) (lf 1827033) (lf 1827033)) (lf 16980599027)) (node (node (lf 12282224791) (lf 113254932480028) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 1098981670956720188) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 8781415881189735350308) (lf 778319) (lf 778319)) (lf 3252619)) (node (node (lf 125356406513826) (lf 113261375242286) (lf 125356406513826) (lf 125356406513826)) (node (lf 99135754527527676485877768) (lf 6567788562548890320904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500755017) (lf 6936777505910978658346) (lf 66527500755017) (lf 66527500755017)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 1333122667058085896) (lf 12080382004) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 15772278987) (lf 8560136001704948105224) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 9445669807928862441514) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 950373879711924232) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396576851988690042896) (lf 9002776796880513089548) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528306045013) (lf 9003074085033454960744) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114908697043081) (lf 109960827043856) (lf 114908697043081) (lf 114908697043081)) (node (lf 33539064487979) (lf 1004417077119418404) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 6936714443421567451156) (lf 8120901657) (lf 8120901657)) (lf 141304224768189)) (node (node (lf 12550627467) (lf 927853678659469340) (lf 12550627467) (lf 12550627467)) (node (lf 1144019321196298398) (lf 1062977070374420584) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990887) (lf 7674728330355460833316) (lf 1990887) (lf 1990887)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 7315365931) (lf 116560715481146) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939109294114947084) (lf 9445669789237164769288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076637231) (lf 8707908135768241799218) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 81000833945388945089052676) (lf 1597480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 950362884863918092) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 7674701295563557027852) (lf 1745107) (lf 1745107)) (lf 9298262528114529304756)) (node (node (lf 46732801155093) (lf 900803493189877784) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 846770194004541482) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 9002812830075578630164) (lf 1810587) (lf 1810587)) (lf 9445872510601273245884)) (node (node (lf 999903581552427150) (lf 10604183582) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377215173) (lf 9445363544462503018504) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 9003083054849314373668) (lf 7852564549) (lf 7852564549)) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 13691191372) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707800064226900869260) (lf 7231790286609372577804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 8707908141265799938108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113809185431691) (lf 14228676692) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148056213) (lf 1004396184921784334) (lf 12148056213) (lf 12148056213)) (node (lf 9003002017000365523092) (lf 9445804899425009385484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543863466164312)) (node (node (lf 954862087049461892) (lf 7822320290746845429784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 1062965522482430002) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 6272640672762163413028) (lf 6510321693) (lf 6510321693)) (lf 9445881518900173848766)) (node (node (lf 417827) (lf 983080) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 9002677715489687502856) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 8781496947082539794470) (lf 7047274535) (lf 7047274535)) (lf 3424567))) (node (node (node (lf 79791760605869320014209028) (lf 3449251) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 105015105904783) (lf 17046683768) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 9445471633052583362572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941713) (lf 8560226106682844512324) (lf 1941713) (lf 1941713))) (node (node (lf 1140973581) (lf 1144030866671910996) (lf 1140973581) (lf 1140973581)) (node (lf 12282388647) (lf 1062972117538930708) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 6936777490517815869454) (lf 1728711) (lf 1728711)) (lf 17114816747)) (node (node (lf 84122774184073) (lf 927837185984806940) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307647519) (lf 1153037515701092412) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 7674647265562168016932) (lf 2089183) (lf 2089183)) (lf 3211529)) (node (node (lf 30239321546759) (lf 138550143057966) (lf 30239321546759) (lf 30239321546759)) (node (lf 114912455598217) (lf 8781397851398063046664) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 7010609518202224869418) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408201))))) (node (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 1135002771931267118) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560226109437932765320) (lf 8560054936911655288840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 8781496949281563050026) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959233624260750) (lf 1144027563506270286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 8707610877302113878028) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 9445795923012080205892) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 918813493921284112) (lf 1140957193) (lf 1140957193)) (node (lf 12282290327) (lf 950352990869733412) (lf 12282290327) (lf 12282290327)) (node (lf 1826967) (lf 8781496933888400261134) (lf 1826967) (lf 1826967)) (lf 2072701)) (node (node (lf 14563877013) (lf 954865381221548060) (lf 14563877013) (lf 14563877013)) (node (lf 105015911309471) (lf 1153044112905076798) (lf 105015911309471) (lf 105015911309471)) (node (lf 106390194929471084095537232) (lf 7010609514903689986084) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 109963377180726) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928820162635) (lf 7674701293364533772296) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501035) (lf 9445795908718429044778) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 1062972116733624328) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448525) (lf 8707664920497642422284) (lf 14027448525) (lf 14027448525)) (node (lf 112434676543674628493180980) (lf 9445831973799331790956) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422724115) (lf 9664659472) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 1098994318561935396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 9445471637450629873684) (lf 761931) (lf 761931)) (lf 141304224719037)) (node (node (lf 33537050976269) (lf 139646433427484) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 1153052361456877678) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8707800041680603316260) (lf 1925283) (lf 1925283)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 7315365901) (lf 9298113878533520130106) (lf 7315365901) (lf 7315365901)) (node (lf 130305886871693) (lf 9445795890026731372552) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 8707718990081450033212) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112159850864778) (lf 12215148598) (lf 112159850864778) (lf 112159850864778)) (node (lf 64324987297813) (lf 950373879980359692) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9445615748240659480588) (lf 64327135043605) (lf 64327135043605)) (lf 8523800631)) (node (node (lf 83418980840614172431630340) (lf 100065759117336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 950367284923760682) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 9445579723841686962196) (lf 1728715) (lf 1728715)) (lf 115457138711704186097745982)) (node (node (lf 2080579601) (lf 11677319208) (lf 2080579601) (lf 2080579601)) (node (lf 7822338331541218279556) (lf 7010402333927667777544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 7674611237864660615206) (lf 15638241477) (lf 15638241477)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226795) (lf 13825409102) (lf 12819226795) (lf 12819226795)) (node (lf 61028331806795) (lf 6125057699778824273932) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958125) (lf 9445795918614033694780) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 983075) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460757) (lf 1004417075643023374) (lf 134702859460757) (lf 134702859460757)) (node (lf 680007) (lf 6567779558648170446862) (lf 680007) (lf 680007)) (lf 8389615675)) (node (node (lf 10268893331) (lf 918821190502694940) (lf 10268893331) (lf 10268893331)) (node (lf 138551150198964) (lf 950367286131720252) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241755165) (lf 9445480653445977653284) (lf 6241755165) (lf 6241755165)) (lf 70927023808609)) (node (node (lf 1351717) (lf 138546787581992) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 7231862342004387381256) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8707800042780114944038) (lf 15638257831) (lf 15638257831)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9372080992216517935150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 7674647250169005228040) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 8707718980185845383210) (lf 7449960491) (lf 7449960491))) (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284441139) (lf 950349690455752712) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412361) (lf 6936741460621285212172) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 9003056057440805912656) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 927820693310341136) (lf 79724190736521) (lf 79724190736521)) (node (lf 12215287960) (lf 950362886474530852) (lf 12215287960) (lf 12215287960)) (node (lf 9076798002143725928598) (lf 8560226076996030562318) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 114852675792889672658419804)) (node (node (lf 2080612379) (lf 14227767324) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866527) (lf 1098994320709419076) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 8707709969688055742500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 12214599734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928820162629) (lf 7674728314962298044424) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 8781496953679609561138) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624500363) (lf 1335324) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 950340894631034892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448465) (lf 7231970430594467725324) (lf 14027448465) (lf 14027448465)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 918813495263854608) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 950352991003951142) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007691) (lf 9445480644649884631060) (lf 1007691) (lf 1007691)) (lf 139104664395965)) (node (node (lf 4228112407) (lf 100066161770526) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 6051162634893771505672) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 8707908128071660404772) (lf 1876069) (lf 1876069)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743847) (lf 13422559304) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 6272532573176966791180) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 8707746011679214305340) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789811215) (lf 13423108168) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148170901) (lf 1098994316951322636) (lf 12148170901) (lf 12148170901)) (node (lf 134704738771141) (lf 9445669791436188024844) (lf 134704738771141) (lf 134704738771141)) (lf 17114783927)) (node (node (lf 99516071190661) (lf 113259898847256) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124085) (lf 1062972119015325738) (lf 4094124085) (lf 4094124085)) (node (lf 1663131) (lf 9002947938064399990804) (lf 1663131) (lf 1663131)) (lf 141304358887615)) (node (node (lf 6509797401) (lf 12214255656) (lf 6509797401) (lf 6509797401)) (node (lf 1630279) (lf 8781289765007005958152) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6936777503711955402790) (lf 15906676901) (lf 15906676901)) (lf 3227955))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 14228062292) (lf 11745419407) (lf 11745419407)) (node (lf 100948774286038799349235726) (lf 7010501415318493364236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248936145) (lf 8560172060188781084734) (lf 17248936145) (lf 17248936145))) (node (node (lf 113810124955783) (lf 16912769148) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307680295) (lf 950349691261059092) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 9002749776382260445198) (lf 974871) (lf 974871)) (lf 8255332411)) (node (node (lf 10671546515) (lf 1144001175226662940) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1062965523153518652) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 7674611236765148987428) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 102266258800686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877828) (lf 8781388844198808289288) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 9003074048749571244070) (lf 15503777959) (lf 15503777959)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 112162266251316) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 7010609499510527197192) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 8560226092389193351210) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 950362884595482632) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535388905489) (lf 8560054939110678544396) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306159701) (lf 9445795929609149972560) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114908697059465) (lf 9297969740255699828752) (lf 114908697059465) (lf 114908697059465)) (node (lf 1474712) (lf 950367284521107492) (lf 1474712) (lf 1474712)) (node (lf 6510288969) (lf 9445795893325266255886) (lf 6510288969) (lf 6510288969)) (lf 114852565098911132447113276)) (node (node (lf 10671579275) (lf 17046683676) (lf 10671579275) (lf 10671579275)) (node (lf 140200551768223) (lf 1062972121565462608) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876163) (lf 8707718976887310499876) (lf 1876163) (lf 1876163)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 2885984269) (lf 109963645616186) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114947140) (lf 8707800026287440527368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 8707800049377184710706) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167521805) (lf 10940039198) (lf 5167521805) (lf 5167521805)) (node (lf 33538661834773) (lf 950352989259120652) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 8781496932788888633356) (lf 14027399313) (lf 14027399313)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 711652306021744664) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1062965521677123622) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 6936777493816350752788) (lf 1810643) (lf 1810643)) (lf 9445872513900345000124)) (node (node (lf 999886538786652302) (lf 113260301500446) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 7674476113383164837896) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 8781713118765142343716) (lf 7047258149) (lf 7047258149)) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 113263388508236) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629901) (lf 6051198665889813790732) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 8781587031169715273788) (lf 17114718383) (lf 17114718383))) (node (node (lf 81604190059559036492267526) (lf 13825761358) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685058213) (lf 1004392886386851854) (lf 12685058213) (lf 12685058213)) (node (lf 8117540287063797563540) (lf 8781713105571002810380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 113643749955258445950943320)) (node (node (lf 954846693886673028) (lf 138548666662936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389107771) (lf 1153044111562899498) (lf 8389107771) (lf 8389107771)) (node (lf 6510321749) (lf 9003074038853966594068) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 303139) (lf 13825065000) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 6936642379230459625480) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 7674692302657953431590) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452239) (lf 16912449632) (lf 16040452239) (lf 16040452239)) (node (lf 113813078204559) (lf 8707601870102859120652) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906709713) (lf 9445777905315035807806) (lf 15906709713) (lf 15906709713))) (node (node (lf 7600842271574514024582) (lf 954873085252239432) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11437512784544503578646) (lf 950367283447365652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777863) (lf 8707610878401625505806) (lf 1777863) (lf 1777863)) (lf 16980599019)) (node (node (lf 12282159239) (lf 116553870016540) (lf 12282159239) (lf 12282159239)) (node (lf 34638576082975) (lf 1098994320172548156) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 9002776810074652622884) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 125355399856260) (lf 116559910174766) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527527676485861384) (lf 6936723444023752441864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500754985) (lf 8707664936990316838954) (lf 66527500754985) (lf 66527500754985)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 12080578612) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 8707709954294892953608) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 8707908131370195288106) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 1004417075240370184) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396644407632502292496) (lf 9445498654650347634700) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528306044981) (lf 9445795942803289505896) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14026940557) (lf 112159850332176) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115755) (lf 1044951123033391140) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 7674584206371291693076) (lf 14564368585) (lf 14564368585)) (lf 139105067245805)) (node (node (lf 837756402512576650) (lf 954875276826345500) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019321196232862) (lf 1099008065611399276) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892547) (lf 8560172045895129923620) (lf 1892547) (lf 1892547)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 7315218445) (lf 12483035194) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114897932) (lf 8707908112678497615880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61029808201775) (lf 9003074055346641010738) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 112709673787531) (lf 11678277678) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 1004406080392364044) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 8707718963693170966540) (lf 1728707) (lf 1728707)) (lf 1135041811574325428)) (node (node (lf 46731190509573) (lf 83570937004056) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001260109995) (lf 950362886877184042) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827027) (lf 9445534687845413175316) (lf 1827027) (lf 1827027)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 138549069316126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 6051171642093026263048) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 9445804912619148918820) (lf 7852564517) (lf 7852564517)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 8559955859918876213260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773255855) (lf 8781695117560772362300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87420906365063) (lf 786467) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443154597) (lf 846754800841752590) (lf 16443154597) (lf 16443154597)) (node (lf 729171) (lf 9445831921022773657612) (lf 729171) (lf 729171)) (lf 13872528070710259417176)) (node (node (lf 954862087250813060) (lf 900803494800850968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723570810909) (lf 1062972119552196658) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820749) (lf 6936723459416915230756) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 16912449576) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 9445399573259522048008) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 9445579733737291612198) (lf 7449927719) (lf 7449927719)) (lf 3506487))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971407) (lf 139654889193596) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 6272640659568023879692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2105577) (lf 8707800059272789360708) (lf 2105577) (lf 2105577))) (node (node (lf 44531361898509) (lf 8053850179) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388631) (lf 1098994317488193556) (lf 12282388631) (lf 12282388631)) (node (lf 2023635) (lf 8707664921597154050062) (lf 2023635) (lf 2023635)) (lf 17114816699)) (node (node (lf 10268893333) (lf 95665565057052) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 1153044112770859068) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 8560090981101837107236) (lf 1826975) (lf 1826975)) (lf 3227913)) (node (node (lf 88859811120685952419553314) (lf 139649654702126) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668906181) (lf 6936741458422261956616) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 7231970447087142141994) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p30764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c1b38c27049a19ec799c6450e8230f276fc2b306d907fe1b38c270662303c33c8c35079a080c602831f049a1dc45f481d705de085c0ff87b10f66221444387ad0f7e07bc76f822505762edc04b809d17b22f2c0228f318222030a101c367184e09341988c0f0ee22fa40eb826904ca09ac5e58bf91872016417782170cf6080c61e87b50e8221d443286449e130d9c6138331181e1dc45f481d7056a08d4602826904ca2f2c5fc805905de085c1018f2703dd0016102800504490d9e3b88be906ce099c6028239186e09b47848bf886cf0d9c1368bf886cf1dc45f48267180a0d9c77fc239186d0d9e7988c1b04ce3014126877117d2075c1b3831904e609d45e58c39013a183c2ef8eff04493cc61338c050ee208d45f4436784ce30141988c0f0ee22fa40eb827304ea2f2c61c860f0bbe24cc3d887b3110a221c3d6884d06ce3cc461d85bf0d1207bc001858e9e631cb41b543678662303c3b88be905660af41b3872d18753cbe39683669e5b02b42a94ed584ce185c11640cb814a3b52063c0c7001a032a795c6171dc13ca62e886b69e4309bc2f38eea9e2b074449d4bdd80ca083a19ec0a91e510cc61988c1b067a0bf45fc82fb1e2a07943b88be91e5630147968243176e30dc0528617045e09ac7904a9f8b120812198c33d1e2a0cb4602832f06620a743b88be9153a2a7c7968239176e30dc7928ef917b23c7461d82c717ba03240248c2f098e0db439884dd14353be602280c917bb3be41b6433d9e2a1dc45f4833d186e090c11c8bdc93d7154c755844501910cf63b88be91e2a3cc44f5832f067a3cba798cf150ee22fa4198833f1e5f306c11a8c0493d73c5454e8a9f13d63c947968bb68fef20f43fb4f2d8ee22fa411b824117b93ca6134822e93d73c540f2877117d227ac196861718363ca411780a504822eda794cf15066e09941358f2117f13c9e77387ac9e4330e4613877117d22a7c33c867b186a30f47608f1b842e1d044f049eb9e423c540f2877117d22a746028f270016003411a823718362edc1658329009201141568c27185e2f642ca85a30d1a3c6c31c8c3b0e620b1c26380c709ba0a244f54f27980a3c840f2877117d22a7454f8f291e5a0b2c15685950b4618e477c8f269e5b3cac6024f299e523012795c77117d208d460d4f298ee22fa40648f27846e2eda792c44708ae154a791c3d708153c8678a82a106213c7e10b8bf89e3b1cb41b64f1b849a093c1058bf89e3304bc02281549e2f1d043224f159e2a07943b88be91e26301411a8f169e273c4c78bc36518353c4e3b88be90482090c7898bb69e2b07943b88be90596306c120823504862edc6028f13986e3c46052861704613c3e1ec80269e1b0e9426383b29e17134c35d43cd8b961dc45f48029007600dc0198c2f17b22edc1d384d307993c1e2dd85b71e0e30da784c2171e0f19e461a4f058a3e143a781c06504213c060ce819b004d1e1644387849dff1f043ba89329dfb183c61c476f8ede002277dc19b06893be639887231d553bde1d383cd88aa0f3277ac3a50b7a131c1da4ef388a2110c2a9487385ae3bb23e5c8850f951de62a6845e82931a9c0a4873d8ef221ca39ac7350a761cf2778c3a707993bbe032850e90e3219c4384eed83be011c0f94eeb80be083a774c5d303be0b7c0fa4ee7910a1ec2772c1df009e17540fc47758eea1ed223dc3a900c211ec2f483e097bb2f74602446383be099477181f70b22164c2314ee380160034107859b045d3b86132822c852b049c14a4edf81360894307860d18723b763338c369db70e9c02785d507911e561d3804f0baa0f2a3bcc7790f293b663d988870f99118e1078015045d1176231853908b93b5e20d845e98571e1c3f9c8750fe521be34682ae8ee3077c6058c2f10de0034014804700962edc5ec8c2b03ea0acc16682df05ae303c61d8c1b03ba049c34484c7034e05243c787710f960a6c18c831d063630146138ed584ce08aa615c04b17b2011c5db8029001e00341d281df0b2616542d785c90b9e174c0f88c35186e30ec21a84c7076a1fbc3b887b1109630ac11f8c04985708bc126826b04d2099461c8bcb17f2182c2ed805903b2163c102868905da0ab4607486f981630bc0ef81f303ee0acc16e82cd05be0b5c2c985af0b9e2f646078c3b183630dc09384c703ba1a2438686a710de1dc43e5829b06320c7418d8c05184e099c1164c0b83be013c2ea81f69803011c0614bf18c4202bc1184bdd865a306a499c1db00b2094410047a1912e1e82498c5cd0e65245648a89310d4624ca5e3c0570bba08025e1cbc717862f3c12a8c0a9787098412b8bc2978f30045e38259185521fe43f880190da20025e9cbd317ba0aec5f84bd3857e0af45e94ed38af63b0a768c0a501850ffe1ff83f90a1d2b065608ac30a1d3b3e30f822e9d631c0c38085ac8c373ac40df840d832e009a101c5dd0405101e20684f7080d186630d86190aa53b364208ecb911a2082764c82310fa1e6a763c41108713b162be850f0ea2154a761c3d509053b0637f875a9d7f1be439d4ebd882e116275dc61d04653ae6367839e9d6f1b442d64eb583220d4419248178c42154a1a1c7f1110e205a1a0c3430aa20d02759c5db0c1e191a758c16f032a06fa757c19903710bde14782f69d5b26f453a81cb124d3aae05180a70aa5) (ReplayFast.packedGroup 6 0x12dc0458fc98316142c2054fc38a321da47e14fc78d8a1b6a7e2c6c30ec61b942b4835f0d363f0e7b687129f8321e436b4777891e1dda79bc1df1e6d3efe28d8fbd8bf61b7a37bc6f70dea16b27ddc4a908b13ee629e85510e751ffe43e87fe9f6f18c47db479f8fda1e7a7dbc62d0b593ed60b4808b03153b0e32c8ec29f671bcc1cb8f8a9f63062c7d7c2d906c93eb635586af18713eae36f8877112b225c2bb88950e891f3e43a87ce8fc71bb42bb83750d8e1d123b9c7730fc53ea637683751e893e9e2be86550eae1d6c28486cf0732039c79d4f038afe0f542568f029f4b1b1436f4f418a423d02173c57f072a0b9a7d1c6670e653e862bf865501ca1d5c2848f3a9f3f20343fd4ec38afe3b0a7cec0c1004d3b0e0788ec2899712ec265477787a20fd2004c009107a1dda7cdc6f91f353d063588f4089b312f42b684d89f370e347c543318afa0cc27ccc18b02da0c42797c3d51e5d3e5e2028bfd8a16062a413c849104d2fbe6208bef042e2ff2406c89710193e5637c836318753e4e01e80c297f3078c5fc4f9186fe3e027c5c57d1f153e3e25d851502821a842b184cc9dbf12f476f43ff897a0ffa7c6c5fb0a3601c41e8849107e93e2e3b586570eb53e262b786350e6513562b78732877b0ef426a458b871e15f42c54f878afe162a757c57f1d5d3e166ed843319013d0625e856d1e813e0e2b787389f0307ec17c4f7f89563b4a3e4c89d10da1f227bec6350ade1cea7bdc4bd1e813db636d888b9eda222a7bccf610db53dde2bf8175033206fa7bac56d0e753dce20b85529ee305340134f6f8d5216b27b6c88d10f13dae373869b1ed30d4c3894f678a7614f41a24f6589761a6426647a98afe1ea2198c38906613d8e16c8316985f14f429a8c2e9ec33b2c43c4f5f810a01fc0134f5d864a3d6e3ed8f59911a1f8a7abc4bb075e13227aac6e510a51f6644b87d88cb7196c7a74f5397ba21da7a8c3d11057225c41584f09e9f1b2436685ac89b3148426c4f4d913a204e43688129e9718d47a4c4b508bd0bde36282f69e8f14542b484bb0d321c4c0d184cc9e8b0a3c75a4f438afe0e3c7574f4182a6136279fc4c10aa53cf675580269e7712bc2414f398c5a1bdc3994f378b9207d279ac5510e6d3cce1618d848fbb21f43ee4f2f8caa11f2789c6fd0df616b2785c04502aa00740644f0989821bec3484f078afa1bfc1c7875e9e07039423f4eff897a15ac26c4efd897a136276fc3b709a93b7625e84d4908f21244234ed9825e0aa204ac57d072e195c3ae40938126002c04a465d8cb619742d64c3d853a0d0261dc29d068930e6324864f0b5930be0ba81b8981f065c06d81b690431dcc4104bf98c2e08ba5eec89711292f6637c8a9f8ade18d439c48538aee1b1c1c08744909f081c185482387aa102a3e8c88d11151f3644787b109991f0e411871310fa223a3e0c3f70f7f20843dbc88d0ff91ec643e88228f530e1c0ba8eae8f33222c3b9c88d11311a1e42487a88c1322343cc45ed908e2124440458d8dca1c4a2c5c1691d5d16260cb81b887ff15ac1db84d6879b01e43d888850ef50d9e2f785ed0a1d0cc637f82e78d9e1d6214cc1e10bde3c0a14bc1e106220c2428785ef17b908962d3859b00ba083a101c045019107fe0228eab0185001e2e884d30d7d00162e383ff0c0d000e1b38c27049a0cc4607877117d2075c0018c3b057a1a240028319063e0c6c6028c1b03c609a4132826b17962fe461c805905de177c10287b3110e1f3414c812717b20b6478940058662303c0018c3b0d121dc45f485bf057a09340eb8203180a00145fc827104de1a1c61c8bcb013a08943e088750f9e213c14d800703fe163a002c203180a0cc4607800318761a243b88be9057a0d9c613824d03ae0bbc14b87d110ce1edc3e182e7179609dc61c860f0bbe0012173c09d00b22a7c11242038662303c0018c3b0d121dc45f482bd06ce309c12681d704d209941358bcb17f230e417780590bbe0a5c76c820480071dc45f482031e0e000a101c2e71872080c76e42e78662303c1b38c270d0e2fe417785890b1a1824126877117d2075c307860b180a30dc0f18269079a2f2c02c82050f66221c3b9858b06320c6c1188c1b012e00240938bd905ce3cba2c5c24d0ee22fa40eb868717f216241988c0f06ce309c177860f180a09a45e58059040a1ecc44387cd0c1630dc2c5829705660ad478e8c1a8f6b03f405e468784ca09c477e8c0480071a1c00141ff8bb607fc61a46878d0e30e41388bf90bba19b461a46878ee22fa42ef85db17f230d41328c0503ff19e477f400386ce309c1268331181e1dc45f481d703fe30dc1018c390006214c3f587bb04723014134826517962fe402c82ef0409080e3b88be904d608e4602400383fe30dc1b38c27049a0cc4607877117d2075c00188870f9a08e4602826904ca2f2c5fc805905de08143da887510ca3c5c61e820306320c6c60d872706d5080e1988c0f06ce309c1328bf905de1dc45f481d70486306c3938edf052a2f64173836c80070d9c613824d10c63ccc001867f1869000e431824d0ee22fa40eb86450e7e080c60d8f09000600ec01b858f185e2f6434385d105c23c2a101c7270ed907fe1b38c27049a0cc4607877117d2075c33c8c350406301418f81ff17f209c41378c391796027411287bf110e)) (q (ReplayFast.packedGroup 6 0x427e28a86990ac240aa441c7d7110542767b68f6aa1370f54255840aa1331d643ad86c91fba30e484bc6af0e69425632b875ca12718d475e50918caa3f2a44ac895107d057e2b7863508b105660af800f02b1423e3338734a11b1a6436d508b8b861cd2844c0f10909421e0548ecea10b1b943e6458f8b1e1fba841c61d04f608ba3d3c7a708e5420637683790e8941fe052822ea0fb196483dc4a7090141e60218ef0a0ef0eac2a950758cae3b02839c65508f941c678987569f2b06647ca506f808e07e2836c6c30db53da63738f68a0d720ec3fb83b0a0d33bf476e873302a2419e2e683c8a0cb1b1436e5063832e03ac0db506187c2143a405c55f1d8e202c2644f6189923d8436b505f8dce20d27fec6e51ffa3d5282ec6a302820d7c6a2505b9066220282cc59d0d6d224e3f48892a0af106c230468b8d161ada82ac6350c620f22829c0a10185414637f875ea09f1424205504d87aa11f2825c52f08793f763188fdca093104441a504789f214340c5504580920f1a821c54f08bd410602485d1079540fe1e88ed49fff155c2888495075e3ffa81ec0e1004d40ee0df80ed81d203b401350398bf63e9281bc6f906c61cea75ec4a71d7940d60d38712854f0a9c3484ff78d8e3fda819c5d51de121164098844a063122c76a502f875a1a4c76e502d872a06e23e0c3af0abe1f04265502b9ef21332814c0490791409e76584cca01712ac80550258ffe0fc2811c54d08c1408636783950ebd407e1c7901d8dfe1d623d3c8130f4d406e27786daa033010c01e845ca02f0114061429f8d960a7c34847438a5e1d0a113c227068d200675580c489e30efc20243f589e220041fa50158b5a1074325847ca02722643e88f1ca0231b943618742a01f12ec2058407079e0eb44168ecb099140360cc81be8f7f167435a43f787ee1efc26446198dda1b0c3b3874488f3186423c8420a0170f5423f50098836116a803c3d108dd401602183c682ef10642a9417182ee05c2766cecd0991400e39185529017202c4124fa18aae1a847d0500188e63d343a34fff89963b2c42085869fa3157c1d78fd109953ff641b889e9ff705bc0134ff98d863fde37287449feb17441e44ff39ec213227e5c41708f91afe1e884728d731afc2ca86b89f8710442374fa78aae1da434c8fa18b0e3b342664f9182de04d279dc6f30eb53cbe004883a9e571bb43a24f1d8ad21b9c1ac87128f1f1dbc3c74f178caa3b8e37987569dc33f7c3ab4ed5882211b25e3c04d0791225e20b847e911b0f542014887807e010c26b417182e2009a21bc43708da2034402488585b63c7243ec55b1f8521ee7d08fa68c3715fc30d48758a463f2a436c6c71f2121ae2ed8f1690cf12ac79748618af63cea42ec1e11e550a560f18ed483bb077414a485184322f1a424c1e31dc51fb60f08ee08537077414d420183b20802102c1d904090ec61d283b087670e941d943b5874a0ed2237c57508dd133625d84cc899312ec26445878ae6161a3a2c5770e8906ce2bc81b28e8f15dc3a347438aee1d0a3a5c5770e9511d62ba847488e715d4239446d8aea11b2238c57508e107be0eb81ee8fd31fb43f447bd8fda1ef23ebc7ed0fad20de424883690672124419479190ea1e423bfc8750efd20e644388388fe3221c3f8480b90da202a3e3c86d0f8d20be43e882e909b21f443d47d590fa1f52418c88d1061201e44688068f8b22343e24835912e20d23f0c8970fc11fae3f5886a907b1fac42e481d8fd620723fcc7eb0ff1206e41e881a8f1720f43c54781907a1e023c9c8670f25163e442858e8edf22143b7484b910a21822c7c84b0b1d20ee428858e907321342c74533907614ca41bc8390a6520d641a8532906320dc29944f1906213c2417c82f09e120ce41984f0905b20b4278413185a21a3409882ff05593b7e28f856b1dbd3fc60b481b88e9315dc3a443bd8ada0ef27dac5231f693b0e2558ec29f171bcc7c545898afe162276cc1e51db13bd601c8ef4867b078c19e4eeb83c23baa437c1e510dd3b3e0f18ece9d8315f47604ebb83c63aea0fcc1df03f10f161d383c487970e9c1e5469189821a4209ac4c3026907d60ef81f483ef077c0fb41f383be07ca108c1e10421084e0f082128457078c115420f83c2083a106c1e10419082e0f0820a89bb12f426e44d7897a135a26dc4bd09b510861d58420878f0e9c1e343c9874e0f2223fc57b08fd0f861d483e08467078c119422d83c608b2118c1e3046108be0f1822e890315ec240447d8af611f2241c57b090512162bd84848ebf15f43af47578afa1d5a3adc57d0eb52fa63b88be8855f079415742b183ca0ac2156c1e505590aa60f282a88557079415541bd8afe06f20dbc57f036d06e62bf81b88eb315f43ac475d8afa1d727bbc3871eed3c263648f089e23078c7884f2183c23c825f8c1e317e13fbe0b3818a837f15fc0df4fed87ae143a7f5c7a9061d3fa61ea84ad08153f9e20b845e9fcb303c0134fe381c606641c581bb8afe06ea7f0c55b0dca1b0c7e143bd897a1ab41de4fdf8d5a1aa461c4fdd8c5a3d3a7edc5e30c0d3f662bd83d50a1d3f5e10c8d5e981f15fc6074fd5875a189422e47cd8d4612ec2b4835f0f993f4e41388908f6f0f4476383f10f6e201a3e6c71302821f327e8c7bf07dd3f3e7b086dc9f9b036c06f80269f97) (ReplayFast.packedGroup 6 0x21460ec885095332a64588821516652c162a1857d0a6a19ec8be4aab8a8a150c16b82cd068a099c1a44aa3952619fc59c8b2d042a2aaa549ca93160a2c8410c8a9095272cd4549821715452cd610a821b1669476e28384f5031547662cd822ea3af004406451d3a3a62e0c7888b45046a2c548eac0472245474e11e8243168a2c540528231008e47462c981f6a39f029411551cd8b92472e02381f6a3772c5428185050a0e13d48dd8ac09573472c55c82391599472e11b8245169d47265598b09047e2c928e3c5e704190a6e344829aa38b09145d151c3817635a628d8d68a38317248dfc04103ed46f68de824504822dc203ac78100e946f65888247164946ee1228b82a37315fc4848925038a24128dbc1cb1321467e2bf91a5233e26ea8dac8b92367071445951b18afa1da43b18a78a35f26444c98767132d46b63b48990a357468c8d4d1a51322469e0e4893aa34b07040e28952a2b715fc8ad51a38afe46864dd8963233f073c4a0519d93720ebc4d9519b8afa15fc8cd917122d345a44e0519b8afa15fc4d78a3523330dec512519785960c2a8cac97b232727e40e289aaa32315fc8c7ca77231b26fc8c5c1c51329462649d8963039226428c3c995230b073c4ab518394fe29dc3b38a7aa30329dc0e589bea2fb1cec3b651678afa15fc8be916722dd2cc62f5820c95b32b6412f825315b92b6656c8259166145fe02f820aa2fb15f42bf916f13620e0c522516f8afa15fc8b78c3b13fe26ac8bdc38113d93ace2348eb2940b1d8c50251798afa45e261dc5450a8630ea8bcc9f90eca27fa5d3c05d041d2e9602e820a96e72dcc5d3870b174945de2f3820e9e4f3c9c8af51758a2e2932352c5bf0d121a928b9c1c5135145c61c08375136145be2be857f13de26ac1bd89fea2db26f48b5c1c514e945a61b98a44a2cf0ddc1bc89c0a2cb17ac10751638bb618028b0c3010741457e02c825f22b945562be857f22aa0e828aec5df0401456e4e08a7922b307144cb5155a2aa0e7a8abc909038224128aac5450a860a741a4515384024546300914f907a1eea8a6c57f2297276c4d49149838a25c217ac5eb1dd50bce17a84ef05e5451e0548279045d30ae01a83b1185602f28a2c06500be11fa8a1c61706790ff61fe8edaa2831fe43c1513f8c821d1a89ec3d1091e11ba89dc65107b611f289cc56b082e129c31983c108b13fe63b18ff887f7142c1fd818aa26f145c2478586a26b145c899c55b0b0d44c64a58edf129944be36285fb0db9138644e889f1026211c23684e10b0d44b6290808502a2062a7e8c0430b8e10041e44dd18b9a174439a4d69892a3f42650c5d305be1aea608c61d20fd2fd6608821b042e2fd2608cdd1042a3042646c03f012131ae6358ca11bea09046464ca1846a08dc6504c6b9ad235ec11d8c6aa237446c6c582371961446e11d823518e538de7008c95048235ba716ce2d1c6e323c11c8c6c9c6f08fc88d4e2d996a363c11b8e049933326411d82411ae5326664c823518ed328e7168ca3048e38da895c23f1ca9055e006801d02ad44a671082351b69449e89391291c1e08ec65f5129847a091c64851279c8e37f411f8caca20f173c88381f6a24b0104891c5cf03ed448665d82371c15447e2e981f4a23b07a488ac6a12229446e1228d6aa2331874135822ea22f004406149318ada1ab44988edca22b3e3c0a088290fae0b226adc2bd1ab517b62f686dea22718741164df79bee444c11c8237194d444e6c0823f18d537de6fb8d69048a3232888c01d02b9443e75590ef0185443635090c2a217173c0fa5109808a0572883c01100263d3a882c567017606a2881c56d0c621ab439951018eb61d743668f129e571b0c79550ff8ab2161a87ec559092a161a075c0ef01d6009a87dc04b09b943e6025804f09ad43ae39c90eb0e6d421e8438344a1ef142c0b9847f21eb107c01350f389061204285854f037d0ffe28f83fe8c2b185421050f18a3e102a877c0450092135a7e6d0d11f9943b637b8738a1d71bcc7ee8ee09f9b3f34206d0d1037a06ec0b9840ca1d33d3c3ae50e7808e42ba872c2211c11438e3738712a1c3028407a465b8eb2196c3ad4fd1875e0f442ab880b1d8e202440387ff10820fbc36a85868ffb0f447e883ef0ffa437e40381a11d8d43763768894a1b7153422c50d9833206ea86bc4b3080d43561ee80e108fd434e2d186baa1431b0c85050d1832a05bc0dc4f91832a3e4217bc19306a61b9c17b50cf8fbe1a1c0d950cd8c0201e4865c78110b53ea67d487730fc543263b48e6aa18f104423850c18df20d127fdc1731ff50bde14783731eba0bda6aad0c11aa9416e82d86dea18b18ec3ab4f518aea3d421fac57507a20fd2861c5151f9e1332860c1a31cc10bde0b182f6a17f10842a947a781aa1e9c0d942f786e60bda84ec7690ab6427213fc22b046209fc37e875ea17b18a438a50bb88222034238509d8d36427285cc5d303f142de81387daa16b013477850b38abe13322f1c5e50bc6143a856c5d30d75422e37b85c5211542863b390ac9e6742848598f331c6542ce15c82bd1b2942866e090a11cd542c63638895912a161a857c5cf03f10e8e2bf857d074542b62ab902aa1571a842af902aa1530ebc26549178d42245a853c6db0bdb17b42c350a5868a3b3c1a050a3801a08ba850c2b51c85))) (q (q (ReplayFast.packedGroup 6 0x1df2370c84d0ffe1b8481783eea4cf1b3c1c9875ea4cb1b3c1c99094a4371b3c3ab45658aca486a931c6990e25498632b875e91271b9c2b28892a4bf0f7c2f8525d8ed60cc292dc4eb103e203423a5259895a3b4a76ac3931f152096409882489cf1044406883509ce3b5292bc655245116ae2d586b6a0b3164482c525586ce0842369c59f0b521b4c8fe502b8a2a40aa337c4850cde11fa7a9cf531f8d01f62bc81930dce01f2929cb2d16060aec5b15033809e40ca928cdd10789493e36186ed06f63eaa926c2dd2497012c0fc5249819a3b4a923c04b215d491609782aea487082c106806306cd10fe30b8230887710ec293843ea48314547b2523f8b26168c35b523d80b6023291dc5930b461ad291cc5d3239548de367875c89eb13d42a952358b96173426e505f8af2417a270c411091619042708748a467185c1165231891643fa917cecb1ec948b61ae922d245540f606e903ca45b07a444787d5059148ae314835d0e2148a62578480a44f0f742424f058af60f5478252258a321564350870ea44708847055221909a41b290fc8630c8d224e90d83570442224a90ec3791129486e3739216a4331a64387489391260c9a90bc3572179485672d8e1d047a3a5a909c6550de61d5c7ee8738a3cb12ac8f24ecd87aa107a215c05d011d01f63e88ecb0aca145434c84c9085601f2387c495075e3b342c3442b88561c3a869c59321a548462f9840aa41f0d3c906c221064d482e1bd90dca413221c0c552079116138a862c6c12189412e294904aa40b0abc18552038d8a1b0c51a5201a4021a6c34c8a1aa40328843508a7099f73414676823519f547fe118859303f147f61d484bf0a1d3fbe290814d1fdd3fce28a8ff2a3f709c4136875ea3f30a848f951f789e614040c551f58b26166c30351f382ce04d28f8c16b00cd47be291808b1f3147b688581f50ba61cca73bcc2d1cee086c6cd4bfd89ee2ff28f5c3d900cd47a620584050b8e3bc28f3c05b007a023a8dcc38d0cae414236cc6f30cae1dac3ab41ad91323d64192407d8976157c418407b8d8620340d691b8800301ec000807c89c71b6427186e0a3cb19648264ff39fe61b8282fc19320bd478e0b58083031547861c58eaea3bf15e420883d107de1fec406882b035b06b423751d38aca0ebc7bc51bd82ea0e440de51b98aee2f7441591b18a5a1d128d5c54f036d42a62af90a8a1431464850427f815209fa23cc53908f13e8628c8fa08f83144c3e0517b870645ea8d1c16f036d0fee27b83fa911b155c44643238ba20c8a8cfc04103e540b60ba902c9f2b0e1c7ca48678afa219a065c1e301950ef628f83bca3370a8c78447458d861d128c8c48309020f7487a46c98d9a1b247898c390eb53c1625e8f049ef31a647bc84c888db123c1e8846c88f302ac23c4f6d8d863db42c64437882210da8c4c1990afe1be42b785529acb06640db4b5f91e21da447647c396be2c9415e8ba0899b14442b086990ed21f0c2664c4191321f442c64bef98822fbc10c821b1ac92e062598b80a2f30e9c2d485970a42135c76e81530d6d05f60be850ea2df004c2cb81f69bd7154439c4c41988237ac10a8db0a23712dc5c04e37a23638da8b3c0130042030c064915b896a057a8aac1e71c5a090c64c4fa78672154a77bc79f035130ee2be84bf07522c163678b04970b129c0afc3a70756057a5c0c3a70752022c291840496cb12bc59c4b4591da1d9c47a4b3987560ea48394b0582da143a576c8ab039e22ca575c8d5075e2372573c0a50461107e06e841f08fd223628885868e3312ac446432389a60f2a190c3230a620c82388c7110a521c62572c5191f4d2b761e58458958700540614aad801600540624aab838a26324e7c0490b9a3bda484c497149d072e0e589028c9b194c32685ac84b7273c2fd8a26819f096c144857f019e14164dd890903a2258a067c25b1556099c13985050af646e406781cb14c914162828adc9557096c2bd857f155626dc532828903962482555caab155a096c561826915ca09ac5c284690cfa2e02555caad16ca096c5c18b390486474c5558b1495872d942a28543168a0d1c8e9823b15852ab62be8aad22b52b8e8ac89c0955b0dbc2a28543155a2b8c8cd83450afe26ec2a1853509ea0b3c1688efd137226f43b38b050e6e2eac34c89be95c70c348d14aad86de096c1bd8aad187628fc18681c912912ab61c0836f0af615142a1919b145628bc1a3826b04d20a2448c80cf09262bac57387410d062bb2282cae3046a08f411d8ad715d24754556425b8a8a150c12d850506de0d1c8b3450584b615142a185030a0a141c27a9155068e2d145b2823b23a62b028aac25b22a92e1e4fc89ff0ece27ea5b9c5e70b9207dc005820e969f187419e4b39958646245b2425b969e15142a1850709ea096c052822b068a0b3c8d5818b02360a2a12dcb4f03c615142a1919f18760d1415191bd2286185c11780150042199c33d86790416140c28285f10b5a172c318919116e645e45c38aed1672096c8b751798af615f48bc91b123bb29f43208a66a37b0b3455f519fa2ce08b45618b650c2e46261238b82a2fb08ac116800d23a12b36180820a957f46f455f8ab304862b325a7c57d0afe0e84186919f23112d060528bf8966b07940f1834896672ccc5a0823916e12cce11a8243169d) (ReplayFast.packedGroup 6 0x3d8425a85150d3215842bc8f69130a0e241f286d710ee22045ee8847226e06bc4c68ff924f6265a1c4c6c10d86265c37f838906621d7c32a8669131a123c7474f798d3215842bc830d1306058c36283e51ec317ec4b843e58a2a12ec36b8f6110ee2204415884707ca161a7b4c5150d3215847b487a310f2210436b9137131a105c2778f790d86495c4cb4f798326033407381b306ee25ea7b4c6e70ac21f441ab8712942301f425a91a9132222cc45783f10a2a1a642b084c50116148c508898302da0c340c586b9130204dc7bc8f6521421b0476587b1132e21e444784e31ed217cc4c284070dfe0a9c1dc92b294231a648cd43f1a3520fc4359ca6d0b5707144c743f180fa15e425a8ffd0b560fc42b492170a361acc5088a1d145e1a6c1af8fc502c61b147e38a7910ee21e43e887130a5a20ac1e783d1212342445324a11838a0fc2359c07d1ffa12d42d583f1242e146c2b591790a42054c77e86930d66071447089db145e2844362887710f21f645ee87d11f023d5478e89f914f246e451f43f180fa12d42d58ffd0ad645e425e8991115e260c28c855b0d8a262490c89810d360bdc7e38985214e21dc2478bdd131a0fc42bd84170caa1bfc2a992571f9606740cd80610a1644b4013521993061b142ad8519257625c443b88810fb22f744238f8107e244dc4bd898d23a7039c94845ab87fe05440a985aa9ffb01f425a830d02da44b48e985690b56486428d8ffd245628744ed835f252a3db443c8a790fa21b3c7b48a3f245b0e249428330a45707148e94ffd8d36071450e45ab9dbe435c7fe85c50b5548668e99217838a293a8e9c16d225a0c3403e84b50ad645e425e8991115e26044b8855b0d363ff44c4929510f222043e888471ed244dc4c2898d234f15ec20b913922763ac42a991a5a1aa3c027fec5210ad612f41ff83b701164a2c0a684050a063c3c755841b2545137e5fe929908090fc64c18f55132d07261e8848907e101f626f807d14da145434c84bb132215a452d81c912a615e47fe8a2f02c61b148d284b70116148c80785f30dae3d8443b83ad10560f3c20251a58d8a29b428a8a5b23a6293a7fec6990392254c0b68ffd149e022c291818b061a276c09b922d14393ff628a8699132215a40e48953075e13243d8888f061a48ac50e407d89be46a403e8825038a263c7fe89830d32022c8cdc6c51ef101f68d484df00fa20960e2898a80fb0c340e2816d0ab614644c0898f1ffa01f40458523130a062c09b909f1eca209495b4ffd8ab614644c7921913111c561c68ec089bf137c7fe8a1d0d3607244a98a5b2336296c4ed869b252a138c52785f30e293ff626f81c5234e262c4c0869b1ffa466e43c87d12455417e7f780269ffb25c434d84e3252a17cc4c4871590ea04dc91644df8af21c548d2818f0ad20714290830d02a623944708a5b13b628bc362905f147e47e496188772072284452784df096e022c43a91e3242e411c5fe85f30c06181420284e31d620efc3498027083e2994208919b1ffa29e28cdc757233630e2961ca2f13b64b063ec92bd1f03058c1be8f80a42f19fc43a505f91c2239429085690dce4b0481c8a11149e137c25b808b23c63fbc5fe8405077e009c20f8a650822417c4449216a5831b9c2b488790fa2485a508d0391f4a293c2f988748e2b07244c8893b131622bc45985190ab6148418692bb130621dc4408bdd108e3d542c38997092a122c4c4898d01163fbc38a49cd942a273481c8a10a57f1a6c7e352bd851227e295bd2b709d61b041c490510c761954818898ca5770c340a9897113063e9481c85f310ea26220e4c1c90382264244bc4a9112d4ae625b840aa56f1b0c4cb52b38d9e0e2495952b5838a2602959cc3920a14ac64c292af839e25228a4c5fb22914ab60e4894ca55707144c44f9782c606ca7bcc5230ab6146484f8f79214e04dc1d684871f2d209e25d869b0ab614642bc882680fb12ec34d855b0a3201f2413c6c502c63f1c8538f7910ee0f94415407d9ed601f444488911082417c4138587084a49f2954c49514994a9e36290a690433fe44109240a54b0f0c22d52a389660edc22d52a18a4612cc205529f97fa12dc20250398a3640e28fcc19b23f1474602380a523a208ba94ec4b508b946e68dc838d1e9e0b4416d822906813f562cb80268e233f54388529b882e12a422f5299875a3fca846c515211903ce02f80f2a5030ebc940903ea52f0efc44390ef21f2014281fc489207d49062b09240a52b17ec27150d7876e022c86b529389fa154a948c41724ad4a3e3f88862a51b3c042a95025a04a210a944c4190452188a345c6b90a9a14ec34583c125114a2e2a6853b1dbe0edc34592898b961162943c55b214f146485352678cae499a80dc4e520353ca626b8f291df91c5625b86551da60f5406e80e1080a0efc0134427884e1c52942c67120a14a0e2458fc2a4f7195493d519987024662940c82524f949fe1d7927d8a2a157c2644fed8da23fb287ac08321e949ee367838920a149e62e683c490f71dac43d52778de61dac36c83990eb149d61ea84ad23d149ce2fd8a4e8f931abc35585ac84c71f241314f618a2a3d82938c659090149be3108420a4db1234763526b9d62154a934c7ff07dd41d67258435196140be1c690749e1f0ea478745c38b9a170c201477d8f0a)) (q (ReplayFast.packedGroup 6 0x28bc53682890702058c28a92108f8f46a41248523011601f403d87a1096a15e491589830a2a058c144897b06fa0eec4cb8ff512e10eee379876b07751e863ce91a900f601f40b682490116148c186818b026e1e843d387c706b607144ed911d14d91f1e85589908f4f49741b292188f4346a418692b514391e768d4807d1e820c448d4807b00fa15bc25a863502da44b4290824901160edc7f7840508b2106c78788e109cb07144574249a556293a03dc07b049213943d38a1d132229b43508f8f1d9621e43cdd29513b51bae280816b1e791396272807d23521ba67a0831089cb01ec2728a5a8b570f6c28744e58b5646a403e856d0a4205b4896824907c63de409b851b00f613944ed899114f2063c3618fbd10f2182434fc35b220916ae03e91a90a4209241f1807b0d9e30ec47086f30a4215b43cd44e59e82287203dc8250f3a01ec12492250b5501ee41284e5049212542ac879d0f8e071490185190b0e210c426883f17ba1f643d08997130622c4456838110a6058c7e3874905f214c429786eb0dd21a7c2ef81b300f620e412f921e8f8f14642ac8249092a161c8d4807d09ca210c0e286f3109a14842b683e30a32260c7e386930ed641a23cec7a72569139641285592352092403e84e522b21b0c24a85190b0e210c42691490dbd13962b6852102da12f42be86cf1876143c1e7879d104a146424a85590b0e1394421479d8de614842b683e30bf622ec3cdc76b1dc241a2272c5210dc109263d383111daa293c42287a7143a296c3cd84e52352022c291816d031604dc4ed899114f21b0c0c7828913f202ec1ad81e9070644143cb879d0f422f743e381b30e920964124479ba3523b54527808b0a4605b40c581370f4e264450e884514f2296c0c786c3051227e41ad8383220a1e5c3cd8bdd109a1d2436f86410be6426c5324ed5908a4aac3d383111daa1e9c8d4808b0a4605b40c5813721770714855c98f132e26047efc6a121413d863498fc69dab1e9c18888250f4e071425b807d235215b45c0911b02da022c7f784bd0a46265c45786c31daa261437c828912f60e0c270898d0af63d8414b80e123d513862ac84e09dab1b0c2ac8519241648bc9274845908a293c3d383112352148c045816d031604dc36789910f4e287452d807d0de646a40d5876b24ba3b547ef875710f627e4536863b14ca035428a90ab1f1e104492d4845a352211404592aa908b20943d3884505da0c42422c07d0a32485c92490bf00fa1dac28c86f323521b3c92e8ed50eae21ec31d88450a463e6409b8aab0ab214642458fa10b0e27a441f80d5217521162ac89f1108a292a924c76b0ab21bcc51686cf24ba3b543ab887b13ee18ec531884581aa122c86388450b0d485e03e91a903563f7c85fc1c513053f7e7f785210ada12f43b586f30afa1b3c92e8c3b0eae1d6443d864905f63f7c00f819f217d3f7e379876b22063f7c784cf0918713e6e3768f748f4f46a43d38f9b242e48b64ed86c520724b0443b5217861a28ba7cdc1c50f4e146c8d48f9b1316125487f8843109a40e44b84f9b861a260a3d3d1a900fa3d042bc87a7242e0c347cd8a79145e0e040b18a6d0a2a022c291830d145e12dc144921193f2276c7fac86d0fb23fd443b83cf24223e927cdc1c51f351e9e7cd87a7242d089e7808227004d433e0b3814b03151e9e8d4808b061a01f4379818f1e8206ac3b584b7245a49dc36c901d0eae0dbc31d86550f4e07145328a2f13b627e40b180d5219e3e023d3c4ef09d61b145178a29145627b424587a6a45b148c2849047029e47a290bd2171f3701f48d4922b0a2a3e6c4cb86c3131626444c482890116148c25b897b061a260c0b1922d10ee20fc36f90ff245f17cc245909b131948b61c186c30f422f743a487450c761904298898d249206ca7cdc07d235248ac28a84bb0af206ac9168989061a3e6c0458523096e260c4bd81630d8a25c47c087d90fbe21dc41986df079e4842916cf41245a13e42848989011612dc2058405208e181485a522d861a49da915cf41131d213e1c2884ea4331bcc3b58a9e9f5b1bcc3b583891f5a1d5a43dc6f310f547e675580c8a0db1a4c83646c98d921d628dcc41721a946c67ac8326a33727cc24a89f0a3171734778509f891629aa848c9db03d228727fec04b02b93d962b78f649feb1b0c3ef87dd1066226c8d847bb8fd61eea7d5c4c30aa53de626b8ff51df901ee28d83d100f53dd63618faa9ed3012c0f94f658c6a40da7b0c0271e023aac2a980ab02453a3e0a591f89703148c0a89296942307940f0830a904f04fc79746b183ca078c1a043f18d623dd21ddcf8905b62a7a1c4c76b0de63e2203ec07d231629da03ec38900fa0fc428a8699097612d41dd8827038a284451786c5170221dc7e34b8182c615e45ee882b1eaa0f3c1e8909114f128461f88389038a145426f8a1d0f9a1b943738a79147e1b5e367922c89bf0c348d443bb80fa12d41c491a907e2145434c85610af2022c29183bb038a28bc0b186c5201e17cc36b84df10f204dc91743bba352148c045807d170212d41c483f10a2a1a642b084c502da0c340c586b9026e427c7b286c31d961ec443c888f09c63c742f9840707720eec0ae8023025e071453c8a3f1e124aca413d217071301f48d4899107e2131450889891ef21ae44c088271306) (q (ReplayFast.packedGroup 6 0x1da494341c38a0a070c8db89048387070c0e2892485730054006808e856b0ae41608d3705860ad469e4d1b8342068c63642b98572346c6c982bf1af5346e15b82c51b050ae668d8d1d0572349269bc2c11a6e0af46a242c1858e0b0415d8e30993345547168c99048e08f46344037807600dc6a652858b0a249293fc039076949ee08d803d1da149ae2df82c7006e07ba92dc551037d41c632a8f4f20e140262e386068107148c7878027010610124a0c05b21c1045e08b8793832a06da0b5c16b01be06da259c08b0a4615ac1db83ff09662e04202814d1e1e02fc804473d92a6074448146a79226074450e4147824e131c34481470e7a1a9a1dac1470f260ed20a1c1270285072e4a081cb12a5493e927925b1a4e0adc6c2525b85820ad469f524f9b2a351c15d8e32a497308c1f58e50a493002c00b815d217d3bde77b8828a45f04b40cf499f8aae15642ae899ea13b1b1484e45ed8a3217b2916c0a9046548ae1c78199203a3b042868b4f037d45062da83eb000245041d8487d86b21b9c43e52279e3a223c426908c9fab077c7ea81f8a43f01042e481f889db13b417c5217815208aa908c4c3097a0572801c7312005482629081512411440e379876b05cd3dbe2b691031ede1cca174c2e92495482e02a802b01f601e28ffc5b10bba0fb430051e78b6a21448f2c3b10fe21eca8f1c071092e1dc27bdc5211ef5187e30f823088e320345ee8470a25f005410742d385a60cb489782af003a47fa8dcc2df217141861b390608f1f187c11641458f1e05127c0c5750ab241220aac12d02a91af625e84c10d7913ae3628f8088e311cc23884eb0e853d3628581b69d6f196475b44758e923d3423a51b182d206f28d1c6ff0ead45664c08a1d038a26b2140c30105014526195822aa25f003c006832d0462168c157511d87d60ec2140c28104151886310822ea13b146484e510f94e21d9453944798a3644ba152c54f08f1066e0cd82a4986b144461a42a78d960a9a854c513215143de08791e6a17f148c8f150bb832a468a839c4bd221d41a62b690688f6f05bc87b43f78a260fda2e8c4890f6d0fce20c86228493105c37c8b350c6a129c83982490e7617441f950ab871a414283ec4c309820ab283dca7d0eca29ea83bc417244d41ce381864b20b715ec20b84a725263f2a812c5b31e5d3b362568ecc9f7b18147de4ff586ee28927f9c55b1ed53ef630185ac9f57033489e4f73897e41da7a5c65511593cfe48e849314953cf66bc8dbb047e31f2770c49b091e24822c6c55b0b193b5631a84b108b10a9615291f29d7b24a47a089229d6f039c6f2c4a91877105c24047f5891e27d23c9c7930fe930d62ab84c89633124c51548b1882e129c22f48ad882e41ea191c4bd0af6105c253913b064521fe2bd8f7287870f0c26b4853882e4792124c57b082e129c89d8ebd0c6618bc12447a7882e41f23d0c50900cd1e6e30083b10a4b1fc442b44a5882e129482644df8d4249fa1f9c57b22760922191d13924d509262d68eb11e7d06be20b84a720e5057e20b8866823b12bc839407d87b6218203dc07d235201ec2b7824909be06bc034815f143a04740c189db0bf626441918a6d07cb1a84292432393b617ec2b785211dfe135c34983ad07e60f445328417108904764ed85fb11c2239403480bf023a043c4c88f5f06b607a488a8a6d0a42053477f84d70d260eb422283f3079e0f443d0415f82be1e9c26f8249256a07144b885fb0af2263c4c185570d42058c36283e482bf1e9c8d481af010a137c124807d00f61e6c0af813707c612d431a845d06460e2485d415f8f361e9c8d481af09be09241f1807d00f605b4042856f096a18d4422815f08ba15342a7841b079616642e88f5f0e7604d415283648f4f137c18891a9035e060c03e91a900f609240d7852100d215bc77f84d70d261e9c3cd88458ade3d2a3d3c3ad0a36105c3d383f30bf625c44eb855d091e409489b43f38a36138c43f83f28f4f106420b8541074e12f41e783d111ae214a3cdc1c5108914967c78ecb10f2138a0d7c4df115a287412481af14da1a843cd8a6d09be287443c8ecb1f1e26420d7c1af09be0c420d7c07b235222b447088e51fde148403e8635096a137c124856f02da44b40c589db026e149405f81af004e0f448dc8a648a4b05b48968fef097a048c22f845d0a82106c20c802700c2214a0d7c5fb1322063c50e851b0af202c43d3835b14f21b0c7de88790c1206a429485251eea06bc82d48ad89be0c440e2807d00f612d40af863509be09241f1856f235206ac422812308ba117c14483ad1dca151c2a084170836106407b800b0032018402f88530796171c4b885fb10ee123c2c08a1914c61a847f94877986a369410a8de490a705b429083c10a1e1b2c75b484580fa01ec25a815f09be092428d856f017e03043d38981115e25c40f989970bf607a4361924f0dbe261443b88810df22f74422898d0af6105c86a80271e023eaa422c8470d86146c2bc848f07a244dc58c88330a5206bc3a247c786aa28fa26fc7c709be28bc91682488f8f07148d4807d1e8201ec4c7855709be260c0b183bb132e480c31a82490a3615bc2bc89710bf6493c1f289850d2640da3d0c47f14c91e768d8889884931e8418891a90492148c04587a100fa01ec25a879d0af21f1c1dd81c514f2) (ReplayFast.packedGroup 6 0x21344238587090e100c2f986de91ef404447847438b5223b42cb83ab097e462435a8f070eda155499d88d9203e3aa447e86c311ee1d0c89b48f791f223da80fcf070b4a167c330838b04ee4362783cf430a1a407c3388f06a66f4cdc783533b8c0e1d844668b452673407c99bc50d1e854cd641f8f77019a11c2999c02100364b0498880f4a43b1b0c90e53318dda0dd444a521d8a321bb43b3921c9203074449148fd91fa1a6448048f98d3223e2997c6991d51489e34c8712a2b7148c5824fc188c2047c22c4de19b76336c11b8e2696bf038c9674aeb8ad645e245ec4bf0752148458247778a4215b426b46078c0e4cbc45346e98d32489a303c8e511da23643038b450dd23f0499887768dd3123c374477791da23d436186ed168a146444a837506f24cca303c8d9236a181c374c8d122362bb2303c8bd11da123c2fd860711e22d7c2ad91351082210c3e8884d0ffe3dac81c8777118a2324039830d1155181e2cb859f07c6181c45e88ed0bf60e9c00d915b22063ecc4648211118207ec6f08aeb0dd20c52999c8c925d223027e0c07b11711c4e38987d11f814cc62ae88b29bdb05d40de42e7872a0b9c0ba925a8e1f14443874cf79bda379c2348cf6a65f23940e888b2a65b15443994f738df215fc0cc8f72a62f148498b532b8a92150c28747778a2e1dda6f5c53d1bd54c9637c9324a6530a240e1532783a224aa97cd2f920f62a22845d08b0e714c967b38738a5f329fc3b48a78a02709bc7754f9f8c164be2171c04b05c607ca786c10d07da00026a6c5b307d63c32507ce511a9a069c663443d8aea104441a843c83930f441d7841103923e7c2374a0d8ec63fe434c90129417282c3b38769141d282e506876514154c8e0208090a64306940d18c5e9e071ea418844e186fe138244ec1b70a9e3c0a409c89d102640fa98fc36317b14c7607887a680eb00ac03a531b82824c6a400c55308822002970c6ab25c14c6e2b186c325a54c662a78458a62f054c26d5315872e038c8d8443d900a10f2989c169037206dc071839aa62305a48f0530f872a48da87cd0f9217141867779060a61b09a490b47738ee61d2a40bc8170695424e2b7909285cb0b9488f530b8af6143a984c16110d949a640886d524d134560188d14a60f192431145d1875e1742982c30116610f1e02683c6864715ac1914f5d9eba0bca366c20d16621b3477147e5841a45fc105859f001610320cfc7e50fba0bca012c021004a067c7b9510d828244321fbc55f07ed4c0e885911f0e6944362b1910ca1f7447c87d81f2a6031ce416d8732a1d715b437990eaa5ff0ca416582aa9267094402c893301ae1e2c3dc52fd823e112c06349eb809227aa97dc5c72051453e13891649dcf17748a748558bb6180442a8ee704a621428a7c601229e24ca97cc5df08d2036432387eb0f194b3602a80310b720fa48aa810325991dbe0ed809d00aa1dba1dac4c70b72049c0a3862907694bde2908edca2a308648a852f5822209bc14552f3807a046c82951518bba0fac2dc915110a13c3601c8f0ca2a7085c2ee805922a54bc620082b88537049c14d4f3181423cc22ffc5dd0bfd4bbe0c18316a5db010c83352eb8b661b542fe492d8862042449652dd85ca42e20a4c4c70072049c34482bf0291186e076861a81e709bc07950a9a5ba42a287dc04f21f54086816855120414ba607191bca003190480052e78c821bb43a352e58be617b2858c6ed216144f636390c48a531d9c28c848f0a4e44f44068813107e22742c385290e89149e28c86c30a5e149c44a52e38d864312970c6f5053d42f62b483612179431689b86410e8720fc4068bdd0e8611b2818c5732062431441752df86f2483296ec81f101a40fa936c1990aa540361c5900ca23b159c05a926c9d4315b42a9411782d2303c08b8f5e9d1314242024d6186f21904376874a85d3174c1744d158b6a4472687c1990dfe0e3c1a34d0d9c0637641288d029a17342c6b0821910ed342e0f3821b10ed17fe100914f0bfd2f2e5e58d0e979f345468683eb179d31266248ea107d63a225e5cbcb07d6342a602ce1107d630126cec3eb1b394b6e2b583b708b14b667348e0b04a6377a96bc39701e21d7c2a68551090a142c0df52d5924a1d9449552d38d4240aa968c1e503c60d2a813d027101d4b3e0b481b6a59b1fe43c18076a5970fac6154b058afa2c1248bc2171a79245648a891712451a8e9008a7b14de1a8c50f437393de26ac1b989ec8dd705b40b4839882cf059c37549178d32245a964c3310f1e444c3ab52c7822206da7e9c6991e3a3f4c92052c5832e06da1fbc497075e0fda84bc631212d4136325904ca47b060c01f811524790a5e9218307052d4b0e19682aea58305a46b252bb8bf6123c2f641ad851e06b43f1520d83220d5490652b79fba199c77152b58dce0d5c90652b38dce0d640c88324a5471544816417782ee16b294cc065041d4a5e7338d95252708e470552919e9e3b8a945c0bb19754a1e31985ac910f221c7bc523582ea06e27cdc3791f353e0624590ff1f0220fa835c3a520d546de91a84dd1dfa115428f9028a2ab10bc1f483b09e4f11a424e4d8389f60c1c6c14e2d85ae07d26c1c2990422018c2874d4593fa27e43b489fa9a7b3c9c0f749099212249269bc0c31a4b028c0db450589222992161c6990583))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc59d8349034e05241ab898682b72bcc0eb8b0718162d1c263815b0a0213cc0c584fd09e6056c2f98409152a2d1c1f584bd02f625720adc1d7160e01042a58549097a14dc8dc8b5302b62bcc8df919f1816173c16b82cd168e2d3439d8b3f16760d24263870d02920d54523415b808212f426182dd0306056a352c043231516fe2db82170bba18020f7c30d2491075e35281d710b221c455b87ad152a00bc35e85bf23ce07bc3d7883d0cfe2d2c43191de8f5b21640eb86a50d7a16fc34985490a6e21c455b803d25e619ec3388adb0e762d443d691e7235234f45974871848a09045a68729167d21660eb86a50d7a1a4c2a4853710e2216433d873a90e319fc35248599696085c10d8b2f152a1eb60eb86a50e522d342a5850111f64bd408d91a083af1a9433f8b4b03ae21c447f8b490eda2d34352867116a2182c43186bd0b7e152427f873f0ebe2a0c8aa8b3f10b21eb43d7884b107a190c24786009507152427f821704362cbc54a91fb06022e9247fc6830d4921c633d86a483af1a9433d81d690c7176c3388b5090b349ac1228af3156e20e616c91b283af2d3435e8a770e1a2cfc352867f169616fc0eb8549098212f427f876d0ce21a0c39f8b510ebe182c2ed901116761a24438883910c6216447dc245156d21c647f869911f521665a486450c8609342348adb0e13044414546a596aa1c24352870ba28241ec53a46a58e121c2c59f8b550d7a1a4c2a48547098212f427e85370e0e1ccc3338f890cfa19e45a88b4908fa2d2c2ed86d515061d045a1901116761a94438885925d60f8c1f39279168d2a0e5358a8309162a224f3c58513b51c2635e86930a9213fc29b87571f461af42a484ff0eb21d5c5aa86670cda2d345a582830e121b544f38217165d1cf61f590668e172d5435e86930e161cf42a48537069a1cdc8c18b548e7b45542a484ff0cce1d5a35ecb530e7a1af49648b3f097a13f427992d7169219e45a58241156e273c5a3840307ce0b8457981a313114b5e33e873ca5932d4c39e85cb256f130425e86ba8d7b0b6c35e473d96a6455459f8b4d048a2adc16d91b30a96140495b873d038600f482981b68e7b2a54579850109e6062c0bd873d12754ade2a5850109e64b1c08d926f83161ad2909c2b90185479e15982c723662bca8f0c31906d5477e300868307da2d228d9c04524211af639686bca353152c280802f152a046c82991a1836e070a8c4d155164608f45835155848608d45a644f589e613d21a1c3b1068612727f9c1031fe53e7e07f8f9e9fe710bc7f946478bbe457c3dd8646a28f10d45c446bd8b961af2751c43317190fde2fd83f69be737cc75182191895450697c87670ec629da7abc5131ead1d56284875508f93a068a08cc71d0210cc743492d87d224b223bc57b09fa11dc2a95141a2823a5c2188cdaa28310bc21a8ccea1e30e6490d839e9d733ae41cc4fa786763e9a7cfc0591f3d3fce7f983e90fe620647934f9f84be02647cf5099996e36441228e62839b254c49281cd132130de1f58c3687670fac1d94d838a1a360a834c76b256d419e01891e6a09b00c48a042498ade09227d6cb851f5905262de8148a06b1bf498345278ece149a80fc6cf25913fce2dc91548d4b0af4352470f8ed23fca2acc5590e1d0a0e141930485370afc14d501185f64bfa78bc41d20993bbe3b58f16854b151c1524ed5808246e2754c0af24dd1886057862096732ce40094b6596ca004a5c2cb85002509e613c8eeb0b36451a370c51b0dc1370624491de84932e1412444e78aea139a576c76b2425213e29090688b1b15bc76a43a38eca1632109c6d1109d018e1d1821300c63bba47ec169225a3f3247cc03d20a50a9e38082a691ef01748a7486f9d3e36ec10d8c4685eb012c16e81f285ab01244e7845521e2419a142c28505e904ce16a832f026621ba478c0210ae249bc46448d985760afc6e043c38ad60f0a46ac2d7118123460719216919315fc2a98501037100860f1800d004202a420648c183ea07cc2c9800d04611d0e90b822b032e06ea044c5230112062a36fc9bf0da726e434c89bc8d6b46a48d046078ed642622d2c65f25ad1556379876b0eb5004e00991b311c912fe03d81c28027004c47241618d8a058441540139172181c466857f1e0e004c57681690a421ea436943a78ada3dca009c8ed097e004c2d485971ee61ad4783876d267622cc46e88f10d320e9c46081cf262222aa25fcf0711e90e9e46c85a50b3e093432086611d51004e46c88ed26763c1c1d388f50b52165c35a876d002613ec2d2859f11ba23c434c91e10cc223043208ea8874f004c27d8f0703324cec476851911b20eac25f918911aa22cc46e88f524621b0c4208ecb1f1e23147ca88c909c223041c581b88027004c783933b11da23642b885190afe235445988dd246221047658f8f118a3e543698169039e22aa009c5551e0e4cec47688d9075616a425f859723121db435a801311ea22cc46e88f111a21a64372848f226e3a645728841089a1f4481a8cde802712c436f8f070afe23641d380130752006c20287a90da605a447a87431fc602323a1c64111811b7e47683ab097e4624783855526760e9c00985a50752167c00d87430dbe198425884051fc64ccc04646df8b52165c35a876d0a320e9c1d48ea911fa1b0c47b889b113e) (ReplayFast.packedGroup 6 0x1a7a0c2c6911f6d05f60c2921102f92be60a085631dee3e3a206c0ed08192b360c886c30ece1e72563c0e5245123e601e88f91a6d2ade0c886c30f392aa60c8879c954308ac90b80ad036d1e76376822106f21e7484044dd8ada137254ed0f91db92a6e31a80c69513007400780c29503003488849e58ba641ba3dfc5910f7d257e34984d492bb40844adc28503791d163728c410e8924f62c8859b21d10a8e151869091ff15ac82b48fb8a463fa2478c54f0a7a030425480e508b6010c091474d8d3215620e5c4171f75071e0e5874d03a6071c4dd422d845e1884116819d0aa51f56096922f06c605721b9c3730faa0dc41be89b08fab3fd44d747d38fa61f546b6823f18dd1f56122823919211f4e65f8d97046e383a3a9ceab04051d4634690108e9b455c0e545b98b7200d41d840f5815203d238bc66d0ce6102a387c75f0ce21d6237ec17b00ed1af695589b2878b143c29b8119022204542a383c5080a116c37e86bd158e2a2c5658ac5085e1c3a35ed32b0a1e0f1408a8119080a1bf408885470a6e116c14487170ec21d342c286bd15021d445c683e915491d463b0823f02b62d3c19e91f50d091d3629b8119022a152c2a384bd172a091c11f824516d6056c58d82e305ca2d3c054818b0e6611f48a488f10d691c5e35e87170cfe1d345c48a9d17260fac524474d8e9a2a6c5c583ed14911c5e35e8b9115522e64387c3e914911bf608881190a8e14dc22d81150cf6450c33c815b0dfa173c0fb804b03161c5c3a8870f17222aa4580843107d205ec4ad475197121dc457c8b9302f606841f5893c8e1f1d4454d8b8b15ee16141f6870e8ea310c43a6ca4907d20f9c5504717958e2a2c5628ad1155e0fa42c2870f82f6257a37ec5470a6e116c37e8ac715162b145588ad115920fa42c2821b13c91bf637e8237151e2c6c58b83e90862161454046fd846e2caa1e2c2890a1e14dc08c8111022a152c2a384c1097a47f499583c508be199c33c85cd0c5e3f2c20583cb0016003400880f70b5a06e456685f0878b302c0888119078a1eb4387815b0dfa08fc11b8b22878b151c26084bd0cda19e42e3870f078a3bc431180111f791c3e25e81190222151c29b845f051204545a780a9261a0cf423e85931de242d4005818b01ee1ea418a46fd959608e455846fb8ade117a371c11121c11a9e70c8ccb046e369a1e6c05710a20fb401683cc8cbb1bec37e865d21d10bde72482f71c65133637d86fd187243a218fd0530016438217bc31f1c150b261b881fb1eb90aae9038f1c838323ec5fb406380c607042a882ab05da0c4a09dc14102762542155c6b5205a251c0e78a2e833f05b4830830a80c70aac29d86f30df62adc0a8814d0dfe491409b852122f21a9c1b481c1033e25741ac81910dc6018c0e1916d0d3613344dd82f700f628bc3b0926513f20ddc84882c90fa61f8490744cd8d360d640e2870f111e1f544d4842d83d20b22031c3590dfa1bfc2a8854d0a9214ec2be8169205a3fc40db874d0ea61d441cb8ec500c648b4030842d03a2133449388e91fc913363b4909d25b227b2216ca2f13f20a3c71788ff1b9d0aae35386f30dfe0da40e0819f12ba0d640c886fb0aa21534371853b0d461ae45bc8b75085a40b47f882ab0e9a38c47358a89051e1da4517442d838645b421689b913760504266442d8ad2071453681411f1e207c41487b1106a1e7c44781a90e2e02c4312842d1e92296a462c1c513791a9e3798a1f0d4e1a8c35c86f30dfe0da40e0819f12ba0d642a89159143a3fc43b48b068d4f230c46281c10df61bcc2a8853b156e05340a891590d4e2bce0b4816b1fc92a2650f828f1461257637f81c1147e1bfc0e28af3136107060e08551033e1bfc4c2898113261d844c8909d130640b4119c4bf12c507064c0819f13261a6c37f898506a6070449d86f306d21bec29d8233248a2adc4ae42338de6067c37f8369038224ec4c0898506a608cc4c089930d3614844aec9910d724322119c1c11276260437f89850de6067c4ae828f130605b4367899306a60da42a4857d24ca25ec14b899106161da41b7823292bb26044c9898506a60da48d68e32838307044c8413d827a263a0e0c179033e1bfc2a88993130a260484e8983205a1ad20cfc6f3132a07045a181690aa2257459786f30dfe290c1a8836916862cec37d86fd0dc64c3c1558a33051e38bc544836f072e3ad40cf89fc95132d0c54481c096871bcc53b86f3167f07144df49c58b8e171476e41c1967e073c5a18b3f0de607044e24b438aa240b41894b3f8de6255a59dcb3b0ea61bcc2a88957167e3fc44df4b3f8de6071453b4b3b839e1bcc53b4b2f8de62882031c36700c52c1e3a68e6a95e715448168310833f23fc0cf48fb91f6376256dcf5f03152ade2908f28952b05a41894a898aa23fc2541c259064d291e12882591bb925763a681b891ff097c1298cfd245a37d2119c6fd0dfe392418087531bbe39a496c825f046602a468448fb8436357a438c38b20751af635e9147172909f613e921690c7152427f87570e15216617683148f5f2bec5cf84c71719075e89281d68f5b12f427e84f3231649e4021840a8d7b10c475141d785ae2a5a0adc1d7160e3ba45a9815b03ae0bd4583415b83ae2c1c2a58549097a2bcc6058b47098e056c5a585c9239a3cdc7168ab7059a)) (q (ReplayFast.packedGroup 6 0xdbc7c351499e1211628a3c56302824b4a0d6c6ed0359051e01c81469fe711f48c84ed7817e3b5a78bc7032511360e0188ff2876716d41d947018a02360a13fc21923fd09f613e827e8b2f0ea42cb434b8dfe0d2a2dcc4350b710a8e38082a28503017c14043c38a420f0a77cc4ab1e2d0a962a082a4844f1ac41134855843221520b3c50702cd06b61ba81ac828f16f40a3451da3663be20b0c51d02c11f960f087e49267027449951418b6e454a759c2591d65342e0348d0a9a8335040d08cb2a2230b6c7bd510f8da21b2a80acf0f08151b2e28486cb202943ae234825f0c8d43a600884cca1c30e5c32d50cd829a066a23dd02108f606f2864c2730f4d14b60b683910a59424631a84b1200e4b6a844cf910b513b5e25a8ed6a0cf14840a98f7b0b520b447c845ab8af61b442d5500788360ffc1db84b1029a020a56dc411200d16a60b48c0f15b5165e2cb85a920cd41a6834867d16713bde3b590ea8cbb0ea41d58ef68cb7197432d5081a09246f283eceb1102e16b281ed03d24b1401e2449006878705441e1507b83320e2c9688870a0df19cc72d41779d6205da824c14d02a203b21dfc3bf09b5107e20f800690271904409913e958f18ec5634f5d82d2303c2bf81990df241840b585531eba108223fc47f00250726289848903913b2607181691d9115d62ba90488f271e4c00350678c9a0eac84480128003432c00050639ca6362c10b8dd6a0c3039496050578a1e0d9c94c503b81e22372806c3912469035e3c580d69f870f44244880d1f853eb6357863709a91b363668dde8c0f181c7d685549feb1f841904fe58d9e0e54951870e8c0f1bfc3034fd7845e00340fb45a580b603d2206c3970b4a4344009840c8b4b0e5c2d280f10a1a06f27eac38f1d813eee3ae875b0a1a496a1a5c38f03320d2a59ecb3d258d1106220844d0aa53eb632a80129e93152c0db4ec98a7a06da762c12108b937960728de4912f039444b4eb98a7a3fc2077d06301de009a751c655095e03948794e0d8ed64ce2303c3630c0d257e31a895e967b0654884490181be019a46ec16920191fa67628a6c8c471074311474f8a46022c93a4003892e000a378c3611975138636384e08d9315342a783448a67103c37d44cd899a1b22233c4671d8a3e7446e83550a661bc41ca86cf1d911bc653886e70322443c539890113ee3ae495a8f5911321d1c89f81d10c76298c69b89228a6706448818f3314e624044fb879d0d8629ba296d0d101da06f21e9c52d0de23cbc0b283d31055119e46e8f9d1d8a29640c88a2d1c1a3d24751831906d605a42ae857314e21b9c48089f706e24ad41108fbb0fce1fa4539884714de14640e8858712462a847058dfd167a1d3c2998d371c0e119c5314e0d945a06441aa8e0d1f5a240614489009f5b236c18c89f71f7629cc3b58fad24313eee363879c9c1b1d841aa88db145a05a418c81d10b0a248c25a828913ee2a841b882211c1a38041cd8fad98720d927d1c53b0a9a116a7cec1c513713d762d380269eaf1bdc54f4f4d86aa488a7a4c35914e13ae61bc8a7298730e2435586af0de615f45c286350ade3eb43648c3909fe3d3c75c841907e6154c0cb822a9e6729cc3b38a6e9e5303947a54efb86e2483246ec98f11ba28f2764cff10aa21c3a46eca591d92071477d88dc9e1318bc9434efba62226e246ec8dd0f5226e246ec3111d1e28b44fb89b914de06643628f091d463bec0b488dd11b615740e881b71246037c06d80e5004e298c0a790c51f6a2932784c6c50a3206642b783630c6a4c7c90c8249206e1d845398a630d260dfc32087492442226a77dc58b14e53bde242801288e319042384edd817e3e72764c98f1d8b073c4a84eb5a456343a751ca710ed229ba750c657072e1d6a47dc08b11f538c67188ea11b1a091c63a4ea1848609146594e3199a236bc1208e5c9a630c241839060855315fc15682a920fa1a3c936407d8ca201f209ecfd717c904ee09d813d1275316e5098a2106b2260254acc5b1a8608fc69847b79846365410d8e60839732ec733823f1c15001e18b8a9501ca2d442578169258234dc0db854f160e38c43db84af0a9e2c1c71890d50cb23aec7ea80070236199c64c400783ca153c583853d0caa12bc0918bfd0cce19c41018deb03961c2c0038f33118538c6042912d024644245fe4e2f944628743b38a1e9beb2cc414c88609b9f435420b8b789a7b195469b4a9581ca34f40ba8a949a7b35941b24d3781ca12bc24088610a9e3d323dbc0e5004e1edc8d590d499fb27744ed876713c1329e5228a3f0ece2902620cb4922112e6629e8348972b1b142f64b939e124a42594c5210306221a593c521097a43bc8fc4b0d814a080a585caef16160afc5934af1961a2bc415f8b28804b004c5a8857b01ca00925c8ccd9057e329a5c5d0af21721cd25c4c02f16e92de6005801501912dd602b85dd21992dae27b84f90be12d5637c834896a30eac5a8447d87520eac23e801285430a8477d4b5387520eac00984af16a52d1e0528b4696a711f45a786590c4211fa39bc55f1ead1bd62b686f50d521cda5a8c3a9160e004a326c659002619325a6c01f23ad2d2e2a6913b0ded2d2600e800f01912d1e01e80c8968712f47504b3b8e822822597c59d0da248120c2c72d0e460612583c4af08fd1a7e0a08f8f1d92) (ReplayFast.packedGroup 6 0x3f421180971c1608dc65d844f08aa396c728803b07ce0ec43f787f71096216c75986011a1212943db40978c8e39846ca81d91cd203f42118b7d16fe450c42e82651a120c645a08bf90c4232ec00a8097015a00cc2248ba7174a17bc17684850cfa396c07f92a308d202f472887870f123bcc4ba87cf103a0cfc0f4849d1c6607741f1877d1a8d112673080fd0846308c3db80fb0ef60fb492584491cb51a262e0803b042a015c1f491e522b9191e33c81d99cd203f42118e670c16191c0ec8e0b03b608fc11c8cbb1b2a473491c919f237e39847358c0b0b5e176c4b98e5083b3399c30584230d1247048cf91bf08c6302c73085af0ba6377c72885db1cd607644b9c3a50b1f0bd4166858f1a8d1a267338d95048a49ec65d46479cd2399c30580fd0846308c32389731c16076c11f8cbb008e473473085b10bb6302c728924b006241ac91c81f31cd60b343448e3292e7308c73380fd0846118c6ef89731cc216c410c8c0b07f925ce07e91cd18161a0422e4647984639a4733860b01fa108c6ca85bb048a32ec4be8ddf042a191c73083fd0896323472d90eb1a11191e73482151cce08e470582451976182c07e8ed31a12097c4b98e510896191c72d49739cce360c4b94ed3822209a41454c8d80923cc24bece671b2a091465d85bb184639a407e842312fa39843db83fd08961a121fecc2307fa39424bece670472382c1228cbb014a0994117859b239e188473480fd16fa2dfc7908d09041e41dc3408e5b1b0611a472884531f4e25f41308e48894b09bc02d86e3094a43da2c7ce331dea1a242c74999822a016c13480f5094a023c340901892f3179c1328ba692e71a0472d48b5a5e634223bec18319191dee015809924161df405e46279ece116a1fed24b1a2a14948b140fd81fa0ff489280fd07fa1a5465d8d950c4e396c3bd82371c16450c68486671cd23b4c234898c8ef703f41fe869519764bb49438e5113320f9c94046958236031a1fec0fd18461a548ea8cbb0c4e396c1fe92b525b51a5607e92811846189c72d8695197603f41f690ca8d2b189c72d8c231b2a00bc07e80c701f2044468480550d2a0f8c45a8e610f6e101c03c80490ef60324333884b014a39a47598e0a916b19e407e469581fa189c72d8c23251219e43db89728c4f19f407e45fd823e031a1fecedb1ca210c41f4899881fb399c88c8cbb01fa396c219898a81fb446465d8e6712f204843408e610b624a646ca804107fa394401a8435116a241c07e83e30b721fdc11f885b237e382c2e984631cd61cd46ef89a10bba189c2fe869520d503f6047805b01f94a6688c9279997609147334979a23232ec7338c2324f225e407c81191a1202643408e6125324b6a4bcd279223232ec6118e6712f2342407d8907086a4b6e6058e5092f349e461186731cd21a0473089710432377c140846304de017c1058e491c160bf412b82f7068225e293cd119197649e473351199cce031c08f81110236396c6848c232232473473083ed18163944203842f133144666118d950472382c0529119019239a402492d79b063942323c4690c8d4b4e1fd8404a5a320f48b152cb84be4502964c67d1cb5432e6ca8c23046e199c7058e69228619e46848e610f6e16dc2ed920b2196180295cc09901fe4a8a95ac3ad0cf2101a615c109086230aa955c3e707614a8e1f384310b6a30aa94cc5b1086a4b2a936c09b013249b47055291859a0d02814c5cd20514a261f683e91cc24bec7285287886610c473392ed1ca14a0633c8e6081fb03f46845279848a365293aca2f13f207ec4ed526da2863422935ca5b14da0ebc527526992f608844c2525b872e195c7dd52598b6a2152924c985132e0dd44c1496b930a25ec1b889829297492c730493f80f624fa4a1c903129601c44a14967844227e24b2c96712ca0ebc4b55121a2423652920c237197548d64bd898506f2265a917c9930d32263a903c699240d489e36186e5244d48a6010843ea33b290403d89b0911f1d243a386c30dda29023cfd19d136914c62b1924110521ec43cf888f035214c4931522392a21a644aa5221947a290434c8a42835b4b1c35a406f80de06b2907c0bb196947f63d486b4a1f3148477290f925ed06b60d689bb23fa01ec53a51fd835a070a8d2c4a9082e469443f41ad94f206b450e8a6d263629d20d6c95314f2287447288e114ea1b0c7818a3f032206b45548a2f0a5a27e2884d1fd137504be0979108a41b02cc05d891ea40b364465b82371c0d47fe3148cdaa3fb12fc53a51fb88be048c20d8f5e897f06ac25f4f9b8bf60aaa037c179062d01b6036890b00e62472036c06f00da274a436c89b0fba21b2409c37910251b2e25586cb1e0903be077814d1ef130be2fd8f9a8f9b1b9c3e6452d872205a461792090a59479e1bf87458ad21d128efc04908b1465e0ba83950d9e465a8ebc06324cd37d68bf8df4a367195443051ad81164ae2820c56f0c6a424c25288b120821cea824c84d20712d4600980e516a121c60cc88708f7741241ff420184021eec32251aba0d237aa88bd06926010ed601c83b4a0bf44b482f401f803e445a839c0c70ad641ca8d4c53d232304540db47fd8a2a17ec1d784890ff9460e1658f90a2f315ac7bd5157a50249a481f51558ac6159c52c4607871e181a21dc4c7087540ae09b902aa2a7))) (q (q (ReplayFast.packedGroup 6 0x2ecc6289151020645043408cb085731cd413fc2df260509461cb81c280a7014c0ec82511bbe39a413f8111023e0a246848e5b0c42097c234848113e909fe0ec8e691cce02940638c010186108c6ca8049007a16ec7288c23042a0ff473086811cb61a24126828a84a3014c0ec82510222047c08d82890d0a41fc31091cd09020ae431091cf014a177c385827f153208143bb80491f4e114c06442b98c4212040528ecf0d0a2a7c064804904ff47d413f8ca105dd09fe67e8b8723b2381c2c28a790c822992128c053014a031c0ec82510516099c505870a84a32a7c5ec861e80a7194c8e680472472302c0f98f311712399c6ef8e0b1cc239ac7288d0904a2014c08f811b05121a1472d8c23138e10bc13f4053981639448e68e611cce031c600842300a61cf43428c2309620ae25c4c653008e48e439a8f31181647345c4811f02360a242038d450bbe343488c8c2a9713194c4e5c04724723cc43dac73505161c2c92d81c28ca74a5c3da86730cda194c088811b051207048358b890b0a272a329c65305153b4e18891030385194e3da86730ca6195c32c8277018e007c0098ed320d63d5c08287869eaf3d5c54f856f0b2a37442a691488f6b1ed494b509592e2276c0e8890a8f6b1ed484a8111023e22d4835858513f1425614587b5a52e0a241269095018e1a14258844b0fee1ed401e9212a12b0a24063868108fa41ac9059219053642548ae8605228a414c13990e8a12b43247e585092129482e340906b0512031c3858cfd153e15bc2a6845900923cc406187a71da64bc48ec907508d2040c490442b823600f42154e079c0e306a8f2cdd71c02094c72b51d99bba364410a8c20a2bf0fac01d515d853614168ae849b0a0945765258493149d45160828ed29c0f362c10a8dd6978b364411c8e0690ab306c5d980ff17891f2e3e58dd68f6b357c3da914510aa0fac60f5145a2a241be8378be48fef1fdc72751419cba380c11f8cb29833450472683ed183145061f383e91839446675d87710432375a75dc58507ce293a598c5eb0c3a09ac3398b31041e0a0c17e80151d761b5c36491450cc143de87b8f8521d6085c2198d8ea1ef39742198cb28b4b0a6c2d2897392e643ac07f90ed9a06085c67450eb98da085c6594d5f9dce39725c4c7b51da634346af82510b6e2ffc08183ed1711432e0d88585137541de08d8092a0eb2f9460f906f84722ffa6afcd6b1abe0944674506b8f9e39527b3c26104aa381a722ce0304ae391277ace5f1c0609646814e899bfa361c11c8e46991f32dc647825918a1370e106820b0b22002c0fb4d89996e32041298c8e9413296c52e876914bd24d649a8e55141232d26bdce4f195e08fc6ff4ca189f23a22503cdc31bb608fc64041c1994207024becd0518a209146744865995e09146c447759b0e391c347c24519591916105820d002a4762306c97d140e0914731825f1a090bbe3ab91a30f1d0816760878f0eb503f664c824d04d2099c13282891c6228142ee85df042e363c6c88ce918da361c30580590e8219144328775040a0bb41778d7b0d1e183405b80fc8d1f282c3ad801d0d1d28165028dda927b163c136893d04211ed63da8dda9dcf363411c8e029943328410b821917c921567318e5d1b1e381460f8ddb0b6e2152769cd051bb333a411c8cf89a0f2ffc6108259178932866c68c1d042a3762615ce4d183208646ea475d8eee15f491b875d09f2490a523d0f709562502079d17f261e03ca505d02f0c3e1d6a504c4311c9d281e6c8825f19d1281664082451abd25f665b825f18a125d672a8d8b048a32c24b9cc8101fe33ca49ad075086610bc65748b5916a37746e1825919e522d645a8a4704a6341a45ace0704be33e23fbcd89047237fa3e7ce010472362a3e5ce5704be34023dacd5f0472370a3d9c3eb22811e2691789948f0f4b544944785802a08ba347c33f0d1e0ac22efc9db13be1da44ee42018bbe08023bdc56f21d91dde27f85490ead191e01580788b1f0e4c91b42e985d2163a306ca5f14c21d9452d45c1932626443b489948b1f0b7c6508777062d14964c889950eca265a252ca0b14122814503444996ee2d9c2638af4853724a44938769124903f631489348077170401d83b10a4a16fa05ed2fb1c9d025e04b8667053603f404b8e67017a398402986731816117214dcd9501fa025c73380bd1cc2014c0eec2451975014e2d8842303b2382c0ed860d03ba36540238053247207cc6058e6b1ca20e9413f8c2311ee377c2ee858e84ff302c72882191a2a377c3f7828305ea0b343e58d471c660bdc14d405383ba36540ec8e0b0b62014c61188f71bbe302c72886731cb60f9c77388b480a707746ca80470846014c6ef84491cb609fc42b87f11a2a4b6a224c1d91c16108c2258e510e7a09447988d0880a701a413885eb050a083c6058d0900a639449258d1500621fe43c18079020641ba0eed29303b309ac60840bd8cda025e3238e6103b2025c8928c2323aa302c65d8e51249649b42da8c2b2591025e0ec80fd1b2a191c73080971bbe077468491431c1608dc65d844f08aa02f472d8e510fee0f9c42d85be83bb36543238e61012e377c10b81d91cd203f4211915f0f661e143f880bd197649b401987b4817b16dc211844f08aa396c728803b2555025e73486471cc2176c6ca85b703b2) (ReplayFast.packedGroup 6 0x48425b8119183e34141f5825913e1035e145809d817a3814731860f00a6006c64c849f1cba32d404d824d051209b413781c3013a449c68281ab183e21ac02a80fb01ae21a224fccb51e421a046828e5501fe1a046058b73126a1174144920d120d02f6029801b193202f413888f718162dcc8a087751af60fac215c673126a11742038a48817b02f4029801b19320a246058b7322824a746bd8685024212dc08c877507d616ec58c8a49086a323a140ce5f05023912174d1b9009e0ba2079c2df0e6902f600d805319320a2c0e1826d04de15fc92d80bd0e0206f205ec59103ea0b7c39a870a813b078402e804122de46fc2c88593174e1e1c49e870a8037006c70280f301f2046c088811f183e341472a8585013a014c08f8e550b0a046c60f81111a0a015407c82710bd6083c72a8b79084619b472e83ed094620643f9877f1a2a393c6058d8f005e086c03c409d80aa027472a8e6304b211a406c878d103a1fac250849f1d660f8c1f48423017a3972173c56f211503ce5038053229e006c07980531396397406384230d0a398c97e84b10fee0a2c702860f049a09b42158e891412307a079c0c700a607842f38f210d0234143bd87cb1caa307c081829a8037014c07982710bd63bac079867300a609c447b85eb140a078400d80f9041a083c0058b791b9e108c3e587b5239607cc2c9866105ce0c3435a47b59dce41bc3e783ed0b0a128c40c877f0e160b9c19886b502f23c3410d8d6b12ce28fa00dc0f30ce6014c13885eb03c20834107801b155a3d5c38582e7038503ce5028685023e014c3da826f0142291c8bf80f318022b0c5c390951672397c10d8d9096730c04722821b1ad6095c6c34ac380a609bc8bf8bff18422e1c12b8301182d2a6610d8cfc8f6b2814342811f00a6031c97e828b084612c4126826d08561ed47738bc50fee3a2483a860b14133454947886a8f6b48e43da4a0780162b0a502d1cd00a619b43bd8a0520e91dee790866d0cba179c0f0811b08562e9c063860504da196c3bd870a940b47340298f211bb21a043e78103178a11a43408f21140a161453282891b9e45da502c0c7115a24823d0c50d0f4126660e789028f97459c7ab47878e6a1f245c543f38eae0fcc7a747799c0244ac6584777853602cc2e04775976608fc5ff46479e2a0732306c60d196203ec680460d8212040c62845c797ca09145d945a5808242e2266c5df1dc633f2219d1f31ebd10060e88928812f14f498c405b80ae191a029c40100b6025c0298cbb1cce09146ca8433181602ec94e89d48867016c02984011976025c059890a8803014c02d8cbb1cce377c2198401184610cc04b81a11a8e0b749774401812e086473085c9249a1002219cddf012e365410a821718463984340866d1cb639a47cf8d09247a10060d08d4687ef43ac640427f83ea07cc2c990a282bf04345d940fd8a761de204ac53b2045016e029809500b609fc07e8c0b07ee0a2494e901f0bbe057c6ed8c811baa10d450443f78516099c134826b1f76070a07ec05b0bbe09fc02d809500a603f4144901f140a057e6a281fb24ea28cc3b48a3081fb016c02980fd02be1a0425881c10126060c14d85c103a235049398a7482bf09fc02d809500a6057c336826b0caa07042d2906282bf016c04a827f01fa0a6c029845d1672078c34285c7099a099c6a2815f133210043e58f4b22b9057e0e187871c0e4c3c93a81fb140e126c0af8a2681fb09fc02d805307ee19cc34080fd03864c3c14d85c1141207443bb43f78536170450480b5086624d46408fd121d509fe02d870a81eb14f4821405b8e6a09fc029805b07ee48644b889db13aa07444858289138e281405d80f52432275437987390ada14e449a8cb124a2122c43389d687ef33f402dc09503c6014c02d828916a618844228a050c1a0fdc80f8ef70eea27cc0fd8a288eeb24d42198dd120f10fde1448621108a0fdc8d7460d8d0204840e043f7940a194c05d90eb0d02328207ac6730232183202dc735012a014c54c877524321bcc77185550e72486c133853900b603d43408ed305c2343207ac7551712295c51489f3123e296c0fd84931bad016e37987390ada2a642aa82671dc6143439a92190d2637ac4c5890517121a040e0806903863f540db805b245a03d477c898f13260fdc4c44b8997ae1a1254cc66d0ce6418c5c490f7153134366a08d0d1a52085c68e477580a61dd404a4d0d9a36068410b8c8099432e243298bd7926a3f44219ce071f0a2f5c10a8d8f086631b25ebcc1f08662eca5c4ca9f0a9a1bea3bac28b04ce09ac3ba909907fb1d041fe8996941705a40df43fd9256074453c409580a6025464c8c0b14160ff258cc97b13fa27cc314920e87fb4a741448d45163219cc1fe4b19916a04648f289351533161452d4a0b80a616ea503c1fb163249d23bbc0b50eed1e1e6408bf70212375a3bbd2751901194e5308a5b0ece297225cd1af097232045fb8dd70212165e493892b0ece249225ccd4104322ecc0d08bd687fb24d450440958516014c64c81df0386165c50383fd04e609dc07880950082434407640959932077c0e18597181616ec3858ea1012a438429d854d09f214242e48461081212e434245bb857232621fecc9907fa46fc2e987b487fb0a2c0e1925b049a32646058d7b057214943c380b3196a)) (q (ReplayFast.packedGroup 6 0x12344c544a19782085c5df449792fe269c32089a488ff3ddc9608314889f47744fd43a9936e270432089aa850b293452a8a5114a60a062b086990a2a3db20eec515244d02360468239046e335a04ece23193609146ba408d9b6e08fc63c4053921a3dfc487400580a602341378005022a0a2a002c053011a09bc00281dd0cce02748bf41dd85020234002914300a609bc79081e10cce19f4834862d0c6211f48bf8709075248140ee8b39170d0a06029808d04de017c00285cf03ee370c1429013001a166c2f7828b02320a0431c8fcb01ee4c3c38542819e42302c137828b0232101c8ea8285228607848348b870b8e0a045d98cb107da16145274337983211fa04ec70b06021d72046c08d013a0a2a046c05303c209c432e808d00ba24f4385805304e20784046865d00ba24f4002912504ca09b404e83370cfa18d432980c7016e32c42269205091a126424b8741149e3dfc543408d80a609c432e826d013a0784002808d089e1c2c49e91010c662ab2227c08d000a027454d408d80a602740f080050cfa023419bc5970536195c32e849e813b014c0f08005066e475408f811b013a0a245a086790cce12843528ef51a0e086c2668cfd1fba177a19bc05303c2001419b865d0cf20a243098701093e12842ef844f01f60812380c7010e15113e2278c8f0d4a08dc10d8cf91a0e3d9c5d2830108991c0619b8289000a014c380885d0c8a2fe437c830105fa02b41a247058946296a309c0050cfa197402981e11b86302c382849f24363e8c3094705800a014c23187018942171c64746138b9e370c31c861324351a966c88ce904b235aa323c6170b9e3f5a307ccf9046e33a21d4c3a91765128e25184950916292a14ad26b052a17fe52a876714a10ece01883b282bf123424c8a6480a70cdc0294107820e042c0af45fd821e25022e1c1cf1325074e0e98646820f32c40838c1a88ff394c60d83eb1c950ea65ff823717c907e602081f8866f199c00242958ca60ebc799926a85071d94477409d87520eac23f40538506001404e82050b9e014a102d1430cba185c0f18f4f2202468c14a405380a6001404e81e30c2e0a0c8a1865d0cf219f4834828917f248cc1778205203e005419b85df09f214247a781c10b96170c188877d05d5014e002809d0506078c145867920d2014c2ef43f78c2e17fc9194283813a001414185cf0c2e0fdc1448fd687ef001433e809d22860a0c89291d5011a165a141c005050618d43854283800a17f41fb809c80a70274002914300a60a0a1fbccfd03822d1c2e383f68c1b4c440e145ff8df208b22fec6790009074e0e981cc897305a40e1409d800a027425c91250b9e077c33c867d051247540fb8c0b080e12840258d8923ca171c83485df0b8230ac75d8d408b8f1c2c8d786350176194a25cc005013a47542e38005224a19f433c85cf03ee012c23e81df051609cc88084b919f9171e002809d23aa19f4892808d03be0a6c83485968b772384474876911dd128e527848914c912865c38d45117e41a224fcfdd1dc5113e6c68cb3046e380a226cd871bfa08dc65642f7889e17f20eec8bb19fa3d3c266409d813a077400286790cfa0bda215c49913a90bde1458111022a38dc0e089e683bb027413981dd0bbe3e2c67e42018d4a1c620eec289000a19f433c81c120c64bcc1fb80050eee0fdc31a920d0216241204ec8b503ba271c002867d0cf20274831820108d20a0e8768cf28403001433c867d20c627e44fa88ad1efe466a0eec0050cf219f4144820119e633a46808d03042e276c0ee890a84030a24002867d0cf2014c45a89db121607746eb8d8b1c02394c02c85b70bfe1d9c72b860f0401077624c849313aa22b44eb4053800a19f433c9063013a11a4029409d9bba397c10b8d9080a7001433c867d20c60a2402989732509014e00286790cfa418c0e08289007a041445189211fe61e9c00e80c4800b014c04e84630009006e0bc86b4800b014c04e8b310036014c04e8d95000a399c13281dd0d0a0914145811f197507767348f2122ee1a0468480651cb6120c23489d6800b006c0298d95013a09947348e67000a1edc112907f03b900161328b7f16fa179c7908979238e1c046848c2306121a0400292d71cb5035e0d889aa813b006c7058053013a17ac1388285041a342414182fd1c920bdc1a0825513dd027604e801b1c16035c00d8e67085608fc65d442ba39a1a1408f828a81af027400d805304de19741368e0b1cce2dfc5be81e105120ae411f8cbb239a011c8e58c01140e031c34281f30b22164c2ca80a3042224f42268801187a1c1205ec1d1124d027600d9296811b183442a401b80a6006c13282e700a6006c231808d1b1e099405e8645203e027472e868502422a6460f408d80a6006c23182651092191480f80fb05ce027405e8685023e12dc25a808d1c620f2406b886485cf17ac897908281f716442c98785041d035e1f58a49086a2a6463640bd80a6006c132828a811b118c046811f0242171a046c46304ca3b4455f85c700ba2e9c047808d0a4605b47f68b0f048a2af204ec01b00a609e432e82650c8a407c0f085e712f21a048bb828b02462de4173870a803702f4029801b1932127c72e8c0b013a23dc3398c1f1caa0fb4215409d8036014c64c8c0b1af602f4702849f1cba398c342809d01ae) (q (ReplayFast.packedGroup 6 0x45fc14040d18d4a020c3e7857306c60d344c98a4111ce23a44758a6f146229442ae8221032212ec1b886990de621ec3b58c3914ce297424783d1082202ec1d784390f32202c40288090dde1f8440687ff0f6240c4190846d08de0fbc26584ef025218fc06885b3027e0f4a34cca4114620dc41cd8a7d037a1b1c3c280e51eb21a6453346a581060d8c45f897b13f627dc4f8852910f61dac61c89f5238627ca294c9ed13de0e6c4ff81bd06ea0334072852913e915e60e8891b0b2e2adc49344e98aba15cc11086ed06f20644554878509d21b0c3f38f5914a2211c41b8899226e103c3a38ac714cd1006186826384c60c52140c1fb1b89098e35a817504c60a040e7899720420e544ad91968503020c881895884c7020c0e986b502ea1f7c1b1834d0e7e1bb414081cf246a25ec93491af13261b0c3ce818d036e0334072826313190a064a2893b159a2552041c281010629da1b5c04920a5020e041836b050229fa1b5c281231a0dac1408995051210021b5c281132a1004140836b14f61b0c4ca855d01061c2c4fe857905b2418452990c514d11a6644c8d608af30a048c342f9894e30ec33388b085030be4041828114f10be617c80830e160a0488442f985f20a044c842f985020dac041870b14ea0be40e685790eea29b22bcc34d0d32454c3a242f9850229d41b588e111ca0d342bc82f91f0e29b41b786990f1915e61b58fe30502020c385895306d627e43d48a2f06fe3fdc44d87dd2612276a1dfc7e51b890b0e31d86411a6e2992140c08305022b8c1618765038a1fca161c36b05020b0c7478765069a070c4de8fe1137a14644b188b9116e1a4c38886d3136a054c7bd8629091614e42438495136e26cc76690d5077e009a161c6b5050315e41b582810106265c99388f511e60b6483087a905f229545358a7d14e6123c90182c28af31f6c140c2810af21a943bac77526220a2a3bac1530a4205a4960811503151a960e9857923c21a9449d87650fbe3f8c4c1897b06fe1e1c44d87dd261225c2352c579050247843b2834d0fbe073c7f183a3128e25544a2869323cd15e614091e1010615e43f4824a8af347844a491e10af10e8e3728765039e3f8c4a2894706fe3fdc44c889f0fa2211c85e9131129a44d4247882d129d0a061a682810746074c309c6e50eca3e1c3d4836f0d4a1e1c0e8889913261dd44c743a38502478412542818dca1d948f0855b069a20cc14082d90f523e1c83087cf06de1e1c44c889f0fa2211c1d18587245e157c309865d94a2170e2478a66850319743b2834d0fbe3f8c42a82810b85215649d922312aa25148f38946906747841a68a3d05022902416c0e5112e142c6b2481d8ce234da409cff1100309cc0db47f792c61fce25f89928fd31fa476491108d4b1a9449347eb993e09146bc42638c82098c89f47e9861a44441cd8eb88fbf1ad43d492b085031d9414047db8106265c0e7895889cb139445b47cf8a2245d23e2c9850f4707144d8434b83ca078c1a588ca8d0f0744451455fa552119a1c9c3930abe004a2bcc1cf1309158628f9056899306847ff42d985b23ed217cc52102a60bbe8c185a884671b143b48232849726140e8891a8467158449141d383a6266448241fd872e06ec0de85510a1a49820d7c6c503fa0be2041c08314ee0dac4ca81af0b1646120d7d18f010706bc0418992835f1f3c12581af010608ca125c58b06d506ce8898aa10a1a0bba0d7c5c101070dac3e78083035e162c4de41afa2d6020e1b587cf0b160dac3e78e8f061a15a41a681af0ed214640e18b650af226bc34384b50e223f1c43c88811d961f444238083036626e2041c8b70a321da4264824b075a030476e80bf0106373c4d99137136d1c4634991790dbd1a1e45b8b65136a18a4243848b092a26dc4d985230116208c77c867f0c06181483846298c5202ec2b485871082201c3e8904b217915e60e281af9376070c0d784be8497145434c8711099106be0c7836b0f9e0c345178761205e27e412581af14da06ce0a9852105b63bfa0d7c37d0af2058c36284bb0a2a177c27587df0d0e20cc0d983cf01aa06bc532424b8f9e0dac1868a2f0ec240bc4fc837d031e058c36288e11d1e15f41a68a5b017618a43d184bd0a42490c93a85df09d61f6c3ef87c50d0e092c0d98259019a035453284af0caa495c7f98c890a7243ba3d1ca5b031e15a41a68a6d0976145434c87a30c123b2c88284c9026e0eb4935852301164a7a3d1c5790f4620b40d983cf019a03548d98a648f9f0dac78386b48cbf3bec7ad84ea877f147c1df45d18d8a451a2afc65f0b1d144e1d7851307a2455a21bc3af0abe10da05ac3af0a2602d42e8911d02023f0c40247cb8dce064441a47b5816e47fa3ccc4890aea2014763443787a210da32dc575100a44721c9c3930cb5158634c8561211a222c871478d8ec61d123c3cff91fee28c20e4ca7114a629a40e48a5e8f0b1bb4193477d9dba11723bdc9dd00f626a23bbd2070c2502763768812811b023404e437b86f60de44d547198e3245a451a4381937e0e045194719a3321c623bac7d10c251d765a790d88e3345c44d74709a32e05d41ca895c8ba3157c2e846a592521a94491470192b2255c4a886a58dca3fe43cc86128cbb1fa44c746138ac2498a250c4a11799171e5d78bbb04722ec2266c98d120a) (ReplayFast.packedGroup 6 0xeae29e8f3486c70e3c1b1437b86de0da21b6c36106d90dde7f181d286db0d5452143698332002416b8f77053a421a1b2c36100090d8e99b875d1a1d020e75b8082864f15a43e541b3a45606ca192c76b093d065e1d5819682fb2e140be42f1857e0ed2177c0090a3906be37692de82cb05940d742eb891210da173c5b122c50b6e29191ac84f709ec17342d980120fc216bc00918790b2e00492c28587002484b429380120baa148c00906d90a06004836484c700241b4422388aa40a210ec009233d033e00480ce83af3dcc7ae41978786401a0bec3c32121049610c8b74807f00fc0be40ed8e06205a068c1d7221502e610c83cc816b03c400980ec800b1d840024009801202e44c8409f882e12a486a887f032e06544788026810718d42b787a7094e424c1b58fe6801302e4041836300121bcc04f876b016a3a8436c81c307761434068812514b502d600480830ed6027c3798363016a0874068828a843b020c05c80090ed623841b18c3914b60a2c092c0830172293c04f8f4114da002453a856306c621ec53287fd13b502d628686eb0eb1027e00486b50e120c52004c0b914f2098c00489bb03860a2405c808314ea0d8c51f8a2f0dda27e432f89da8013020c05c82231e8229b42b184bb14f20d8c51f8263145e0dd4376857703220d341408291124a02cc04f8a5b018e00245278ec314ca12342ba84110cb610f43cb8837220a1f9c263832704720b5c16d8c7a801302e40418a7904c628bc11182810522027c52d8925016605a453a8f4114da0d8c51f88df11c62384472834d016a299432c80f1036e14f42a78551090a14241e783db00121d8416581852601027e04180b9124a02cc7a08a6d14ea14542b184bb0d8e0d8c51f83750dda15dc0c888e111ca0d342b78635013e148c258812510f22264795874b0ec218ec34285f30c06181436e86f712bd04960b48609106206a4207813708be23e40c5409f810602e498e8a65124a3d045368a750a2a12ec3638363147e0dd43768191069a293c4ed84911f1a17ec03887fb10060fd43f087bd064a0bc410e40098a2a158c25d86c706ea1bb42bb81910fc6226444d86091eb220c4426882f03520c9c1928611013e04940b2901b027e0a4c0048f750d3a17d441d429184c60a24140c0b901060d8c1404223810602e453c8263145e1b1c1b18a3f06ea1ad40e692bd0dda088c96f428194f228fc517837513f20e6c93a874304420efa131c08306c602e451f8a7914ea1b0c18686ed0d6a073497489f925be0de4111c2c30ee507561b78f8b12d5064e24a891c828f29ac3b38a66825327c41108a36817302e40a381c2817302e40418363025226140a381d3120a3d044c785110aae3ecc1868997235e49244c986ed0d8622542498499131a4c744c54129810602e42b983630e0e0d342ae81d102523ecc0a3824b1142229475e892b032212ec28886ed124e165c361830d12320dd43f188951132226c7ac8ecb106221343c28325081e18440c9822305220a4c48e8ec31242242c7c084651f4a3f1c48f882f0bee16cc2c68165075a3cbc09f84ca8327123c24a8921263a247a0a3c2890171050e5338a4114fa28c424790b0825302e4089c28903a502e604182631e820d8c05c81c309ca1f14089897b24d2263c4b18377032604a44cb887b0ed6264c4c68c39097e262c2c281430c76144c4c4808b0a460344285871682871dac37990f10aa904a61a687851eb2226430c89928227020c1b180b90f8a13940e182631e8207144dc8113138221ec3b589bd136e30e44da91c313660344186850d24ed044e4d5822103220d341bd87851eb2226430c89bc81a3148c0458fb081730a2c200826302d206ac0418f4102f20d8c1a682b301f20b6435280d1022622cc457898524d2263c4c1896b03aa262436287ab0f2204a443d876b187226344c5848f1ad202e40a185130c763b8c27c8faf05dd050e2ab91371ffe20fc0a18ff48253020c1b18985069a0e6c09491af1fe206343ce41138106098c7a0816908020b6406886a506c6157408988cb146e289451e86c5028e21ec3b58c391476470c51c41478736291465381bd218a039451d41138106098c7a0816908020b6406886a5069a0a040948113036e14f42a783c707a611bc46d8147119d11be041876b16ca1bcc16582db26023ce43188b9287a7020c3b5836310f61bcc46b9116878f020c3b586f306c618d461c84b51f5a004456e411384c610040418f4102d20b64352834d01a20a04094836315420f4c2c28112828f470c469411381060d8c0b48aa104420f1c16c8113019a06442ae8f4102f21c1c1a682b308de02ec8e18adb082228b4407881106e218247ac8807109a06a4190843913b2051c23c446f81060d8c0b48aa104420eec514917f13aa07ec2fd8dc70d0237221ddc3bb01050f1e041836302d22a8416c8221144e13bc05d917f13a607ec0888c7e8227020c3b5836310f63d0446b8a63149630e452b80bb075e044c1e39005208a411c64a86731dc5044e64981131c210f4e041876b06c621ec11083d308de13bc24781191c3913be041876b06c6233c61c8a4888df02ec2458c9f022638721e9c0830ed60d8c46b8a63149630e452b80bb075e327c8228e148253020c110836302d22a841cd812885031d9c274412982d206f451a837113c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285c98d8a6081a700940898fb5021e0a2409b8099063205a4211846705020d545508fd301a6486490086b921ca27f2069c3191f6a0a240b48aa10502021459e80d2821f044c012816907a6022c7da8523096e0264607855d061a433c0a7810f23d23c3c2cc88d7118e234c77886c509164b94203410f822600947da82e1061a002409b80990632108c2338fd3021e23bc31a92191f724c4a087d11b013b0a240a14025821e044c0128377013214642ae809d262a04a409f8a2d0abe29342338a63143627dc147858706a20dc441f87d90fc22034179832104a640fa09fc3770a3211bc09f8465246104fe51485d1142d04a603183950d9e1c3a04ec0250132027450d8a73035e3ea49748a2c813b0ddc04c82890aba027408bca4914ae29844f9848f2439027628c855d0946161c4208ecb1f1e285450c89e9013a288a042c31904c61004042410f822600941bb8099063205a425a828905020d54550810f2432480435c8e591c1204a411087f4821f0c64089816915420d54140842308ce009404c8191010a043c57c80b101a5043e4f484e91445034e2b786350776447c64c4085a4021ae43b68e6a804b02640898009083e00940f285990022077c46388db119e0f2c362810f010a034c46981370ab21a4c1494085a4320212087c8db0dd223ba042c4b5118e0c6498988f30a7a153c1ba8a0d08b218d447740258012026428c811302d2303c0c883190aba0a14012931516ca34f40428137029e052c7e6802706de037c0b5810f022e157c2338a6313ee0a0c53885870dce20fc7c084e70fc22a0c56f41179fa60de2087c0090ed646aa042c113004a34f4142841f0012026428c855d07de128c87f883f10861f844268085027e28b4526903913b1021669e8b6502d2303c03480851ebe045c7e681951f220dbc0db828d019a043c95981c90ed60f1c72d413f8226009469e9315050a107c004809901f2411c1aa855d07de128c12d876b1a8e49447718c231cb63944366813f0cd635542da83af02490fbe5248a2913aa0f3452b4025850a107c0898169181e0c64989853d0aa206540128f5f07de053c1b18fcc87df044c18c841f2626153c04c9203001214642ae8bfd07de0fc425190ff107e2f7421d8a2d0fc629ca21dc3550946146487f8841100e1824901855d214e1a4c0c8825b1f72189488280bb08750fc65248a2914ae2984247933087df03945834285883e002404c81130632108c2338355050a34f490c83550132096e2ae825b1466294c4ef8a69079b1b1495d425b8dce1ba43bb86c504b50a161448169154212d4004931307362d442a78fcd037a03048bf884501ea1db4333828525b214a21bcca5f1ffe294a0d7c55d0abe27dc90e8a728133044c0b48c0f0132446c2918fb5011606bc896814d11d20b2647e828907e20c041e641af8226026488d88e914de0a242888143143e1f3453d81af22060c420d7c11301320a244fd816907a60c6453e844f06f206bc447414381163ed42918169181e053c0a5830d079a0fc204cc11302d20c642ae8099225a0b241bb801311d2294450f8a671f9a145c1a8913706de20fc3ec87e1101a2f741f78a3102860a3c7a2931505e60c8429789fb04a611b21f7c36f25d20e544fd92e714f90d8e144839a859314840c8830d1e82054c4ee88e911da28c41b18a7b0b521b9c7c88289051a0b244fd409986321f3c246809914a229bc51881410f9a3ea47ff8a7b14fa2974140921881a7233c7ff88d28133287c04c80d314a229bc7ff8a5c81a700242484099801212343e781130322157447388eb14a229bc51884bb027e04e42488a5d092a43fc2ac83af107e2104421880d17ba201c3ff87e314fa4c5469e89fb14ce0f4481f8f8115b63b1c1f785db0c7a1bbc04c80d3204912465288113063205a414484b513f60d5455084e9044229f47008d3d0b8512363e792e913f629bc20f8a1f06a21f3453d910309d229f2242c9130ba22462237ca190ba228aa232c84110863b2c4268f8f139910f62a8809e886f0744119c92912320d64119441f861a044a200c31906a2316a1fac92b0fc624621f8c0271e1e24021e9c0e511390f362bf917f1e92490a1e3c1a3034a3192089c113062d0ed614083a386b600121c3c351148506be44c8f59035d0dee28c8fc486ef12bc1bb850b02de107a1bbc0e5181e1e4a1b1c35914f50a0e5388359147907f614188f2839f244490e892a8227002408981cf0ec23ad400481cf000a0d5495741cf839e044c0048363022600244a4835503fa3ecc3b5921906ee25348e7928a83fb2524089895703a2240c1bd8947070e251407181fc870f06440e889030dce157477d83710fce1f84449884711123c7434992231a7a44c489b894e86f73f94089437792923d344a241138226073c4aa876712b10da65a888a68227044c1bb81cf022625544ac837b128a0da44a388ab1152066400481d3070e2534270894f1a6e192c328881d0f92423a1c3c37f0d861464004856f0c6a092481b894f0d2619047a9874886f725644a2811306d2251c1bf895512ae0dec1b0878d03a61a4c1d14369870e0da21bdc95706c225644aa870106f62152089c11307690efe1aa8ca6877718d439a873b0d0603f21dac1cf001225144a4895906aa06bc3768379000a3d6444c8747227e18ec4a78d3703a5) (ReplayFast.packedGroup 6 0x9408980bd000e291447a8197827e24aa003c113017a001c988802502262334521891b14822d7c29e906706f6284a003c0bd0eda1c2c0898369000e065c09f8927125214640d48fc5122506a648881130a4212f42bf800902a6242c1868919248607ec6ef81a31a5d065e012811302cb043c48d400786d2044c05e870b0aba001c0cc813f124e24a4488891d0a321b0c37290c512420c8c48f849522a6225209fc19902d2303c3d4912d02d6009c7478310800f0da405e870b004a044c0b4855d1236064460780e511fa06dc1cd8195061a001a05ec0bd02264c440128289123502f63858025022615741b480bd148a29f44958a7302961ea45358a3524061744511814302532954247813e817b044c0cb80bd039e02f4089812902ca29ec49481430f5228842e88a3282cb044c0d488991d961f440b241298f5204a20b2c6e5022614448428164817b0094089891b148228f40a185190179065e0898197035e073e83089290226418449389230226184c7c381a306de20820d7c025022605a4910891b147a28dc0728559036e28e429e854b0879065e2ae819714f627f452992e314d1065e2ae80250322044c37281a9113e065c4238a4d0abe44d20d4cf870f520dbc3c341979132227c76587d1108e22347a3865c832327bc5208a3725c628ea0b2cf47143e050c493414b948a41844954139892a44d2094c9f7145a119c2708a62817b290c8428a12804b009404cc31905020d5400240858b2e2d145af8142804b009434381d1004a026404281290632229c48980bd04b6246205ec0250afe044c05e8099010a04a409c891f114e12f428c852302d215747f6814b12520ef488186cb125624842459231039e210c840884d20da13620a5c0250252244c04284bd0132146405e81130aba3dac4488847246224847e283d522b624aa09cc52302fa12c42b583b71dbe065c22d868b20e504a60e88085017a044c0a983ff1e82002426280990a3200940c8855d1252247c1ac86e7083e06a448c86930d8a3dec29c812910ce24847c0848b16f61a0c5b44129923224a437385730eda24ac1fa8b7b06ea226486e87d1084e20c2042c0250d0e02640128139010a07442428922810b04e404c80250296021488181d1032215742b98923122624ac48f84bb06a205047c78af90dda3e8440f84291069021609480848297026405e8025084612c4233814b220618d40e884bb032215742b9891312560d447c78af90dda207c05885331069052e21184670a32074449487cd122504e60e8841f0296026405e80250322044c2ae8923035e247c04c80251232002448581391f661dac48881fb06aa1b3209cc9190d8a12ec45088a50a3206442ae857312560fd437683751132226c41890dd1eea3b2c42687dd0826105421285f90bee3f1c0b284cb0d2e04e441341af8976246445380090a32148c0b48573096215bc31a921912560fd43768899113620c4765884d081e117c2c683ad07723f1c2658693026e3ee439d818b036e3fc45a582730bf9052e0e88099022600941868232817b009434381d1035e026405e80250632229c48989190296096e7d4909d125624a40e4c2811ded06be0e88113035e148425e816903920e5423d8b04839300940d78113114e14b448880bd12260d4418c8579125506be04c80bd004a07440a5c5190322244c48e892306a22be491287cd028202c448f89291f4215bc31a88b101a502f60e8814b02260c3401280bd0a32157448e8919123e12542c38843109a40e4485414b8226052c18680250a42054c05e84c51dfe1a4c0e881a98226246475e86c510f9052e012814b013206a40e88009123a248c48f81af075e1dac92883551ca106be48e8923123e1d3449441a98132052c3e78025083e480c0e8855d123a24ac48c891f092a4cc20a5c009004a026420f814b243210da0a5c0990f9e00940a5931d03a224744958911185e242a0a5c41f0aba1f3c01280d30b0e20fc5ee81d107e904fe2f685fb13c1034e7708f3e813302f4012c191022605a404c8519004a034c7da83d3026e054c08788c311ae0d4408b88d3246221043049104822f3ed40a9810f118604dc86b8edf117617cc34984e3110610b2087cfb5029a022c88d8169225a148460782c881a7044c0128521097a026428c81690afe034c1bb810f022e00642d088cf11a6235c1f0814b2461045e08980d306ee004c01288fd027e044c01280d306ee004c47e810f01320c642ae8363002623f41b78169181e148425e85190afe4ba417d83052112143c0c183cf20be05ac29e81170946161c41f884317ba3cac52a89e10bf61b82087c11301a60ddc0128521097a02640b4857f0aba043c00c85a1119e235c1f091370297143c42186c1109a3efc45d410f8226034c1bb8013004a23f4087813f872a0c42087c113004a034c1bb801311fa0dbc25a828902d2303c29080990a32064418c855d07360bec84481370306417c1aa80df024602c40d487970c122f744208f2b0b0e29542478a6a81a7044c0b48025225a148404c81530316034c8d48f7881a7054c7a085210ad62bac77f90670d26233c45d8f9b11dd009604c811302d200947da83d3026e043c14480d3062204a42ae813f08ce298c539814b13ed04fe2ae813f035e1a847d090a1213d06be50c89e91446052e245921c827f)) (q (ReplayFast.packedGroup 6 0x33f405d81e9156506568d783a31c5d064655c91c8831f25ec4cb838312c505f659691c515a505ae11e8ce482cb0594626824719d90596121824118a9052e25e856b01824a320a3cee5153904fe0c78f96802740f400984ad08f904a62a485430bc61bda08bc907000e24ba089c5630ff903be0028e6081d700147198ed91a8d02f6249899c813f16541564085841a082c2ce8017055901be002806e804b058c4368f5480470024150400783a2001c011802502260214075801301790216003809d004a232c4668ca714821da40e48a42800f074404e876100460094089809f000e052c32a8fd4800f027c089858b0226008c04f80ef0a32021404e876114e6001c511892b028e3e3c0a086a125821ea440f88291d96033451a880d0fae21e483285f3022e29849418adb079e0b6c52a411794e61a845ec834d085a278204fc085013a00941da8a12810b008c0128113013e162c0a581130046027c0778199013a1d844798a73000e29ac042931f14aa470c53040ef8b1629f204fc09d001200143b080250226232c4668ca7148228f448d8769262a050c69e8a43187228dc51d8a39034a35a204ec0230226009404f809d03a203ae0b48f43029502760e88013013e044c04e8023017b05a47a188f3032d027e0118025148a027c51d86551a6e092a04fc09f004a008c522806314262904089809d0aba074428c88cd119603ac48d8a3711fa44dc1ca8843144a213495f8fc714861a4c3b58389109d027e089809d02d23d0404f8f43004a02740898f41013e157452081d101d6246c51b830d1a7a289451d83cd13a102760128113013a02f407791030b16290451e8a250ba2284a077c0bd004600945228a7d14e6288c2e887a9146902f60e880250046027405e81130aba03bc1a58607001202742ae8113004a008c05e80ef24323ecc1a588cd147a246c51c8d3d028628ec51b84c91ad103be47a88f3148a24ac0a58f952622050c5359203025102f653e8a4111d2181a04ec11302d202747a1809f804623cc05e409d804a092c012922104c6290c51e8023148a2904089855d1a7a28ec04e8a130d7205042e8835f15ca28942988e6b090e122c810902d016228e433280f4813b4c5446688cb02860c3451b8a25091e4a9a003c02311e6001a011c113004a1cfc0118767013a074404f40eb9196059204fca410b2e2d14474813e813b0744011873f004a329c04e80230ece1cfc0898597168a23a43d4931102860c4204ec113004a1cfc0118ca70ece157404e84230b2e17fc537829525824c448308495019a113c0a390c72152437c407409d8f9e027408980250e7e008c65386f90ece1d842ae84670b2e17fc52e92c1262241847c4931f019a113c0a386931c5e123c1e88141204e11ca04ec0230e7e07f4003402383a2008c08980eb013e05a42ae8195074e3d041de809d01de108c0c888a3124e146408b89211e0a12ac8878310822f1384918848b0c824cd448c40ef81de064448f40ef8df206640be88a3166a23a41a68116813b15b45c083a70a4602740b580ef021e053448889271dfa3b0c36186931242122c8534195804603ac39f8113000e23bc4518fb502a6230c1bd88e8832315b45c084bd01163fbc0eb416b813a06640b48af310e22442077c3a7013a04fc488891f0f76237204ed311117d008e0e880eb013e066439f8113013a07942d080110046078c2d388a311b64c448308fb5117e235c330815d05c219040048b550eda23a499788ee81d7074404f873f022605a4075906106d2228c05e809d1aca044c830819911460c8c2b6852102d2482407740eb813e044c0b4855d002603ac37c816b0022008c46b88cf20f6123c89b92c1117e20fc066847082d7027c07586f90026066439f81130afe157404e8b43027e249c207891d12421b0c89b90c5107e24444068fab11b903ae04f873f0226001c46b88cf11de123c1e88f8725824c44372836f019a400445f409f83a20094465873f017a044c2ae891b013a043c7a083770512064204ec09d1e0600945208a3d2636284a04ec0bd0e0e044c0b48009013e3e54747809d20c20da44938ebd123205ac48e8195029e03ac6b2419587aa148c7478199001205a42558249011203ac8f490f5201505ae0899061207624441bf81990aba092448f8495075e22342938841100e483421c409d8226027c05e86f91f2a0664004801302d6027449389191242065448888dd071609a41a341958d8614641bf864109c21d2448f889b1eca21347b0416b8026044c7478f95033215740d4819502d61b0c0a78af312422474862891083534c44089416b82263e542ae81950d8605ac0d481af218a44dc4f9883f258210444068faa835f295c25189d70bf617b20d4c9f1149629242708a2682d715747ca81950d861be4089856f035205ac862913713da210c4269039138d05ae2b780131d1e1be40cc8009124205ac2d48edd09ea18d47b286210d560ba464c41a98d86004c7478199123a27c45258a27258216a41bf8641019a13d43a489d3081e226c0fd84750fba13b20caca3114ce294489e89fa813f002405e8025022605a42ae88cd123628f4607809d146e06a407281b70a7a152c2a78551032a027c7af8a390ab23ffc349813707562ff433741a99476290451b8191226e4ba44218a252092274205ec1d1000f) (ReplayFast.packedGroup 6 0x11d60028b7c88e716d41f385db0f3511c62da83eb024911be6558c65057e337a232c8251369117e4da882514b50e9e53b8007167d052e2b59139095e105c86a913b0af60ee41d3814b254910f608890d8887700147054439a58a009a21bc11b1f2510ce6118c0d04762ef2216cbbd198e322c39e8cd4812b302c8858eed012910a606083cc84670014733414b8466052a0a1c2330285109e119893c864b08cc19243f384660fca212c2332349107e11991fa82ef08cc0bb441b8466438220ac23320f9104e119861a882308cc76e440f84663c220c2c233030910061198fb687ff08cc77b43f784661f221fac2331ff5059e1198166844f08cc11343f184663dba1f7c23320e10f861198fbc87bb08cc5764171846605c21e9c2331e010f361198fcc878308cc7af43bd84663d3a1ddc2331e250ee61198eb0876b08cc2d640278466009a1d3c233096a15ac25e91a68747378479e82390fd50d2e1a58e0b193e09046bc41dd8ac60d840ee4395872a36bc11a8e1e872b090c11e8d7086430c844ba43899ca6091c66443218642090c1238c728707046c7624095812a47b21bfc2330ef90dee119818308650de61ae899486ef1c2c19141d386ba277a0e6c1d303990dd67158d35098e38521b4ccd51b6a08dc710436382522fba0dad0d9119206d475743518b0a095c59d434f9aea090464d434b869608d4920434b9b2a08ec63e43238646365463e82471b750c8e93c82430482336a190cda70482332a0ebc5dd03ad0c2e699823718c50ba61748d1885930b246bb42e99a4608fc62b42c99b7208fc63d42a196362c742a941c991c20724141c007115d07960f181e505050a560b6830a851b08645f042858cfa3262141c19916a9098e46c8d5b1a4d096e29d90da84a7094c50e40e187ba03848f84253800e4562125d1291cc109260028e488467239445980072369082628b90fc83fb0f9c61441d7836224ca0e8d29703a236ec11e8d7883a308d41218e26833f1b3c0b6819f14220e540e4c8af116e0714470419f917a49740e441978ada1ab44e283c10bad023e2ce808f097a14840b68fed07ae167c2cd85a11f7a0b6c0eb408f83a2067c7a0856d21f2023c290859d0b36065c0fe9245055e135c00e9055151208c464c41fd8b4216742c8808f0516193410381d10da2167c0cb856d0df243341c2822707be17c433f86790e710746047859f0516070c0cb816d05021be4866907a833f023c0b686d103a212f429085ab033e075e2bf81c283a3023c1458391038506566f48215187d023e0478f410ada43e429084bd0da2166c0cb819509b23de40eb81fd0e361c9410485030ada12f414481d0841305b42878541108907f67a08521032a075c0cb856d1ef2135c04786d102da415439c932b049603f20ebc11b1f3106a61ad834f130906562b681a9029a023c7a090f90b42167c77b8289032a075c0fe8b7f165a090411a8ad316822d5a0fec08f029a06a40eb856d032e415497b871f0b3e168477b816d0c6a19f47a08195051243e429084bd0b560fdc5938e3703fa1ea4890915909460d6c4c541fd82da12f429086d10a1e0f7c1b3814d165e0e7c59481fc83af0a242cf85a11dee065c0b685211e8215b425e87391bd6150c37c8af306ce0e7c59741a9829a023c7a0856d21f2166c2c88197097a19ec14481a907924bdc38d81d7157e41fc5998b09164a08f458841d7a3f207461168c98811f15b42c88197011e1c9c39484d925ee05345e381a98da216842cf86710cfe3b5c013820924bd05f64de8135a2d6264a094c1291aba0964671412984be094c672408f9e8215b487c816d0b42167c29084bd0b56166c2c88197011e04a433c85e30bca17842f3921b0a820a243408281219a04d47bc92ef229a05f4551907f1e6238bc5c3865303d22b642518da8826b3b5c42280271ebe3cc4033408f9e8215b487c816d0da2148425e808f0bd617a428781d103521364396914d026a048454941a9a5de06a20e8d0f9165206a6549914c826b15048a686fb02362a4a047c6d102da148425e808f0352143c2f881d70a8a0bf409a41a9811e1364396824b0d09023e04786d11dc63d042b690f90b42167c25e8197029a075c28183df0bde009c9778bef04661c8439684d31d5623fc0e88289049221bc0d4823f0fd5092671791af170e194c0f480bb18d2094c6334233829a05b43688591032e14842b692f704662f1a0ebc6d11e8215b487c816d0b42167c0cb8521097a4cac28785f10412009c0eb92f720aa1cca0ebc72d1dae1a1408f817c811f1b440b681970a4215b425e808f1ef2075c8a6850e83af1b447718cfd02da3d041ef92ef03fa075a047c6d104921cb40b685a10b3e065c29084bd229a143c1ef808f029a134c0138edd11fd023e0b684bd0a421b447718cfd229a143c1ef81971e8214847cc808f03ad092e0908bfc849315b40b686d10b22065c29084d925ee05345e3914d046716842cf856d097a143c1ef8027083608cc8018f01050108ce39986f9050107f62d0859f181e417a047c5a10b3e14840c1808f21120bec47e41d793ba12fc4d441d18a4212f40b685ab1d521b442d0859f1fda143c2a98f7907be02b47b841cf9a1621dc78f8be881a7034c38241af8432319a0d4cbbd18fa086c66a41978ada05b4904417d8afa05f48d786531c5e))) (q (q (ReplayFast.packedGroup 6 0x14dc035910b08c201cc0d582e51c5a08747b48f370b2603440a281a7047e056c169832b067a1a1c0df843508bd069e0d5854b0a92151c26084c309fa13fc280853709e62b14346855f15920b2c19482ad05fa056c56084911569051625e82b70f2a13042618b8d0d162a943d78b9b055a0bf41f58b370432278a068cf690356130426182af11aa1a2c346823f02b501ce03584bd098603447fe807281a3130425e90ac80e701ac885866e80d712f415b87950a961524159800905ba0b3416f866f028a056c1a4806b034e076c5b38449157a2d6457a80d10b7a276405d8127149a01cc93f41db897a08ec1aa8ac5155e131c51e41458b9e07dc006854b0a92191c21f8267068901ae2e781f70052152c25e82b70f2a15240ed821f06920c745b38449157a2d6457a80d1074a266c4bb809b024e01ac0398144863b12f411d8ac5155e2b3c55d84c7063919be29b84bd056e1e542a384610d2d0c7618e8986856f302c15b45a580123b9215bc2b705ba0adc16f85a50cde13f427991cd0d2a10222d2c5a5224a19bc15b80090d2f1a5c34e84490f5e1a641238ace8d3b12f44c746978a9214dc39d84bd034e1a6434b8a588d3311243d78247155e131c5624697897a02ec53883611579069e57f8acf034e2dda346caaf159e0afc55d468b95f62e7c15f8b5c8d0f2e3c57b82bf16b50ade25e84c31ffa0adc2d2c4f309fa10143408408856f13f4279921f0806087489285a50242152429b873b0a96151c25e81c311921a1c4c0868308ea0c442e082fb16020adc5b0466f896219ba343c00714ee287482e8a6c8cdf13f427984050cd747042014661862647f4140444d889a35b412086608ccb180c1208ce4889b113411d8661889a324411a8c6e8cbf2cac59685528cbb0014735434fa40a0d3c11d823518f10ad6542836513450a4e14982b50bcd196e28981c28cb31d7c828878e836b365c65f82411c8d0086310874300423b3c0da465187da0fa4662464d987e307411e8c068c9700e4239442181ca168c210463f84d24364914463d9b4a090c74645ab8a0213f426185aa8beb17d4744463799f63764121816a8c3b41ac30e823d048635ba30ece19046a369a30dcbe1047a2fb20b5c16b19f51866665823b1c31183e30786028c27184c64b82471c3d184e11e823b19a118467118e63046a36da304ccd71cc609046db460796de2b2c1208b228c07313c626823518a117f63108fa702c908ae1ca8d5e82cb18843c78f2d045503160b2897c801f007400780c4813f07cc0fa800f013d17e611e8d5c8beb17d411e82351b2d17d66b682431c1d17ae32a83248bd3001c50e45e784a62602054c0a917f10bae31282ea83bb1d8c0ee442784e2109a2cfc0090b3d11c601884708bc7022c950437986b60de20cbc637032d038603f80e083ab0754924442783c2109a2f0c5cf0b921a122eec53b1731170e02480c28b6b302c891845c8b3f167c5f845ad8cf632622d5c067004d0e167728eed22161172036c06d12850b5e1c282d68b5346240ad8b6f04722c3a1f2c963137a26e41f289ac8b4f262c4c4890523c625c22d0c93f126d167e14e86c8800724144c5898912e201c4001459d862e0a7418a458d9ca2396c65d892d1845161e73a8e71185a24b46604579800e25c22bbc3d3069115d64c9856394ea143c462455f95162a342a94559a59e070a299c1410a633ccc536452f83320a02296c8590f5224e2294c1a914260d544c045278e161db4693450d8a1a1d4a28eca2f000e260a289c925000e2412287ca75000e264a286c56d188113be71b8267197913b64d78331136113a63d48f8706250d0e29092f7178e3bf201ac3e7006a16d41a144e7852e061c18b434388620d0a1b3c17f030e0d9a272c4950916270a0dcc1ab0e5a1ca413141339af234d41638e2a826304c43468133202206e2042c2fd0109138e9128fff028225b2233c46714d913865b18b2d057a2eaa262c0090621098e1318d85098a390a26bce7b1b360b1c6a44499893236ac6be82bf1a3d126624c8e390576353a265cdad1aa20aec71d44c99b5a3a641638d50898b0b1c69f4499857a0b1c69c4193921212640c944ad877a42aa255c0091fd61ad2254d0470625129e4d789630ba226f209ac07b0269127e6068dcd1c42457c70a4491849e4542242cbd317c511ee52d80071315116e9568a5a88af115c6b88245192d115e11c823f18e905360a680268357002450e8457035611ea22bc457000e116a23dc00922b1116e004898088af00244d640ed81da08b21b6c7c7132105be1b6848481c7187411740df932228fc1ac8a76809f12d460580df009e4b1c8ea8096809f013c60584b501b64a7206fcc0b009e12d40ef817302de0dfc20880dba24a048a027c04f01b6114422b862f0b9e15bc29d80e501c612d40fa9123237e0024025849081b7302c06d84b501be077c23d837e813b027453b40db896a3b9406d404f809e003c89184b51816036e088845c809f039407180db01be12d40ef80270822116c025804f008211f420c845d0c6a442c00484918cce19e433d8491220e1d5a248c48d080e12444bd898d1312265c3208c48892302741e38a0f1a82293c1f38e5a891b1494003836514ed12164c283571329116e0ef80270822116a23ec54d0a76011c22dc04f08b511ee16e82cd1f21) (ReplayFast.packedGroup 6 0x1b1c160409d8386144c04e80b30de102f605e920d078e32ea05ec99513161ed448240ad80061a0c00f8011061e0c8c0ed870b0022007c18780030d060c8c0ed8c9904ce06d418a826901061c6439a932505a20c42041ca0b1bd61232028c231015a282c0e14003800609a4133831523624ca2001c01f00220c540bc830f049a32640ef8c0b03ea46fc0fb845d00960b7c98b80030e6a01443858e8114b20dd4041827104ee19b4216823b0379020e008830f003e3264605800303ea0b7c39a81df00a21c2c740921508ba0a240418a5b0386001c05e811680a30a2402840d389f214242028fda80070044187801f193207d416682df03ee012c605831502f2034c65180f103aa000c1c685dd1d7e1db2001c30f062a05e4008801f1932302c0fb804b03ea0b7c06982cd194603c40ea867f237e101c22e828902de0db43b5839d000e000a0eac011061e007c64c81f5059a0d04893932902de0db400381d481e32a5472a8e4b05e23962041c011061e007c64c81f5059a0b7c0ef808304e603c41a08215224d034e008830f003e32648df8c0b0cfe101c33881f5059a0b7c22e81df04020d0489380d3010603c410ac719042a153489d83ba842b1c3c31183bc81a70a240694201861e32648df8c0b0cfe101c33881f505be0b3422e81df051209cc0698083a4e2120c2a6841d0a120f6c34883b4803f080414483150d06020c3b5867123960044187801f018e2a245038227042a0ef40e1839702d2104c387804904b5085654480c70b4610641589035014a3b4480b83c30429089e78b84ac8107080433f868300220c5418782890eda0c4400f80c7140e020c2b783df1d7e0b44113854f23be0f4a1efc0c70ade281c544801f2396070c151861d0756130401343ab807a012420385050a250a8e0638ed117e2477a100c30f0512080415182d3818e001438591af17b20efa151c30f0922486429b426f8af2069c249861a842b48ec1494201a396004418a8179061e0a2412681d104d609a413280a5018e3b447c98423009205fc34081bd040236ec7528df11d0e3a5c3448c4680a706f41008dbb188e3a9468b8df11d0e3a5c08183e908d2085402942018486368c6d68cf1259a2fca0dece671cb6394468492cd184505fe0bf81930486311c68b8df11d3e1ecc74341939cce03bc7288ddf22a2308a0bfcdb51b46359c5f991511b7500de6cd8249048639e2008c2890cf6004401b801f00a3106c0e1403780a20c5400891cb062219f433386790cf60c3c14480c7084618d422a8193038605a40bf88f9006d05fe0b4826f04da06f201bc03702fe053c80b8f31014646820c9c28904ce09a41698f1082130f7c8f840378496064c01b81091cb639a472887b708e5064e2938dbf1b4636b4215864a821308d424f4051802219ec14480c70c6a14da008c3110cfa199c33c8315061e0a2408486351e82014415183ab1c6e064c19286d90aaa004427c850904e63bc4241840301a5064e2cb86530326148c0af820110450eae31a867d0cf2077c60591bf20d2101c67e85970ca6478c2ff8a4e85470a2415140518cf60c3c1448051237e0d2c151c2670c7e070a028c1090c6a0c4433e86670cf219ec18a830f051201440ef8c0b03ee0b7c1669069080e00341d58227087e0a8c306858c854709bc136858714161c62113d0c104ce2d52028c311062a04247a086350cfa199c33c867b061e0a241a581e304ce09a413282050cde3a3c37c82a3044e053c02892510a463f22151c62d23e20f7c284840107ee0a8a337c43f001a02b47788a0b080e1c642c3460d880e10cc3068cdd199e327c6638c8b19aa0fb492c460d847638744968e1482130c44159867d0cce19e433d830f051214dc30680ef1cb639a465d8033181646fc203924b0212308a019ccbb069636541348265006616dc68489171bbd183618a82890c1a05ba2fcc1990385171e710821b18190656121857904ca06542dec21b042e2fea2bcc243046a079c115821b1811157e134826f0456069c249c2190bf10ece14489db1216124c24d83b313ae214c4e94559978a18420dac1b50ab2091c1218c6e8ab31a3c6c345578dfe0cfc3b6870b03a10dde3b683768a8f23740e141098212247229bc30f000a1c2c817816e89833cc4051855889230a2406344618512073222bc28921290c3e99482810a5e00248069311061d112636185570ece429a21acdab021631ea215cdb51ace08645f943b38856276a1d2c46f047e3a9c72082bf1ab10d4e6fd8d35057e38aa1a2cf99062d0a565c88c60851b0c4414a8316828b069c0a28457047e0a346ae431d8ade0254341838485a743640e142cb9b7e38a411b8cdc855f15e44ed41db8ec240bc32b8c9904ce3cec0ed413d827a086c10b8bf683b705bc00241a79ac636bc10c8bec828b31d463382190b8d049e6b7823f18e5016e1f5885710b61fc43c08d15016e016a068c0a504ce1d6c760861e80e70294064406b86a60d7c4c2403980d621cc77682cd008e07dc2c9807323aa152429b92390e763cc401c816f16dd00e6035804703ee164c4398eed059a01cc573815b05ea48e48e684bd056e1e5411e844916ee2d6457a8b6d15c2049c5b382f1007205e483b8a9680730e9401c83b30ede1fba039c54b0a920d241a2826720fd01ae25e82b70f2a152c2a384c10a02)) (q (ReplayFast.packedGroup 6 0x3e1b381088007014c0078c0b000619f433c9125080e19ec2e7801103be0e4c88586670512007c97084010da2081c2f8830d07b601b402880b70ee1007e029801f0006003c2e780110c72185c0684053803e000c00785cf00224754885867d18160c3c31a80d102de099c2cf829d0c4d0146144830f001e302c001867b0cf219f48ea912500a2101c2e7801122160c3405e40518ee210cc6198c43177a09a490692b917a1007e00780030cfa19e489291d50cf60c3c1448051003e1a4c00780030b9e07dc0089125221619f433c867b1816077c187824d084611f400280ef053e3944611873d081e081c6ef40519816101c002858c803f003c001910b0cf60c3c16f865c8007014c00f800f01262304186809300a6007c13482670512000c2c980508127007c134805311ba4ca2029c3150512007c13491bd038d00ce2f3930306f1007e144801f0cae09dc13a803300a637b40e34053803e19c43368657006619cc138800f18160c3c144824d01260c340294093813a0c348cf401f801e0a24049801f1802028c08b81c2803f02b400f830f01e1024e056801f001e0c3c144809301d203c600281ca81d3472c06384b10bc1024e049806d000a308a056c01f001e0c3c0568033057203461bc816f05ae179a00fc00f0512007c60080a30386045c0e6401f803e03441878683001e302c14481c3039a045c774853d01e24bdc07480ff061a00ca07fc00f03be103481081f1000503a68cf810712290346187800f0512070c0e681171dd23ee200fc67f0d06003c144805301a205bc082801e81a3003c18782d700660e3494840539816179c1c2919f06b6101c2d340478c22156411e82431ae9003e02383110392014c007867b061e19fc341861d08c2020c144816d018e2a2450381c3263a0e441d58412808f11841868053001e19c4041828900061644023804901d23cc4068828681d300cc1448250808f000c2c880830512011c068ca070421011e0238053001e00cc338828904a20a1a023c00f0cf619fc34180e904b600cc029830f0c3a19c4041828904e6028438785091f96070c1d580c2801f1184068830d01a24994023800f0cfa199c33c805301060c3c2f380e9084618d422a870b080e092c07f87b7184636547348e511cb600bc23940ff86ba074c53d85fb14a503a6248808281a3011c0748082801f020c97980470cce014c230830f0512060c0079265061a179c06882d3249d034617d82fd050d003e023866701060c3c14480030066165431985cb0e2a003a023c05301060c3c14481d1000a011c97980d1003e00cc32b871524b60a6c75691810ed20d5c51f40d1861e014c0e8808305120342023c30f00a607440418289008e034693282d2808f0c3c02981d1003e0c3c02980b3000a0a242ef829b008e06542af810102d5011e340810d0c39003e007804680a711840bc8083061e0a24135826904ca029409e815f01fe19fc34080d105a6170c0294067a3d6019c2f2900881ff04f404180a504d61184144901701fe000c019859315ce411c85540ff8106029414480c30092057c09e826504d209ac187824d01fe05fc06882d281ff118404180a50512031c0af82690d0603fc2b785470545057e134846101060a242a38f10827b49ec04140ff8eda499c36b861e817b0a2403640b78ca6057c2cb40b3a0ea186c12182351811020e1878289010619c4341867b0b5a0c841338269039a070c0b481bf21e603d42668513000e057c52d4083861e0a2404186790cce19f405e8005015a00cc2cb80b3016e03fc1348273069e0ff422640b784ca09b417e834f089a31ac1a0874106362912059c0b3016e149431a898a81ff0c3c07f8ccd18e632146648f1b09dd03fe1d982890066165c07f81e90bce041618681cc81ff041462640bd810619f433c830f05120d2c1348265017a115c09e80ff0327335463e8217191503fe1208cf101fe196a09ecdad0482333a05ec0ef1976365472d8d091bbe03fc10b890a815b163c38a801f02dd020e1878289039a0c8c64c81c304ce09a492d8082808f0ac4149403388c2011c994801f061e123405682af0066179c0f4876d1b2900ce144801f265202b4157830f091a05a402380030b2616441598033017a281c108813d0cfe0744133826921b22b9a09ec8f9038102f600180472652007c187848d015a0acc1bb8033861e0a2433d86790cce18cc7308e69018e00ca056d329008e007c001830f051205bc46e838b033209a41a083470eda02b405e8556808f0a241878003003e011c994411782d2204a023c5cf0b261db4385831502d24c440b780470396099c2c48230808f011c6008f311a4903a6074800281e70e0453f40f19cca32e411f8e0881d30a2405ec633018d02d6125813d085608d42e340ad8e160d2a00fc003061e007c18a85910b2a0c442cc84010d5e3ee4056867f0bae4ca42c885950b3210041878289016a282c13480e90b86326205ac169100102b618780030b2216542cc840106221abc7dc8315051207c417a82cd23e6070c0b480b5036d007e161831080070c3c00880030d0602b40fa80f3015a07dc00591bf1816000c34186810ce60044187824d003e1c54213816f013b00140c9401f815a07dc0018683090e007c0088315061e0a24025870b017a0f0c04e8997132226544c189930f12) (q (ReplayFast.packedGroup 6 0x1acc4dc402180a21cac041832b011a3f8c010408d80061ad4046876100a204d44dd8083066601fc01e871d0e5619fc00f86210a0615ec42282db0d060b8c22f84e505410236041832d007a1c7439587270356000c00f8af1043a476a041c0030ec20144041813500fe00f4394872b0e4e19fc0d580090ed619c478186b51376136443a89b91366138c22f929b063a02b4174808d0d42050424b40838012198403f803d0e5219fc00482e30322060c18880830f5205148a5407f80123bb403f40858f5200240e4832905520ab486c8429014e108203fc28100a200f438e872b0e4e19fc00487610222046c08f807f0652436435a808523b647dc8a5813506220bf405c4085813e002441c815f025e27ac2688ad7162a06c4042407f8502014408884ab2582452c03f81871072047c08d803d0cfe1d8409a8085010602e638e872b0cfe000c338801f06c604ea042c50316422a4420589b307da2c72041c0090006139a03fc051023e046c0888281007a1c9c33f81ab00121d84084849909564b0409a91ef13660fb40a6407781ee11dc985406d8656027201ec7270e5200f403681e700fd01d60f38074807b00f414081ab03d2044425592c1229500f614081ab03d2031c14081ab03d202e439481e70e4e06ac0f4807505021cac19580212295005e394871d0e561c9c0d58077007a07a40428281002e0cb43e180c70106007a063cfe32295005e14081ab007a07a400b80770e521c9c05682bd1bee02e619480d11f0e452a042c03d002e01dc394872700fd020e5cf82bd16b901fe0d58281013a0ca419580759bee0af4056403d80a20024330828100123c0c3948077007a1c9c0d58281065201fc0c180b8807b1ca403b80751ae6005c140867f0e4e06ac00487d31f0e031c03f8149007a020c04241499ae6045467681b104aa020c09d40c783060a047c380770e5202e633f80090172031c8a5413ba3262582063cb23164a069c0c38296817301dc00b808280eb0a0403b87290cfe36bc00b8c7716462c9438e872b0e4e06ac196801f065601fc126809d01f23f8c35a817903062fb41328d63034e015c03a8850813b070c7c381cc807b03e46b1824f1b5e069c05c81d7023233b200bc0770e521c743958727002e00f40d58db91a462c8c592807f013e0a044f5832909ba368426381ab027629b44c78f871f3900f6393872900ee06ac00b807f013e1c74395867f007a0b1c57d8d5315fa3aac14089eb0652352c21b806d17b6047c08883eb080e06ec0ca403d83561c9c3948077002e01fc01e809d03920a040e686b5065210a204ec1ab00fe0a0406386b5065210f201ec7270e5206ac00b8ba1173e01dc03f809f0e3a1cac04e89eb00790276395871d0e521c9c5cf80770356005c03f809f1742154c04e84451d09027e1978280807b1c9c3948e850356005c5d0867f1d3a2e7c03b807f0e3a1cac063828123f20ca401e8f87188a047c1f58407032902760bc87270e5206ac38e8b9f0e562e84755867f1d3a07ac0f681e90846110474a83e707621fe43c18f0d086e311203fc07f013a38fc15d8d56813b0b1c15e8d3a80ff36e469182bf1b01005e03b867f0e4e1cac38e872902d620e40d587c303fe03e43a984231d560a040228009039201fc0aa8441013a05640bc801706f607a40a482bd1c7a027c71a41499d3a0524742409d8e4e1cac04e4155801206640aa92f70fa9005e6d08daf01f20a0400481c9084a108c0d587c308b2153c04e815902ba05e40c3837b17da101c82681a71a62005a04ed2f701a101fe140872b10721c740d5872900ee1c9c33f816b0f8607fc022800903921d4c755876113d6112c0cc83d302aa1f5403f84b3013a2fb46d78da707da05fa04ec1ab0ec202720cac76102ff04d44d9416b8502011441c8009025e057c78c832f065213447c389eb1706070c2818b9d1e624bf408d8ae9172e102c55381b107da26ca0afc009025e4bdc78c4149a09a311204fd04d182501de0048ee50e521cac393867f05c63bb487d8281013e01dc74e8e8319a2354c0d084c7131d027e00480f91e06070a03bc2810e56002487d87290e4e1d8403b809f0f520bf417f80091dda467c0f982e31dca1ad404481c3026a1dec0a489b304324a742fd856312ca30c20a4cd2d1bde378c64381a117f60fac263899a80ef1ca43938707000606ac004919f05c6057c772816b07d63bb414a81f50b5e16440f980290016083c0928d2d1bde06841f581491a9a374c3fc817b20261e0c03b8cfe82d73a146a582bf1c6902e65f68da71ac602e4691415f988a2f6c15f8c12829b36cc69082bf1afd04f62948004815f06747558553015e0e8a095c2af24ea001c074411782a20532056c2c9015a08dc1228e24821b13fc00f4109890a2f4c60a82c717a90416082896c80ef015403b407580ea1ee2083c17b05e104160d5896f13763f7c4dc41018356070c07fc135094d03c64ed8971055e45ca076c0090be604d41f240e9930607ec4bd40d180120c5a05ec5530cbe0b1c58040b7874a0d4a049c6a70126091409340ad993a08e466c409d83d21dea049cc73199608e464a406d85220a0437c8009140e031c26a856f000619c40e1852f20b61b8c7bb92cf0625005e00b84c302564952029c45b13690146001828a803f0cac196833301d90046234825f1405) (ReplayFast.packedGroup 6 0x29e4361800f035614842918a4f0a6217ec886403f801e007c6348c6f18e60d4463c400f807e013400f801700b213140268017007e0214004924700a21ad409a800f08be0a443968137050207240d58331054e452c0f48c7d017604140478400810b02e4140405985c60e8a01fc2810012025419484e9052200fc0428009002e013400f83a31dca13740288135001e06ac35a845f137626e427191ef136500fe026805100b200fc33e8122807f0a441408095065e1cb439886f90012026c885803e81370144148800f0e5a002415280ab0c2a0394073910b05020254194804d00a2007c00b81ab09ae04cc165813504ae04ea04ac29105021be400b8009012a1cc48f681b8812b013400f8017035602dc042c017009a007c17283a2809b21cc04a800f16920a441408051003e005c0d5804d03d2026c0998d350e5e0aec8a580851bf5013600b804d00a2044408f8095001e0a4414086f900b200245958b2d1b762fcc6788d271b5a05ec9668da3009247e42b6904523de034204dc017009a02540d581e90472356416382bb1d4e3904098914a812b01340078b7905220a0437c801f0012072400b8839008a14346208f0b07a614d42a08b57174643e411c865e809b003c00b81ab0012439c02682ef02d62cb2026c04d05020a4400490e703721cb439891b7001e2d2402881ab010a04d404186a10ac625b2026c2910502002487387310e5a06e48db89cf0356005c04d800f1692014402c8e8b023e19e42648085080e0fa40bf403f802e06ac01f80bd0aa5003e14882810df2005c0d580090ade025400790e7088e1cb402681b9013e00fc79280bd817a2ea2026c095001e1154148872d0012439c02880bf018215bc14086f9002e06ac41c815f02aa1384792400f80a2025405f80c1052215bc14086f900b2072400b81ab09aa1a4c08881010d6a059c007804d026a062c8fb875113761484291842501da020c06c89b3138205044c6896d091e1122080c3f51ac9013600b809500a2002414882810df213544f28111023e1a4c060856f00b207240d58167258204d44dd800f02ba132c0c584250a42148c04180d913660504026400f8502014404a800905221be400b84d513ca04449608693017e15bc02c81c9026e20e40c380d9032e1aa408b84d31f8215042a7800f02ed0366028813513760a0400b808302020cc44e090a10ae9025604a8291002e007c31a83a2812b0a442b780170012025205cc7a90989026e02c801703562fcc5ef82c71895016602c806d8236014202cc09b00b2005c00480d900823b548578ee519be0c5c0c4810d09b602e4036410d80b2026c00b8c65001203647728cc71daa337c26381ab08de07e42ca901103123fc426d808281b3016404d801718ca007c0d58c7d058e337c44283a281370024977405980a2016410e80b1003e005c33c83a280b3043404d80f9043a02c400f8017046e0e8c1b481150242000c3338cf11b5a0b2c12c8eb308d221a43c580d900b2359c4fa807d174d0436086821d003e005c7138885003e005c0d5800925de04ca086c21d0162007c00b8625074502be2b6888680db0024351403f802e06ac5d5865f058e2c0a00fc01f0502221401f401f850200fc1878281066a0ccc0048621003e4b742e9800d045e168c35b86bb0e5e13d40a3401f8c420a0419a833306560cb400481c905221cbc27a806d003e029483f84370b26166c2d190d3256e1054877857f0a0e03247688fc109a649ba036c3350656005c2be810d0eb1007e14082910e5e188419a8333065a06ac004806d1686007c869822f150202bc0ac81838a6646ba036c281065618842bf91bb031e0a040d5816b0afe2acc05d806d108a117a0b5c1e9229905665578afb048a2bba057c0170356494c0ae80ae807f00fc0048f69001200fc8cf832d0656118c18b9047051903b600b8009066212a480e40e38ca602ec8d7409d9316264c26f898e807f06ac01f8017098a0cc438580d119fa07a48d7834d0f52027426c8083018f44548b6409d8656005c01f84c506621c2c19a8f89235e194c05d81ab01a233f40f4833300122c340c38ab3156231bc0018621170e0a5c5a18c67150209740718c78807f005c0d5832d09c2098c19a833300120a4404e8159097a15b400f803f0d69027614884c5054e005c19681ab04c60cd41958009039205b40c181871f0e02748a5813501da08a41098265076a031c49885f307c903b600b832b03560cb41318f87229607a4595809d03060a4427083350666002431084e7168603b4063415d802e06ac5b08b2b05762c02035c06b070e26520adc4f9209d053627b84fd052d05263bc8619048e08f464a4145a0d204be3b587348213000c1b783730dfe1c3a07bcd9d17d101860308122818f005c0d5842b1be60af45fa40b98a7a4cb2056c0071329029e0538c271cda0fac73940a7814e30941f68e6e814f0fa40fe408d980608fc5da407f83d2051203bc471175901861e284fd00c2154c055807680eb338467382bf19dd005e00b8290809b123c4c6403f80124034189403d8ed6000c1cf4021815a01d46fb82bf05d1005e140807f00a200f400b87270cfe06ac004802109e6140427f84fd0a7e152c01c83c515622c7c0db8ad5047e1ad40ad832d06562c2c5899211007e06c40268a8f08122c5c1f589b28107))))) (q (q (q (ReplayFast.packedGroup 6 0x5d418a403d8012180c307823b00121992002c0090c6a01f42118707000a074434186710cfe1874023822b011e00f400085b10c1618ac42f881b00a202460048c9901f2046c08880b30c6e0fb4793408f801218d403e800503a219c402386830c3a000c2d48c992432033c2b786f905b23aac82084370166113c047831f0cb6040c31b408f80120304088807b07520794080403d80120db431a807d000a074433880470006326490c808f06aa48d44cb897b0bea190401e898d212622b46f2836a811f2614003919d0385001600492190ec200148d7931f077d01f6004807d0ec22f6409e407d801201f402880f9084618d42d686830c3a046c08886710cfe000c05988ad0c6e011c11583ed08d2127452588190efe0c5c0bc85e31e1a140c0a6801f8012007c0e0407d801218d40e8407980124862032c05d0385017e4fc800712f5017614188e080ab17a44c0404f80120d2c5fc923302ae167414940359d1e0f02018ce2104763352017c96b000e14744fc8371147d00b6004812e80030004028402b80120012000c009000200b402e8c1f0056393c01780931caa0fa40019177080e00c40888cb508622922018c009005a00bc00191651cc6083c2cd802b00ba024c8bb84071cba307c7278e5507d203e4682807d08d200d45008cb504b241fc702402f801200c4004805d183e00ac7278e5507d200b402f8d0500ca023c33f8671080e398c4308469149500ae004805d183e00b400080f90056024472e80031816044408f8d8f1a0a3954017821b0b6e01541f680790f0620f430085d916f2083a015c009012600ac0274093801200c2015c009005a00ac6828c0b04f23262015c00900ba307c72a83ed196a00ac01680f900aa302c6c78c99043616dc13d80791cc64b443c1405d801200b400080f900ba000c08d811511ee45dc090820f174a089465a8d051cc6397472a859108d246fc64c88490fda1ea401a8e4f079200ee04586b4805b00240008ddb005a307c01d8e4f1fa23974001811b022a04846058d051caa363c64c82170c42023c3388e63090211a412f89c8807700246ed802d183e024472e811b022a048465a8d051caa10c41f392b9007606846c782f51a8500b6004802d0432013e0278e5c805b00240168093012239741f68e5500631a0c119402d801200c4017802d1c9e363c6a185d52499024e004805701f201e43c1883d0122397423885bf024a393c6c785b31dca0b7c73240918012013e33f8232800300240498091183e013c6c784b51caa08cc07c86710cfe398c72e85db07da086c2db86b50c0205e400040938012013c6c78091183e08cc33f8e5d04360aba048c11b0012024c25a9019009e363c11980f5000619c433f81151cc6397468292cf036e05cc0ba8091174a0f8c9658dda812700240278d8f04662dbc5b880030ce219fc08a88ad1cba1ad48a5808b042e376c0c48060809f002402784b51caa03e40498c1f070a302c727929d00620fa48e691cb0d6a39742c885af024a376c18680030419024e6058382811f002411940858cae444a041c6670cf61d5a03fc0091b5a396c11a8e1c80ef00242c2861c80eb00240e88c11064501ae0358c5a80c334c49214059823647346058406809b1bfc0b7403f8012181c121824715610086094825f04b2090c6e5401f801209bc11540179b7e090c752400f801e389c1238c9e801f08ec11e8cda8013003c04a870b0012005c028809503ea164400181f30016083c2d2910b10e64a7417182e501f23cdc10e800f09ba007c0718c5d18b201dc62f4017812a003c0268009002e00847cc85210a6233f401f91af03560d340f480c6809b1ad401fc009062e0254007850f235e001c00b802102d2062c0268cfc803f003c0c181aa802f021400b8021012a003c0e481ab003e14f40c6812d235e0a0414886310c6a067439686530d6a070c0c3916d0d3e020c1a18151096e19e480a401f802e0a44398872d0042002400f82f70c6218d433c8f0b18820bbc0c383430a06102a00fc30f0522005c33e8667003e005c31a8095001e06ac071803f03d233f200fc0170cf2199c187867d05221cc4391872d010a008404a81c9073e0e848b08303054e0c1420085f116d6070c2818060802f3d8c04281c300b20254007830f010a061c38582810df246bc010801f0012072400b81ab069a131467e81e922da445404184bd02a215b404782970e660fc426980750ca647e405d807f18e231dc340842f024d01d620c8fc080b3003c04a830f170e021400f81ab0af6064402281c31e62047c67e81e9163a2b5c2c289bb01aa2992010c00925de0144004831703120604010800f012a1c2c396872f19fa1314036801f039206ac09081150116024c0f4805905020ba40cd809b083e02ba010c021012a003c0d580090e160c5c0c084d900b214c4350817c80430084262817500b314bc8c88050804301b405b8021098a014417d8115012a003c0d5805903d236ac6cc90cb19dd016667e800e80430254007801f039206ac05580b70932027c2c289250042016408a8d771b7a01d4234825914ca0c3c03e8861094a14240c240b78242070a055c1ab003e199c0104059803e06ac02c82bb0615027e24c8435021632a415d8c628137003c0d580830b0a05044c84095802e0a0419884c480b337e411b8ca8809b) (ReplayFast.packedGroup 6 0x10442c986450d6a07bc1e54069888a114c2a9857f019e179c77280f103d2050410881a902ee0de2031c02b0335009e0f881508027009c00980f0804f258c4dd855d03861ad40378069061a26bc078810f01fe12dc2f98575004e01ac0318b950ed20e9a035c4b70116148c2c2848b136e0f543a78405029e01241e380bb0171009e35a81c30116148c18689af219e258c4dd855d116e3d040a983a7217e2ff43b4806b172a009c2458ecd136d01a6078896313761ad42ba80691e820e9c3b480de80d3024c2ba85fb00de26ec24a8963038626e43cf8113136e01a47ff81a1034612bc06c80ed25f604ba034c79f137215d403789bb012612544b181c30ec200ac3b48767095e068c1d389c10f8205741618eef00d2034c73e406393761ad47a089b912c6157445b81c300de0c344d780f1021e15d436280630ece00ac4e080ff034617cc8618693025a198c1924063861a26bc288888d108621347d285f301fd004e4b189bb03861ad4037915900c603ac4b180630ec215743b5857513821b0c8a389b9097a14842b690f9002617b42f985fb0126022c25b82db039e140c0018296802722dc2458495136e024c47d808b170219a47f78012821f1ad40e189bb00de19fc07fc4b70a46022c186887505b6426c16e8299042a26da075c9bb03861ad40378761074e15d428c80f101be148c04580eb136e122c31440eb8cfe3fa206fc57513761ad403780930272210c4269039135e0c348ac869b252903363d18a3e815b265c0038a7880df296c23d846480c7179c1ad80ad00de001c0e2806313820334049857500560824421884d0d863efc07840cd8056108c0e48523011612dc05b848b136e3be447d83d50c0a0f848f7840502fa42d2031c02b0356179c03180cd0a4600bc25b89b9016e03fc245816d0d9e3f644db40cd8846024c28b820910862134066819f109e26bc3498fc70ae9033611389b880df00ac056806f2212179c881802d0b163ed45178a3f026e0a3c07540ad8bce07241d3835f005602b403785750d3612fc0f589bb0d72043c01640ad8bce0e9c1af802b0ace072400381c5015a27042ba85190d3607ac91f9059019a48c410489b701260fbc2e288fa819b1a6c42088430fa221348718fc709d902b61af802b015a024c25b80b70b063f142ba40ad892a145c3144087880e024a035c51f010e13c202ac76102ee1c2a016c0f11fca00b404980ad0a3a0154003855b0a1e17042fd8b950936123c24a8513011e3ca423d40558a1e3f9418a80cd063200b406f802b015a26442b486e70126146c7f2851d01e217ec7d288790fa21ddc53686c50e261a4c02a8f7b0ad6159452d40559fca147401680ad01e2033418c809300aa01ac015850f0bf6427434d82ab13210276251847a805b143c016802f839205e2016c161000e0334049802f005a263a017c07908f500b60038fb322060c6401780790a3a00b402a828f013a207c3ec812b05e500b600388af0ed600b431d864f0c9219541fb808f05d604b2016c007115e440c28e83af064a00b43498c351d9621e423c82ae82c3033403c876b11c205e40ae899124d60d5409ac02b0269033606681611c1a02b2047c08f131902b60568a7682c326140038a3e819b3c1c51f8007130a03340cc838f1fe20732066c55b000e1c1c049822b0b16170411891370a5a20fc40683d1091e001c2b98993266e18ec23686bf0a5603340b08f770a3908c61c78ea3000e2632115c0071309024e52780930d7908a698a8142844f0f8c21183af02ba04d2112c6750cee087609a80ab07d202da10ac48b039d084e341814884231d841ad87f6840f1b3c32c420182ae06fc2348046819704440cb818903c602941e681010195065e0158197267205ba0ffc1a3034a31620fecc85048e379a0fcc169154107d61208db483e7314c1238d108013002419b4145801205120f8c009050900ce004803283db00241a741eb80121972077c00901dd070600481c0816b002405a41e7801244820a4c0090291079600482b4806f002401b41db80120dda0ebc00905250756004860883a700242d441d180121932059c0090165031600480c4839700241a540478012011a0e3c009045506fe004861c837b00242bb41bb801217d20dcc0090b5906d60048f828357002423a419d801210ea0cdc0091295065e004848c832b0024191419180120e220c6c0090641062e0048248831300240e8418780123df2075c00901d501be004806e830b00241b24183801230620c0c0091f7105fe0048e3082fb002437a417b801237aa0bcc00907fd05de0048bd882d70024852415f80121ac20aec00924a1056600483dc82af002431b415580122afa0a8c0091c6d05360048a9e828f00245b4414180122c4209ec009196504ee0048cae826b00247284133801237fa098c0091c9904be0048e4a825b002439a412980123402093c0091cad04960048cb6822f0024734410d80123642085c009193104160048b7e820700246a340ed8012394a073c009183903960048d9281c700246eb40d9801232c2068c0090691031e0048dfc8183002470040bf8012380a05ec00917fd02e60048cba816f002472d40af8012377a055c0091845027e0048d08813700240e891cf0645003e004800f0395025673c82471981024e52780071311023e0038a6480fb)) (q (ReplayFast.packedGroup 6 0x26d2032c06502361a0c33f8009000a021203ec16900d1019603e8065038605a447c40718bf615d2032c0f10cb601f403280450972022404980710aea17ec33f80e680cb01f40e1806502d2030c00a80a100d101f60e6807d010b03c433d811b02221a0c00186710cfe2d345bc8b490012302c02481c101923fcc1058301014a0f340dd8157040206c44db407d839a12d4002811b0cfe002203cc16900f900262038009012501a685d843880cf01340588c0b026208ec1238e131d0644948a18122809b0144605804d023e046c8ea840701260024034807907d23a0c11e80671c2501e66058051009a046c08f8407012600248ea8e8d047a019c70b406980a2013408d91d503a2019e00191d0809b302c028813d198a01345dc91bf224a0e0c090919f0ba633440c88cd3085e1c346698cc5027a019c16e8c5e80cf04dc0d184c71342137452c404d827a01347b4911f18be334c162932113010136166804d19a2302c6628ca505ba0b7c62f810719a501360268c970006191a026c13d1816087c30991251772019c66484070099019e09e821f0cfa184a026c651012500de01b925d00cd00de026910300f2004c01b8035147e026425f406794ee00d601a8037000e071435a88b7002601e425a83a70ed2019c25980f1061a1b7c35c85e706c20e140f480e480cf001c0e2801300f20e9c35a80670dae024c25a855d000e1b3c2b989b106b201a40428bf104fa495c4db848f226e04a40a38127107e11ac1934069896a0014034822113560c348eb4069826603041f483e7017a02fc8e086750041019e176926509da464c1ac901f0442067201bcfe50d6a258c25f830d0ec200ac2f38331035100d628c8573006e1ad401a8079005e004c037899f097e07144c188af131e1b140b18067012612dc291808b028a1a4c80785f31f9e148c93e90b3075a04dc9694067805e263c25d88af0ed60ebc033881f0e6e1a4c36a812d1b8217ac4c64067805e263c25d88af10563d441e7898d023a14e40ac4035806a01361d38994806b00dc35a855b0ed201ec4d78013096a00d402688430126213481c80f0806f00dc01640358a321da4899848700f6156c35a88b712c626bc0268093226e26dc32a91d3115a464c06e803506e6485c4d8839904420d540634035890e105c86a80930846052c233800506c217442f38e8f006a0dfc1128182809b01ec4d786c512c622dc2118523011612cc36f8467000a101c202902b07f500de188805d04520c52010c11b0215007600481490c260f9c1f6808d1861006630b822f0152003400e8ff2800b302c02680670146012406180370ec201340338021000600642a885450a9614f41d6811b0eda061c00285750d26059403d8199138226ec36185190db621e47658c3513720b6426784d3068900de033844b009200840018019009a15142a5853d02f601a4065809120fe07642fe86850be61c2c2ba91f5006e01ec1db818f138226fc0ee89b881231c2c0c440698146030a033c0210006006402680f5096a1a0c0bd85450a9614f4385800f0bf20592010c0030032013422a862f0c6a19ec60585450a96154429e822d0e16072a00cc04d0006019c0ef81e300d2042c22580190ce201d403b88e08033077c0f1810b03c2006400180790aa2153c010867f00a2046c041c01f01e10086023810b0eb61d5c0c4875500563514371802102ad01a603381e303be01e422a867b0b76072a033c04d0aa2019c2e6862f077a020a033c003009a15442a2854b0a7a019c07a86830ce61d6c2fe810b0baa0fca033c00300f2112c03480670ce21954605805100ea044403b819702ae27e40f280d51375019e034844b000601e439f8423181601440df804702220804078857500ce05bc01580010136182c33f81c70bee0244321884b1029019e02680510aea03c4088806d181601a402480030aa214f40cc86d707a61ad40b38067238e08342f781c70bc617ec04940679816019c00f40698092000c02685510a8a152c29e81d91da205942fe8207191a046c1e9870f0c8a1e82027c1970329013602684b500a101366058069009a034c0a680d90cce013c2be870b15a62cb41208104809f110c02788631de503660ca85c1030a0e9a069c051000619fc33d81b902fe188442280f10aea076c2fd809301a6056c030870f06021912069c0f10aea17ec04981db00a2022c35a902d062902ee424806182fe070403082430b7901860e0817f034e091c0d78bae80ab0d841d3404f832a1144779865f03560904568404d981601a407e86350cf6013c0e5802b009a1c2a027c06901fa19ec0288667000619e42e68c0b03c6450c5fc9233040a00341dc833f00aa018402784d1099e075a027c4f70c6a173460583cb0f7e178c027406181fa17341dc853b05f219ec02880030cf218d4605806107961efc791808b009d01861db80930a86152460580f10aea01840c985fb03ea03ba034c4530092112c222845500d2014476b8c0b0a86152400181111d9e00140df80bb0cfe19b40c48201090216140f240bb837e046c05980f1003e071c1f6809302b602ec27d8523035902ee0f0924302e2415a035c50b20ad01a6028806901761404222845309ea4b1c03540bb897a0adc3ca406b88a6115476b853f097a130c27e84ff0a0201240e98003078a046c0f1822f0b56) (ReplayFast.packedGroup 6 0x3247f980a50402055c023826113e90066036800b0d0619fc33d8019181606ec002801f809201ca00cc0a7010d005e5da82471861003e026800f176e11c4661400f8ca20f9c5da400b801e005c00380130006001c0058019001e005c078801f0042009c0179155005e000c8ca81a3038a23845368575028a13ac28a8693216d008600180070016007c07880250052008409f87a50fba465427585748053002c013801e804b002c00f8025004f071451740258016000c00383a10032007c1ad85e706aa003c00b80f100421ad48ca81a5034603340e280d503f61be40af8a651bea03846418d2b008a080c16780a5037900861be917b13fd007e00f8575235e12fa007c00b000e000c007801900aa007e4c880350ae9006e4df836112c50066078800900562e94057919501d207ec93a81c5135d003e00580f1000e000c1d0800f001200ac0c58115174a027c0d880af232a07ec4d7400f8016000c003805501e2265c4ca896312f6260c2928024801b063c1b080f28017000c0058331203e15d4006816f0e0e00da006c0090056046c00791250395002e00680f1000e15d400580090056046c04584bf0126004c2fd800501de19e494e400b801a002c1ad830d0bcd005e31a8005096a096c0da400d800e1ad2005c0f10006003433c867d002e00646058647224a101c004800b01250066003800d0cf2005c00d80030cfa199c0f18019015203c409186b5011615d48d7809300f617ec4b089bb138226dc748858125c5006e8d781ca802f003433c80070006063c078806d23aa2d048d780b522c239da006c00d003601b40048111023e001c0018575235e01ec03a8017031225844e086850c82188483f91f5201625a200dc11f016200b4078400d800e006c090800d1816467c8df80410b6a0b0c29285751d020212006c195001a063200dc01b235e065200dc0070006302c94e8039181600240c791af001e0254310917d04fe0cec19c80cf0aa63ba40968571262e006c2d0400b8aea46bc2fd8030800f009c03680090222008400f86671a6e19f433d86790016000c014800700be023c02e803300fe065c19280ad0c82386c11a8da88067123c2458093131600142034029a1760024078857f11c20db47bb8d6509f6140428581732486102c208809d039d009e010801f0cce34dc33d800b0006009c0e581ed0b0a23840cb89f914ca0c9432080ac8043007c33e800b000602a45a0803d0245007e00580f10006007c01986710cfe1a0c69b804f00420634025806100020454035802901890086001801f022200848e7404f84f219147bb81751541012e00580330cfe05fc3388d370d0603c403081150096023a019c01f0016000c0d9803300ae1ea408c8111022a09e40ca818d001216140279275132204b40ff835b05c2094a02bc003003e06cc019802180423ddc18a403395421d0c0ba839a80434b040fc401f80160084004801f0312042c08f80770222065c1b686f902f64b042ce80d0803f002c085811102ae047c0df8021016603c400186710cfe34dc0238201038e007c4fa821b07da096413080931ada101c180800516f2082a005c0f1001602c408f802da39a0164026801580e2024a005cc0b0006002c885919f04fe3cdc004801d0d0600ca005cc0b03be03c4001800b02320454004801505be15d401688d1067a1ea418a8143012647d42fd8067009a091c74683e9187d00b608a8119003a19fc0968197001d005600581150012046417a8c0b0cf219ec8a18407012600b407885750bf60054018400b801619f406d400b83be0b7c02d8121237e01048e08593001601a403e80572645016e00481230d0604b423f816e802b4c848d7400b9816077c001800b002a05cc1178101036e06040b78009000202f404080bf014605241f38092803b101c00e809280af142c27d8c0b0cd5012e0c680c508d207540258217048e31e2025ccf708d2091c644403d822a046c3338d370cfa000c03c8c0f17f207b40a8803d005311a4047400d8b0a2642004c00d005219b43398008805300a4006805700a200a4006811f0222012c33f8001005604d405580b7013e360c08b40578012047c02840298052012c02d868300ad016e014804b001a002433f805780560652025c00d009500a60068029009719f433c80088053003401480090ce61a0c00080a1013200ac0468063026a03bc05c80af022e016c17340298002028404c800d0b9201440fb80f90052012c340867f005604d405c821d015e040c2dc80570ff21e0c37e40a3827608fc09940a188c6028405e80a2817f02fc11f813c817b1a0c015800e81470034004800316e50286001800d16e619f400440998132003433f86830011026601580aa801b00340028c0b00560264024806500e6062204cc02b18160014001800d0216065433f80990112026e03080f0813303c425e8c0b001a00ac0ca867f02aa042c002800303821914424809181f60c2418385610791022642480fb1de101ae09282450219003604c80030cfa19ec00286790f5a01ac0069033011101ae33e86790cf60244001802b01de041405b80ab07da024c0ad851f00d6102a04cc0990cfa19e416a409984460f641eb83f9000619ec107809181e2023601580ef0156086405740898056079a006d18b001a2fe2031c3e300c6001476d408580f6))) (q (q (ReplayFast.packedGroup 4 0x19c433d8003022201940098005003e04440058671000619ec33f868300da01940098c0b000a006c049815b0092074c0068ef10a3e102c285850320ae020a006c00b0cf6000c338867f0d0604440328013181601b4006859101060c04106401b80920f8c1e4859320fe02cc0df83ed0729004e03680b1080e024c011801b23a2004c026402380da101c04980b1004647440268c05047a0082011c407012618f4010824301ed008661b8e7e8037006c1f683e717ce090c618401b8032090c6cf8db117d6360c6754019987e0fa4741401387da0f9c618823d18050036005811100da02c4341867f0ce219ec0038003003200842038093001a0094026801301ae09845e1825507da386a009c40701262f2c1f683e71791003600c80210016044403686830cfe19c400380030c4241fc240859b001a2de4107802701e2000c8e8806d00161a0c33f8021080e024c088867100262f2c5e7825d09420fa467a400d8006473c0528ecf0016019400380190cf61a0c0368111004208442f380230c42078c04b837f1f8205ac2b7829d0c8a00343d081088027002c032867b0042000c31080070362006c009856f1f81009e203809301ae27cc4fa84891795008600581110d0619c433d8003181600140248020804b055c02381b104c226aa010cb49169a) (ReplayFast.packedGroup 3 0x1884006800b0cf6001494e86830cfe19c400d804d048e3a6c74180191bd210c408a84810022344a00dc07101e1005e1f184a280270034005867b000a1a0c33f800702fe004c00ac0f10d6a022c00a401382fe0634004840701260fb41f38016800b0034005867f0cf6302c0858005022a09e404d4005801619ec605800d003600fc0aa810b000a19fc00180f10026007c03086450122022200fc00d001619ec60586710d06000c08586210902063400280070d6a022c251806e8037002c3388683000619ec0068c0b0216188424080c5031a001c000806b08d226dc5558a648027302c08580430175003600586830cfe)) (q (ReplayFast.packedGroup 2 0x3433d8005253a001c0458093232a004400b845e802304a4093825f01c5003e009846300060014006800b0d0619fc338867b000e03e400881fd001e04540f9801b048e0064666401b9d26006612f9194801f101c049800f048e00847464011800a002c341867f000e0044049803b080d004600984630006) (q (ReplayFast.packedGroup 1 0x34005867b0cfe1a0c002801d04264a740038001017e028c21783e70126022c0294003800e1ad400586710d06000c310800f00120454240801308c6) (ReplayFast.packedGroup 0 0x288007001619ec33f8683001a0014001801d0002005430940018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30764 : (runProg 6 (evenMask 217) (s30764,get4 s30764 0) p30764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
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
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h84 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,Z5552,Z959,Z959⟩,⟨Z1879,Z6810,Z1879,Z1879⟩,⟨(R Z2651 u56 56),Z7599,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z174,Z3863,Z174,Z174⟩,⟨Z1191,(R Z5791 u112 112),Z1191,Z1191⟩,⟨Z2046,Z6950,Z2046,Z2046⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7822,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u16 Z358 16),Z4732,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1391 92),Z6230,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2234 107),Z7139,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1591,Z6608,Z1591,Z1591⟩,⟨(R u16 Z2450 16),Z7440,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1044 22),(R (R Z5615 u32 32) u96 96),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1939,Z6853,Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7626,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4009 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,Z6010,Z1286,Z1286⟩,⟨(R Z2074 u56 56),Z6983,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2962,Z7847,Z2962,Z2962⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4861 u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1487,Z6332,Z1487,Z1487⟩,⟨(R u107 Z2272 107),Z7197,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3191⟩,⟨⟨(R u16 Z682 16),(R Z5170 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1623 u96 96),Z6696,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2514 113),Z7470,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1112 22),(R (R (R Z5714 u32 32) u96 96) u124 124),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1973,Z6875,Z1973,Z1973⟩,⟨Z2807,Z7729,Z2807,Z2807⟩⟩,⟨⟨Z286,(R (R Z4384 u32 32) u96 96),Z286,Z286⟩,⟨Z1324,Z6070,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7015,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2999⟩,⟨⟨Z478,(R (R Z4927 u32 32) u96 96),Z478,Z478⟩,⟨Z1513,Z6416,Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z7260,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3220⟩,⟨⟨(R u16 Z778 16),(R (R Z5276 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,Z6734,Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z7488,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R Z5767 u32 32) u96 96),Z1168,Z1168⟩,⟨Z1994,Z6913,Z1994,Z1994⟩,⟨Z2839,Z7790,Z2839,Z2839⟩⟩,⟨⟨Z333,(R (R (R Z4570 u32 32) u96 96) u112 112),Z333,Z333⟩,⟨(R u92 Z1349 92),Z6134,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2212 43),Z7038,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3078 u28 28)⟩,⟨⟨(R u43 Z522 43),(R Z5059 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u22 Z1539 22),Z6530,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2335 45),Z7405,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3264⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5381 u32 32) u84 84) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6780,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7547,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5580 u112 112),Z982,Z982⟩,⟨Z1887,Z6814,Z1887,Z1887⟩,⟨Z2681,Z7603,Z2681,Z2681⟩⟩,⟨⟨Z182,Z3873,Z182,Z182⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R Z5867 u112 112) u124 124),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2050,Z6956,Z2050,Z2050⟩,⟨(R u49 Z2902 49),Z7831,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z366,(R (R Z4774 u32 32) u96 96),Z366,Z366⟩,⟨(R u92 Z1395 92),Z6300,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2238 107),Z7144,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3169⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1611,Z6630,Z1611,Z1611⟩,⟨(R u49 Z2495 49),Z7454,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z1083,(R (R Z5664 u32 32) u96 96),Z1083,Z1083⟩,⟨Z1947,Z6858,Z1947,Z1947⟩,⟨(R u22 Z2754 22),Z7631,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4082 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1301,Z6026,Z1301,Z1301⟩,⟨Z2079,Z6990,Z2079,Z2079⟩,⟨Z2978,Z7852,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4866 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1493,Z6344,Z1493,Z1493⟩,⟨(R u45 Z2300 45),Z7206,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3199⟩,⟨⟨Z696,(R (R (R Z5198 u32 32) u84 84) u96 96),Z696,Z696⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6710,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z7476,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R Z5753 u32 32) u96 96),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1981,Z6882,Z1981,Z1981⟩,⟨(R u120 Z2815 120),Z7775,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4476 u32 32) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1333 u28 28),Z6082,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2176,Z7022,Z2176,Z2176⟩,(R u107 Z3037 107)⟩,⟨⟨Z484,(R (R Z5002 u32 32) u96 96),Z484,Z484⟩,⟨Z1517,Z6426,Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z7271,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3236⟩,⟨⟨(R u16 Z784 16),(R Z5333 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1780,Z6741,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z7496,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u88 Z1177 88),(R (R Z5772 u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2006,Z6933,Z2006,Z2006⟩,⟨(R u120 Z2871 120),Z7795,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z340,(R (R (R Z4578 u32 32) u96 96) u124 124),Z340,Z340⟩,⟨Z1353,Z6156,Z1353,Z1353⟩,⟨(R u43 Z2217 43),Z7073,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z545 107),(R Z5066 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6577,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2339 45),Z7412,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3276⟩,⟨⟨(R u22 Z894 22),(R (R Z5511 u32 32) u96 96),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1850,Z6787,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7557,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R (R Z5588 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1892 45),Z6834,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),Z7612,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3878,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1266,Z5972,Z1266,Z1266⟩,⟨Z2056,Z6963,Z2056,Z2056⟩,⟨Z2942,Z7836,Z2942,Z2942⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4816 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),Z6316,(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2243 43),Z7159,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3180⟩,⟨⟨(R u45 Z628 45),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1615,Z6650,Z1615,Z1615⟩,⟨(R u113 Z2506 113),Z7458,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1093 u86 86),(R (R (R Z5669 u32 32) u96 96) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1956,Z6865,Z1956,Z1956⟩,⟨(R u120 Z2771 120),Z7703,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z247,(R (R (R Z4151 u32 32) u78 78) u96 96),Z247,Z247⟩,⟨Z1306,Z6042,Z1306,Z1306⟩,⟨(R u120 Z2087 120),Z7003,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2991⟩,⟨⟨(R u65 Z446 65),(R Z4891 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z6352,Z1499,Z1499⟩,⟨(R u45 Z2311 45),Z7218,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3204⟩,⟨⟨(R u16 Z732 16),(R (R Z5258 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1754,Z6718,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z7480,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3498⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨Z1160,(R (R (R Z5758 u32 32) u96 96) u124 124),Z1160,Z1160⟩,⟨Z1986,Z6892,Z1986,Z1986⟩,⟨(R u120 Z2819 120),Z7781,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z316,(R (R Z4556 u32 32) u96 96),Z316,Z316⟩,⟨(R u92 Z1337 92),Z6098,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2196,Z7027,Z2196,Z2196⟩,(R u107 Z3045 107)⟩,⟨⟨Z500,(R (R Z5015 u32 32) u96 96),Z500,Z500⟩,⟨Z1525,Z6438,Z1525,Z1525⟩,⟨(R u109 Z2327 109),Z7282,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3250⟩,⟨⟨(R u16 Z792 16),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u43 Z1789 43),Z6747,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z7517,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3559⟩⟩,⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨(R u88 Z1181 88),(R (R Z5777 u32 32) u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2020,Z6939,Z2020,Z2020⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7802,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z346,(R (R Z4584 u32 32) u96 96),Z346,Z346⟩,⟨Z1374,Z6176,Z1374,Z1374⟩,⟨(R u43 Z2225 43),Z7081,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1583,Z6588,Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u112 112),Z7418,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3318⟩,⟨⟨Z929,(R (R Z5542 u32 32) u96 96),Z929,Z929⟩,⟨Z1859,Z6791,Z1859,Z1859⟩,⟨Z2626,Z7563,Z2626,Z2626⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R (R Z5610 u32 32) u96 96),Z999,Z999⟩,⟨(R u109 Z1924 109),Z6849,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z7619,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,Z5996,Z1278,Z1278⟩,⟨Z2064,Z6967,Z2064,Z2064⟩,⟨Z2958,Z7842,Z2958,Z2958⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4839 u32 32) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1466,Z6325,Z1466,Z1466⟩,⟨(R u43 Z2248 43),Z7189,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3184⟩,⟨⟨(R u109 Z660 109),(R Z5157 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1619 u96 96),Z6670,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2510 113),Z7466,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1102 22),(R (R Z5709 u32 32) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1965,Z6871,Z1965,Z1965⟩,⟨(R Z2785 u86 86),Z7721,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u22 Z266 22),(R (R Z4216 u32 32) u96 96),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1314,Z6052,Z1314,Z1314⟩,⟨(R Z2097 u112 112),Z7007,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R Z2995 u124 124)⟩,⟨⟨Z466,(R Z4909 u78 78),Z466,Z466⟩,⟨Z1506,Z6400,Z1506,Z1506⟩,⟨(R u109 Z2315 109),Z7242,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3208⟩,⟨⟨(R Z773 u80 80),(R (R Z5271 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1769,Z6726,Z1769,Z1769⟩,⟨(R u49 Z2528 49),Z7484,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,(R (R Z5762 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1990,Z6903,Z1990,Z1990⟩,⟨(R u120 Z2823 120),Z7785,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z323,(R (R Z4564 u32 32) u96 96),Z323,Z323⟩,⟨(R u92 Z1345 92),Z6116,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2204,Z7032,Z2204,Z2204⟩,(R Z3074 u28 28)⟩,⟨⟨(R Z508 u78 78),(R (R Z5020 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1529,Z6498,Z1529,Z1529⟩,⟨(R u45 Z2331 45),Z7289,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),Z6758,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z7534,Z2575,Z2575⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z1186,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1186,Z1186⟩,⟨Z2038,Z6943,Z2038,Z2038⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7814,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z353,Z4616,Z353,Z353⟩,⟨(R Z1385 u28 28),Z6210,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2229 107),Z7098,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z565,(R Z5104 u78 78),Z565,Z565⟩,⟨Z1587,Z6595,Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7422,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3326⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5546 u32 32) u96 96) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1866,Z6800,Z1866,Z1866⟩,⟨Z2643,Z7586,Z2643,Z2643⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3660,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z960,Z5559,Z960,Z960⟩,⟨Z1884,Z6811,Z1884,Z1884⟩,⟨(R u120 Z2660 120),Z7600,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z176,Z3864,Z176,Z176⟩,⟨Z1192,(R Z5836 u124 124),Z1192,Z1192⟩,⟨Z2047,Z6951,Z2047,Z2047⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7823,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z360,(R (R Z4741 u32 32) u96 96),Z360,Z360⟩,⟨(R u92 Z1392 92),Z6232,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2235 107),Z7140,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1592,Z6616,Z1592,Z1592⟩,⟨(R u16 Z2453 16),Z7442,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1050 22),(R (R Z5616 u32 32) u96 96),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1943,Z6855,Z1943,Z1943⟩,⟨Z2731,Z7627,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4010 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,Z6012,Z1287,Z1287⟩,⟨(R Z2075 u56 56),Z6986,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2965,Z7848,Z2965,Z2965⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4862 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1488,Z6334,Z1488,Z1488⟩,⟨(R u107 Z2277 107),Z7198,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3193⟩,⟨⟨(R u16 Z683 16),(R (R Z5173 u78 78) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1624,Z6700,Z1624,Z1624⟩,⟨(R u113 Z2515 113),Z7473,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1113 22),(R (R Z5715 u32 32) u96 96),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1975,Z6877,Z1975,Z1975⟩,⟨(R Z2808 u56 56),Z7732,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4430 u32 32) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1325,Z6072,Z1325,Z1325⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7016,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z480,(R (R (R Z4942 u32 32) u84 84) u96 96),Z480,Z480⟩,⟨Z1514,Z6418,Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z7261,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3232⟩,⟨⟨(R u16 Z779 16),Z5278,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1775,Z6735,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z7492,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R (R Z5768 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1995,Z6915,Z1995,Z1995⟩,⟨(R u120 Z2867 120),Z7791,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z334,(R (R (R Z4571 u32 32) u96 96) u112 112),Z334,Z334⟩,⟨Z1350,Z6136,Z1350,Z1350⟩,⟨(R u43 Z2213 43),Z7068,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1552,Z6532,Z1552,Z1552⟩,⟨(R u45 Z2336 45),Z7407,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3265⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5384 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z6782,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7548,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u84 84),(R Z5584 u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1888,Z6815,Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z7604,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R (R u88 (R (R Z1248 u84 84) u86 86) 88) u96 96),Z5954,(R (R u88 (R (R Z1248 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1248 u84 84) u86 86) 88) u96 96)⟩,⟨Z2051,Z6958,Z2051,Z2051⟩,⟨(R u113 Z2924 113),Z7832,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1412,Z6306,Z1412,Z1412⟩,⟨(R u107 Z2239 107),Z7152,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3171⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5149 u32 32) u78 78) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1612,Z6634,Z1612,Z1612⟩,⟨(R u49 Z2499 49),Z7455,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1089 u86 86),(R (R Z5665 u32 32) u96 96),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1949,Z6860,Z1949,Z1949⟩,⟨(R Z2755 u56 56),Z7632,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4084 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1302,Z6028,Z1302,Z1302⟩,⟨(R u120 Z2081 120),Z6991,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2979⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z6346,Z1494,Z1494⟩,⟨(R u45 Z2306 45),Z7207,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3200⟩,⟨⟨Z724,(R (R Z5225 u32 32) u96 96),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6712,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z7477,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R Z5754 u32 32) u96 96),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1982,Z6883,Z1982,Z1982⟩,⟨(R u120 Z2816 120),Z7776,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4514 u32 32) u96 96),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 Z1334 92),Z6086,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2177,Z7023,Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨Z488,(R (R Z5012 u32 32) u96 96),Z488,Z488⟩,⟨Z1518,Z6430,Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z7274,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3237⟩,⟨⟨(R u16 Z786 16),(R (R Z5335 u84 84) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1781,Z6742,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z7497,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553⟩⟩,⟨⟨⟨Z151,Z3825,Z151,Z151⟩,⟨(R u88 Z1178 88),(R (R Z5773 u32 32) u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2012,Z6935,Z2012,Z2012⟩,⟨(R u120 Z2872 120),Z7796,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z341,(R (R (R Z4579 u32 32) u96 96) u124 124),Z341,Z341⟩,⟨Z1358,Z6160,Z1358,Z1358⟩,⟨(R u43 Z2222 43),Z7077,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z547 107),(R Z5067 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),Z6578,(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2360 109),Z7414,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u22 Z900 22),Z5515,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1853,Z6788,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7558,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R Z5598 u32 32) u96 96),Z988,Z988⟩,⟨(R u45 Z1898 45),Z6835,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),Z7613,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3879,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1267,Z5976,Z1267,Z1267⟩,⟨Z2058,Z6964,Z2058,Z2058⟩,⟨Z2946,Z7837,Z2946,Z2946⟩⟩,⟨⟨Z383,(R (R Z4828 u32 32) u96 96),Z383,Z383⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z6318,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u43 Z2244 43),Z7163,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3181⟩,⟨⟨(R u45 Z634 45),(R (R (R (R Z5154 u32 32) u78 78) u96 96) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1616,Z6654,Z1616,Z1616⟩,⟨(R u113 Z2507 113),Z7459,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1094,(R (R Z5670 u32 32) u96 96),Z1094,Z1094⟩,⟨Z1959,Z6868,Z1959,Z1959⟩,⟨(R u120 Z2772 120),Z7704,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1307,Z6044,Z1307,Z1307⟩,⟨Z2088,Z7004,Z2088,Z2088⟩,Z2992⟩,⟨⟨(R u65 Z449 65),(R Z4901 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z6368,Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z7225,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3205⟩,⟨⟨Z750,(R (R Z5268 u32 32) u96 96),Z750,Z750⟩,⟨Z1755,Z6722,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z7481,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z1161,(R (R Z5759 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1987,Z6895,Z1987,Z1987⟩,⟨(R u120 Z2820 120),Z7782,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z319,(R (R Z4558 u32 32) u96 96),Z319,Z319⟩,⟨Z1338,Z6100,Z1338,Z1338⟩,⟨Z2201,Z7029,Z2201,Z2201⟩,(R Z3047 u124 124)⟩,⟨⟨Z501,(R (R (R Z5016 u32 32) u96 96) u112 112),Z501,Z501⟩,⟨Z1526,Z6442,Z1526,Z1526⟩,⟨(R u109 Z2328 109),Z7283,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3252⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5373 u32 32) u84 84) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u43 Z1802 43),Z6749,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z7518,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨(R u88 Z1182 88),(R (R Z5778 u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2021,Z6940,Z2021,Z2021⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7803,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z347,(R (R Z4586 u32 32) u96 96),Z347,Z347⟩,⟨(R Z1381 u28 28),Z6182,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2226 107),Z7086,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5079 u78 78) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,Z6592,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7419,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3319⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5543 u32 32) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1861,Z6792,Z1861,Z1861⟩,⟨Z2628,Z7566,Z2628,Z2628⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z5611 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z6850,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z7620,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1279,Z6002,Z1279,Z1279⟩,⟨Z2067,Z6968,Z2067,Z2067⟩,⟨Z2959,Z7843,Z2959,Z2959⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4849 u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1467,Z6326,Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z7191,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3185⟩,⟨⟨(R u109 Z663 109),(R Z5159 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1620 u96 96),Z6674,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2511 113),Z7467,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1103 22),(R (R Z5710 u32 32) u96 96),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1966,Z6872,Z1966,Z1966⟩,⟨Z2787,Z7722,Z2787,Z2787⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R Z4274 u32 32) u84 84) u96 96),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1315,Z6058,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7008,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2996 u124 124)⟩,⟨⟨Z471,(R (R (R Z4911 u32 32) u78 78) u96 96),Z471,Z471⟩,⟨Z1507,Z6406,Z1507,Z1507⟩,⟨(R u109 Z2316 109),Z7244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3209⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5272 u32 32) u96 96) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1770,Z6727,Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z7485,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1165,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1165,Z1165⟩,⟨Z1991,Z6908,Z1991,Z1991⟩,⟨Z2828,Z7786,Z2828,Z2828⟩⟩,⟨⟨Z328,(R (R Z4566 u32 32) u96 96),Z328,Z328⟩,⟨(R u92 Z1346 92),Z6118,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2205,Z7033,Z2205,Z2205⟩,(R Z3075 u28 28)⟩,⟨⟨Z509,Z5021,Z509,Z509⟩,⟨(R u22 Z1536 22),Z6506,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2332 45),Z7292,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z6760,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z7535,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3574⟩⟩,⟨⟨⟨Z166,Z3860,Z166,Z166⟩,⟨Z1187,(R (R (R Z5786 u32 32) u96 96) u124 124),Z1187,Z1187⟩,⟨Z2041,Z6944,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7817,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z354,(R Z4675 u112 112),Z354,Z354⟩,⟨(R u92 Z1387 92),Z6218,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2230 107),Z7103,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5105 u32 32) u78 78) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1588,Z6597,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7435,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩,⟨⟨Z941,(R (R (R Z5548 u32 32) u96 96) u124 124),Z941,Z941⟩,⟨Z1873,Z6802,Z1873,Z1873⟩,⟨Z2648,Z7587,Z2648,Z2648⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z962,(R (R Z5578 u112 112) u124 124),Z962,Z962⟩,⟨Z1885,Z6812,Z1885,Z1885⟩,⟨(R u120 Z2666 120),Z7601,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1193,(R Z5845 u112 112),Z1193,Z1193⟩,⟨Z2048,Z6953,Z2048,Z2048⟩,⟨(R u120 Z2887 120),Z7828,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1393 92),Z6296,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2236 107),Z7141,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3153⟩,⟨⟨Z606,(R (R (R Z5138 u32 32) u78 78) u96 96),Z606,Z606⟩,⟨Z1609,Z6620,Z1609,Z1609⟩,⟨(R u16 Z2455 16),Z7443,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1068,(R (R Z5653 u32 32) u96 96),Z1068,Z1068⟩,⟨Z1944,Z6856,Z1944,Z1944⟩,⟨Z2734,Z7628,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4011 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,Z6014,Z1292,Z1292⟩,⟨Z2076,Z6987,Z2076,Z2076⟩,⟨Z2968,Z7850,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1489,Z6336,Z1489,Z1489⟩,⟨(R u45 Z2298 45),Z7200,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3195⟩,⟨⟨(R u16 Z685 16),(R (R Z5175 u78 78) u124 124),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6704,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7474,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1114 22),(R (R Z5716 u32 32) u96 96),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1976,Z6879,Z1976,Z1976⟩,⟨(R Z2809 u56 56),Z7771,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4432 u32 32) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1326,Z6074,Z1326,Z1326⟩,⟨Z2155,Z7017,Z2155,Z2155⟩,(R u43 Z3009 43)⟩,⟨⟨Z481,(R (R Z4969 u32 32) u96 96),Z481,Z481⟩,⟨Z1515,Z6420,Z1515,Z1515⟩,⟨(R u109 Z2321 109),Z7263,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3234⟩,⟨⟨(R u16 Z781 16),(R Z5305 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1778,Z6739,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7493,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1997,Z6916,Z1997,Z1997⟩,⟨(R u120 Z2868 120),Z7792,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z335,(R (R (R Z4572 u32 32) u96 96) u112 112),Z335,Z335⟩,⟨Z1351,Z6140,Z1351,Z1351⟩,⟨(R u43 Z2214 43),Z7069,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u43 Z532 43),(R Z5064 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),Z6572,(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2337 45),Z7408,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3267⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5385 u84 84) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1838,Z6784,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R Z5585 u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1889,Z6817,Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z7606,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3875,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1254,Z5956,Z1254,Z1254⟩,⟨Z2053,Z6960,Z2053,Z2053⟩,⟨(R u113 Z2928 113),Z7833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4790 u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1442 92),Z6308,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2240 107),Z7155,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3176⟩,⟨⟨Z618,(R (R (R Z5150 u32 32) u78 78) u96 96),Z618,Z618⟩,⟨Z1613,Z6638,Z1613,Z1613⟩,⟨(R u49 Z2500 49),Z7456,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1090 u86 86),(R (R Z5666 u32 32) u96 96),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1953,Z6862,Z1953,Z1953⟩,⟨(R u120 Z2762 120),Z7699,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,Z6032,Z1304,Z1304⟩,⟨Z2082,Z7001,Z2082,Z2082⟩,Z2989⟩,⟨⟨(R u65 Z437 65),Z4868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,Z6348,Z1497,Z1497⟩,⟨(R u45 Z2307 45),Z7211,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3202⟩,⟨⟨(R u16 Z729 16),(R (R Z5237 u32 32) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1731,Z6714,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z7478,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R (R Z5755 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1984,Z6886,Z1984,Z1984⟩,⟨(R u120 Z2817 120),Z7777,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z300,(R (R Z4516 u32 32) u96 96),Z300,Z300⟩,⟨(R u92 Z1335 92),Z6088,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2178,Z7024,Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨Z489,(R (R Z5013 u32 32) u96 96),Z489,Z489⟩,⟨Z1519,Z6434,Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z7277,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3241⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5342 u32 32) u84 84) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1782,Z6743,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7500,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3555⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨(R u88 Z1179 88),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2017,Z6937,Z2017,Z2017⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7797,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z343,(R (R (R Z4580 u32 32) u96 96) u124 124),Z343,Z343⟩,⟨Z1360,Z6168,Z1360,Z1360⟩,⟨(R u43 Z2223 43),Z7078,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z548 107),(R (R Z5070 u78 78) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z6582,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2361 109),Z7415,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u22 Z901 22),(R (R Z5522 u32 32) u96 96),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1856,Z6789,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7561,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R (R Z5608 u32 32) u96 96),Z992,Z992⟩,⟨(R u45 Z1899 45),Z6837,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),Z7617,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3880,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1275,Z5978,Z1275,Z1275⟩,⟨Z2060,Z6965,Z2060,Z2060⟩,⟨Z2947,Z7838,Z2947,Z2947⟩⟩,⟨⟨(R u88 Z385 88),(R Z4835 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),Z6320,(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2245 43),Z7164,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3182⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1617,Z6658,Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z7460,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1100 22),(R (R Z5671 u32 32) u96 96),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1962,Z6869,Z1962,Z1962⟩,⟨(R u120 Z2774 120),Z7714,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z262,(R Z4157 u78 78),Z262,Z262⟩,⟨Z1312,Z6046,Z1312,Z1312⟩,⟨(R u120 Z2091 120),Z7005,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R Z2993 u124 124)⟩,⟨⟨Z455,Z4903,Z455,Z455⟩,⟨Z1501,Z6384,Z1501,Z1501⟩,⟨(R u109 Z2313 109),Z7226,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3206⟩,⟨⟨Z761,(R (R Z5269 u32 32) u96 96),Z761,Z761⟩,⟨Z1756,Z6724,Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z7482,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1162,(R (R Z5760 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1988,Z6897,Z1988,Z1988⟩,⟨(R u120 Z2821 120),Z7783,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z320,(R (R Z4560 u32 32) u96 96),Z320,Z320⟩,⟨Z1340,Z6110,Z1340,Z1340⟩,⟨Z2202,Z7030,Z2202,Z2202⟩,Z3063⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5018 u32 32) u96 96) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u22 Z1527 22),Z6446,(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨Z2329,Z7286,Z2329,Z2329⟩,Z3255⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R (R (R Z5374 u32 32) u84 84) u96 96),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R u107 Z1815 107),Z6753,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z7532,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨(R u88 Z1183 88),(R (R (R (R Z5780 u32 32) u96 96) u112 112) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2022,Z6941,Z2022,Z2022⟩,⟨(R u120 Z2877 120),Z7807,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z349,(R (R Z4588 u32 32) u96 96),Z349,Z349⟩,⟨(R Z1382 u28 28),Z6198,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2227 107),Z7088,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5081 u78 78) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1585,Z6593,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7420,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3322⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5544 u32 32) u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1862,Z6795,Z1862,Z1862⟩,⟨Z2636,Z7579,Z2636,Z2636⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1014 u24 24) u28 28),(R (R (R Z5612 u32 32) u96 96) u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u109 Z1930 109),Z6851,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z7622,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1281,Z6006,Z1281,Z1281⟩,⟨(R Z2072 u56 56),Z6969,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2960,Z7844,Z2960,Z2960⟩⟩,⟨⟨Z392,(R (R Z4859 u32 32) u96 96),Z392,Z392⟩,⟨Z1471,Z6328,Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z7193,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3188⟩,⟨⟨(R u109 Z664 109),(R Z5165 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1621 u96 96),Z6676,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2512 113),Z7468,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1104 22),(R (R Z5711 u32 32) u96 96),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1967,Z6873,Z1967,Z1967⟩,⟨Z2803,Z7723,Z2803,Z2803⟩⟩,⟨⟨Z269,(R (R (R Z4276 u32 32) u84 84) u96 96),Z269,Z269⟩,⟨Z1316,Z6066,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7010,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2997⟩,⟨⟨Z475,(R Z4912 u78 78),Z475,Z475⟩,⟨Z1509,Z6413,Z1509,Z1509⟩,⟨(R u109 Z2317 109),Z7246,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3210⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5274 u32 32) u96 96) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1771,Z6730,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z7486,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,(R (R (R Z5765 u32 32) u96 96) u124 124),Z1166,Z1166⟩,⟨Z1992,Z6910,Z1992,Z1992⟩,⟨Z2831,Z7787,Z2831,Z2831⟩⟩,⟨⟨Z330,(R (R Z4568 u32 32) u96 96),Z330,Z330⟩,⟨(R u92 Z1347 92),Z6120,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2206,Z7035,Z2206,Z2206⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z510 u78 78),Z5023,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u22 Z1537 22),Z6518,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2333 45),Z7398,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3262⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5379 u32 32) u84 84) u96 96) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z6762,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z7536,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩⟩,⟨⟨⟨Z167,Z3861,Z167,Z167⟩,⟨Z1188,(R (R (R Z5787 u32 32) u96 96) u124 124),Z1188,Z1188⟩,⟨Z2043,Z6945,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7818,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4692,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1388 92),Z6220,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2232 107),Z7119,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z593,(R Z5108 u78 78),Z593,Z593⟩,⟨Z1589,Z6598,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7438,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3352⟩,⟨⟨Z944,(R (R Z5549 u32 32) u96 96),Z944,Z944⟩,⟨Z1876,Z6803,Z1876,Z1876⟩,⟨(R Z2649 u56 56),Z7597,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,(R Z5579 u112 112),Z980,Z980⟩,⟨Z1886,Z6813,Z1886,Z1886⟩,⟨(R (R Z2678 u84 84) u124 124),Z7602,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨Z1200,(R Z5846 u112 112),Z1200,Z1200⟩,⟨Z2049,Z6955,Z2049,Z2049⟩,⟨Z2893,Z7829,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z364 16),(R Z4760 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1394 92),Z6298,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2237 107),Z7142,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3158⟩,⟨⟨(R u92 Z607 92),(R Z5142 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1610,Z6628,Z1610,Z1610⟩,⟨Z2456,Z7453,Z2456,Z2456⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5663 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1946,Z6857,Z1946,Z1946⟩,⟨(R u22 Z2743 22),Z7629,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4012 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,Z6016,Z1293,Z1293⟩,⟨(R u120 Z2078 120),Z6988,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2971,Z7851,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4865 u32 32) u96 96) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z6342,Z1490,Z1490⟩,⟨(R u45 Z2299 45),Z7201,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3197⟩,⟨⟨Z688,(R (R Z5191 u78 78) u124 124),Z688,Z688⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6708,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z7475,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1115 22),Z5741,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1979,Z6880,Z1979,Z1979⟩,⟨(R Z2810 u56 56),Z7772,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4474 u32 32) u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1327,Z6078,Z1327,Z1327⟩,⟨Z2175,Z7021,Z2175,Z2175⟩,(R u43 Z3018 43)⟩,⟨⟨Z483,(R (R Z4992 u32 32) u96 96),Z483,Z483⟩,⟨Z1516,Z6422,Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z7264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3235⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5330 u32 32) u84 84) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1779,Z6740,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z7495,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u88 Z1176 88),(R (R (R Z5771 u32 32) u96 96) u124 124),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1999,Z6932,Z1999,Z1999⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7793,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z336,(R (R (R Z4577 u32 32) u96 96) u124 124),Z336,Z336⟩,⟨Z1352,Z6148,Z1352,Z1352⟩,⟨(R u43 Z2216 43),Z7071,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z542 107),(R Z5065 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1567 u86 86) u96 96),Z6574,(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u45 Z2338 45),Z7410,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3270⟩,⟨⟨Z883,(R (R Z5415 u84 84) u124 124),Z883,Z883⟩,⟨Z1849,Z6786,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7553,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z5586,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1890,Z6833,Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z7608,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1255,Z5970,Z1255,Z1255⟩,⟨Z2054,Z6962,Z2054,Z2054⟩,⟨(R u113 Z2937 113),Z7835,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,(R Z4792 u84 84),Z380,Z380⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6314,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2241 107),Z7158,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3179⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1614,Z6646,Z1614,Z1614⟩,⟨(R u49 Z2505 49),Z7457,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u86 86),(R (R (R Z5667 u32 32) u96 96) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1955,Z6863,Z1955,Z1955⟩,⟨(R u120 Z2763 120),Z7702,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1305,Z6034,Z1305,Z1305⟩,⟨(R u120 Z2085 120),Z7002,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2990⟩,⟨⟨(R u65 Z440 65),(R Z4878 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1498,Z6350,Z1498,Z1498⟩,⟨(R u45 Z2309 45),Z7214,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3203⟩,⟨⟨(R u16 Z730 16),(R (R Z5248 u32 32) u96 96),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1742,Z6716,Z1742,Z1742⟩,⟨Z2522,Z7479,Z2522,Z2522⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1159,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1159,Z1159⟩,⟨Z1985,Z6888,Z1985,Z1985⟩,⟨(R u120 Z2818 120),Z7778,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z309,(R (R Z4554 u32 32) u96 96),Z309,Z309⟩,⟨(R u92 Z1336 92),Z6094,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2195,Z7026,Z2195,Z2195⟩,(R u107 Z3044 107)⟩,⟨⟨Z499,(R (R Z5014 u32 32) u96 96),Z499,Z499⟩,⟨(R u22 Z1524 22),Z6436,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2326 109),Z7281,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3246⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1784,Z6745,Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z7513,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3557⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨(R u88 Z1180 88),(R (R (R Z5776 u32 32) u96 96) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2018,Z6938,Z2018,Z2018⟩,⟨(R u120 Z2874 120),Z7798,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z344,(R (R Z4582 u32 32) u96 96),Z344,Z344⟩,⟨Z1371,Z6174,Z1371,Z1371⟩,⟨(R u43 Z2224 43),Z7080,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u107 Z551 107),(R Z5072 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z6586,Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z7417,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩,⟨⟨Z907,(R (R Z5532 u32 32) u96 96),Z907,Z907⟩,⟨Z1858,Z6790,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7562,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R (R Z5609 u32 32) u96 96),Z993,Z993⟩,⟨(R u109 Z1918 109),Z6848,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z7618,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1276,Z5994,Z1276,Z1276⟩,⟨Z2062,Z6966,Z2062,Z2062⟩,⟨Z2949,Z7839,Z2949,Z2949⟩⟩,⟨⟨Z386,Z4836,Z386,Z386⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),Z6322,(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2247 43),Z7169,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3183⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1618,Z6660,Z1618,Z1618⟩,⟨(R u113 Z2509 113),Z7464,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1101 22),(R (R Z5708 u32 32) u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1964,Z6870,Z1964,Z1964⟩,⟨Z2777,Z7719,Z2777,Z2777⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4214 u32 32) u96 96),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1313,Z6050,Z1313,Z1313⟩,⟨(R u120 Z2094 120),Z7006,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z2994 u124 124)⟩,⟨⟨Z459,(R Z4904 u78 78),Z459,Z459⟩,⟨Z1503,Z6386,Z1503,Z1503⟩,⟨(R u109 Z2314 109),Z7239,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3207⟩,⟨⟨(R Z772 u80 80),(R (R Z5270 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,Z6725,Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z7483,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,(R (R Z5761 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1989,Z6902,Z1989,Z1989⟩,⟨(R u120 Z2822 120),Z7784,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z321,(R (R Z4562 u32 32) u96 96),Z321,Z321⟩,⟨(R u92 Z1344 92),Z6112,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2203,Z7031,Z2203,Z2203⟩,Z3073⟩,⟨⟨(R Z507 u78 78),(R (R Z5019 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u22 Z1528 22),Z6448,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2330 45),Z7288,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),Z6755,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,Z7533,Z2574,Z2574⟩,Z3570⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨(R u88 Z1184 88),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2035,Z6942,Z2035,Z2035⟩,⟨(R u120 Z2878 120),Z7811,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z352,Z4600,Z352,Z352⟩,⟨(R Z1383 u28 28),Z6206,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2228 107),Z7091,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z558 107),(R (R Z5082 u78 78) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1586,Z6594,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7421,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5545 u32 32) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1863,Z6797,Z1863,Z1863⟩,⟨Z2637,Z7584,Z2637,Z2637⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z6852,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7623,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1284,Z6008,Z1284,Z1284⟩,⟨(R Z2073 u56 56),Z6970,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨Z2961,Z7845,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4860 u32 32) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1477,Z6330,Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z7196,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3189⟩,⟨⟨(R Z665 u78 78),(R Z5166 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1622 u96 96),Z6694,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2513 113),Z7469,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1969,Z6874,Z1969,Z1969⟩,⟨Z2806,Z7728,Z2806,Z2806⟩⟩,⟨⟨Z277,(R (R Z4382 u32 32) u96 96),Z277,Z277⟩,⟨Z1317,Z6068,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7012,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z477,(R (R Z4918 u78 78) u124 124),Z477,Z477⟩,⟨Z1510,Z6414,Z1510,Z1510⟩,⟨(R u109 Z2318 109),Z7247,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211⟩,⟨⟨Z776,(R (R Z5275 u32 32) u96 96),Z776,Z776⟩,⟨Z1772,Z6733,Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z7487,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5766 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1993,Z6912,Z1993,Z1993⟩,⟨Z2833,Z7788,Z2833,Z2833⟩⟩,⟨⟨Z331,(R (R (R Z4569 u32 32) u96 96) u112 112),Z331,Z331⟩,⟨(R u92 Z1348 92),Z6133,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2210 43),Z7036,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3077 u28 28)⟩,⟨⟨(R Z511 u78 78),(R Z5024 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1538,Z6520,Z1538,Z1538⟩,⟨(R u45 Z2334 45),Z7402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5380 u32 32) u84 84) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1830 107),Z6763,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z7538,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨Z1190,(R (R Z5788 u32 32) u96 96),Z1190,Z1190⟩,⟨Z2044,Z6946,Z2044,Z2044⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7819,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z357,(R (R Z4699 u112 112) u124 124),Z357,Z357⟩,⟨(R u92 Z1389 92),Z6226,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2233 107),Z7124,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u92 Z594 92),(R (R Z5112 u78 78) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1590,Z6600,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7439,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3353⟩,⟨⟨Z958,(R (R Z5550 u32 32) u96 96),Z958,Z958⟩,⟨Z1877,Z6809,Z1877,Z1877⟩,⟨(R Z2650 u56 56),Z7598,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30764 ok30764)
