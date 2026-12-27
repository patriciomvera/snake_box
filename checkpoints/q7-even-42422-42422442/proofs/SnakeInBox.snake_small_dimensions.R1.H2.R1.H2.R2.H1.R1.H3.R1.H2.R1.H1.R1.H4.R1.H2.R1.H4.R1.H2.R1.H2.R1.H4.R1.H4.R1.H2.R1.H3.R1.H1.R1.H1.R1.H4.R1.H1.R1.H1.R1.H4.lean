import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s20785 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 99517413531813) (lf 102266124582956) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 127552744914956) (lf 35738221977629) (lf 35738221977629)) (lf 876647)) (node (node (lf 92918464454789) (lf 12483584058) (lf 92918464454789) (lf 92918464454789)) (node (lf 3959791659) (lf 7527172407557188288576) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 828743699323617300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726059)) (node (node (lf 7600770206283894702214) (lf 9372080975723843518480) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 909327) (lf 1004417075643023374) (lf 909327) (lf 909327)) (node (lf 1712209) (lf 828752495416639524) (lf 1712209) (lf 1712209)) (lf 13724936101521842143284)) (node (node (lf 3691192343) (lf 7600815249972386922526) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025317) (lf 1071984269629177960) (lf 134702591025317) (lf 134702591025317)) (lf 1630359) (lf 3350935))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 9371765743541136310324) (lf 127005875314855) (lf 127005875314855)) (node (lf 532511) (lf 8707655913298387664908) (lf 532511) (lf 532511)) (lf 7315726437)) (node (node (lf 2885787659) (lf 17047249022) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 9298086866831360507980) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 11140562982) (lf 1663051) (lf 1663051)) (lf 16980484325)) (node (node (lf 10035244958226898321416) (lf 7600878297068635340824) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751766673) (lf 14966980688) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448465) (lf 8707691956389057855526) (lf 14027448465) (lf 14027448465)) (lf 17114783975)) (node (node (lf 10330573028832560988168) (lf 9371765731446508404766) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107986675685277846) (lf 9127297032) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 761931) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 123157382692916) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187618913452080) (lf 6272631653468280750094) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443547813)) (node (node (lf 42333143932933) (lf 7084306408210998558736) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 1004380791356112904) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 127555160834096) (lf 59928820162573) (lf 59928820162573)) (lf 17114718443)) (node (node (lf 936845489248239752) (lf 819747494782369820) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133603213631667) (lf 1004399485067329574) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 8781713122063677227050) (lf 1728659) (lf 1728659)) (lf 17114816699)) (node (node (lf 10671579275) (lf 123155906297886) (lf 10671579275) (lf 10671579275)) (node (lf 101717107974297) (lf 765686707470549000) (lf 101717107974297) (lf 101717107974297)) (lf 1663131) (lf 3162407))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 123157516910646) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111478853765) (lf 93468420816916) (lf 117111478853765) (lf 117111478853765)) (lf 1621353597059760168)) (node (node (lf 918828891648401546) (lf 9371783738148436525072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485355) (lf 1004396184787566604) (lf 7449485355) (lf 7449485355)) (node (lf 8707854109071898083468) (lf 129755526299716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1908945)) (node (node (lf 117108257235091) (lf 12482723868) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286629) (lf 1004417077924724784) (lf 33538930286629) (lf 33538930286629)) (node (lf 729111) (lf 1098979471933276216) (lf 729111) (lf 729111)) (lf 17114783983)) (node (node (lf 999886538786652302) (lf 7527172394363048755240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178115550791936065562) (lf 1062924286098374664) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16980353229) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 7600959372857044434988) (lf 125906229469349) (lf 125906229469349)) (node (lf 33538661785629) (lf 738667308729532428) (lf 33538661785629) (lf 33538661785629)) (lf 1925349)) (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167022219) (lf 109964048269376) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 93469494558756) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610)) (node (node (lf 927828394254614662) (lf 6641539518842936737816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 14966489108) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 1062939679261163556) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461525)) (node (node (lf 10268893319) (lf 6715389548831227346974) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319140) (lf 6124949611188743929864) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6510288981) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 9371783757939645825076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523309111) (lf 8707691942095406694412) (lf 8523309111) (lf 8523309111)) (lf 7852630117)) (node (node (lf 13624254603) (lf 9371630615761105649680) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 9371900865823608832078) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 96768432144426) (lf 13893214411) (lf 13893214411)) (lf 16980484269)) (node (node (lf 10035389090457605734408) (lf 105563317338136) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460905) (lf 1004393987374891044) (lf 12953460905) (lf 12953460905)) (node (lf 15101206733) (lf 1071947978161750054) (lf 15101206733) (lf 15101206733)) (lf 2056315)) (node (node (lf 828746454143238280) (lf 9371783745845017919518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 134149546344456) (lf 1515577) (lf 1515577)) (lf 614427) (lf 3391773))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 102266795671606) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 765690006005432334) (lf 614467) (lf 614467)) (lf 7449944167)) (node (node (lf 81000834017453136398098442) (lf 8264898028930557345808) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 1004396184519131144) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 12348522552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718415)) (node (node (lf 7748434236364146507923) (lf 11274616860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 1044957720237375526) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762089264516544363790356) (lf 882802288551755824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 33537051025421) (lf 94569274638376) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115288703145) (lf 9002776794681489833992) (lf 106115288703145) (lf 106115288703145)) (lf 6510321741) (lf 3211569))) (node (node (node (lf 40133852209159) (lf 10940039198) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121808009) (lf 9298023806540972556346) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 9932603412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621353596925313064)) (node (node (lf 43431850270727) (lf 8265006115321614434320) (lf 43431850270727) (lf 43431850270727)) (node (lf 401423) (lf 1004410478438940684) (lf 401423) (lf 401423)) (node (lf 100948774286038799349235726) (lf 747687702123823140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679219)) (node (node (lf 117110136316053) (lf 13422362652) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 1099000916437008432) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 1062963868517138492) (lf 974871) (lf 974871)) (lf 2089185)) (node (node (lf 417827) (lf 109962437656616) (lf 417827) (lf 417827)) (node (lf 137451504287914) (lf 8781713103371979554824) (lf 137451504287914) (lf 137451504287914)) (lf 778271) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 8265060173910305767468) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 95509714830349899919687724) (lf 747674507984289804) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1990887)) (node (node (lf 6198790635083801870468) (lf 13690830883) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 9371873836529263165504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 11006345252) (lf 128106595131529) (lf 128106595131529)) (lf 13429788191944845590572)) (node (node (lf 44531361898509) (lf 6641602569237720039448) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 14966620196) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 8707908128071660404772) (lf 44535388905489) (lf 44535388905489)) (lf 1135041812513980596)) (node (node (lf 10671546503) (lf 9371720695450234617886) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 630578718649188360) (lf 1499191) (lf 1499191)) (lf 6510288921) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (node (lf 450591) (lf 1062926485121630220) (lf 450591) (lf 450591)) (lf 6778560549)) (node (node (lf 11476885643) (lf 900799095143366672) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 123159530176596) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 107763548586026) (lf 13893197963) (lf 13893197963)) (lf 9298226494919463764140)) (node (node (lf 114908697059465) (lf 116558433779736) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 122606552842276) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 7674638261661448142890) (lf 14027399313) (lf 14027399313)) (lf 8523833403)) (node (node (lf 972878684850667656) (lf 109961766567966) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558553) (lf 8707601867903835865096) (lf 35737953558553) (lf 35737953558553)) (lf 1810635) (lf 3522845))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31339370061833) (lf 9371810780636921724982) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 8707655914397899292686) (lf 1613893) (lf 1613893)) (lf 16577798375)) (node (node (lf 112711552835723) (lf 6862999522521609830416) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 1044957718224109576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793800333) (lf 134152767569976) (lf 121509793800333) (lf 121509793800333)) (lf 16040960177)) (node (node (lf 15944596496389) (lf 864790088797028380) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638579237) (lf 1004399485335765034) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 1071953475719888944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088513050675347516)) (node (node (lf 10478164998020038606868) (lf 9297978760649094119464) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992488) (lf 8560081958509419560968) (lf 864792845495992488) (lf 864792845495992488)) (lf 6241820701) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 12080021539) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 9298077849736501100602) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302198343) (lf 6789140490831622602772) (lf 5302198343) (lf 5302198343)) (lf 15638241449)) (node (node (lf 5301723143) (lf 9298059812248247402512) (lf 5301723143) (lf 5301723143)) (node (lf 2886000655) (lf 1099000914021089292) (lf 2886000655) (lf 2886000655)) (node (lf 114912858267791) (lf 8560054952304818077732) (lf 114912858267791) (lf 114912858267791)) (lf 2007157)) (node (node (lf 954862087250813074) (lf 14227767324) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325524299797) (lf 1071979319209607224) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777815) (lf 1071986461069115452) (lf 1777815) (lf 1777815)) (lf 2072769)) (node (node (lf 1466531) (lf 123156577386536) (lf 1466531) (lf 1466531)) (node (lf 1126002723126591642) (lf 90169349013516) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1826975) (lf 3490125)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 8523358267) (lf 8707628891700623392780) (lf 8523358267) (lf 8523358267)) (lf 1925283)) (node (node (lf 7379454317793767399558) (lf 14228676692) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350187) (lf 139650862661696) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 134151425392676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726093)) (node (node (lf 26939175837705) (lf 98966247473176) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 14966784056) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858317001) (lf 792724797909237798) (lf 114912858317001) (lf 114912858317001)) (lf 8523800679)) (node (node (lf 31337759285257) (lf 6863008537417445982238) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 90169080578056) (lf 135802102669479) (lf 135802102669479)) (lf 14564368537) (lf 3408145))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 113261777895476) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581121) (lf 9529950222) (lf 1581121) (lf 1581121)) (lf 15638241445)) (node (node (lf 15944059559941) (lf 6346391609265000529936) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723173) (lf 138553498501216) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 134151828045866) (lf 42336231399437) (lf 42336231399437)) (lf 8523735143)) (node (node (lf 792713258540826760) (lf 774706000279355420) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133602945179827) (lf 1062972118612672548) (lf 133602945179827) (lf 133602945179827)) (node (lf 680003) (lf 1062942977796046890) (lf 680003) (lf 680003)) (lf 16980599019)) (node (node (lf 1946378259) (lf 9298086841542593069086) (lf 1946378259) (lf 1946378259)) (node (lf 35737953443865) (lf 6789149491433807593480) (lf 35737953443865) (lf 35737953443865)) (lf 1826971) (lf 3195173))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 9298077847537477845046) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 1062927584633257998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927)) (node (node (lf 112711552835717) (lf 100065222246416) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 1004384090159480844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8117504253868195217548) (lf 15838576700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941737)) (node (node (lf 46731190509573) (lf 837769590141796380) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325524299827) (lf 1062972119015325738) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 936849882932019256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549869)) (node (node (lf 999886538786652302) (lf 9371783751342576058408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1531963) (lf 8560117987306438590472) (lf 1531963) (lf 1531963)) (lf 15101305045) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 7674638249566820237332) (lf 15503794375) (lf 15503794375)) (lf 7449976939)) (node (node (lf 113810124972175) (lf 116557896908816) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436175) (lf 1004396184921784334) (lf 7449436175) (lf 7449436175)) (node (lf 8191291231262545068174) (lf 8707655926492527198244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329300533)) (node (node (lf 1237015) (lf 6715371534432717832222) (lf 1237015) (lf 1237015)) (node (lf 134702591025331) (lf 129757338239036) (lf 134702591025331) (lf 134702591025331)) (lf 1827015) (lf 3162371)) (node (node (lf 88255274414894044227608610) (lf 98967589650476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504349) (lf 101164465455116) (lf 33539064504349) (lf 33539064504349)) (lf 1585320401457348696) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 9371783753541599313964) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723839311925) (lf 129751768203276) (lf 68723839311925) (lf 68723839311925)) (lf 942183)) (node (node (lf 110510650499205) (lf 12482797626) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 7600959383852160712768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 9002839851673342902292) (lf 1646665) (lf 1646665)) (lf 16040943787)) (node (node (lf 927820697673220230) (lf 756688302966538264) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142328842870677880846) (lf 1044957718626762766) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 44535523156041) (lf 9002839860469435924516) (lf 44535523156041) (lf 44535523156041)) (lf 139104664576213)) (node (node (lf 3691241495) (lf 92369580261406) (lf 3691241495) (lf 3691241495)) (node (lf 134702591025301) (lf 1071986468652433516) (lf 134702591025301) (lf 134702591025301)) (lf 2023575) (lf 3547567))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 127005875298439) (lf 7084387492795500675124) (lf 127005875298439) (lf 127005875298439)) (node (lf 1040449) (lf 828739301277106188) (lf 1040449) (lf 1040449)) (lf 7852597349)) (node (node (lf 9597722763) (lf 5829855753602429288464) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 116561923440716) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 114360350015526) (lf 5302231115) (lf 5302231115)) (lf 15906676941)) (node (node (lf 10035389073414974177288) (lf 100065759117336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953460909) (lf 15571083368) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 936839987327369254) (lf 123709085556937) (lf 123709085556937)) (lf 17114783927)) (node (node (lf 10330573028832560971784) (lf 7084387480700872769566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076626847213796245654) (lf 114358336749576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1007709) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 138550545711156) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953526449) (lf 738668408241160206) (lf 12953526449) (lf 12953526449)) (lf 15369543845)) (node (node (lf 42334217805837) (lf 7379454313390888255504) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 14966390792) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 129754184122416) (lf 59928551661581) (lf 59928551661581)) (lf 16040943823)) (node (node (lf 3422724115) (lf 864783491727163420) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 1004400584578973734) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 828759092486406192) (lf 1744981) (lf 1744981)) (lf 16846315707)) (node (node (lf 12550660251) (lf 138549069316126) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719529) (lf 7231889363602151653384) (lf 106115288719529) (lf 106115288719529)) (lf 2056347) (lf 3326247))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 138550679928886) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377247941) (lf 96766955749396) (lf 125908377247941) (lf 125908377247941)) (lf 13282128667113555558440)) (node (node (lf 918828891447050372) (lf 7379562399781945344016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401447) (lf 1004399483322499084) (lf 401447) (lf 401447)) (node (lf 1695823) (lf 127557308317776) (lf 1695823) (lf 1695823)) (lf 1908913)) (node (node (lf 117110136283283) (lf 12885426204) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 1044957720908464176) (lf 33538930286613) (lf 33538930286613)) (node (lf 680007) (lf 8781713129760258621496) (lf 680007) (lf 680007)) (lf 1148555360443678942)) (node (node (lf 303139) (lf 7600959370658021179432) (lf 303139) (lf 303139)) (node (lf 102816351084699) (lf 1071931485487333384) (lf 102816351084699) (lf 102816351084699)) (lf 794719) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 8265042159511796252716) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570810925) (lf 8707601870102859120652) (lf 68723570810925) (lf 68723570810925)) (lf 1990885)) (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (node (lf 837764100167843978) (lf 112163071557696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 96768029491236) (lf 57729796874249) (lf 57729796874249)) (lf 1941613)) (node (node (lf 1187857) (lf 86871619387416) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 1004392886789505044) (lf 3288702993) (lf 3288702993)) (node (lf 44535523123217) (lf 1071946878650122276) (lf 44535523123217) (lf 44535523123217)) (lf 139104664330421)) (node (node (lf 12282175639) (lf 6862963501421172195358) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296319124) (lf 6272523563778688778248) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 5973385289) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 7822284277342989189172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 483359) (lf 9002839847275296391180) (lf 483359) (lf 483359)) (lf 7315693637)) (node (node (lf 10403045515) (lf 711647907975233552) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 123159127523406) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 97867943788586) (lf 15772262603) (lf 15772262603)) (lf 15906480301)) (node (node (lf 79724190736521) (lf 109961363914776) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879653521) (lf 1004396186398179364) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556881) (lf 8781587019075087368230) (lf 123709085556881) (lf 123709085556881)) (lf 8523849851)) (node (node (lf 972861642219094152) (lf 7600923336363444011038) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 6272631650169745866760) (lf 35737953558581) (lf 35737953558581)) (lf 1007643) (lf 3440925))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 9371783759039157452854) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 8707628892800135020558) (lf 1614019) (lf 1614019)) (lf 7047274535)) (node (node (lf 81000834017453136196747268) (lf 92368640737296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 1004399483054063624) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 114361557975096) (lf 130305886871693) (lf 130305886871693)) (lf 1144045712696983758)) (node (node (lf 1220629) (lf 819749693805658140) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 1062972118746890278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 936845484885508144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727732084797)) (node (node (lf 33537050976269) (lf 98967321215016) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288703129) (lf 6789194527430081380360) (lf 106115288703129) (lf 106115288703129)) (lf 8389402717) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 13087522846) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 9371810782835944980538) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 114359142055956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257865)) (node (node (lf 2080514063) (lf 105562780467216) (lf 2080514063) (lf 2080514063)) (node (lf 909361) (lf 1044957718492545036) (lf 909361) (lf 909361)) (node (lf 100949364644900102929465358) (lf 6494019616045590200356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846332147)) (node (node (lf 117110136283269) (lf 13690830876) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864341) (lf 122607895019576) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 1071971067906097212) (lf 1827033) (lf 1827033)) (lf 2089153)) (node (node (lf 1351843) (lf 8265060171711282511912) (lf 1351843) (lf 1351843)) (node (lf 137451504287898) (lf 78074720927756) (lf 137451504287898) (lf 137451504287898)) (lf 1843423) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 112161729380396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362559543) (lf 8560036924712169029644) (lf 4362559543) (lf 4362559543)) (lf 1892547)) (node (node (lf 7379382255801213173892) (lf 13690830915) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 116561118134336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906121) (lf 114360215797796) (lf 128107668906121) (lf 128107668906121)) (lf 13429720636300764741676)) (node (node (lf 26939175854089) (lf 7379472332187444281368) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 14966636582) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 8781713118765142343716) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513849524)) (node (node (lf 12282224791) (lf 6862999530218191224862) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 8559919828922833928200) (lf 31339772796967) (lf 31339772796967)) (lf 5973286937) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 9371846808334429126708) (lf 31338833174565) (lf 31338833174565)) (node (lf 1040439) (lf 1071933684510588940) (lf 1040439) (lf 1040439)) (lf 15906709733)) (node (node (lf 13624500363) (lf 927820693310242832) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 138552693194836) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 114360618450986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999)) (node (node (lf 97316510998665) (lf 123155503644696) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 1004410480049553444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206673) (lf 8707655929791062081578) (lf 15101206673) (lf 15101206673)) (lf 8255332411)) (node (node (lf 972878684850651272) (lf 112160789856286) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339772715033) (lf 9002749773083725561864) (lf 31339772715033) (lf 31339772715033)) (lf 2056413) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 109963377180726) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 9002803819577788989454) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831)) (node (node (lf 95117487743109) (lf 98965710602256) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 1062972116733624328) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 13153894460) (lf 130305886822541) (lf 130305886822541)) (lf 1958121)) (node (node (lf 29139004497941) (lf 12080021532) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 1004403883382341674) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117540287063797563540) (lf 828760191998033970) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020088513050675216444)) (node (node (lf 10478164998020038606860) (lf 9371765736944066543656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495992472) (lf 801715504489578504) (lf 864792845495992472) (lf 864792845495992472)) (lf 8389369933) (lf 3244349))) (node (node (node (lf 79790579942186610048679940) (lf 12080930868) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 113262180548666) (lf 128105521160329) (lf 128105521160329)) (node (lf 6912860231) (lf 738671706776043540) (lf 6912860231) (lf 6912860231)) (lf 15638012073)) (node (node (lf 5301854223) (lf 112159850332176) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 14966439950) (lf 7449436199) (lf 7449436199)) (node (lf 113813078204559) (lf 8707628904894762926116) (lf 113813078204559) (lf 113813078204559)) (lf 68727329415253)) (node (node (lf 7822230218758660702340) (lf 15033171996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 107757710114876) (lf 64324987297813) (lf 64324987297813)) (lf 1728711) (lf 16980385985)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 91268860657676) (lf 35738222026805) (lf 35738222026805)) (lf 1843297) (lf 3359055)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 3691323431) (lf 138550008840236) (lf 3691323431) (lf 3691323431)) (node (lf 532535) (lf 6789194529629104635916) (lf 532535) (lf 532535)) (lf 1990851)) (node (node (lf 7379454317793767399556) (lf 15033983072) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131661) (lf 113263120072776) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 93469628776486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726061)) (node (node (lf 44531361882121) (lf 9297969744653746339864) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766697) (lf 679996) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448525) (lf 8560081975002093977638) (lf 14027448525) (lf 14027448525)) (lf 8523800631)) (node (node (lf 10330428896601853558792) (lf 7084369466302363254814) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 93467615510536) (lf 100617327796375) (lf 100617327796375)) (lf 15101272265) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 9371873829932193398836) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362575929) (lf 114358739402766) (lf 4362575929) (lf 4362575929)) (lf 16443613413)) (node (node (lf 24740957921293) (lf 7084261372214724771856) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 139653010145376) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 101166881374256) (lf 59928551710733) (lf 59928551710733)) (lf 7449927759)) (node (node (lf 7674638247921714299016) (lf 810734797835190300) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816485367955) (lf 1071979317867429924) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 1071950177185005610) (lf 1745107) (lf 1745107)) (lf 16980598971)) (node (node (lf 1946378251) (lf 116558836432926) (lf 1946378251) (lf 1946378251)) (node (lf 11511025036863824265240) (lf 747672308961034248) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 2056403) (lf 3227941))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 113261912113206) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 1071934784022216718) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959)) (node (node (lf 774698310208405636) (lf 9371765723749927010320) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686631) (lf 14966423564) (lf 3288686631) (lf 3288686631)) (node (lf 8707800064226900869260) (lf 15972810812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906709681)) (node (node (lf 46732801187861) (lf 864791188308672540) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1071979318270083114) (lf 29140480991253) (lf 29140480991253)) (node (lf 729171) (lf 1044936275599523896) (lf 729171) (lf 729171)) (lf 1139548161054703836)) (node (node (lf 122056462254230) (lf 8265006128515753967656) (lf 122056462254230) (lf 122056462254230)) (node (lf 4094124083) (lf 882780298319200264) (lf 4094124083) (lf 4094124083)) (lf 15101305037) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 9002803822876323872788) (lf 13490512007) (lf 13490512007)) (lf 7315742795)) (node (node (lf 113810124955787) (lf 123154966773776) (lf 113810124955787) (lf 113810124955787)) (node (lf 319503) (lf 1004399483456716814) (lf 319503) (lf 319503)) (node (lf 8781650092566125297806) (lf 6789203550022498926628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727329169461)) (node (node (lf 1677910035) (lf 6862945487022662680606) (lf 1677910035) (lf 1677910035)) (node (lf 99517816152213) (lf 1062972120760156228) (lf 99517816152213) (lf 99517816152213)) (lf 2023647) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 9371756731943835041836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064438813) (lf 9395732492) (lf 33539064438813) (lf 33539064438813)) (lf 1585320401457348688) (lf 3424597))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 105564659515436) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221912093) (lf 6272631652368769122316) (lf 35738221912093) (lf 35738221912093)) (lf 106994141370981130044981282)) (node (node (lf 92919001325701) (lf 13087752250) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 7822320312737077985344) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 1098959680723976212) (lf 57729796874309) (lf 57729796874309)) (lf 16846250155)) (node (node (lf 927828394321764490) (lf 10200776728) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450033) (lf 1062972117136277518) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 936838887815741476) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576181)) (node (node (lf 10268893331) (lf 9371702681051725103134) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 1099008066416705644) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002143725928598) (lf 3358983))) (node (node (node (lf 1409359877) (lf 3260781) (lf 1409359877) (lf 1409359877)) (node (lf 819747502366670982) (lf 102266661453876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8523358239) (lf 7231952416195958210572) (lf 8523358239) (lf 8523358239)) (lf 7047258181)) (node (node (lf 10403029131) (lf 83572547584016) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 139651667968076) (lf 33538124898317) (lf 33538124898317)) (node (lf 7181279307) (lf 127554489745446) (lf 7181279307) (lf 7181279307)) (lf 15906676909)) (node (node (lf 10035389090457605750796) (lf 9297978751853001097240) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 15839518828) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1044926379994873894) (lf 14027432137) (lf 14027432137)) (lf 16577781943)) (node (node (lf 119307280490633) (lf 102265185058846) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107986675685179542) (lf 127552476479496) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 761883) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 139650057355316) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953518256) (lf 8707601871202370748430) (lf 12953518256) (lf 12953518256)) (lf 9003074085041038983332)) (node (node (lf 81000833945388945089052676) (lf 7527028265980833103888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1004392885984198664) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 11945869362) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718439)) (node (node (lf 10403094675) (lf 900812289282998300) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 1004403883113906214) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 8560118009296671146032) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 12550627475) (lf 139648580960286) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719513) (lf 8560054936911655288840) (lf 106115288719513) (lf 106115288719513)) (lf 9224371956932425629850) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 1335324) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160359) (lf 139650191573046) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 97866467393556) (lf 117111747289221) (lf 117111747289221)) (lf 13282128667113555558440)) (node (node (lf 918828891648401540) (lf 7527136352371890192400) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288653839) (lf 1004403881369075724) (lf 3288653839) (lf 3288653839)) (node (lf 61028331806735) (lf 129756331606096) (lf 61028331806735) (lf 61028331806735)) (lf 1712305)) (node (node (lf 99516071190661) (lf 1135012667535654940) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524332597) (lf 1062972119417978928) (lf 64325524332597) (lf 64325524332597)) (node (lf 974919) (lf 1044942872669356092) (lf 974919) (lf 974919)) (lf 2089213)) (node (node (lf 319523) (lf 7822320299542938452008) (lf 319523) (lf 319523)) (node (lf 138001260109995) (lf 1098953083654209544) (lf 138001260109995) (lf 138001260109995)) (lf 778319) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 109962706092076) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 6494001588452941152268) (lf 68723570810909) (lf 68723570810909)) (lf 1876163)) (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578930204834) (lf 8265069192104676802624) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877828) (lf 97867541135396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68726792478797)) (node (node (lf 9346855575561) (lf 9297870665461944008728) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 1004399483859370004) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412305) (lf 1098968476816998436) (lf 53331750412305) (lf 53331750412305)) (lf 134705544077493)) (node (node (lf 10671546515) (lf 7600833264370896437278) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 6493884492663606050824) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 5973385241) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 105565196386356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1040443) (lf 936825693676208140) (lf 1040443) (lf 1040443)) (lf 7315693605)) (node (node (lf 11476787339) (lf 756683904920027152) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 138552290541646) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 101166478721066) (lf 13758980235) (lf 13758980235)) (lf 139104127590573)) (node (node (lf 97316511015053) (lf 112160387203096) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 1004399484933111844) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 8781713119864653971494) (lf 14027432081) (lf 14027432081)) (lf 8389615723)) (node (node (lf 972878684850667668) (lf 105563719991326) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813337) (lf 6567779555349635563528) (lf 31339772813337) (lf 31339772813337)) (lf 104576584825608356753915930) (lf 3473693))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 8265006136212335362102) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 792711603769704462) (lf 1630403) (lf 1630403)) (lf 7449927719)) (node (node (lf 81000834017453136398098436) (lf 7600833256674315042832) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 1004403881100640264) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 127555697705016) (lf 130306155323589) (lf 130306155323589)) (lf 16040960233)) (node (node (lf 15944596496403) (lf 11543085084) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 1071979318001647654) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 1044931877553012784) (lf 134705007206549) (lf 134705007206549)) (lf 68727329366077)) (node (node (lf 10478020865789331144716) (lf 8264961092519480180776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101716973658265) (lf 792708305234821128) (lf 101716973658265) (lf 101716973658265)) (lf 6510321693) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 13087604776) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 109963645616186) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 129752305074196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257833)) (node (node (lf 43432789811215) (lf 9371810759746200797200) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485327) (lf 1062972117002059788) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929432590) (lf 765702100633337892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662515)) (node (node (lf 810731505810817156) (lf 1008919572671741980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1044957721445335096) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777863) (lf 1062977062656868412) (lf 1777863) (lf 1777863)) (lf 17114603713)) (node (node (lf 1368227) (lf 112161460944936) (lf 1368227) (lf 1368227)) (node (lf 137451504222362) (lf 639588116927201292) (lf 137451504222362) (lf 137451504222362)) (lf 1827023) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 8265069181109560524844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532539) (lf 6494019602851450667020) (lf 532539) (lf 532539)) (lf 1990891)) (node (node (lf 7379454313395251101828) (lf 13691805772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 127554355527716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13429788191944442740780)) (node (node (lf 44531361898505) (lf 94568200896536) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 14966669354) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 765703200144965670) (lf 53331750363153) (lf 53331750363153)) (lf 1135041811574325428)) (node (node (lf 12282159239) (lf 98966650126366) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 639585917903945736) (lf 101717107957927) (lf 101717107957927)) (lf 15101272277) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 112162266251316) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523276319) (lf 90169483231246) (lf 8523276319) (lf 8523276319)) (lf 16443580645)) (node (node (lf 1155085) (lf 9663905808) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 139652204838996) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 127554758180906) (lf 1679437) (lf 1679437)) (lf 8523735147)) (node (node (lf 114908697043081) (lf 138548666662936) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619602099) (lf 1004417077119418404) (lf 102816619602099) (lf 102816619602099)) (node (lf 8265082710607389065360) (lf 936842186350624810) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114833147)) (node (node (lf 1269787) (lf 9298077834343338311710) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 6272640657369000624136) (lf 35737953542169) (lf 35737953542169)) (lf 1810587) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 9371846809433940754486) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 936826793187835918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047)) (node (node (lf 112709673787525) (lf 9297969740255699828752) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 1071979315988381704) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306960629901) (lf 13959299132) (lf 130306960629901) (lf 130306960629901)) (lf 1958097)) (node (node (lf 46731190542357) (lf 1135006070465789980) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 122606955495466) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406036) (lf 9002839868166017318962) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14020088513050138345532)) (node (node (lf 10478164998020038557708) (lf 7084387486198430908456) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 833265998702641304) (lf 9002812823478508863496) (lf 833265998702641304) (lf 833265998702641304)) (lf 6241755165) (lf 3277117))) (node (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 9298086856935755857978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302181895) (lf 9002749779680795328532) (lf 5302181895) (lf 5302181895)) (lf 1049465172316979368)) (node (node (lf 87420906365067) (lf 9298077826646756917264) (lf 87420906365067) (lf 87420906365067)) (node (lf 352271) (lf 1004392886386851854) (lf 352271) (lf 352271)) (node (lf 131405532684431) (lf 792723698397610020) (lf 131405532684431) (lf 131405532684431)) (lf 68727329415221)) (node (node (lf 954862087049461892) (lf 16912449564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 122609505796156) (lf 101716973740197) (lf 101716973740197)) (lf 2023635) (lf 1843393)) (node (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026781) (lf 93467883945996) (lf 35738222026781) (lf 35738222026781)) (lf 12986944728738600517712) (lf 3457359)))) (node (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 139649520484396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362526751) (lf 792710504258076684) (lf 4362526751) (lf 4362526751)) (lf 8929278100447367282850)) (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 138551887888456) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 96768163708966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127639725)) (node (node (lf 44533509398541) (lf 7379517368183718068248) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 1826876) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858316945) (lf 828753594928267302) (lf 114912858316945) (lf 114912858316945)) (lf 17114783987)) (node (node (lf 10330573011789929414664) (lf 7822239229252087496734) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 828762948696850582) (lf 96766150443016) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101272217) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 116560312827956) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575921) (lf 129751902421006) (lf 4362575921) (lf 4362575921)) (lf 15906676901)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723149) (lf 139654889193596) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162629) (lf 11811651632) (lf 59928820162629) (lf 59928820162629)) (lf 8523735119)) (node (node (lf 936845489248256140) (lf 927828389891653660) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 133603213615283) (lf 1099000915631702052) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 8707800044979138199594) (lf 1728707) (lf 1728707)) (lf 17114816755)) (node (node (lf 3959660571) (lf 9298113863140357341214) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719541) (lf 8560036922513145774088) (lf 106115288719541) (lf 106115288719541)) (lf 1728667) (lf 3309861))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 116560447045686) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 90169885884436) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266164902)) (node (node (lf 918813498284261508) (lf 7379535378184181071888) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401451) (lf 1004392886252634124) (lf 401451) (lf 401451)) (node (lf 8707854109071898132620) (lf 16375513148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941713)) (node (node (lf 83418980840614172431630340) (lf 12214255644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 1004403883784994864) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 1062950674377441336) (lf 729159) (lf 729159)) (lf 2089087)) (node (node (lf 122056462254222) (lf 105564391079976) (lf 122056462254222) (lf 122056462254222)) (node (lf 4094124075) (lf 936823494652952584) (lf 4094124075) (lf 4094124075)) (lf 14832804045) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 864793393975787578) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 801722101559345172) (lf 15503843527) (lf 15503843527)) (lf 7315742763)) (node (node (lf 113810124955783) (lf 138548129792016) (lf 113810124955783) (lf 113810124955783)) (node (lf 909351) (lf 1004403881503293454) (lf 909351) (lf 909351)) (node (lf 8781650092566125265038) (lf 801730897652367396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13724936101522781798452)) (node (node (lf 2080579607) (lf 7084306415907579953182) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573477) (lf 1099000917779185732) (lf 134702322573477) (lf 134702322573477)) (lf 1826967) (lf 3293443)) (node (node (lf 88255274414891845003001860) (lf 100067101294636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860077) (lf 107761535320076) (lf 68723570860077) (lf 68723570860077)) (lf 1013431976714764496) (lf 3359067))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 7527172396562072010796) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311901) (lf 6493992581253686394892) (lf 68723839311901) (lf 68723839311901)) (lf 1892581)) (node (node (lf 110511187370117) (lf 12885426211) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 8265042170506912530496) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 91270471270436) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187)) (node (node (lf 927828394321764486) (lf 1134990677302804504) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288703017) (lf 1071979316391034894) (lf 3288703017) (lf 3288703017)) (node (lf 44535523155985) (lf 1044925280483246116) (lf 44535523155985) (lf 44535523155985)) (lf 134706483601589)) (node (node (lf 10671562903) (lf 6641602572536254922782) (lf 10671562903) (lf 10671562903)) (node (lf 828761849185206420) (lf 76974940848136) (lf 828761849185206420) (lf 828761849185206420)) (lf 1777753) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999074) (lf 9297996781644673400884) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 483383) (lf 7674674273965792755724) (lf 483383) (lf 483383)) (lf 7047258149)) (node (node (lf 11476770955) (lf 9297843639466133225488) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 9372081008709192351820) (lf 59927477723179) (lf 59927477723179)) (node (lf 99740291179273090748661770) (lf 129753513033766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980484301)) (node (node (lf 10035389090457605750792) (lf 102264782405656) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751733905) (lf 15973736558) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724066449) (lf 1062940778772791334) (lf 114912724066449) (lf 114912724066449)) (lf 1144050111280365750)) (node (node (lf 119309428007049) (lf 9297996769550045495326) (lf 119309428007049) (lf 119309428007049)) (node (lf 1107986125593821334) (lf 129751499767816) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1007691) (lf 3375389))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 9372080995515052818484) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 747675607495917582) (lf 565315) (lf 565315)) (lf 1892455)) (node (node (lf 81000834017446539126980612) (lf 7600815242275805528080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1004393985495842824) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 129754318340146) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911055)) (node (node (lf 12013707411) (lf 927833887449874460) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 122606687060006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 8707691961886615994416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372081034555501134010)) (node (node (lf 12550627467) (lf 9372080983420424912926) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 8707628889501600137224) (lf 101717107875993) (lf 101717107875993)) (lf 6510321749) (lf 3359023))) (node (node (node (lf 40133315338247) (lf 1597468) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716705222821) (lf 105565599039546) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 101165002326036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1621353597059530792)) (node (node (lf 1171471) (lf 7600923328666862616592) (lf 1171471) (lf 1171471)) (node (lf 7449485351) (lf 122604942229516) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929465414) (lf 129757942218856) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1071986469257216176)) (node (node (lf 117108257235077) (lf 1008916274136809500) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 1071979318672736304) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 1044949469739221052) (lf 581655) (lf 581655)) (lf 17114833089)) (node (node (lf 352291) (lf 8265042157312772997160) (lf 352291) (lf 352291)) (node (lf 102816283967642) (lf 8707908112678497615880) (lf 102816283967642) (lf 102816283967642)) (lf 1040479) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 7600977387255553949740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570745373) (lf 6789149493632830849036) (lf 68723570745373) (lf 68723570745373)) (lf 1925351)) (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 113262583201856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 101166076067876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68726792233005)) (node (node (lf 26939175854093) (lf 92369177608216) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 1062972117538930708) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395977) (lf 8707800041680603316260) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980628)) (node (node (lf 12282159251) (lf 94568603549726) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 6789032397843495747592) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510288969) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 9298023803242437673012) (lf 1384489) (lf 1384489)) (node (lf 8523309087) (lf 1044912086343712780) (lf 8523309087) (lf 8523309087)) (lf 7852564517)) (node (node (lf 13624270987) (lf 864770297587531792) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 139651802185806) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 11408998442) (lf 15772278987) (lf 15772278987)) (lf 139104127393965)) (node (node (lf 97316511015049) (lf 113259898847256) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 1004403882979688484) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101206729) (lf 792726996932493354) (lf 15101206729) (lf 15101206729)) (lf 8389615675)) (node (node (lf 7969822186296669536392) (lf 9371810767442782191646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 738665109706276872) (lf 35737953558569) (lf 35737953558569)) (lf 1827037) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 105565330604086) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7674638246268285353998) (lf 1663171) (lf 1663171)) (lf 16040927463)) (node (node (lf 112709673787531) (lf 94567664025616) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 1004410478170505224) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 129754720993336) (lf 114912724033677) (lf 114912724033677)) (lf 1958125)) (node (node (lf 46731190509587) (lf 837768490630152220) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538930286643) (lf 1099000915765919782) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 1062946276330930224) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675347548)) (node (node (lf 10478164980977407000588) (lf 100066832859176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288604825) (lf 7674638242969750470664) (lf 106115288604825) (lf 106115288604825)) (lf 6241820749) (lf 3178809))) (node (node (node (lf 40134926016521) (lf 13087637548) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222793) (lf 112162668904506) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 6567779561946705330196) (lf 1630279) (lf 1630279)) (lf 15638241481)) (node (node (lf 5301739535) (lf 109960827043856) (lf 5301739535) (lf 5301739535)) (node (lf 352295) (lf 1071979316256817164) (lf 352295) (lf 352295)) (node (lf 100949364644899552838074382) (lf 7674611236765148987428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9224480056519836713138)) (node (node (lf 954846693886673028) (lf 13825064988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524299813) (lf 1062972119954849848) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 1071984262045827132) (lf 2023641) (lf 2023641)) (lf 2072801)) (node (node (lf 1400995) (lf 9298077839840896450600) (lf 1400995) (lf 1400995)) (node (lf 1126002723126591642) (lf 81373255860236) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2089183) (lf 3457357)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 113261241024556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362559519) (lf 765688906493804556) (lf 4362559519) (lf 4362559519)) (lf 1925315)) (node (node (lf 7379454317793297612932) (lf 13826023502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 138551351017536) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 129753378816036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16980484331)) (node (node (lf 44533509398543) (lf 9371720692151699734552) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 14966718512) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 6789194543922755797030) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023543)) (node (node (lf 1253401) (lf 9297969747952281223198) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 8707502788712033533960) (lf 101717107859607) (lf 101717107859607)) (lf 14564368585) (lf 3375377))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 9371864822732938641460) (lf 57727112241189) (lf 57727112241189)) (node (lf 1040415) (lf 96766553096206) (lf 1040415) (lf 1040415)) (lf 15638241477)) (node (node (lf 15944059559947) (lf 6198817656675055681552) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124849165) (lf 9372081013107238862932) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162635) (lf 129753781469226) (lf 59928820162635) (lf 59928820162635)) (lf 7449960527)) (node (node (lf 114910844559501) (lf 139648178307096) (lf 114910844559501) (lf 114910844559501)) (node (lf 100617462112403) (lf 1044957720103157796) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 1044928579018129450) (lf 696403) (lf 696403)) (lf 16980599027)) (node (node (lf 2080612379) (lf 113260301500446) (lf 2080612379) (lf 2080612379)) (node (lf 31339638497305) (lf 6494001586253917896712) (lf 31339638497305) (lf 31339638497305)) (lf 2056415) (lf 3178789))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 112162400469046) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 1044913185855340558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015)) (node (node (lf 112711552868493) (lf 9371756716550672252944) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 1004380791624548364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 15570108476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958065)) (node (node (lf 46732801155093) (lf 1144013269854748700) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 1044957720505810986) (lf 33538661834773) (lf 33538661834773)) (node (lf 9002984002601856041108) (lf 1098976173398392882) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088509751603462204)) (node (node (lf 10551960965571011592206) (lf 102265856147496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 828737102253850632) (lf 864792845495894168) (lf 864792845495894168)) (lf 8389369885) (lf 3350935))) (node (node (node (lf 79791760605869319544422404) (lf 1144013272338382900) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118009301034123428) (lf 116560715481146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181639) (lf 792714902304587796) (lf 13893181639) (lf 13893181639)) (lf 1925227)) (node (node (lf 87420906365063) (lf 113259361976336) (lf 87420906365063) (lf 87420906365063)) (node (lf 909355) (lf 1004393985898496014) (lf 909355) (lf 909355)) (node (lf 8781650092566125297862) (lf 7674638258362913259556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727329300565)) (node (node (lf 954862087250813060) (lf 17046683676) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 127558314950716) (lf 101716973740181) (lf 101716973740181)) (lf 1728663) (lf 139654889996480)) (node (node (lf 88253503491431971867082756) (lf 9372080988917983051816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 96766418878476) (lf 68723839311931) (lf 68723839311931)) (lf 12986944728738600517712) (lf 3293521)))) (node (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 100067638165556) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358263) (lf 8560081960708442816524) (lf 8523358263) (lf 8523358263)) (lf 1876069)) (node (node (lf 1006739467) (lf 17046986878) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898341) (lf 139651399532616) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 101166210285606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307900154029)) (node (node (lf 44533509398537) (lf 7527091320773662916632) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686313) (lf 14966882372) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 8560118003799113007142) (lf 14027448521) (lf 14027448521)) (lf 16577880247)) (node (node (lf 10330573028832560988180) (lf 100066161770526) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986675685277862) (lf 101164197019656) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14564270233) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 9371900851529957670964) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362543153) (lf 130851414065166) (lf 4362543153) (lf 4362543153)) (lf 16443547845)) (node (node (lf 42334217707533) (lf 9297870661063897497616) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 1004379691844468744) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 114361021104176) (lf 44535388872717) (lf 44535388872717)) (lf 13503584176538450182222)) (node (node (lf 936845489248256136) (lf 10603446300) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 102816619585683) (lf 1004396186532397094) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 8707908131370195288106) (lf 1990867) (lf 1990867)) (lf 17114816747)) (node (node (lf 10671579283) (lf 9371900839435329765406) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974313) (lf 6494019600652427411464) (lf 101717107974313) (lf 101717107974313)) (lf 2056395) (lf 3326245))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222823) (lf 9371900852629469298742) (lf 101716705222823) (lf 101716705222823)) (node (lf 125908377215173) (lf 91269397528596) (lf 125908377215173) (lf 125908377215173)) (lf 1621353597059760200)) (node (node (lf 7527046280383705464964) (lf 102264245534736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686607) (lf 1004393985764278284) (lf 3288686607) (lf 3288686607)) (node (lf 8707854107422429315212) (lf 114362363281476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941681)) (node (node (lf 99516071190675) (lf 864793387331960860) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412501) (lf 122607358148656) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 1071957873766400056) (lf 974937) (lf 974937)) (lf 14093884496544902529118)) (node (node (lf 122056462221454) (lf 9371810772940340330536) (lf 122056462221454) (lf 122056462221454)) (node (lf 3959840811) (lf 1044909887320457224) (lf 3959840811) (lf 3959840811)) (lf 16980353237) (lf 3195205))) (node (node (node (lf 84122371432581) (lf 12482723875) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 9372080998813587701818) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 9002812830075578630164) (lf 13893165191) (lf 13893165191)) (lf 16040960235)) (node (node (lf 711647915559436422) (lf 139647641436176) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449403407) (lf 122605076447246) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092016033906830) (lf 9002812838871671652388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724904574675183108148)) (node (node (lf 1677910023) (lf 7379454321087469649950) (lf 1677910023) (lf 1677910023)) (node (lf 101716973625493) (lf 1062977070374420584) (lf 101716973625493) (lf 101716973625493)) (lf 2023623) (lf 3326211)) (node (node (lf 88255274414894044026257412) (lf 9371765739143089799212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860061) (lf 114358605185036) (lf 68723570860061) (lf 68723570860061)) (lf 843877) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p20785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1e0f88346868707c41a1434583e20d126bac1f11ae9077e2f881de83b717c40ed41dd8be20772291c59b0a45383e38e8e0e84c707b413144e1857e1382356c5f10d5906160c281aa83c317c40f0447988f21612736c1810beb16442f181a11c2617d23c1c783101d1c2601a80908aa314ec38485509cd70dac1b98d0083b317c40ec4e6983260e823fdc6fb0ff5148e2f585db0a4617f2726c5e307663932733c5d7037a0ffc0e8480d8df6399a3f8c84b101a1fc23fdc5370bae10343a9815b0ff537c62f18df081eb03d407b801e9ccf175c2068de88bf3178c2fc4e658be61dda700c5d102aa380270fc1eb1c3d39860a58e08907f1ce439b861c8fd320fc3f447dd901e38043d8c7dd0f61107e502841f0eca3982731c187011606aa730ce61140128462818a109cc3106450e4d1b8b32346a72fc0d5003d152629b85489cbb02f40e94e5b80de04a272cc7f30f2d38e62ea8e389bd3056c6f4477d800e20043be441f883e1d9450e441f883e10945024d1b8e16346a6d4c1ef1b51155629d85df0aa9395e19a83889cab14dc0a5854a8f3b1f743ce4e5380b6040a3f9c8510fe536e639d8dfc922701ac0378912834707bc6dc419b834615840cd4e518b56168c0e84e078a76381a6ecc53b1bb1393e40787db088139360c08e16883f1d9420f4e4b866a378a2a8c45f0aa138b62f78ddc9b571c8c6d58e0c883f2874502898f1be6107c4fe4e2b8b1a38b268dc53b0bbe38aa1f4cd1b04ae0fa2724c30d0881361e28f8d869c8f05540e84de38782378a722c53b1c5536ae3a081c31b563902721c16b02c6007a720c5f10326070c0f04e3f837a0fe40a981d09c7b16042bf83a09c77177c3ad4e39817a073a71bc4a90b890e7e0b0801e873b0e742c1839e8f5f1ebc406884a9c6b16cc2da83ea9be717c46f94df78b6a16bc6fb4e338116365203cc07f00f2007a718c53708a6151a717c71d0e4218722aac5990aa91f6e3ee87da8feb20cc3fa4e2d82aa067a6d5cdab07d938ae0b485549c530dac0ce4e278a7e1712712c52109f9388e0a9840d03a13886036819c9c3f18e41084d7d8be235f270ec58f0a2a17da6f8c5cd1be1374e29d8dd29c37332466e8369192138662ed852b0bf9385e2e685911be238560cf8e13900e1e8e41f87a29c231cfc39e861c9c1f14fc39e86ee9c1b17bc3a087629c1714ec2ee85549c1314ec2aa4e0788b61542702c0b50271380e29d8550901720344054e01837a0fd40e8409b8f521e8204cc0990012026a6f4c5371bd137fe19a83e69bfb0cd41f54dfb8d821b1430e4df98be237de0c981da83b3070407a81d8909f21444274df5866a0e826f6c15b1bd937ce0c98d7c9be316442fc4d8d88ee1272424cd8d0ea5211642388448ff721243fd854a9bdf20146bc47fb907e1fea6f6c5d11bd714dc2c4854b0ff235e26f4c54b0ff620fc3d581d09b1b36344224de7831606b26f2c6f10ea51ea642387a89bc7062c6f0c7230741377e39587529bbb061c6be47b38bd61eca6edc1c103b507ee01981fa9bb3177422d85529baf029c6d44dd58cb619642c24dd183da0f441cc85850cb637423e6c6190c1e015411440e58ca61f32070c0e100160392418c63f0e21098e329826310511f5641887d49ba717642aa4dd180be08a26e7c0ad051d37360f883790dda0d1a3f2c8010fc913563e087b68997132c26a85c49b97192c3324dc988f6007a6e3c4470a8a115a6e2c1e30c5e0dbc0fc4dc38cf21a4241ec5970b09206641e8818838b071c0e2801e8f9b0164116478f90861e3a3bcc779000d134e41b8843102d11b622584d308d91e9642087cc8f0706843c187a49073112c236477b906220e237fc7e30ef620e437f482980b208a23c0c78110511f0642087c08cab07ac0238643042913d640f86928903113402d84f50caa1202111c61d003e088c30e801f0e4a37060ca83a49b7f07ac32086ed042e00341a34dbd8dda1c42270c25903d636ec10986070c1213826ddc009001608a4307828e9b731a041474db78896011c3218468893f112c023864308d500160f482410726127c002833289c308a4009828e89b713842d884da9b6b209c3c9c8010f251f8641e87e09b671bb41a44db183d6011c32182129b5f208c3ddc83d0f7536b6316802f03fd36ae0568da98d060a3a3e2c6930f8a210440f47b38bb216542fe410790a21eca082c1050026041a6d3c8d311f21bec47e4bbf91a624640368a30976b369c5da82e3177d369e17782dd176d369632b867f0d95361e2f68d869b47029c16080da9b431a141474d9f8e8a1d0c30e4d9d8d5a07846cdc1c1003d366623c847b0459127e325821c8933127c2b684989b2f167c0d74d958b3e06c23fcc8050cd3211c3fc46678cd217fc3334d938ba215240e787fb107e1eaa6c8c5cd039e17dc6c7c7a91b1b211c4024d8b894613126c4c5ed08ee12a428c84f89b0f11dc27e4d858e761d6a6c1c4a909ad36061e789829aff2f341718bba87d32edc5e5824117a106ce3418292835306cc2b881a887cf0fa42e183e68d5b06340df81e08d3b1a74356861c9afb070c0ed4d7b835606b404483d09af3178c2c485c70bf10eae1d58d79149e0eb451643ab9252248c1d589189af30ed41d88a1e9aef172428984c48beb16442fa40a9814a02a42e24d75828e0d1a6b9c1e303f5) (ReplayFast.packedGroup 6 0x14440914f4f88fe13e26ecc5971bb1366e01e80410aa503d60c680f5010306340ef81dd0322366a03dc08100f6007a7a6c72f0ea53d2e05181028beb14542fa4f499c3a09e27a3c5910bf13d163318f438fae1efa7a0c5bf09ad3cb60e181dc9e4f05f477f4c8d811a3c9a632cc651e5a0d6c1ab8c9098cb3194662836d191906360df818d03b53cfe37d88209ceb171c73a4ed59daa11520a4c1bf02913cf60be8f04800f02e40034f3b8cc601d43c5881a9e7320146f84f378302210279ac03501b93cce28284a309d53cc60ad8c849e1f06047874e6d832239b2797ca630df6287a61fc6bd187d3cb6634835518b91cfe39f87629e571eec3c84f298d1e1d52793c6730a621262792c6a905b13c7e78f8f271e4a34bc15b8c149e4f0a5c15682ab182d3c9614f82a118393c7e78f8cf5180e0a946754f1f9e3e30141588cec9e470a5c15782ab1a713c8614f82a31a9d3c7e14d829918113c760218f1b8c82085a4cccf19086e10b44cc4f198862109c21989a88beb01b42fa4f178e36248a78ac9310b222ac20cfc181033d3c4e1f58da107cd3c46005828e9e1f05f44cf41a38592068a76cc0a71db13c3618d82d89e170a1c30e4f09837a175c1ff81d29e0f11dc28f849c9e0b054c42043ad82a60eb2781c3351c693c06035819a9bdf1ea46f741778bc21a9c26b417182ee00340b8482b8a2602f44154eff82aa210277ec653045904ee296813a800f02f405b84550fce001a77dc03f01b53be639587fa9def399c77acd8f1be13bce19e861c9de31e8c0ce43ad875a067a777c0a7051d3bb628d84fa9dd7113c2e24ee98c821c3a773c0f303ad3b9603781269dc7171c2fb4ee18d9213da76fc68701660a3a76ec5710ade37d26dcc1c31b713b6e01f82169db318241474ed78e820faa755c0ed1d5613aa6c9c06b1b253b563f387be9da7070407d81e09da31bec0ad840d19093b3e25684de9d9b3afc765cd8f0bf13b2637587109d8f028c06d4ec5831606c2761c47709ed3b064028e6b8f5221147354ebf836e074275ec4a30b59191632284678082119a75dc5c109b93ae62388e169ce7171c2c4850f08a639ca73ace750a953aa6754875a9b07146c6c144f58c0a13d233dc67b0b593ade04481a89d6b15b42c081ae9d6719cc298832b093209f40228eb18c8620e2671cce3194608dc6494eaf8fea2022756c5051c2d3aae2d481d69d03147c740448f8fd2123a6f0c1931bc13aa62df84de9d4f02d426f4ea58e461d8a751c0e703c13a8641f85c49cab1bc472a4e9f8e56179a74ec03b006a136a74dc5d50f521fb40e785a909893a6601e80da8ddf1c7c19c86ee9d2f169c2f34e958c3a3a4e25786c309ed3a460e183351c820fac1f387451b9d3a3e33c86210cc61a4c3fe88169d1b070c0f04e8b803205b2744c6110e1d3a1e0568da89d0b159c2474e8388a2136a730c6f11cc13a0623b84f89cff12b426c4e7d88e213a273dc32b011a19cc0a0813f0932010405180e2908f065442347f982fa06dc0eb45478ff2151a73cc5cd0bf206dc73bc803020e075a73ac669100a17e2739c5490cd239c640285f69cdb063400f4e6b9ca21d4a234c63f08d11c5625484f68e271c543058712829306340a447858efa1e12712c5d70e5e0ffc3a94dc1843e3702711c0a701c538760238643042d385e25184e69c271ea440e4deb8b9a39c26f4c3350739370e7018e0902d611a26ddc4a909f11f3e3bc87ce9b5b11dc24a4d9d9c2637c26c9c3b31cd9364601b803b0aa5015e0ca80570b0921460218556908f063c00f48438ba237a2420c5e31c2d20de2f88d9c906714dc6c9482b8bc63642410c5c71bd520762eb8e2290270dc473548118bda3892400c5e31c3907ee31881fa8ebf18846e145fb83de36ea199c1e31b5907a60f483328507079c1414455888e115222bc44708ad1166223845883f3078c0fc41ff83c607fa274c5e509d1152e29b854a8a8f14dc2a345e98bc617ea0ebc5e903ad179e2f3875e89df179427744ed8bca13b2273c5e509cd13ae2f284ea83fb078c0fe41f783c607da3ffc843106d1f7e42187de8f73210c3dc47fd908620823f7c8330fdd1e6e419879a8eff211c3bf47ed908e1fb22d6c8510b59014642880508fa321443e847c790a21f1a3ebc7d710391f9e3eb87e68fef20043fb478b90021e2a302c8410c09129e42084a68ef321043bc47eb908220aa302c8110c091e1640986048b5b1ff42d6477f8ffe16b2253c7eb094d01463c28050800f1dfc003421d8c9607960f2821c9ce316442fbc5e30bed381e2cb85dd1c0d39be0c381da8aa3177c2a84e198bd63862731c59f1cc5376e2f88dda9bbb17c46ee40e583da03926e7c1ef1b9d20a60f688289baf07bc6eb4db383e236ca6dfc37d1b7d36660f68d989b4307bc6d041b383de06ca10bc1eb042d08560f5821488d7112c23546ef8a7e1bba0a4c541029108460f58210842707ac109420f83d6083a115c1ed045508b60f6822c851707bc14545fd8bd617f2114c1ed0451089e0f68226844b07b411245598a7615622a9c53b0aa5155e29d85568967113c25944678896119a234c44b08d113e62f684f8852707bc149428d83de0a32148c1ef05210a3e0f7828e89f717b427d44f78bda13da27ec5ed09f913fe2f684fe8ec717bc3b1434983e20d221a5c1f10695)) (q (ReplayFast.packedGroup 6 0x194c02a8ad0916f015411246cd80aa194c114441988320b443278faf05c110662f685ef0d9a3694170c2e108322ca41248b48883308f41188b3685c32cb45b18237168100be01789d30832260445b82e1118e02d436a813c918f10644ec82e1805e02d44e98419130222dc2f685f1162e0b840848af100b2050458986d505ce2c9a170cb17015a0b5458a86cf05c22c9a45bc5ed0be2041445b88c701e62bca4c0c5ed0be2042c4c08ad888330c8c20c49df96520b9c59d49d3883200bc05a82011e1a0c6c1e482cf16f6274c4eccaf3162e0bb459349d39f4602b45788274930b0f24222497992f2261421889d292f310dc219897892f717bc4bd8437085627624bdc5ef0be22614216897a930317b42f880ef01d626024bec97d15f20c045ad497d85ee0bd4583441992fa00bc05a8b0115d2277c20c4b0f88762c6220cc5b90b6e0fb420c4ae9858625f4017829516222ba436b8b2695d32c9433c8ae88ebf1d7c5874b7b8d9a3ebc13b475f85d61d7a587cb0705d22d9a580c5ef0bd63c943bb4a858b1e2a12577c6e90df92ba63728f9709822c8256cc10515e5277e4be802f016a17bc2f58777063e3c924bec97d0b7216dc4ef83ec957f16e42db83ea93bf16dc2d789df058e2afa56bc229002e1872569c5b70b5e2afe3ad8fb293bf25f42dc85b706fa0faa4eac37507d526a61bd83ea92fb080420cc5ef0be227542f785f1083225f421789de883317bc2f88417083226123dcc42b085a26ba166c657045104be2f685f1025e04120fbc5ef0be2108c2108415135100be1668ad3005e17b42f881f70216044c57481050daa2c1a0fbc295059a2b4c017834d1f76009c0fb87b90f923ea455f8063060a2b5c7d7864f04f22b6418c4aeb809e079256fc48b0cc52b662f785f1084610844c24ad795a62c9a55fc30505a20b3c2f685f1157e028c084805916260b6c58a402f95a60b341828fa90bda17c401782d1059e2afc05182c902122b2402c82db158d2afe2f685ef157e369456b8af905b62bda56bc2df1f592afe5ad82df160d0b262f685f115b100be56982cd005e0b245778abf0bda17bc2f88da515be0b9456b80ad15d500be56982cd1f760a541a6802f0f7e1f5c59386830bda17bc36586471f5e193c1718b4b169218b43304af18bda17c4575c053021100be0fc802f0c5a2de2569c2eb059900be0f181fb03ee07e46e2802f0c4e18b45694ae98bda17c4085811f16012b8e31386491e8a07e2570c6490cc52b4e5698b7e95b304ac08242cd9f5216e42db82cd07da0fac19a8b170bde0b0c1608ad915c210dc21089d31e1a2942570cad90bde17c44bc89a11e1a108c4cd4ad98bde17c4219843108362b844c242cd9f520b3456c82c3058217bc5718ae915d627642108f0d14d52bae21b8ae995c617bc2f889a912f6108c78689a295c710b42f7842b0be2261420a8ae19e1a26ba56cc2cd15c6029c0d98b670ebf0bf45a08fa306022bea166cfa9059a0b445a882f70d9e2d9a166cfbb069a3efc56c87bf0f020b3417b82950bde17ac5708b570ebe1d24191877695c30bf41808b3f04c62be2166c2f715c20b345ac4ad983c60a540fd81f703f2009c01786270c5e18b45758ad3059a2ba455f8ad91f822bc24eac9d512f610944ec4ad395a62c3c5c28b7b1f83153c01d4fbf8dae3efa575cb7f059a2baa7dfc5ed0be22bbc5ad82f5160e3ef60968104933317bc2f889989f773ea45884fb9890612d429a4faf8bda17bc3418fae8c9f17b42f786830c9e1b2a7dbc3bd07493ed605681b29f6717bc2f587769f6306dc2e681ce960304145804ee38b123b8a7d7c6570d953eb61728b3e8f871f5c3e14fab857e0b145714fa984022b6c16282cb162a2c5c1708b27162e0b7c16d8af316263e9e32b88289f4717b42f88fa29f4b17b42f882dd05d22d6c5838fa3815a01640844f9f9f3e2db45ae8249165d3e861b183671a193e7e7cf8b63049a2cb27cfc24504a62cda4c5c42d086e262a7cec3890a9e0e1a7cdc0271ae53e6602f805909f13e5e31686011f2b36bc3494601805a35ca2ffc5ff0c021a4a7c9c153076e21027c8c59d1c313a86238850909d11b1e376834688fb1b1c23e84f68c6f1774254851b0d46118c26b44918bc23a8201dc4910c6e00ec23541458b1e14242fb40ab828a02ac00f4f8f80b23da242ac19303bd214e42988550fea202c273855d0bed01fe2cc807f02ce06aa6a7cc1d19ea0aec6a74f8d851a0a4c05382d89a732e9465282351929305e69c8f7f182e0a8c6044f7f85523dfa69ccc311a120a8469c4f8b9f160a9415b8cf29f17306414f8c0a9f13002400a816e9f0f08dc11e8cf49f0b1e74407484387f2210a7c1c0bd02513e0632082109eff0aec6764f7d92c202ec46f4f7b9b1e074a738c7a91ce13de6341828c9eef3bd471f4f758152366c06d45a58c7a08420eac03d02e907360e685a503a9194632887268b4313ac2d085f69e0f19cc7834f738b9217da7b8c0fd01f6007a7b7c0a701b93db602185589ecf1dac7b34f6b8086011c2a94f69845a1c8432b87629ecf0f241e18a1f079210cc5224f65881e074a7b1c3e707d6071c1474f618c761c427adce031eb638227afc7110c7e154a7aece091c06051c7adc04502d93d662d985b507d93d5e298867309393d5600480dc9ea737541164f51817a) (q (ReplayFast.packedGroup 6 0x1f0420d81e4801f003c04b8439005e08ac099832e84570afc0078097087200bc197810b026e04b4115846d0dc61b7c36b8647093a2ca457a82ff167512762bc856b093a0d343168b211586009c0fe87bd0f16193c2458b4916060bfc5c0464f8bda17c44bf89e300ea03cc0278af68c8f2d2c5c182ff160911b6371846d16522cdc1218ac488db11b4563823715a111b611a824f16910afe0fb802f0b7216dc3e98227044a183c009828f07d9003e115800f03ee2afc1bc833508da0afc58b446d8872107c2db85ef0bd616bc3bb86d90eb5107e366864e845707dc04b802f0b7216dc01f837504263b641f7400f805e272400781f7012e10e41a685790bde17ac2d7856b0eee277c00480211b3600d4020803d0c3e1b643ac86dd093a0e3419a822b0c8e107c23681fd0f7e1f5c4ec869716c60aac5bb46978d2e198a4eccb6105562dd234bc48b090a2b3a20fcb3d166e2c2c5998b350a8a12144f2400f83ee025c21c802f0af215ec2f785eb083e003c0088035007e00f458a89c90eee187c34b86cf0db21d64350865d1de60e3230fc9d91582187a20fc41f13bf025c21c85ef0bd61ddc4ef8a6b15222764560c2b305562ce2548c097005e1a9c5488b31052e388c5aa4a91812e00bc14c82ab1c462caa535c9df005e2d7c596861f053e1a9c7118b5093bf0dd41bf838113bd29460f782910c2e007a4efc02f0b6e16bc3ad838d0d42084a4eccb7916be0abc598462f8c12084a30fc5b70b5e2d943ad82b913b111b630f86310c5e18b45be8b85008211b24e9c0a7051518e631c89a3807e084a04bc7bb012e1f4e58081f68ebf2b6c58882b71639025e3af802f0b7216dc2f8809707d60ddc56d8b11163a2c2415b81cb0fa5025e21c80968ebf10e43af499b8ca6089a319c6530c662b5a136c63904da259601c8212918f231c15d82b716f1252e57c894b165d01ce3de878b00e5252e566824f16d924e603a878b0f79231e59882bd1671107e21c85ef0bd6107c3bb47d3927210744a5441f887200bc20f47bb961e2c72366c6cd15a2091c59b46cd84921eea15fc22f162208c41248b13057e2c8a327cb2d1596093c5b144198d521d6a04bc5ef0be2025a15fc653048b015411540979e3226640fb8a50805f00bc1178097057e1064122864f06ea0afc04b85b90b6e0fac2f785f105c63c644cc8b4716860f6c525464f857e025c017822f05d60b8c16e8419168a2d3459f82530c9e2d2220cc2eb15223e9215fc097060a00bc15f83bd08322c6411782ed05be1b347d7865716a608a4128805515911b361178b710fa6094436647d39702094c5b8475f8b7216dc1ba83eb0f71106620c857b0afa0e9220cc2450af615f41ba83a6848b025c182802f083209143af823113bd1d7e0178097162609161178245044e089432980550ebe2cdc3ddc25515891d7e1178249048e231a122c305048a0ef415f4097812e1d7c15fcb010f71025e4e9875f012e00bc14a834d0b7216dc4b282bf0f720f641f682c30582268c587841113361f4c3dd8a6b165e2dbc572862d005a07fa535ca6b15ea04bc7d18ac5047e2ca2535c22f0466093412588c715ee04bc56349a3845e2dac5988233049a092c4638b46857f25943af85b90b6e0afc4d1496593a61d7c04b802f0b7216dc2d78b5f048a2d7453582c71f5610ec3dc83eb06fa0dec3ad8b0d039625924e9c75f13a6025c0178295069a16dc2f785eb0b5e1ddc354875b16ca0e041c18419165a2c345b3862d066619e43df87810d21274e36b85ed0be20c9408289d313362c1a4e9c3250be217b44e949a387da1ee62f785f103ee1ee44d14a918cae089a4ecc3811659274e082883986022bca3afc323162d1b363668ad4826308bc57e8af5049a092c58186cd1581025e04b813085c315ec2be8fb682632a445af875f02622bfa164c059044904c617182dd168e3e8c5aa409795221d7c01789d916322bec04b82e315ed025e57d802f0ebe2a444ec8b1913a6025c1718ac704aa2d2204bc02f05c2083410585f10bda041411782c915e2014c09880ad05aa1aac22285790b5e15ac1e5838106fe025c70488390929274e5488b5b13b2274c548844493a700bc3af8a9113b22c6457d8ad907021b6417189d295f700bc3af8a9113b22c6457d8b41169e2dec5658235047e2cb45ae838116d21b643a68b6496f72a443af8afb16b70b2457880ad0db20b525a7cb4116c6090c5658af1015a0bbc5a84b19962e08bc58c8b4f1606194c1138229077a015457e825115812d3e117825304aa2bf456083bd116d2c6611780591052089432983bd1646094c58c4a6b8b7216dc5a883ed07ba268e0fb85ef0be2268c21b8a6a962b2b645a08acb046a2cb256ccad9046208ec5624ad9958e091c5944a918ebe17c42f6832515b126be33c86928ebf1d7c191899b8be226bc211842d086e10cc4d18b01133526be2f785f1152226bc0fb841b16022682548c5ed0bde10840798a908ebf1d7c17482f516a11d7e073875f1f5e0bec1748b40960316e42db8dfc95f32be412b824b166d2be6568824d15892ba601b809493b31d247d949d396961d345a742459f3e27641228b5d0466092c4e949d99f3e08bc5968b2f0472094459486cd158909161178231048a091c5a286cd1599274e1178f9f16821b34565498180aa08a2463c227044a) (ReplayFast.packedGroup 6 0x2be61fd8b10863b023418e8af8966738242ac85971b6d20961518cae83f318b40fc422b808a08aa3eac7d5104911a62a984691c112cc6021820e8093167c0b38048965f07c40f683a6859f082c1674b2d887610fc65e4b2b83e207bc1f34af98a4e2be2594c70b1c7509c61928270964f1aac19282d8964b080418e82d89647175c207868f16221ebc3aa451d8a3a36ea590c7231bf6383258fcef51e112c66044832b02812c5e38386ee962b02140b281a8962714ac3d94b118baa030c0e9462f807e029c162862f051d2c3e29684da961b36d43494b0b8a2a04a23b1c6d70ec52c262318558960f0f046f344c9877e1322582c0bb03a52c0e02c80fe809311846c88d9b1ed6012257fc5031d712bf62ed85290bf92bee2b985c495f3035c0a0498b8b52262a247c48f100d18ee38985bf0b663b24231863b09ad2bde2e585f89063154c4188e0895eb092466b4af189021612576c6c915b5280e1e68a0295cf080413e4ae58ce609f2571c08f1e0d11e6392847895bb1ddc36a8adb8e46383256cc18b078e06ba56bc18b011e0f1c6cb47f184021fc256acd9f0b892b4e19a82628fe30c7c16c44c78fe2131a2dcc5b9098d2b462ca8dd2959f159470b4acd889a3722565c3bf1b811e263c787888b73114437885b89593055c6424195802a087c0ca8db3074d2b1e6b0836d1a051eee36e81408e4f184c30d87270f75039613a80e504f92b163098228958713fc36a84f89583028c55fc05301fd2a461d2839d0e3e0d22535c0471d61292e0218214940708041c74227814603fa02ec225044e01746ea464f845201741d040b381660a4a23dc47b0c9d2796340829093c7080478649df828e0ddc1a347478ade15c41d046eb8dd61d1a388c6090c2a1c424ecc0530121231e4638cce9343182430a870e8597190416589a2918f31b40cc8ba684ef09dc463827c919b1bb446649998a0a3dca4c8c08d1d65263614283ec9317159c27749898d160b524bec641042925ee3788331071511de2f684770c9d25b634d861c9297015404a45478a1e114c2a385f6919b190438848c780aa08b245cc1eb070d06ae6c881aa907b002400580fe90731bc41c747d38cda19c470847bd98b2311414f8c4a8f77113429e8584830b16640b081848f73140c287896c874707c40f683a28ebf014c01a80948eb31c8c38e83468eaf07b456b475184922b8a36dc2bb1f2d1b462ea8e5c875b06041d646cd857a3dfa1b5c36b1f411a8614b8f208d2f173475f44a78892129a115c63f04551a56056828a83f70ef476e41e383c607ea32ec3851e3915462cb85508b8f0cf4707427186620f8413f82d48413056c2e34207866a082410382708c9f14ec41e44e78a1211c427344c98e4637d2084c109071d127628984c9093a3b8a323c80d0b561fea319c1c30be21cec2f085c48b8f171c2c48ecc887b10ec21e8cba8c3f14b426c45d9879611122dcc5950bb2380a236c52708d916de225861b0c1a16642a98e0302d21c422d7c2690425168e298846c82ef14b40bb41f383e6305c15c8f8a8af33e34168456b8bde14f422683818e460e022a7c51b02ef112c2278176893b1fbc404446d88961134045859f092d119e290844f089a3b8220fc5c71ef63b8a1c0c18b0b090dd61fc81bd03a10b860c983a484e30e7410f8221038a367c1f5426384020e2212fc51f1b5908ae2a7846a83fb1d442d18756826317b42f88131131a03bc45c413181e603ac4664109870e1bb438740979336107a017c617051d003e2dc85b7001e0fb43dc8329005e16e42db800f07da1ee412f83bd05c204240f6857b0afa0e8419c822b12f607f409882f516a62cac1258097049a2b245ab87cd0c6507f62dc85b7001e0fb401787b904be0ef4170810903fa25f2084c5ed0be204bc082832712f6042441482630c0e084c4a5425f8bde17c44cc825f1e3210ac52541098bda17c4004800b021107f62f685ef0cae08a436580090c5d003e007822b005e1b44340828d0b6e3d8c19e828f0016006c0fe80a70ebd07f631e827104d6084a007c00f005e2c74592822b03fa0af456d80a7007e0a3c6d18609064e084a115c02f0bde17c41ba899104562c044c54375805e17bc21b842b0862280c58089fe84bf17bc2f88f1913322682115c5ef0be226442198988801f00bc0078dd7045620e4593400f805e003c50285b90b6e1ee41f5833d04be1a04147801b0da21b6c138875e857f2a6435e8a8e84e31a040f785790af6138431e865d0c39097e017800f140a097c1be8ad284df0a2c146800b0c5d097e4638ae715ba0ae4576422b8bda17c47de400f801e1eea0fecb1d164a0ae458841f783e207bc1f741a3814e068a04bc09716aa0a8c5bc4097853e0ae45ac400f887217ac0fb8097005e16e42db85ef0b5e1ddc12f875b0d4e003c01f837501c6029c1f7400f83fa003c58b8b1d05562c42007c0970bd617bc00784390eee16dc2d7825f0eb61a9c350856b005e08ac36e8e7b1b86119c36786d9045e0d345888b2316422c9c58f848515c5097e0fb85b90b6e0de41f5422b887217ac2f781fd0eee1d2404b802f069a16dc2d780e1096a1a9c3ad822b164a0e041c18b11161218b41998daf0d2908ae2db85af0eb60e0430f41fd801e08bc1a6827104de097c1338b1316222b0c5918027009e189c32581fd0f6e)))) (q (q (ReplayFast.packedGroup 6 0xa8464847c38f86199205fceb1017602fc4b54eb999ce12246704eb39d6632dc1528cd89d670af41548cae9d6323cc06188b49d570a540704ea99d520ad41548ca89d5332dc14d8cc297ef2fdc601829d17e93a5e58a801e9bcb080419a83bf07d60e243948de49cff0ed47824e7b9b62155a738c7af1ccd39762e681bd07f602ec7bd85e89cb7165c04c4e57808e3db2729cdf90b863a923f7ce6d0b091eb6238850b09d91c6e6318ee28ddf1c6c0a245b98e6e1bba273c5d7081e3ca2094c30b025105160a286bd10061fcc4278e9709cd0c562e680bb062a04922d3c1550a9107f63d687b10fde21343aa81fd0b4e16e2190c3210889391620384409c87004c06e4e3b8ba205540e74e378a1639f2714c5df0b89389e1898e5a9c4702140d74125824a17a25a7c441024e0ea45a74e1781763d92707c5450ea504a605d8128961701b45854dfd81ce04826fac5e10d5e3aa2525c64114952cfe0f881ed073918963128b3e9bcf070c3a083ec9ba3177422d84d69b2b0f340478d949b5f081c72b4d57866a37a41f383891aa713842224ae9821a06723adca250eb629ea0d8c18b074a06c40d6805515d1343667f8994815f02bc0814cff93861bec4dd43818bde0e02675c2a919d533f654b8a930df628b267dc89910ea1bec44e4b3d882a2692350cb3d1e461a846974b3d99ea342414e8cec958f2cf44098ac698ff0dbc67d4c7d86b20d3a1a9cc7d06a60da467e4c7d9a020d746a94c6f84d6387a4c6c01f038a26325b3c6c31d85188e2f086af1b09115e01286230912151422b87df8fbe199226ac02715d613546b94a87950e0172300c62d057618025acc1871d1915963f9884f1c2e15942f34a8d96ce212a2fec40f162102ae2b780aa8bd7054c77b44f18b3a064c2f587231bf237dc5ac8ddb0b7a17f42c284f11ca513262648a8c98c72df440146a38d461872247c58f08e2123a596c5051ee617944014a8d9d4a1c8c7d383a6887b10f45968cc881c70fd407146538ca620a237fc5450dfe371a1efc13701c10f6e1ed83df195d2a1e1cb8dd086e71aac26d41ff9b5e07fa052c0db014a07821b8ca870a162a321afc013001602520e5c1cb18c631741188c5e83970d7c64881cb17e10d7e1ad81cb17ee08c45f9435b997a08c4650435786ae0d6c1b9836f06aa31fa1abcc6f06ae34341af8cfc86af0d5c1b88cfe98df31bc639835918e90dce1ad8c7d06ba32121adc37306da0d6c6ab4c178026002c0484493982e3e2c15e82a71809069e0d38493013105760a1815c83d31ba40f44d55872635526e9c1931d4a170c0f0419f8762067a03ec59f159a007c03e84969b93014c7a54659877a0cd46f483a10cb220a26e2c18901ee07826e1c08b0b3e177422d8dd90a4e012424b8161159a033c73f4dbb895e13fa6dac0150032040a6d6c6fb1e6136960db8e770bd1366e37d88429b2f17347d88d838f5220142f44097812e01726b0cb7f024b3e140924ad19bca2b426aac7c10f4a2bac30181e89a9f363c73340ab836206b40298037015534ae2a0853b02e906ae2cc816703550c1e1838d189a07174c05e8e711e11292e1c28a4a80eb0134011810d00e92b7e310864b15bd32ee05682929907002c0814b8585c60bac6954b71970a2dc2640c1c30e82383474383ec98e33da47c7819103c10a262cc8e44843f081c19a83e7073a0e1c1c48221043e390c3868707051218721a7c34f19fe355c1b08d54869f0d3c68683511ac10d3e1a783551a052df63f9884f16f912c674386830cae36a436584b1158531662cc85dd1ebe382a567c84f0fe61af456785e6989713dc27d847f01fd31166d48013045130c61db8914970b2e1462282ab055a30c2622cb8518420adc6a74b8585720aec1578c1c96e32e145b88c07057a353a5b8c2b316e12e1667c8c0b056234225c1c43907552e06342828c96ff172428985e88bcb17942e48ebc968314545a04b7d89da13ac2b28e9696c716040f04b59830e077a5a1c0230c42130c59fc48908a92cf66408c8306de31c2421c1bd10851fd65ac838a8c9f0e74308871f0c9d1ed63f9810716850c5e18b8ee48abb1ed459e87f50aba13b23afc5cb0bd11a1e095875e81671a1c059420783d6081a56ac53b1ee91d6e37d8a768c7f12a439d81f70d4e146c5b18b3f0eb618fc56a4b7b815a2c0a5bcc6c915f52dde0a5882096eb1b8436c84da96e30ad46044b6f900617a2584cf1b1612085a5b6c72b0ea92dae71481a096d32af421a8a6296cf202c57b4b6580d60ecc0d04b638e8a1b0c57dc5ed0952146c57d8714959f14145674b618c461e125a8c3cd16a119ae337866a96bb08041c3466b8cd618725adc53d1dd52d263648b4896b33ba41c34a838a1a2a0a5abc5cb1bbd22e60f888b896ab01f46cb4b538952146c26e4b51811e365a5a7c063035d2d3628d8637089a1c525a5c67309292d262548eec8c6f14ec2f684a90a3611f431b4b478bda38da5a2c4650aa52cfe2f684a90a3611f46c186a30d322cfa3efc7df102d2d0e0768eab0ace13b228cc4a90a323b0a5a0c06d024d2b562f6847d167d18de31b8ad4967f18746cf8e26954323d42868aa0967b1ed408387f51006168259dc4a90a363b82247c509091e051259cc5cd1d963ec258ac3cd16292cde75785f6966b383c6fd40e387f62812054c0a901c5) (q (ReplayFast.packedGroup 6 0x1bf237fc50d0a1221742d1888e84d30ffc0de872f089616446f888050dd222542ee82688a8b20143d488451c4a0ffc2258e670a8a334a37ec5cd1c8d09a66f882691009199e0a586f10ccd09a62eb844b089e1ea442281d304d21d5230fc44b089e177430f46e9908a1ea42e681bd0e5e0ffc7848b2d0eaa130c5b9465f9a6a34c41558cee8a5f112c008844d002e166c32e852f0cbd1b6e0c38e328ccf39c4712452988960044227801b0a51199620a888c86e714b406b83728cc717742db465f8122125a2a3c5250d563742294c5db0a52135c2a384d88cbb112c226859b0a5e2d2a2a3c6ab01b5124e2c4854683e707cc2494643869e190c63f83528c870d3c1b283528c731cec2f881c316b518de75e8ebe81ab0354041c083028118ae1fd8b048c4b3e145a04603836a3a8a2dcc5df1c051686352896c8ac310346f881531d81134e0b48dd88913028c7aa8f4a88d705d40048c8288af2ebc11d8ce888ab202c6f843df84ea3bf413e4327864e261202bc0571b2202421c9c7050b710d265358278851314cc3d9426b8e3e0d041d042698d163a9a0f4c1e916fd099e05e8b7f1b1e073212ccc811d1908ae1de8d56843b164c71042178ba2391a0f4cd8f0da10796652824d190d075e308872506920e8204dce01013638aa0aec1d7100615842fb41439a3231341788d2e826f16440c08b648267177431b40df8a3e3b0a050c0bd12262e1a03bc5131b25011e2c8806b061e143407781270f2e1e6c3f988090b4100c626086da804b00942848a10804b282c2828a06800b312c08240038d16209475f8047000a000c14e82a70d160a545fa8cd3197a33243218db10b5e3b6c117826b04b22e8466b8ca10c96013c0188cd509162b7c40a881b0f821e2c0f28393198a0dec6348199004a01da018c1370061011e0028003053a0a9c412868b052a3afc6698cbd04ce36c2018c4cf01c100a62cc8e028043090c64f40058c56000c14e82a7104a1a2c14a8ebf17ea32f401f8005045e09a413582591742335c65080290912192c1788c39014604b406f84b50fbe1892002c68b104a3afc5fa803f00060a9c14e8cbd052a083c31c82cb19ae00146348cdd069a0a5401080310c5604cc37f87e50c06206c32f4005854e0a7465e82cb19ba0a5401f82130c0e18e466b820f069a0dfc1bd8cc9198a0014010c483091202845d040058dd20a9c14e8cbd000a2e8401086670482260465040218dd218ac223867d03ce205430286490dae336a002c62b0052095c00284550d1e1bf42698666800b1f9440d86668007209434582951912008424180471962000c6568bf5195e00fc1598ca904ce085c107837f18c1000e3458825191200842418047196218ac0a1815d19720a545fa8caf007e18e415983650e9a084c1078cb51952181c10b8c6106f632ac37486fd106a20ec3e087a50fca001464d821d08aa000c01481e917360e44122421d8d16011c658829517ea32bc1598ca9096a12f41ef8cb2842f00c43bd415d852a1904109803f17e9050e4128c89195e0acc654826b008e09a401086e5093104ce0188dc6808f209464482950c86011c5cd85af0cc5011e0ae8cad104a322402382950c86085c1a68db1045e00842418133197219741be8c61195e32ac01281990566050c65482591936013c332415d904a322414a8db104ce198a099c82519120a546d881331936096433141338c52209464482951b6208bc0108483009e04cc6308025033201dc3c687d7195e0acc654826b1b9632d2099c629104a322414a8db1045e011c32182170042120c1bd8caf19560acc1c98ca904d632d432587c3043900864128c890d160a540998b9b0cc61f8c117826b04b2099c65a8c9b195a188432580211962190c023846b042e150c1a6815d197208ac1bd8caf19561d341c9870115d61f0441a422b808e0a54321821702ba11ac6db85dd051231840cc892b091632cc2678bf482bb0d34023864308d6150c115837d18c232ac0128199028605746aa879e8043198c4128c890fc609ac65a82591936192c0998b9b009e099c656822f052a00a42448caf00420d3422b8cb90cba0df46308cab0332050c332c0771aaa1e1a22bc34d091218843a684570cca318440b837b0ffe2bbc65540218d16209464481330cc61f8c133826b196a32bc5cd8489195a008465c836514611f8e4128c890d160a543f18cb50c722fd23f1c1331736209464482951b6232c424487e30086083c1bf8cad04ae27a23f1c1331736209464482951b6232c424480290cc61a2c6308bf50ef736c4658862b007e0b2c1078cb9069a15146e387e30ef632bc3a68700826704cc331cca9056632ba099c82519120a5401c868b04d22fd4050c13301410aa600980da81430d7c06d4021852a3e0432e86411e363b6c1178021008e00e43318ea91d6231bc12c8267055232dc6368ce11d72339c4638ca703ce0284223864b009e01dc3c387c10ef22bac0a183911b7e331a154c2a918c232c465a8cad193612245a18199009e1f9c3c680768cc708bc14a8bef17ee300c5fe8b8718de0964133862b18022fcc5fc84890c96013c0cc80770f1a1f5c3314bf59d662fec5fa82a718053afe6448c97054e324275ecebd104b0ae44124ebd996e0a7c66c4eb1974e0aa45cd45af807216ba152c2a519120adc65742a5854a) (ReplayFast.packedGroup 6 0x273a3d3c627049e35ca096c12d1e951e7e2ee8b468bef17dc5ff479b8b9a360c0e647938e1a38223c6cf150b121634499477d8b8637e23b6c3db19891d7e76380091e951cf635580d709b912de3b584b68e6b1624406472984420e922f5cdef0df9156e0058e8a896f1df43b6879f0f2617ac39e87350ed20ffc0de85d70e5216cc3d5879b0b32052c3c681d1100a1e9c3d8884d0eaa38943788a950bc62bdc3af855b0b1e16b454484b71c0e2a2a2f5c77d0eda1e7c3c987b50ed217aa3dac793145917ae54a85eb12511eae67e8a2d1526210c2c48a948f3f1e4c3a0876b14cd1df63b5877c82af055c79f477d8f26258a3b6c77d0b861db4737879e8f0f1e1c1d3479f8e6a270c39a8741085629ea3b6c7930e6a2a5c3d5876d0e6a1e7c55c87350e821ece2e68f390f5238fc53d47ab8e6a24d23d2c5cd1eed189631287a18b9a20023cfc73514851e4e21087410b861e4c6fc8b3c8f3716644184797814e2dc23c9c41508361d04524478d8bae1ca42d987a9108a074473087528f17346417f8d508d430b443508a1a8f0f0f1c543477d8e6a25d23bdc2431a9903a620383f7129d032e1b283631041031e04f8793018e032c074814f0ef907fe31681ff0d250cce3168f95066519861e081ae84bb09744c0463f87f6286a2ffc5ff0cc10ab601b863e853b177426e429b853a0ab415a829b19e50a7614e8c0b052e306214ec29d055e3012321c0a3160503fe00b801b01fd162e2c58e308bdb144428788fa89e717b42b984f30b890dae05680fe86d3309c3c38c2886a72b1c3bd836b18e60da4642434f8c860d4c1a74787897a3092321cc7d0c851dee563836b06c20d9463a44d58c9a135206fc77b1dbe13ec06f8053015a1a5404c8ddd01fd1dee7438da91dbe3a041af463f828e05ba2f0c1c31dad14ae2898d0283c7178431f40338066078a293c5890a55035629380d480ef172403b45a78b1a169a249c5c909251d2e0958ac08e0b12bc5b341a784e6069a233c4670125153e2a780928e030c441858a04888f20a43078dce84472cfc1114007888e001a31fc54f0c7d1bfe2ee8b4c893b172424e46e98bba2c22365c0d7164d1a460468f568ceb144c6b04665836e385a202c405160919760c3807f01e918c601a8ec683c718c476a81e28c3f184c79586008c2700b42608111018d0fa62ee8b44847308e430983e904a609445de461384722ee468b82551a3d08e611c8613047608f45ec461384722f2c1218d44847308e4120823f17a102060f7800b003602b4040460d8422083c304800b0521176e34a85da8bef33942618cde8bcb18b47cd45db83ba070414545d583262a42208c6290d221f54208459d9afa160c706459b81f23cb22b2c5d1017205640e7455f865a11122aec3cb0c2e186c00d86130c1a37a478183350b6e0f9c3878757066a098c14745458b9a15821c2ce03070a154a29ec37b06fa1562297c16d0ab114ae0aa8e748a47177c31c42698a0a09a2265c335077a1fd225fcb7d16dd10ee0db881c84d31af42e484a310a615942f388030abe17da0bbc74b1ca103b640287a91dfe10ec37e409381da024c225837304d222140bb886b012603b425f801b0c2e0a3c43780170c2637cc116887b038617c400184cb196e329c17882db187a04b466144cb8a7a132c3a08433114112fe0498269110a05dc435801b0c2e0a3c00b86131be608b443d80ed10ce113c44b844b002200742968b0f0c3e136444c85db113612fc28486ff111e218c0b78c8d02aa21b410d8c5e897f1b7c6518cb305b632fa0bbc86702ee218c0be80ed0126112c008844f003a06dc25f889b0a5638642ed8b130a46161c26c889902de223c05a8155106638ec63587ab090e3bc2294c5cd0a52057225fc17710c6173425f8529820e200c7a344bf82ee218c0ae889688db384c4024177912e024c0768f91113611b4447850908960044309860d002e05dc436867506e614b4109822919c505de44b809301da3e4444d846d111e1424225837302ee14b458c886f10ce227433180b5036e103c20f889881db09a444280ed1bba21ac210888d0ed6125e21b88a081db225c44a84a3012609a44428613002e218c076889b0a0a219c6f58803020e1fcc0ae886b1be621ec116849701ce3cb224bc44b1d42223c2988c8d1946086c436415d82fa06dc77340ed90ce03b4080c775111903b644a85d510c6112c2268533051222642c6815501da140c447859b0cba1dbc24b886d113a018c1dc840703361e843d48669039a12fc2d340ed90c60a2444c8155002200740b7853318d5024e08080ed10ba218c43380110036005c294852f112a03744478093017a01b45c340ed8036005c0818269110a03b4796886a81db217408088631136225c28680ed02fa219c0db8e771bd504061348885112e1514080886b1136219c2e6885d0a1a03b46d2885d10ce0574359818310f62b6c35e88a082bb17340db850d01da15743da815c820321742a2886b002e006c080889701da185c309859d11421b2c61f459d8b3a14f42268381086221ea2a2c269110a006c00b810316b109a633287710cca225c43382690eea226a134c89d0bae06f4397844b04d2218c37f85450cc622542f48803100a17942ad86e88a8b227413488630dfe227444c85451dc509a61ff81bd04d237c444c88050f52))) (q (ReplayFast.packedGroup 6 0x130c05a88df161e29ba264c41514f109d60c984c91c81067e0aa85430f1a10e42e8809b0e82070c0fb8c71076217e42938805100e1bc433487a30b8e169c3ee819d033e3bfc031887b07520ebc13d86730ce209d45298dfb1352121c3708b8518f11f760bc8d7c8763106c530409b82aa150c3ee81810762026a3eec7dd1491244e4e089950bf20ed42008e4e81db03b42e889c1134a244c2fc40ed882e03b453c409b9dfe026a4dfc4210836267a4decab9126a03b44e147d58a8635e43ea841d138126761d88a6101da267a3bfcb2f077e0e843bf827c85c31c8c170443d877e10f24ccc9991c191e2e3c58c4c8137026c53c49998b063a321f8c1c307e1212664e8cc104862e72058c1b31f6a02c234fc69f19410d266cc83488b7b212457b405f830e17bc1d2805f1d4a374c2dd8dd51051017e0c386571f4e08a40f0805f0b7a0e024c4c5bd03c125fe0ad8f3e81db05f40db80ed1be1244e6c78e00912f3b4c07e801e8b0316042b088970b0237cc20d8a5c912f160441bc41514ed142e036850b024d205e07787ac8d132c5407a406181ee01822c0ca9302bb05744b844af895e1a220aec58102ba205c41b45818ee220dc0ae8913154616044bf876b112d25fe0db83c5031619d447c80bd0a262dfc6cb880502961ea4368897f1312103455949898ed610dc51f497f866a132c4bdc71f074125b61208bf2926308044f188959ede0b4241bc83714ed19d61e2855e8b031dd4558415d8eea0572290c0091c8505760ae897089770edc780415d8ee2057221dc0bd0ce905762c084bb1be624c40ae876b087610cc290443b937e10c452f415d8ed62ac46f888050f5210ec4dd84bb066a0fac1de8e3d156237c43b58803020e16440be8e7901ce2b0c21b815d15510fae2df85c107d510ee44a843a8bfb21143d485fd0b56139a25dc4bb0ee22aca3bfc33700f5174e0de8af8897725c453b8ab1122624c41ff872f037a178c55185d31be220143d488451e121d5425d8b1b0efd0a66364829892ab35741578d0092271dd4489492b877a111213fc27f1311244e25a851d156100ee355852d064a0dcc06b803b05a904f620e89ba8077050409e803b1f6a1b9a30cc619003d2266036848e8c5706f4315451d8a3a20dc20a8a92906f1dac2168ab48a3b147453b40858e4637040c381e1106e16f404281651d6a0e02351c6710fa637ec7524573830e376c74b451d8a3a15cc44c89128d331a6435144ef85d213ba489c913137638b4732491395261d94463c423156922662b984211525225e52e8435156915ce28e8ddd137610dc2b9488f8176049240bcddd13750b3e06c82ce8a3b25c428e8a7689930cd43a084c88a3b205c6f9851d1526158621089ba8a3b29dc40b8df3102e24c45518df11006041c2b0888f0a3a1dac4df451d8ff20ef419a8e3d01ce1dac0ae80eb1552147447c456192621dc451e8df10b9a158440287a9036e207455948958b9a28f421b8561937a33fc2b0443b956e26fc21d8a3e911f10dc4dd48178b02205c52e40cf819e397a40bc41b1525197e13d89d504f1160652e84330ae5133e26782d88ae71dac55a4521886e2672279c0bb03991016407879d0809075e6f981d6815f016c2b985c509e602ba074c52101d225541fa8a268a43288c51783ff12a113ee07c84fb0b02205c2e081dc89f703e40ef429981f2148427d88110b822d8a14bc65f05320a7c14b429985323412437c3cf1d6d192e027864b1e750fbe39d83ee9077113c41d42998cbe0a6467b42979a6a0a5c6a544f7889a113c27b809290db21b44378c1b056630a2437c2bd0562351a436cd4318460ad46ae4843889a113c04985211085214e0538290908713dc7438edf09f1084e78882128b9f19b430e458b8b9e162a012c025142a283c2878a089077113440b8092906b20d411e823b172520d65c48255182520ce5c68c0d0486307a412c2e51a29206e29d8e28902f148427c480d8006333a150c00310160a84661480b800632da150c297192d029601a863101490a6e14d82a085170a2c34a80b181620782404c42d14490a861508809057633aa404cc07054630523ffc019001a036a3f3c17d1f251db65888d8f13311cb62bb857507411bae01c820e8d97181c74446af864611120f2c6af03ca327a357c6af199a08cc64a46af846e0904647469f9a7208dc1218b988c1733245d0825719ad17560a5897a893f01b44bf436d8e46064c1d28e531f4e077a0e0c053020a040c0e08e6f182d0d9e6ea898086c717742f881c101a212b424f85c50d5e1a7c375436186c23324648836718d10d861b08c8f06da319a1b0c36106c631721b2ce1b0baa0dbc1b28c8e8bab33441b08c98842b182c10a43db87b61db41ee8caa83af06340c981df0baa075c414418983122d5227ac62909e9152e0ad854a893f1774767429d8d560dcc06b852d0d960b5424f80b3053911ae6da846a880b02ec71343158b9a101430183148cf71cb433d87548fcb20145bf47e39c1e35da3efc74107e10a8614d8cf91a660a8461043f38fbe10041f989608fbf254c1fa8a248fbb29844ae8a5d0b9a1f746bc47d594c235e452e428d94f235e453b41c7851e3b7c14681c70b891f0e7548bf68c3f0aec30f43af8f560ee41d78922879b0f3471147c18bae39aa3dac0ad02051eae48789dd0762) (q (ReplayFast.packedGroup 6 0x106c46c40af9e5a04f418a80cf015e106c52b40af8e82070c0c385f10b3214ec2ee8b79015e1a442c287590bc10e7e067813d062a10e44df85990be2061c0e18e2d03b21d5c3938dc500fe227c1cf43a38946139a09ec067027a29746f98560827b019c4638067019e38b409e4315819e10e418a875d087a019c1d18315084a26ea18ac3a3062a0e8c0678e4b137d0e8e21180cf00ce10e41d18ab5087b346c3bb43a39c5a033a110c6a90e762ca2067c4230442033c18a42218442033c19dc423074508866f980cf083605de2118a64819f033c0bb8421167905de067899d06762b6c36486b30eca033c20b85cd0b2237c44018805101e1fcc3d487db0842270c4db840709d2260c0bb8995122639fc40e82e9131505de4ea843c819f0cec3be81930e46105c2f780670b02142c0678e531bb6077c35986c901ce040c23d841502ee249a067c9a90eca26f46f880cf096e3a9435986c9044212063d98a42844337c440787db100a1ea440187f3082a28945398e7f076a20742b384410b5213ba067c7650fba1d944de880f0fb613a440284670e46064c597841513ae0efc17083a10ad637041108339066e11042e3848115ce033a2e3c72303262cbc35140cf94022f342fe819914de31dc34c80cf06f62dc22b5c9d708ce064c39185c70402394c6ed86d30efd142e6f9833b8a1626fa03dc741038607dc2338de70bc20a14143833b067a01ec2b5450b88261f543b2850b080e32f43b2850b080e104c3a081c318e20b8c650456b83ee197c33885ce882f105c1dd448183b201ea20bc3b1082a37cc53c408f882e2cf2042c18b0f0e0e8202fc72303162cbc29d8599070215ac0b483c1035e017c047848101091d5e0c38d7a8ea7116c26d473d91f207a428e46a18a5a1cf2273c5031cf9131e34780c31646139c2d484c687d3059c1f440578a76015a348cdb50d59199e05e8b7f03d220142d487ed1aed18663788e0a8acb14142758f3288c311842ab4543862210ea259c18703b217c40e1873b028237142e28619096513ae75785e889d30ee4724447394b2086c4f7446b9c3a214220fccdb19420bfc61c441d9bb2199c7034419829607320e4c1b5039237f40f04349877e2b4a033c42300cd0226044832b0d223234339834880cf019c18a80670746019c20d8df314c90fce2da85c3083101e603c8388879b0cd46ff839d0e8e1cb41438dd50ead0eee21089c08747105453e43178b3e2b8a18ac42113890a3620d8a6484c70aec5fd41d58a2a352a0cfc51100de3e0a0a0c0f916b1049e06b8df48137080413180799caa0e1a033c7690eca019c25b828d00f2049c2a18ea50daa1b2436b809b02b605044bf8aad062214340778c7908d6313a0a0c5430e262ae455586fb062203bc63d846b18a5026e1468067096e3a9436b86c90daa1acc04d818b00f2049c2a18a41148628e46bc8407062214340778803101e313c3f987db0f3a11ac3d68b4f0b3e28c203cc28d00ce01e4210819e80f31c8c04d818b08ce150c0338713096e07647528e2d0ec6063459786d501621b3c1f9807901ea050401f81d501a61a841508dad13f10a361e68067033e10747978a1f1bda29820cfc995138225fc4e1412780ce234c47d897f11f903b621089a480cf1da43b2809b1266392c0768067137a10542e8854314f20a345378a7b083e201413380bd0b5216ac3f688450fc5019e3b28415013624cc72589bd01da062c1e0872307460e441a685d10a8629e4146888514f6200c402880f0fe61ea442287db0f3a10844d282e11bc60cdc18a856503a6074405b814b029e019c53984a91676146c5a48f99033d019e1888441110621fc0cb850d01de049c5a7859f14da0c5c03387cf07750c56499809b1bc60cdc1e082e11c96221425a818b0e460e8c2e881b50b5216ac0f087550ea6039c02c86f3062a12a459d851b033f03ec23e856d003e067c4144315910621fc53983150a1a13a4275829508e61adc27a49e98d92361a076c0ed0842026c4998e4b167903b6499809b1c9603b4344c18b07821c8c1d184670d120db24dec3f5080e29ea499c3cd137d107e28980bd083d1f7620a8a7a8b8f0c24500450b8836298a21fc6070ce209da1e6c3cd0827105420d8a48862b29cc500850d06290f36716809a833f05941e6417791be29b453983110f5a396428540ed882a237a04dc769013603b4499891912fe171a076c0ed02aa026c0cf854302e21e343be87651be60fcc0bb843f18ed067e2a1809b02e210e45c183d3033e24640ad8c66833f10e404d83d31706150c0b8815518cd026e0cf809b0826242c3ee89bd13ab1c8c3a087628fbb104c04d87dc882703b404dc19f0faa1df404d89270826248a3bec7230efa1d8a04dc19f01361f5636b859c833f067c3ea899c937b105c493499d8842242a3eec90b083a248a3eac19f01db05542a1878d0872174407687d50eca2b6c4de8add0d9e101c21089c10bf220143d48669108a073472885a7016a1d5422884c309b626ca3eac1550a861e343ea8f0f133a38520cfc19f0fba09d44d4c415124d1f760cf841b1245171e3b28934833f150c3c685d102aa067c3b28275099217e440287a91c0229ec20381d1036a37e20bbc1550ba213242fc8527100a203c3d48669108a1f6c70085a714f6114420381771c8a1d540e683110d16) (ReplayFast.packedGroup 6 0x1c4482463d80be25a2313c05f129112f631384bd080d17b62458939080d16160be85911cf1115e6b582f71a69105e28988c2872f0e5c2c242c791de17b447942138d020b1c31e8212825704ac6e44111882e2a52087c457021e044222bc45717d9044662681111a95115e60e81171859043e08e810f18a9094e1298bcd183a046c6a542a5854a2fea1adc35b1921104e3ab84571a3109461288d4d1a86095c5e641978e0a33d45e6824f1a9901ce0cb8072819b03342098bcc8caf195c62242a980120aa2027c5e5009e24e2243c03f0ffe05b437442c5814e0b1477d40339a92121c01944138e52352a064c0c919790b7e2f28f43082501ce01380730bc9050e16f81428f630a5406d475788ae1d5c67a47af848232823d6cba117f6046c66a42118422083c3048f108f3316d475d424d849a1e646ad82331a0d0a8e68582a31a7504b602c812c8f4f1e9c6b2848b17b51e9e242848717bd1446288851313cd1e263c48d6c8f372ebc5f082a317811e663cc824c8efb1df46b44799848208dc68047598eb2349a3c4cd07054634da3c3cc43054631223bfc6870a3e3722126cd2519d2093468e477d9a6a0a8c682475999d20a8c68a4757846a2f32394c11518990c463ab8311061a22b2129c2530e511d5e4a1830f115d1d0e2f887ee8d4f39b40f042df85be312416d8c4685bf0b7c4124253823e046461640cd8d4e2f7408b8b948193094c61c4001819200040664729972204745d14727847a2eea38fc11f19a9094e0898ba084a3094c5ef82511ab5094e12a825317ad1c163828baf04aa341a382c249048e2f7a22bc457048e08c45dd46fb99220abc66c46d189c61afa361c62d1f2a1792353c11f02263152351c6830d3b0b0477740c5858a375a03ac023013e01d43c480c48d2301643da45858732161225ec7bf0fae2b82019c4bd006501b6456890300da2512347ca4d0436276a046c08d191a19cc7a44665863e0382330c66112be109c4ad4661882a106c4ac46478d0a32ea24fc06b093d18c631880eb01e6239a318c8bb01de26aa30fc0eb01e622ca061c0bb018623d22c9c08113c9087603685930fd21e8c10e461380be2a4a2e8c00319b1098e66c8263192106a6375820f008606a2235cf8108d6083a2e7c6fb126916362c681d48b8f017c05d80c311c90eee19d83ba89cf017c54b44bf89ce12fc21b8aba86430f1419045a785de34ba13ecf3504f912fe2738775086e12fa2cac4b9151516363d784ee8aef017c527457580be299a21ccd9f087109fe05a827e843b3a1410e44e789ce1dd44e08abb0aea10b453c45759be610cc530456b8e561cbc53e44e98b1a191a273c4e70ac212fc02f8df309d1159e38f83411cd1158625f805f0866293a2a1c05f11d503b628f80ed08ed142e05a8e8289e31bec55e44ef8bae377a275c05f145913a62168a6689cf017c4d644c994a6021452d44bf80be2a6225bc05f125112be392872884b315dc2ba8258895b081421f44a3866a026a23dc373136911be1e3899115ad0cde3548d8481f3024c07c883a8293057c19b814888c703842ee8ad4887b3cb46be859d03221b243da44399e160fb2212c3bf1b5d081e1df8206883318844d743af88720eba15dc09f0c3d0a2615d82888827090c56f43f18e820fc2203c0270f4d0fd6095863086fb0df446643e98ba2169a19dc59907d10b8628f8704851b1b1436086c90126187210fc3bf043d0a2604f861283fb192474741d58bae19920ccc72501d905de3a18b1681db15fc38f8e94815f062c330406781d603bc4db405f85c2106c0bb80670b0202bc02f859515f902be211805f015e03b42038769157903b61468423015e017c3b48abd154a017c144841503aa03b46f984f114f903b605e8311082a175c0c9805f03fa1b440e681b50b56078407680e70fb21e64090844103321da449b41fd8f521ec40fe87d9109a1a3c2208769126e287453e84e9076a070c4fa8de514890b863b4805e851b108c02f84210ed227120eac76911fd04f619a8e6881db175c3d4884508322b42067c69d107e2ca2057c76f00bd023e2558222810b1af440b405f827a02bc033828d00be29dc1fa81bd0e79017e02f80af0825017e057841501da02bc146841511be0cec067808f137a02144428881030e17c42cc853b0622017c39184b71d4a1d8c36486d514e614346a54085811e1c8c057828d082a237c21c80cf067626f42f885990a76052c0b4816104ce12dc0428db314de0c4475287631c0e1b540ea8a6c80bf0f0402f82e11d4a37542d987931c210cee05787650675100635383bb8a4a01f46e8428d815e104c0578067106e033c0c5808f00fe0a342338723165e03d2146c0af067503b62118a7c811f02bc07680af011d04f626480af88420a3409e80af13820c441dd810b09c61434077810518761b9461b413d884204f414680af077726dc576843c862b1b0c14384ae827b10841dd828d015e04f418a80cf0872265445e8401084a10f621189c4884b21a427180930b9a166429d85ef15b61d9439183810d661b3c042846f06822c8421289b30a0a13ac756442590d2370c62c84631362052c5878509016a1e6a1ddc28d07750ec628686bd097d0e7e35e8564851b37cc057c423137e0e7c057828c80fb12b46ec845b0a4a058403e40af9e5a039c1d880af0a86))))) (q (q (q (ReplayFast.packedGroup 6 0x3a442b0413d80be001c0848a668243001c732410980be03962168a9881b3017c54540bb80be103c05d40d1800e12da05dc3fb14d1026e1dc87aa800f001c1948984808f0ce44bd40078ee2011c003809a816f182410686a50af1011e3b88007008e0c6c05b4047800e011a05bc43314c5026e3b58abc80ef1dc450d4047885a29ea008cdb10a79001e0238007029a01dc1008329079237c4407879d100a19a4193876b0b221d242e6801111fe22840a880e5087e018c04d80bb016e2a92008c047000e053403b820106520f246f8880f0f3a201433485910e92173400880e5087e026c21983c901ca018c193887b11b202ec52b80b78a2602f405b82e9024502ee59581c30d5604cc4f180d101b204ac353409b84020f240ae8109055a026a008c72b000e0534023807706520f246f88805108a19a4401884f064e164459581c30b9a04f46ff83491c8237a40a884a30e2e1bc4348801102ba179c3a786b30d161bfc498407786520f24193876b1656070c7488df1100a1ea403b88ff143a228405d87e5024a103c0e68aa5155e0554099815c80ef10cc6f8880f0f3a201442287a911b227f405d87e5024a103c1858b0b039a295c52d8c1d16ae294c0a58d891d8e00fc41c4047829a01dc003876b065a0c6c023812113ea37c440387a3026e23fa090c76b14c9011e21980070636273c003814d063601dc196832302422cac0e1887b11b227f402387e514b604cc52b41219be220143d4815d02aa23644fe80bb081e073203bc007063608940a685cd0242066c0c8876b13ea299447f83b304360604187806b00ee364c2fa8bb7154a14042868a9f0d562abc6c48e9d13b106462c88d9d0321066e112876b13ea2874532821b081e0c1a090c007029a164457b88070f4604840c88433101e1e7440387a306362cac0e1887b11b2273c187806b016e295c0238a5b026605740aa819b07521112023c6bd008d064659580f90abe03d46be83a901a6082c0bc81a105b2018c3dd4121829a164457b8007063608940d7843311b2273c4fe830f00d602ec20781211afe30740c88708835f05342c88af7100e1e8c39580070636089459581c30b3603e42af80f51afa3cb41d4800b0ae205e40738f131c560de41bb815d0aae06bc70581cb08a2213426389ec829b1dac0a6412581de14342e680bb061604920e5c1af0aae36dc02081ca83932484134891e829b001c49b8863029a17240a8c3c9000e2cac3a48e910692087c2b386f10b022ddc265414d926e0c6c2e44121901e1e7440287a9017618941898603024104a613f8e24800f1dac00383bd011e0ef4032c42d084e2992003c00700a30ca422240078ed6001c2e3806500a2023a032c00700ca023e4408a7c80cb157c2ea40078b8e157c2eb805114fa171c2af85d71be2203c3ce88030fe62014028855f032622144eb830f00d602dc5378007081e072450083230d56019424185250252057422f8e0708b6151c0b1816b0e1a1c1c19d808e825319a43d48e3b0a160fa2032c9d7061e29b404c80850a2a29cc28d8bce800f37c4407879d13ae0c3c03580b714de21fc3958805108a1ea42c885cd0b7a1d5403286f10c5228041918bcd0132120c70380070b0102de2898f82800f201c3d188050cd21ea40aa821707d206740e681b902fe001a032c29501761f94094887d039a29bc28a814b08bd01462c885cd0bc606f41ff872f0a5615cc6f88825163e1bc44018805029605440a680bb016e0e2c3e88449108a0cc43aa83e10c52079c33e8693103e1de417a817f00ca0bbc028856308ea129c09a45d791be175621688fe8b9310cc491427f8baa09fa2e3c9370a9f10b4493427f837a0ffc784872f0eaa09fc1f044b3888632f2237c83f0c7d0cae2ce87b31bcd04d62eb85c6821b04d43bf4075821a01d2046c32b011901f6227807c8803153c20043b987721f721b1c62115c10c563a28314818f18e4259402b8056031a044c46f01110cee29d836280fb0cec03e439f8b920e7a200c33b0801192e121864a853b0c9414e45658b9215923ccc8351065135611a84d48c4b175c70b43df8c4a001c090431b8326196472040e584020c6c1ef80e50f31089616482250f33064474640878b3e021a37ec7651531174e2e986fc81af1aac06b852d0f3122ae02f8960910710dc4d248818866292243ecd79100a1ea4493896114023df40aa81cc90d31424547485183d22a2a426c94d122a285c5068df10d7a142463141038126040c02c80aa810714c4041483f8b1220fa055cb3f01560e9241fc155104920ee4b08df3127d20de21b89ac904b353c57b48178b122a121f8c1f103de0fc443e45bd8b9616f22b9c5cb0ae51bf628e81bd0df915ce5468f4c8a730f0439181491b8215ca224c4490a72171a3f7c5150a262a023f2c5fd0fc9197e6f888070f46201433487a90302164402f815507d239340ce81cd08a2277403180b516ea197a230c14b02d21a5c6f7815c835f165c23040878782062c0b28087035d171e39781bd0b59139e2e38a04877f139c4ba413d877e04f22c5ca8b1512162c54947e39176017c45547dd8766293a3ecc97712c210bc49f47cf973a33041278c8a8f673a1c79647579dbe171222fca6d1bb229da076c45f01d9131e2eb84c680432e7c0108ccc8e53000c5d3470592ee1af44b746e992d2) (ReplayFast.packedGroup 6 0x39c54f8e3702662aba05dc0b9000e291205cc069010a070c1ec80cf1be2201c3d18805108a1ea440187f30b22173439580bb02a60eb4206854509d2207407c8b6d04ce073437886f90dea05740dd80bf0172295c43d88791c0e04cc26440b9817202d434586f11be220143d4815301f2201c2e681931c82039c1d880c10d721ad434988230fc2116407681231126224427a41238bba381c5a98a9a81db145410e40c19be2201c3d18803109e1f1c2c885e70e2e15a47828b6b075204641d28219060502fe33e87c5050502ee0428069000e10cc50f81c3019e37c4407879d1006213c04180070be217340c98e4101ce0ec405f815d01821acc29d887510e628e437f8a35017a144c0918bbf0176165c23c80ec81831cac2f3887510e628e438b813308ee28d45df8f51146102fe2e683b10e5637c4407879d100e1e8c40286691006213c2c881550a4e0fa44388a390dee114405d819d0ad205ec0bf85e705d60f7a05dc06300d62efc4e586730a3e1262034c08311fe02140e180cf1be2201c3d18805108a1ea4401884f0fe6164404185cd0e5602ec0a983ad081a1514274881d16da073437886f90dea05742d481bb03721a2c05a88d903263904073813711e602fc567868d0182130c26088cf11ee0c8c16c80690bce0bac6a58d490a3e36da034c85710b61c5c2b4871908ee2dac3c2806911dd04de42e88590266381c47b8ea111dd02ee003808311a5021604280070902033a042c0cf0106001c09e8085017637c440288450f5216442e68a29026e14ac412862b1e1238940ae8a37029627ec05a86f10bba10742ac86ab16a628cc2288899147502166f88805108a1ea440187f30b9a20240a987a5081a15145b68267039a29bc378875b0d1602d42ee8e0716a629b40428a72827b04f447087a511ad04f609e87a511bd04f621688d0826f20fc51240f9881213ca067c76b019d035e29d879e819f1dc449b85c9126e24d406b80cf12fe057404188a510c2218c2068e4101ce070c2e680f9122a0ec44978133125a2dfc133843b100a0c3c422890f09de0f0c0c981c30ace12bc4098125840a10e207cc86110c61f94092892d026624ba06bc76b0b8d026e0ad85cd1bde0dd2041c09b0106001c02f80f90756035c0a981279e6e293a07ccdf30136020c02f80d501af020c25b409b800e13ac041c76b01f2020c02f809b0b2237c440387a301ae0eb452740f99be603e2090c05f151d03e604d808300be035406bc007010613aa06ac7a514cd026e25b8083800e035406b80831afa05e478283a90abd020e041809a81af001c06a8083148a10cc50f40839be220143d484fb0ee217346f988551bf2039c0da808302a61e9440e81d114ea29fc204839f1436035c538408390aa039c6fb8df31be2201442288030fe6164427d8093065a1dc44048a47145228ec43b8b1f107e209471280f5016a05740a586f1010615645198465074628da06ac0f9024224dc27d832d0ee2173478b843310be249449080f5028a1cac48e80d50391048649b8df30a9d03462e685f302ba1e342e7854a819f001c48c40bb8f4a29f204dcdf1100e1e8c2c883ad0f4a292203dc05f14ce0ffc1df4007813602ec03d8db901a237c440387a30b22001c02f82210b02149c0aa86f10c46036473985770302393479b819d151227741d4806304020c7c572407b813604846f3843d0242001c04d87d50176379c14385e1067a1d0413a81c318e20f6402f83f101a237c440387a30b2201ec23383d7149e27740c083b90342018c03882390cd62a2205bca8f159e2a2a058c43d1bcd026e003805f14ce026c3b280d1016202ec00380b71be2201c3d18805108a173402f83bf11d6293c3978b1f07fe04dc05a875513ba1a2c3f840b7800e02c406880bb077e37c4402884510061f442c881bd0b9a1cbc58f83ff104a389405a875502961bc43458b2507ae09c41c5409b824202c405d800701a21aa404d80cf031a16043858b2907e61cdc39c81dd069632ec1ed409b824202ec00380b101a21aa46f888050f5206f42e68127064a160438585df165204f41f987390af20804599814b039e02d416a864703c205e404d88408163001c2ba80b70eca02c205bc0b10176064c00380d1016e033c2c0870b07e6076a067cdf1100a19a43d48803037a17342f1805f0a6e149c0aa8e3b07d21bc405a84511bea05440a68aa4816f02c406880bb0d520e4c0c9800701f20c9405b81270b021c2c2ef8b29027a1ce42bc81eb1666033c1bf837b0e4a0e82093cdf1100a19a43d48803037a17342f1805f0a6e149c71d83e90de211440938a9902a31cc42ca85ac829b38e447640b1800e017c53381930176001c7328723165e394c36b80b1016e0f6c19c828c827b0dcc22d829c817704f40038765077e02ec0e1813d0e8217c412c8de7000e017c3b28edf0b8a09d463887d501a237c44028a05081e05342ee85810cbe15da05dc13d0eca001c05d805f149e109c53340bb800e034409e805f140a37c4402814d02a202ec1df415197023de475240bb80be28140c885dd017637c440288450f52200c3e885910e46064c02f8a050b9a299c0de88250ae63c24397828102961bc41f0875502a215620c8c0bb1be220143d4805f0ba6299a0a8c3310d9a37841d3825b1b61053602f83bf0bfa2a2a09ec13d000e)) (q (ReplayFast.packedGroup 6 0x38b4037402b8eba001c0c380650be2173402f807b038600ac2cf80450092042c044873b0a46177c2a8881b094201f403f8b7f0a2602f4401880500ba1ea43f68703098a11442a9814b1c7216ac0fb80b708ee147c12f81990ca101fe003807b038600ac0228089013e01f639d81f7080101260228007005601ec032805f011201f425a804911d501f603e804911c901f644484008093177c024853b01160614063404580ca017c54980070056011403e807f062e35e4407879d0b3e019402f8087061e277203fc06501b201ec0e1808903c601f6047804580f6070c3ae80650be601140f881ef07de1dda015c07b0386001c0c380650be2173402f807f00fa00ac2cc809d0fde17a440287ed01121cec29185df1036128404680bd098a11442a9816102ce07dc7b88e8c813f017c0328a8a813b14ec3ae84a90c6601ba015c07b000e061c0158e8c811b019402f809d151500ae02f806500fe02743f780890e92173440b85f9100a1fb401580e70172023414a80d9152602f402f809f0926114c6bb849d0cce129420840b980be0194544409f82b639ca04ec07b00fa02240e181e2811f17340308065024102362e6805f140a1c04447407f80f6001c032805f00fe01f202ec5df00be017419b84e680fb01f403d40898eba01ba043c5130a3e10ec7c180e700c6361c3698d8c80bb16642aa85b90296114474d4045800e017403d80bf0282001c03e859f00ca37cc36d83d1011217c400381870db637cc04581c31b8a398c2cf806507a2011418e808c80fb01942e6805f1be601f202ec065000e017c03d805d00ff0504475405d800e01ec037806500be024c03f805d11d501fe6dc80650b9a017c03eca4f151e1bbc544407b805601942ba403b89a600ea037c0651cc9018607783b08077167c20085250bba116c703807d09b218ec2a384628057019402f8889007600ac060806f037a0194003805f00c210045168a8b07f207a2030c03b0056030403781bd00ca017c05c81e9077e1074545403b805603040378065000e346c0b48dd9037a0f6402f807b10a100ae032805f11120184032805f005628b404d8a928057017c0038065111a0304037803b07820524043807f037a17342f183ff0e5e07a4047873d0296053c0ac85370b1235e40c485731006201400f86f10dee1bcc3e887f3026a11243d48845013a0e2c31581d30eaa19ec198869307c2207c41381e70ef21814253802b08ea1aec28684ec80df027c01d8065000e173402f80d50b3201bc2a18a89145a02ec3d088050f520dd40a58765019d01be00380d50b32027c0de80650b9a017c0608a89145a14543d083f91cba20140f48a050f522a2c35581d306ea177405a814b16a6154c5478451091e018c0378ad913b9035604f803b037a019402f80d50e7a0fe451540d580be019404f809b1459027e032805f111200ec0328007013e166468d8169019f0f6402f8a8911d60efc03d858f0e5e14ac2de86191515027e032805f1526017c03288170b9a17e440287a9018218ac502880f0f3a19a4003809f15122a2c2c58e730de2052c50189dd061e067a060c03b017f01942a1409f80ca017c003809f017e0186032805f00c102fe1e0888d0a720db204fc4b50a3a019404f80bb80be2a642148a4e813f00ec0328007030e017c0a4809f09523b4c28d80bb02ca223400f88971e9d02ee28d8007030e3b4c254814900760f64032805f160e22344758a890ada145474984f90e2a397414988970dae0b3c502409f91d62a2454c8a8f057e1454077871a8077001c032805f0076168c04f88890cb9027e003803b0b46019402f88891526162402e8a2d1b3601fe1df876500ca042202ec08b0db6398c2cf818703b236540b2815f0782017201dc007030e019402f803b00fe13ec049888901e901862138a4e8077019402f806100762a245498e7315150186030806500be205c0de85cd110e222c5448a93149e14dc0ac814f00762a2c2878f730926114c4018805100e1fcc3f687e908522a6414c8a8f08e22bfc59683a31b16123432486b70e66027c0788b608077019402f8a89000e0f640c3852d00762814071828b085a0a0454c8d35053221a2030c06500be205c5498061145a366c1df876501c90186032805f000e1a24072405d80ba018205cc3d907f203a2055c89505b1023e2e681d11bde1cf2022c2651b323d4c24d80451a55018600f8acd00c101963b580648107173428a84051001019604180071bba023c0418064810b29ec512856b0ff501762f882c913120172041c0070cea01a61e2806903ae0f1402840699bf217040c38ddb03be0f1449586d70dca0ca427b8103015611f44144007800e01a405c83ab010602140a9805f024d02e6034805f010602146f980d4810b017c0348928810701a402f8007145901a63b5877100d22af405c8069010a033c6f888070f46164405d83ad14c6033c6f888050f52054c07c8a1b0646070c40387a30106001c2e681931c82039c1d880bf078612bc2b380c1155a03ec44e8b2b087216840998671040a09f416c40c1965605740b887130a4e0d4c67d8124817f12ec4f940bb800e290a05cc069010623f2034c0850386033c6f888070f4620143d488030fe6164403480b90176054c1d6840d0a8a13a440e82670de205742d4889f14ca22845528e411c0e) (q (ReplayFast.packedGroup 6 0x23e25f8972811b22dc04b408593e2001c4a4401982ba1c4c0b88019005e25d44a98157120901864f889831396252479e890e809327c40178948803325cc55c8ed11481002e00d800a8027166403080488017004c00580190109022e3e78249048e2e92044c06b00f9011e4e68941008e2742041c23b194901e603c83c30ed625dc03fc43312b901ee4bb893f086a257203cc76b097e0f3c7b383c3075201ec1e78f6707860ea43b5807880f7001c4858f0f1e0901e679e8923086a24da037cdf11215018632a8a4b12fa154c00686c71c6901262cc86550052155c71a8167042a35d201dc3410c9d005e1a3834e801f0114017804702d20f2c45c801700e2003c437876b02d201bc01d857d16a1003e3b5802f008e05a41e58017008a01c445c804900c2003c01dc07900de10d401d88ff143a1f945524071879605a445c8599066a3c0c2ae80af070e1e4c10f896480c305a445c859900c21bc4038843511fe27d450e83130106103c3f28b5f153e00ec552407193fa299446c840f0b1901be03c8183086a23fc54f80eb0b1e39e200bc02f008a011c0b483cb002e1dac0474017866a2d7400b4061871e01841c54047808e1dac0374047808e06dc2e68089075201c47a3858500fa201407380630f522114045840f03aa12cc03f81d30ed60ad45b6807a81171dac04640718112011c1e483a9000e173403e80710ed6022c4bc407186460f243b585cd075201f4031858501ce001c4bc8071027e14c421b843114a902260238585088a0cb4044408d886e10c44ff408981d60222045c06b086e01ea043cba117521d345d340859656263203fc1b70b9a074c2218e0480fb16440be87831e8d01be21b893680c30dec73d4047808a1dac01783bd066a38f41ce83eb1bfe3c0c0fd85f300c2111419183290dbe1b9437184e10bf63e746d184d7092a011c2fb8513058d01863b5802f077a0cd471e839d1bfe2cac0db805d008e125c10f80170962111c4088437126e28745578591081e1db200bc335073a018400b8ac480c337fc1438285066a05dc0308387071205ac0b1870d044501866ff828516022cac105820d108e0f3202ec3bd066a0fac6ff8b2b1e0614b4350884300ba087c6d88f9c80bb135c0d184d8808f10dc55240458ed6001c02289c5085629f2022c42d000e220a021c46d1be100be3b8802b800e0574015834d02b600bc3b5815b104210dc278402f9a1a2082015c76b005e00ac04e402f808600ae0238431008a01740158e4b005e298a015c02f00562da4023c02f00f900ae017805d0796011419a818b0aba011c3fa814b1bfe00ac08580071bd22dec19a83eb1c7a3c0c0ae85890b9a17e441088050de219a41c484250a92084c162845109be2b0c03081b7105610dc5534061938e01844dc402f8ed601bc218806f005e01e621b8a64805f05742c485cd005617e4402866900ba0f2c022833503f62c040c5802f073a1cb41f3864f00f219646ea84cb09c20974109814b08c2208459c874d01d62e5c08c8c5080df0174022802b02ba001c2e6806f010a10cc4e2406f8b1217e4402866907960cd40c5802f1c7a0fac32c8ac3138a01844db4045800e01140378a270856265a037c06f008a2892037c42b008a05742c485cd0bf22014422800700fe34347124045808a10ac21b876b14f9011603e805d0796001c4d2815d0b12173401585f9100a21143d488030fa2001c315898f0646011202ec15d0b1200ac02e8d7900de022c48c85cd02ba16240158d7900de201433480870119022e02e815d0b1200ac6bc806f0856249a037c8070f4620143d48803020e06dc0aa817d0ff22ba471d405d80ba001c0ae806f12123434293406f8ed6001c04589c480bb057403e800700ba2692015c77100de00ac0ae8da71bda027a037c15d00de35e440286690ee2027c104897f0812032c50d8f2701361dc419080d0813f00ac3b5806f013b10dc522409b82ba25fc2188a6280df00ac0ae8589000e1dc44e180431df21dac4e24043800e2652015c76b008600ac21b88fe808701bc015c02b0ed6010a046c4311245010e19685d9011a1dc42e68043011f10dc2188a64811b1dac196808c808705742c4833503f60ef46f48b010e5a17e44028669005e01e432780430995023600389c50bb2022e003886b02ba16242e6890b0bf210cc2938805133e1bc4334833503f60ef46f48b01084a1cb403c838b00873e24021822902de063c6ea408988622362043c335077a37a46ff8d5300f100be1de833500f237fc2518207003600ba042c007133d01f600389c280f710c446d402b8ed600ac0ae807b0ee21624042407b8056057403e88df0ee229ec19680490ad635e440181b70b1214dc2e685e30b5a201c3d188050cd21ea44018107036e249c0aa817d0ff238ec1f4819d01ce02d425c8063027629ba015c087005605743b5807a810f1dc4015815d0b12001c4ca8d9b138500ae21587710ed60574003802b117a01261e5855e805701240de8537000e17342f18d79100620143d4866900ba271c4868731005638ec1f485ad08a212e423d407f800e264c4bf89a680fb001c4d2407b885e026c522406f800e22f202ec007107e242a024c007009222fc21789008093001c41f88a3085e22a2022c5cd02522092015c1bd08de17aa003c05f00ca00ac37e807b000e) (ReplayFast.packedGroup 6 0xfac27f8f0303f6006450d822b088a1bc42708387029620840ae8f9d02d625d46d186e30dca1b7c26e84950186011c5ff40258ee2009401dc01912e9009600c807f00ee1dc401d802f003201fc0288305065202e420484b3199203a403d802480a31734003844507520f0c4f98065081232f4189805080cb235448d8089132d014645f87e7114d00ee00c807f00ee1dc41e28051003200bc03f859908d60f1422286df01c6038406180e917e20ae46014025963a14ec1b283611922156c2a683511d32331406c82a4803301a401d802500ca1d242f9801880d319d401dc76b004a1d2401d802b010d00ee2f98749007601a4012807f1d22006201dc76b004a1d24015808c804b00ec0128065877a157a012c025065201aa012c06500761d2403f85f300d601c40fd8f0301aa0092038c07f00f1009603f89c9077a07ec0388de91bfe0cd478186570bf6368c76f84471f3a38f427f86df0dc61b9426f8495013200946498ccb04962e8a035c92b00750196035803b0ed601fc7488065010d004606a80110e8d021e05a897680df350c04b8d010db209246ad406b807601bc04d807f1bfe2cac035821f1086024a035cf03066a2c046ff83bd1bd21d2403f81fb0a7603542238389070e1c340b5806b065a0174041c0830e8a36843588796810702a40e3868116e101ae1de83351c7a0fac6ff876b1bd201fc25884ff00d6111445a80b71b4630d415b8bea80df00ec1de874900fe01140fd8071066a3c0c595806f070a0354225821e80df103c3a4800f07120e1c378814b0f822014037406b888a368c04f403b80fe00ec0358079808a2532035c06b007602ec03f89c9014a387423586eb041e2cc47c085590b32165c01f85dd129a284c050832d00fe083c01f846b0b32387c7c085a50dd638743a4813900f2021c223884904aa020a050c0a1119d02ee03f80651299029601d807f0ed602ec182894d014a1034259807f139202fc0638cc8817f14ec2cc818b065a01fc4e48ec50dc607941b38131025e2bca05dc03b00fe272405d855f129a00ec03f83c50ed6032c20680bf130d032e03f83c5019e20143d4835b01a20e540a58c6513f102ee01d807f1392172c4a6844507520f1446780bb081a261c044891081770f14259835b19222c741ca83990492091c71a8cd71742069c02b40a5930e10dc4fd407d8f1e0a2201dc06b007501ee24380e0807701fc03e803b008a01ec10785a50c1a00fc07487c280fb01ac01d804500f601f40528305096502963b5803b008a17cc03d87d900fe029427d88550bb63c7c150812b0db2065c04240a58e9201fc01d80a516e20a8407082a90ffe029c2ee8a5105223a6423287110ab1029601d80450ed622d403d87d9032617c403f8df90b26170c36e86cf0db23c7c2318297014a03842b6850d032e1c544a3407d807601143b581d70fb101ee20583fd129d00ee6f9803a80f30f9c7ac833f019500ee01d806b8786014201dc76b00760f14035894900fe01e423586eb0b4a3e042cb86e9010d01e61d4844300f201f437d84b280f31b642e58949120a01e403d406b881e12cc2e5807f00d611ac1078f810b0e00fc72b8af70bba201442285fd154a2db415a8bfa80d7103c2598c91055e336403586d915e9025e4aa8d4280fb102c4a9406b8b9627d45b6884b08aa243a01dc55f0ed600ec03580ed0176102c077406b8b96252445a8905012e01ac664807d081624ea077c957086e24ea076c74901c500ee03f840f0076038422280e980fe1b7c04f82110ba102ee03f859908d60384222809f8dbe098a01dc5dd0e9201fc071809f0ae2160c23580bb0e2200ec4188f610ab63a6414781f2813f1d24071807f04d603a46ec8e070ab63d8474c809e81d31d243b5844501c6103c04c8ba10dc6182c4fa890f119610dc24f40e38bba2cfc29d807f031616640d481ab0cc609ac07183bb1ec2381a071c18b04d63b140d68b3f00fe06c44a5835f0af61c941ce8e990d3207cc06cc3e507c61d5a06acdb10709032e1be80ca81a31a5c4c740cf9be22452065ce570a5d031e61889f881830ba462a40bf836e10dc4fd8043122d02e600380b8817b29144ca8435143d02ee7ad8f5d031e0e82014c5dd005102e65238437132d02de07580ef1279024e226844f012603fc56140b5885a2582057c38f028e0e2204fc5250ea50236046893e813b347417e8d5e81371dac3ec4097876e254a047c00712f1004e009844480ff1abc009c01300fe1dac02284be80ff01fc3b5842d12ed022e2f984be80ff004c4b0407b8f9e022c5cc8255192901e6031807d127d004e3b8801280c3133426740138eea004a023caa10a26143c4784013802637cc0238a610866011c3b58aba808f01e4009800700c2011c1de807e80c3004c3b5800712ed011e6ee8df307a9004e3b5808f00f6004c3b58079012e260c1d48061077a003c023843513ed025e3b5807b0026025c04d83bd138a10cc4cf409b8ed6004c03d8097138a270c1d4890b132a37c4782840d100615a4259884f05d63a7a04bc097077a003c5b44097886e24dc3f38a4480f71dac04b83bd00f5025e3b5807900260f541ec883b011b10dc4bb401388861dac03c80131b0210dc4fa4013811e0f141e5807b005614ec2cc8013011a025c4e1835b081a265204bc35b16d2103421b84311441)))) (q (q (ReplayFast.packedGroup 6 0xe2400840838266276a040c3710a2a2a0a03bc0d50d0619fc017406d8c62017c30f406780ca23aa031c977000e2aea024c01d015e051c1a780108073144c28788b0804b122c3254021871a0d5c008401d871e0d4c0084003865a1dd400e8003088601fc36f83290dc61b9431b807f1d5603a46d1804101a2135c0f285dd00910076001807f0dbe00aa001c4430eea0ca4196876b0dbe1b5c37186e50ee20084001807f01a60204080803f003a181c304809e800701fc19480d300c6126419684e101c2041c04d8003004a27c4047806c804b0ca403f80e1020e026c6ee89788007018c001402180fe020c27080e1020e026c04e8077004a008403f82bd0c5e13844b6814c804b01fc08380e1013618bc0f58025057a2e1c01c806712f100965d3807f01c207ac06f80390382019c012407780fe041c070809b0c5e138406981eb00ee00e407180671ada052c4bc407789321eb403b81511185038e03f810701c2026c31784e103d600e4033814f0f5e25e204ec62f09c2054c04e80d3057a038c5c7864101d9054e6b182fd1a41038e26d82bd181e0da4615874d08e5020e03f80e300fe174403f80ed0c0e26040aa8152803b07ac03f8083003a3aaa0aac2ef00fe0a9c17b8d2c81c7034c24c80e3174605540ab8bc717860af42428b8b05962f243a68a9c82af0a9c17b8be882ab2f0417b8be282a7202c03f40e397ce2f7c1538bc481032fd403f40679afa0204046402580ce30f2010cccf194e0094010823301c6325a0a8cbdf17ae09045dd414f99ae053615e8c00829735741208d26804b00946674021999e329c11f8ba68007182c0108003004b329c1208ce68007000c15e82c5004a2e1a01dc7bd0f0e0ae401d41498efa052415382b919dd052669e829f1a1d05165d582a7176100ee01d87bc828335046b8829f1a25017602e8788817b006c4a84011803628b43b58953097e001c00880bc80b307b402c40878c12021a035c0b700d503fe565819481ab3e340174045808a035205cc0b901fd02a614d80a8827f07c43768078816b2dc405a406780ce23dc07988bc826b04d409dc7750276258a07dc07101f600ba09ec63d151104ee2f98769097d01666da805882731eac1d783b9125104de06780b4826b1da402f842312ed04ce003894280b3028c02c801e823304644b1413191d2001c457411d80be0ed4482400189820474098831900be00043c8879510321e042ff41318f961f2440c87fd0bfd04be003896282531b3c7528776824f166438940e781ce1592092cc4d05ea34ba043c60f0956021a091c05f0cc104660038a9481070a54041406b895a01aa055c0ab00d50186030806a8017002c035407f80fe01aa084c2950655041e14a821082070a541544101852a268a07fc31500d503ee14a8efa81f30a541fa40f5852a274a078c2950ebd037e14a80de81df0dcc03540ed852a16ba074c2951dbd038e14a826c81c30a5413740db852a3a1a06cc2950d29035614a8daa81a70a546d840d1852a17ea067c20300d5032e161806a818f0b0403540c3850e01aa05fc20100d502ee14a832e81731a6c03540b7863e01aa05ac2d900d502a6169806a814b081403540a181a601aa041c2a901b6020c05383ec813f01fc0358853101a202c2e8800319ce0f7453c89d704ae09043948ca70022091204dc3bd1bfe354c6f440999192001c45640198032336464882af1979003e0078f70812f003c3a14093801e2cd2046c00f1cd9022600787d2810f003c2484083801e071203dc00f1c5d01e6007861c803f003c00f40778f4e2f7202ec05d1a220a7c69f405d85720a9c678404f804e08d4027402b8056098a022c72303da07c40c983a680870174444402f85a20a84035401d8b663d0200dc05f12a5003e43380790036226c007804480371dd403c400f80f201fc433807b113a00bc30b861b003a006c008800710f621ac00781b7086a21d41a388a10086218c2db85b500ed01ee03d889b0ee601e203dc86700f20044003876710f621ac21a88a0805f00bc02f8866805f0404017407980f2219a017c86700be226c017888c80f3017c4464077851e1f7a038c7c305aa01aa037c2d703e601ae035894d00be281400889fd000e263c21a8a1d00be1dac502406b9432253402f8775140901a64558a6680cb017c45a405d80be2192028c62713b9011e6048d090982341201dc2a7188100ae01582b9056e300a015cbf1057a325a008c7710021009611f8bf280230044022803a80231dac008401980320aac15c8cc28033322c1598c9680231dc40128011064e00644ba8019008e37cc03f8a1b0172102449a8df102a620143d4869713850046012832d0032009403f8a1b00220ef44f9802b0dd6083c2d28e1f007e1f0c09c844710921e6415882b519b100ae00c8011077a27cc03f8a1b12ea02e420481f51921004600c807f00a23c0c02e80110055017619a872d1e062c046ff807f0032286c01283870712052c378882102ba01740b5870d0105014600c804700fe286c4f980510dd6083c2d28e1f007e21b41288a4308120edc48340518032011c4f9807f12ea286c05c840900de0edc49a40478cea00963b58024805700ac4ba4025804a0ef419a8dff1bd2011c11584450de21c2c270815d16ee0e1a023c025077a0cd471e8dff00fe37a42588e9116f6) (q (ReplayFast.packedGroup 6 0x5403b40218432001c0028cd90dae1b9401980270042316c6b582bb0136031c1788d3a804319e417f8c5500622fb406382f31891003e00786d70dc6001c0108237004f310c17f8d0a8043315c17f8d6e801f003c3698219000e1e2c118801d98860bb4685400f9f0e35341188d06800f001400e8027043200ac00380b5005e02a40078412800f1da400e802700560014019807f005a014c372802100de005c1b58ea50162048c003402d84321b8c34f402b84321b240154027803a001401386c91f4e00ae36b80b50256104a013c01d000a009c05a802f0152003c2098653032d009e00e800519b200cc37286e3004201bc00b803b00fe33a46948d231822093433c802d098207fc752834d07a10086371802b00821a7a00ec0050042009c019801d0dca1b8c01e802b008233a46948d231a4a2eec24584bc80830b24414812d08fa16fc752403d99b201bc00b803900773a94164403999d234a4691803d182100ce3b580ba803b00843728033004e0084002875d19b21b8c023803b00960bcc00e809f175e341c676848b018e00e200ec2f3003a2f040638040803b18b433c82f300fe08642f284d50d861edc1c884b50fd600740278d35018e046c3d68072809f141c281804e807700cc013802119b200ec063804705e634d46768d3705be2f02023cd0b1ad635bc16f8be2807700cc01380210eba336403787b509c600d401d87b70fd6010400e8d6b05be35ba00ec679003901065f18bdd172200f633c8030807718b43008f9b172100d604f8baf1a16032c6834033804e0084002876919b2014c019809f1a16140401a86e3090600ac6838039808e07f2019c0210dca014c01380050eba33640198d6b0cf21934015806f185a1ed430084e30f6e1fac35f403380a6009c0028769005601bc05687b506d600d41708032806b025474e80d28057028c09581370d0d009e36b8021816a0084082822708fe2cec29040218ed20014042401d8c9a1afa00bc7410c8d003e070810d02561a1c37382e10cde003a006c11f1a4500260108395003900160158005001200bc00c807f001a01dc00a86d3007100567968cbd18721b540368cd5022e1f8a006c02b0012006401780a7000a336400a80170dce00e401a89991ba60a4c30a86770082009c006803d015d009e11780dd096a009c01d8c90804f0d341a280210d5a009a020c061008202aa024ccf51a9a12f45e640398256020a00bc6e1001200bc3b4802b003203840538671000a01fc00780c30cee18540448ea50ce600541178cd9007212d40248011068a005c139826501c61b0c0a08cf4809300d41178cd9069a017401d8d0a801f003c1494039806a122479a80cd0091005600487690056006400280150cda19cc3388765005e029c03f803500ce0a4c33b822f19b21b84032834d00ba35ac685808100be00ec01c87b912cd019e06180df0bc101963888dbd0bc20a4a02eccd90cf201fc01780a7045e0d3402e803b096a122479a80cd00cd017603f8cf51a0a0bb40408c4302562ebc38f8064807718b47ca81f8802b1da400280090056006401a802f014e33643738765002900d60828c3919b60bb465e4015802a00ce2ce8292802b183c33b86850e223a941a682770706336c65e8c9118d2335c1998fb90ea10026002802b016e0024351869d01ea183c4ea810301e208b420f4009816e0014015822f0eba336436b86e50dc602740a4805d0cf2192400480d109160d8c40a87eb0d7e1394078803a80130984095803b05fe1d62002c02b000a2d243328005169227a4364802b01c200bc0538033006a2bb43a08e0d0ade15fc390871d09fa2b0c6dd80790dc216c407483eb00d609e44ef8f69001200542348dcd0c8900d636482931b7615fc0994033805e029c5a48f34800b1b2401580a301b202dc07080050066167455f403395da00d405b803304f100d63a08f8e806702e43648671001f01ec706400581b202dc017802b01461b24059800f0e96190c00286e104f1003e06c80b7005e32ec30786470d9200ac07e8ea5045a003c020803504f204e405b807f0d9208bc3b48cd901f200cc08f804980ca04c2007c6770d9202dc070802b045e17bc66c800f015615040df84b515f6021c268851b01ae1b9c4d0804904e6042407c80330d86050667482e71a1504e637081099ad6348c1738d4a806700cc67a40f997c62eec1738bcc81b300ac36484e3045e1d7466c810901b2027401786790dca1b8c0a4805d0c921afc417881906c6122c07c80d08213028c084883d0f6100ae05a802b016d046e09c83d7184634745eb8d5b1ab2090c08d84c1118904fe460805f115904de28c8f3481bf18d409f40d381be034c462851513d5032e2458501018e032c60480471a12046c20c85170fee209a047c8dd082a238a014c34f011d009e0b6802902e9004e01385ec8007000c0094133852606cc39f41018ec22bc2041c69104f1001e041868f000e0402083c61312e1040610d895a8143028409b40ed9516017c4b540e581ca299a054c0ad014602a2071c0e3175e2ecc1ac8bac81c7038c5ea836f17a5038e1aa835d17c903860f581ef005d037e28880d30a1e2322069c9e7082e2782068c79b028a0ae414f8bc6815f0d2c01040178092005c0084081810204c204fc6e51a09027615181408137304417f8c32811f) (ReplayFast.packedGroup 5 0x33c0468d7c80031da400286c50d92001c117876b0da61b5400780c50012030400280c500220004006401185d22fb2000ccd90c4208bc15a8000801333646a68d4b183a13040048c4d021e0bec68c825d179a122c03a805f0031002666c8621183a352c34880091a322f3412980230049003e364800500e200fc007812500b2004a007c00f05ba0ba4624400f800a01c401f86c900b200240078bbb05b62f02007c6c900e23d2c02d86d3000a00fc02c8007001209ec0518db5020a1d8436a876b0eca03ec6f3803f03d6029405f828d002214fc04b800f078e03fc38f80150b2e0b8c6928d230916023a00ac8a511f2369c0b98ac8801f0d0c1e981270125001e3b586c9000e003c7d38009002a007412a8726803b007411d86d31a4900763698bde802b34645e686d30ef5003e00386c90d8a00143b486d30daa32f40068255047a003c1868015003304c43184015988e09745ca400f847a0334007825d188d003e08b8cd4801b0ba462b40078d921b1400287690daa001c7d381050012003c3178bb50132004c171800c8027169c68c400f8012041412980988013014c09587b500e1001e09f810f019a18bc12e8142800b1d7466c8005000e00243b5800f002a33643ae8005000e00243b5800f002600646268b95048e0324460805f06210066002800700121dac66c875d001e004c00c8be31aa2091c08988ca803333643b48005000e00243b5875d001e004c31680b5003200bc33c801d0dce065c0108f9b0d861edc25a87eb05da01246a684830c921b4429a401d8ed61d7400786e1019a0072010c2ed1799007605388cb0826266c3918adb0265004e00e8cf4801f1b8c36b86e50176003c04f8c431a160be4272803519d9003e05d8013001e2f8c5ca8bdd0cf2192417c84e517821afc063882d00fa2e42007c0bb049e101c3df87d7001e316c62a848b06c5003e12780bb009a0c040078d6a802718b462b8d6f1ace19e417c8d37018e30bc14484c11619003e08a801280131d94002800f00aa00241668020801f009c0078007000a1d7466c8ce9188e1dac0148d190492349436982ed1a5100a637186d70dca02ec6928d291a46192433c82f909ca345435f80c7105a01f46084027801e001c0028cd9004e1b5c3b286e5006600246238d2900720be40638d14801317bc45b89810e46181c308865b0ec616cc2dd800906ce0e5c1c0839b0052015c387400980aa00ac01686cb001100b62cc8e5a805700dc0d28090804f003c0038005004e008462382e91a31008645b87cd15b60352007c007001e0084013802b05fe0b946a8402b98b60b9c6264027803201fc00380158d92))) (q (ReplayFast.packedGroup 4 0x2a640458003003f046441b40198006008400e801512c61da40098119135a06dc07980230022007c00185ef004200640c583bf003a005400d88eb12c6010c7258adb145a1cd420681070a7616646e18101000e142462a40238006007400a80f30aca10ac3598adb00d1006600180211252008c3b48003153210dc00c40238006007400a89630026046429489ac8043000c5278021023210c44d640218006293c001876908662a6200fc42b00d10076001801c8037000c00d801d827604644d6842b086e10c40348a9915da293a00dc003002a04ec08c89ad0026143421b8a9901d6042c0828c3b08561d94218806915ba293a00cc9ad1be6039200ac003024225ba009c0030221004600180ec801b003400280030ed22a52006c005000604ba002c00d0e92017c3b48011000a003c00180010e82002a002c003000e00343b4801100be25cc2c7800515ee203c20a841b0fb601a44ae84411c5a09d408e801a800b000c00687690e920014005c41500d10016001830d000a0c24182805f00861d042f0800b08362574720833f01ee04a4050801e8023000c02f83f7080601a405e805f04ea003e20d895c801b017c004c76512e9001e001813c8003000c75281290dae0002002c00300a1000600281eb0d821b24003800f0002041406d80ad1976) (q (ReplayFast.packedGroup 3 0x17c49f80050e0a003400c800100221414359800f0006001c56d8ea51ba601a400b83f708ad0066001800700be001427187050eca10540348add001d0016003805f127e04d400c8003002600140008011000e002c003805f083625740738e408003000c3b283bf000e017c0218415083601a44ae85e10e8209d456d8045068202f4146840308ba03bc0004019800e017c49f81350031001600380050033108c03140078006006c4758019000e26b42998118800f000c00e801501e60064280801b11d6258c29985310a5a004c00380110b9a163c59b83a28033000c0108a99003e1dbc00c40218eca006600189630032) (ReplayFast.packedGroup 1 0x3000e002c0008015000e017c211841b12ee2bb44ae4001800e1084271800700be0014382876909c6001c02f80050e0a002400984e3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20785 : (runProg 6 (evenMask 217) (s20785,get4 s20785 0) p20785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h31 h60 h64 h78 h80 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20785 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z920,(R (R Z5461 u60 60) u124 124),Z920,Z920⟩,⟨Z1531,(R (R Z6927 u16 16) u80 80),Z1531,Z1531⟩,(R u49 Z2495 49)⟩,⟨⟨Z179,(R (R Z4542 u60 60) u124 124),Z179,Z179⟩,⟨(R u23 Z1044 23),Z5753,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1833,(R Z7248 u94 94),Z1833,Z1833⟩,(R u113 Z2714 113)⟩,⟨⟨Z348,Z4903,Z348,Z348⟩,⟨(R u31 (R u23 Z1168 23) 31),Z6148,(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,⟨Z2049,(R Z7444 u94 94),Z2049,Z2049⟩,(R Z2972 u60 60)⟩,⟨⟨(R u43 Z522 43),Z5201,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1348,Z6680,Z1348,Z1348⟩,(R u107 Z2239 107),Z3328⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨Z971,Z5597,Z971,Z971⟩,⟨(R u31 (R u23 Z1580 23) 31),Z6978,(R u31 (R u23 Z1580 23) 31),(R u31 (R u23 Z1580 23) 31)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z4728 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z5821,Z1101,Z1101⟩,⟨Z1890,(R (R (R Z7311 u16 16) u80 80) u94 94),Z1890,Z1890⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z374 u16 16),Z4995,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1241,(R (R Z6272 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u120 Z2085 120),Z7527,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z590 u16 16),Z5257,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1409 u95 95),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u45 Z2299 45),Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R (R Z5644 u60 60) u124 124),Z998,Z998⟩,⟨(R (R Z1651 u16 16) u64 64),Z7069,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2557 113)⟩,⟨⟨Z265,Z4789,Z265,Z265⟩,⟨Z1124,Z5960,Z1124,Z1124⟩,⟨Z1959,(R (R Z7338 u16 16) u80 80),Z1959,Z1959⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z405 u80 80),(R Z5076 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1293,Z6356,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7627,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5304 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1442,(R Z6809 u94 94),Z1442,Z1442⟩,(R u109 Z2326 109),Z3498⟩⟩,⟨⟨⟨Z139,(R (R Z4110 u60 60) u124 124),Z139,Z139⟩,⟨Z1021,(R (R Z5699 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1772,(R (R Z7175 u16 16) u80 80),Z1772,Z1772⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨(R Z297 u78 78),Z4858,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1152 23),Z6052,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1995,(R (R Z7379 u16 16) u80 80),Z1995,Z1995⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z489,(R (R (R Z5145 u60 60) u78 78) u124 124),Z489,Z489⟩,⟨Z1318,Z6472,Z1318,Z1318⟩,⟨(R u43 Z2214 43),(R Z7739 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z776 u95 95),Z5382,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1491,(R Z6852 u94 94),Z1491,Z1491⟩,(R u109 Z2363 109),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5474,Z924,Z924⟩,⟨Z1536,(R Z6937 u94 94),Z1536,Z1536⟩,(R u113 Z2507 113)⟩,⟨⟨Z184,(R (R Z4578 u60 60) u124 124),Z184,Z184⟩,⟨Z1088,(R (R Z5758 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1853,(R (R Z7294 u16 16) u80 80),Z1853,Z1853⟩,Z2731⟩,⟨⟨(R Z352 u87 87),Z4924,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1203 23),(R (R Z6172 u16 16) u80 80),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2054,(R Z7457 u94 94),Z2054,Z2054⟩,Z2989⟩,⟨⟨(R u107 Z547 107),Z5210,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1355 u94 94),Z6717,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2243 43),Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u87 87),Z5607,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u31 Z1585 31),Z6997,(R u31 Z1585 31),(R u31 Z1585 31)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z227 65),Z4750,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5842,Z1105,Z1105⟩,⟨(R u109 Z1918 109),(R (R Z7320 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2775 120)⟩,⟨⟨(R Z379 u16 16),(R (R Z5018 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1245 120),Z6296,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2089 120),(R Z7536 u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z3105⟩,⟨⟨(R Z612 u80 80),Z5267,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1413,(R (R Z6777 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2310 45),Z3452⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,⟨Z1002,(R (R Z5660 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7098 u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2576 49)⟩,⟨⟨Z271,Z4794,Z271,Z271⟩,⟨Z1131,Z5980,Z1131,Z1131⟩,⟨Z1969,(R (R (R Z7353 u16 16) u80 80) u94 94),Z1969,Z1969⟩,(R u120 Z2821 120)⟩,⟨⟨Z455,(R (R (R Z5085 u60 60) u78 78) u124 124),Z455,Z455⟩,⟨Z1305,Z6384,Z1305,Z1305⟩,⟨Z2177,(R Z7653 u94 94),Z2177,Z2177⟩,Z3158⟩,⟨⟨Z679,(R (R Z5324 u60 60) u124 124),Z679,Z679⟩,⟨Z1450,Z6816,Z1450,Z1450⟩,(R u45 Z2331 45),Z3546⟩⟩,⟨⟨⟨Z150,(R (R Z4242 u60 60) u124 124),Z150,Z150⟩,⟨Z1027,Z5715,Z1027,Z1027⟩,⟨Z1780,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1780,Z1780⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z307,Z4863,Z307,Z307⟩,⟨(R u31 (R u23 Z1156 23) 31),Z6076,(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,⟨Z2018,(R Z7402 u94 94),Z2018,Z2018⟩,(R u49 Z2902 49)⟩,⟨⟨Z501,(R (R (R Z5162 u60 60) u78 78) u124 124),Z501,Z501⟩,⟨Z1322,Z6488,Z1322,Z1322⟩,⟨(R u43 Z2224 43),(R Z7783 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5387 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1514 u94 94) u95 95),Z6878,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u45 (R u43 Z2395 43) 45),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z5483,Z931,Z931⟩,⟨Z1541,(R Z6950 u94 94),Z1541,Z1541⟩,(R u113 Z2512 113)⟩,⟨⟨Z188,(R (R Z4637 u60 60) u124 124),Z188,Z188⟩,⟨Z1093,Z5773,Z1093,Z1093⟩,⟨Z1879,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1879,Z1879⟩,(R Z2756 u56 56)⟩,⟨⟨Z357,Z4953,Z357,Z357⟩,⟨(R u23 Z1209 23),(R (R Z6236 u16 16) u80 80),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2062,Z7479,Z2062,Z2062⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z556 107),Z5221,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,(R Z6722 u94 94),Z1360,Z1360⟩,(R u43 Z2249 43),Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R Z5622 u60 60) u124 124),Z990,Z990⟩,⟨(R u31 (R u23 Z1589 23) 31),(R Z7005 u94 94),(R u31 (R u23 Z1589 23) 31),(R u31 (R u23 Z1589 23) 31)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z237 65),(R Z4759 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,(R (R Z5854 u60 60) u124 124),Z1109,Z1109⟩,⟨(R u109 Z1931 109),(R (R Z7325 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2785⟩,⟨⟨Z386,(R (R Z5044 u60 60) u124 124),Z386,Z386⟩,⟨Z1254,(R Z6316 u94 94),Z1254,Z1254⟩,⟨(R u120 Z2094 120),Z7572,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z616 u80 80),(R (R Z5282 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1419,Z6789,Z1419,Z1419⟩,(R u109 Z2315 109),Z3458⟩⟩,⟨⟨⟨Z113,Z3881,Z113,Z113⟩,⟨Z1006,Z5671,Z1006,Z1006⟩,⟨Z1731,Z7114,Z1731,Z1731⟩,(R u113 Z2603 113)⟩,⟨⟨Z283,Z4827,Z283,Z283⟩,⟨(R Z1143 u94 94),Z6012,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1987,(R (R Z7360 u16 16) u80 80),Z1987,Z1987⟩,(R u120 Z2870 120)⟩,⟨⟨Z470,(R Z5117 u78 78),Z470,Z470⟩,⟨Z1309,Z6404,Z1309,Z1309⟩,⟨Z2202,(R Z7657 u94 94),Z2202,Z2202⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z694 u16 16),Z5361,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1461 u124 124),Z6824,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2336 45),Z3589⟩⟩,⟨⟨⟨Z161,(R (R Z4457 u60 60) u124 124),Z161,Z161⟩,⟨Z1033,Z5730,Z1033,Z1033⟩,⟨(R u43 Z1789 43),Z7192,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2667 120)⟩,⟨⟨(R u23 Z319 23),Z4874,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1160 23),Z6096,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2029,Z7418,Z2029,Z2029⟩,Z2946⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1326,Z6560,Z1326,Z1326⟩,⟨(R u107 Z2230 107),(R Z7791 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5409 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1518 u95 95),(R (R Z6917 u16 16) u80 80),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5500 u60 60) u124 124),Z936,Z936⟩,⟨(R u31 Z1576 31),Z6967,(R u31 Z1576 31),(R u31 Z1576 31)⟩,(R u113 Z2517 113)⟩,⟨⟨Z192,(R (R Z4684 u60 60) u124 124),Z192,Z192⟩,⟨Z1097,(R (R Z5787 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1886,(R (R Z7305 u16 16) u80 80),Z1886,Z1886⟩,(R u120 Z2763 120)⟩,⟨⟨Z365,(R (R Z4988 u60 60) u124 124),Z365,Z365⟩,⟨(R Z1227 u56 56),(R (R Z6256 u16 16) u80 80),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2076,(R Z7503 u94 94),Z2076,Z2076⟩,(R u43 Z3016 43)⟩,⟨⟨Z579,Z5247,Z579,Z579⟩,⟨Z1395,(R (R Z6764 u16 16) u80 80),Z1395,Z1395⟩,(R u107 Z2272 107),Z3393⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R (R Z5635 u60 60) u124 124),Z994,Z994⟩,⟨Z1625,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1625,Z1625⟩,(R u113 Z2552 113)⟩,⟨⟨Z258,Z4769,Z258,Z258⟩,⟨Z1113,(R (R Z5866 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1950,(R (R Z7330 u16 16) u80 80),Z1950,Z1950⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z400 u80 80),(R Z5058 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1284,Z6336,Z1284,Z1284⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7601 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z625 45),Z5296,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1430,Z6796,Z1430,Z1430⟩,(R u109 Z2321 109),Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4038 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,Z5685,Z1016,Z1016⟩,⟨Z1756,(R Z7141 u94 94),Z1756,Z1756⟩,(R u113 Z2616 113)⟩,⟨⟨Z292,(R (R Z4846 u60 60) u124 124),Z292,Z292⟩,⟨(R Z1147 u94 94),Z6036,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1991,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1991,Z1991⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z477,(R Z5127 u78 78),Z477,Z477⟩,⟨Z1314,Z6436,Z1314,Z1314⟩,⟨Z2206,(R Z7735 u94 94),Z2206,Z2206⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z772 u80 80),Z5372,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1466,Z6843,Z1466,Z1466⟩,(R u109 Z2356 109),Z3615⟩⟩,⟨⟨⟨Z172,(R (R Z4502 u60 60) u124 124),Z172,Z172⟩,⟨Z1038,(R (R Z5744 u60 60) u124 124),Z1038,Z1038⟩,⟨(R u107 Z1818 107),Z7232,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z335,(R (R Z4891 u60 60) u124 124),Z335,Z335⟩,⟨(R u23 Z1164 23),Z6120,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2044,Z7430,Z2044,Z2044⟩,Z2964⟩,⟨⟨Z512,Z5196,Z512,Z512⟩,⟨Z1337,(R Z6588 u94 94),Z1337,Z1337⟩,(R u107 Z2235 107),Z3317⟩,⟨⟨Z905,(R (R Z5440 u60 60) u124 124),Z905,Z905⟩,⟨Z1525,(R (R Z6922 u16 16) u80 80),Z1525,Z1525⟩,(R (R Z2458 u16 16) u64 64),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z5463,Z921,Z921⟩,⟨Z1532,(R (R Z6928 u16 16) u80 80),Z1532,Z1532⟩,(R u49 Z2496 49)⟩,⟨⟨Z180,(R (R Z4543 u60 60) u124 124),Z180,Z180⟩,⟨Z1067,Z5754,Z1067,Z1067⟩,⟨Z1837,Z7255,Z1837,Z1837⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z349 u87 87),(R Z4905 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1171 23),Z6152,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2050,Z7451,Z2050,Z2050⟩,Z2978⟩,⟨⟨(R u43 Z531 43),(R (R Z5205 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1349,Z6692,Z1349,Z1349⟩,(R u107 Z2240 107),Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5598,Z982,Z982⟩,⟨(R u31 (R u23 Z1581 23) 31),(R Z6992 u94 94),(R u31 (R u23 Z1581 23) 31),(R u31 (R u23 Z1581 23) 31)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z221 65),Z4734,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R (R Z5825 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R (R Z7314 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z4999 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u120 Z1242 120),(R (R Z6276 u16 16) u80 80),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2086,(R Z7533 u94 94),Z2086,Z2086⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z591 u16 16),Z5258,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1410,(R (R Z6773 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2300 45),Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R (R Z5650 u60 60) u124 124),Z999,Z999⟩,⟨(R u128 Z1669 128),(R Z7073 u94 94),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2558 113)⟩,⟨⟨Z267,Z4790,Z267,Z267⟩,⟨Z1125,(R (R Z5968 u16 16) u80 80),Z1125,Z1125⟩,⟨Z1962,(R (R Z7339 u16 16) u80 80),Z1962,Z1962⟩,(R u120 Z2816 120)⟩,⟨⟨(R u1 Z414 1),(R Z5078 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,Z6360,Z1301,Z1301⟩,⟨Z2155,(R Z7643 u94 94),Z2155,Z2155⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z5310 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1444,Z6811,Z1444,Z1444⟩,(R u109 Z2327 109),Z3506⟩⟩,⟨⟨⟨Z141,(R (R Z4112 u60 60) u124 124),Z141,Z141⟩,⟨Z1022,(R (R Z5705 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1774,(R (R Z7176 u16 16) u80 80),Z1774,Z1774⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z298 u78 78),Z4859,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u31 (R u23 Z1153 23) 31),Z6056,(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,⟨Z1996,(R (R Z7383 u16 16) u80 80),Z1996,Z1996⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨Z495,(R (R (R Z5154 u60 60) u78 78) u124 124),Z495,Z495⟩,⟨Z1319,Z6476,Z1319,Z1319⟩,⟨(R u43 Z2216 43),Z7763,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5383,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,(R Z6853 u94 94),Z1509,Z1509⟩,(R u45 (R u43 Z2383 43) 45),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z5476,Z926,Z926⟩,⟨Z1537,Z6942,Z1537,Z1537⟩,(R u113 Z2508 113)⟩,⟨⟨Z185,(R (R Z4579 u60 60) u124 124),Z185,Z185⟩,⟨(R Z1089 u87 87),(R (R Z5765 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,(R (R Z7295 u16 16) u80 80),Z1856,Z1856⟩,Z2734⟩,⟨⟨Z353,(R (R Z4934 u60 60) u124 124),Z353,Z353⟩,⟨(R u23 Z1204 23),Z6176,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2056,(R Z7458 u94 94),Z2056,Z2056⟩,Z2991⟩,⟨⟨(R u107 Z548 107),Z5211,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1356 u94 94),Z6718,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2244 43),Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5611,Z986,Z986⟩,⟨(R u31 (R u23 Z1586 23) 31),Z6999,(R u31 (R u23 Z1586 23) 31),(R u31 (R u23 Z1586 23) 31)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z231 65),(R Z4751 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1106,(R (R Z5844 u60 60) u124 124),Z1106,Z1106⟩,⟨(R u109 Z1924 109),(R (R Z7321 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2776 120)⟩,⟨⟨Z380,(R (R Z5026 u60 60) u124 124),Z380,Z380⟩,⟨(R u120 Z1246 120),Z6300,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2090,Z7554,Z2090,Z2090⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z613 u80 80),Z5270,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,Z6780,Z1414,Z1414⟩,(R u45 Z2311 45),Z3454⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1003,Z5662,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7103,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2579 49)⟩,⟨⟨Z272,(R (R Z4796 u60 60) u124 124),Z272,Z272⟩,⟨Z1133,Z5984,Z1133,Z1133⟩,⟨Z1979,(R (R Z7356 u16 16) u80 80),Z1979,Z1979⟩,(R Z2839 u87 87)⟩,⟨⟨Z459,(R Z5090 u78 78),Z459,Z459⟩,⟨Z1306,Z6388,Z1306,Z1306⟩,⟨Z2178,(R Z7654 u94 94),Z2178,Z2178⟩,Z3165⟩,⟨⟨Z688,(R (R Z5349 u60 60) u124 124),Z688,Z688⟩,⟨Z1451,Z6819,Z1451,Z1451⟩,(R u45 Z2332 45),Z3547⟩⟩,⟨⟨⟨Z158,(R (R Z4244 u60 60) u124 124),Z158,Z158⟩,⟨Z1028,Z5716,Z1028,Z1028⟩,⟨Z1781,(R (R Z7182 u16 16) u80 80),Z1781,Z1781⟩,(R u120 Z2660 120)⟩,⟨⟨(R u23 Z308 23),(R (R Z4865 u60 60) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u31 (R u23 Z1157 23) 31),Z6084,(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,⟨Z2020,Z7411,Z2020,Z2020⟩,(R u113 Z2924 113)⟩,⟨⟨Z505,(R (R (R Z5169 u60 60) u78 78) u124 124),Z505,Z505⟩,⟨Z1323,(R Z6536 u94 94),Z1323,Z1323⟩,⟨(R u107 Z2227 107),(R Z7784 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5392,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z6885 u16 16) u80 80),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u109 (R u107 Z2409 107) 109),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R (R Z5485 u60 60) u124 124),Z932,Z932⟩,⟨(R u31 Z1573 31),Z6954,(R u31 Z1573 31),(R u31 Z1573 31)⟩,(R u113 Z2513 113)⟩,⟨⟨Z189,(R (R Z4639 u60 60) u124 124),Z189,Z189⟩,⟨(R Z1094 u87 87),(R (R Z5776 u60 60) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1883,(R (R Z7301 u16 16) u80 80),Z1883,Z1883⟩,(R Z2757 u56 56)⟩,⟨⟨Z359,Z4957,Z359,Z359⟩,⟨Z1213,(R (R Z6240 u16 16) u80 80),Z1213,Z1213⟩,⟨Z2064,Z7483,Z2064,Z2064⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z557 107),Z5236,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1362,Z6726,Z1362,Z1362⟩,(R u43 Z2251 43),Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z5624,Z991,Z991⟩,⟨(R u31 (R u23 Z1590 23) 31),(R Z7006 u94 94),(R u31 (R u23 Z1590 23) 31),(R u31 (R u23 Z1590 23) 31)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z239 65),(R Z4761 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,(R (R Z5860 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1939,(R (R Z7326 u16 16) u80 80),Z1939,Z1939⟩,Z2787⟩,⟨⟨Z391,(R (R Z5048 u60 60) u124 124),Z391,Z391⟩,⟨Z1278,Z6324,Z1278,Z1278⟩,⟨(R u120 Z2095 120),Z7574,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z617 u80 80),(R (R Z5289 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1421,Z6791,Z1421,Z1421⟩,(R u109 Z2316 109),Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1007,(R (R Z5677 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1742,Z7116,Z1742,Z1742⟩,(R u113 Z2605 113)⟩,⟨⟨Z285,(R (R Z4835 u60 60) u124 124),Z285,Z285⟩,⟨Z1144,Z6016,Z1144,Z1144⟩,⟨Z1988,(R (R (R Z7363 u16 16) u80 80) u94 94),Z1988,Z1988⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z471,(R (R (R Z5124 u60 60) u78 78) u124 124),Z471,Z471⟩,⟨Z1311,Z6412,Z1311,Z1311⟩,⟨Z2203,(R Z7688 u94 94),Z2203,Z2203⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z695 u16 16),Z5362,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1462 u124 124),(R Z6830 u94 94),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2337 45),Z3601⟩⟩,⟨⟨⟨Z162,(R (R Z4458 u60 60) u124 124),Z162,Z162⟩,⟨Z1035,(R (R Z5735 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u43 Z1801 43),(R Z7193 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u120 Z2673 120)⟩,⟨⟨(R u23 Z320 23),(R (R Z4880 u60 60) u124 124),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),(R (R Z6108 u16 16) u80 80),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2035,Z7419,Z2035,Z2035⟩,Z2952⟩,⟨⟨Z509,(R (R (R Z5184 u60 60) u78 78) u124 124),Z509,Z509⟩,⟨Z1327,(R Z6573 u94 94),Z1327,Z1327⟩,(R u107 Z2232 107),(R u128 Z3306 128)⟩,⟨⟨Z883,(R (R Z5415 u60 60) u124 124),Z883,Z883⟩,⟨Z1520,(R (R Z6918 u16 16) u80 80),Z1520,Z1520⟩,Z2435,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z941 23),(R (R Z5506 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u31 (R u23 Z1577 23) 31),Z6972,(R u31 (R u23 Z1577 23) 31),(R u31 (R u23 Z1577 23) 31)⟩,(R u113 Z2518 113)⟩,⟨⟨Z193,(R (R Z4700 u60 60) u124 124),Z193,Z193⟩,⟨Z1098,(R (R Z5799 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1887,(R (R Z7307 u16 16) u80 80),Z1887,Z1887⟩,(R u120 Z2764 120)⟩,⟨⟨Z366,Z4989,Z366,Z366⟩,⟨Z1238,(R (R (R Z6257 u16 16) u80 80) u94 94),Z1238,Z1238⟩,⟨(R u120 Z2078 120),Z7507,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z586 u16 16),Z5248,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1400,(R (R Z6766 u16 16) u80 80),Z1400,Z1400⟩,(R u107 Z2273 107),Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,Z5637,Z995,Z995⟩,⟨(R u31 Z1626 31),(R (R Z7062 u16 16) u80 80),(R u31 Z1626 31),(R u31 Z1626 31)⟩,(R u113 Z2553 113)⟩,⟨⟨Z261,Z4774,Z261,Z261⟩,⟨Z1114,(R (R Z5867 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1953,(R (R Z7333 u16 16) u80 80),Z1953,Z1953⟩,(R u23 Z2806 23)⟩,⟨⟨Z402,(R Z5060 u78 78),Z402,Z402⟩,⟨Z1286,Z6340,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7602 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z627 45),(R (R Z5300 u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1437 u60 60),(R Z6797 u94 94),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2323 109),Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4039 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,(R (R Z5690 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1768,(R Z7142 u94 94),Z1768,Z1768⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z294 u78 78),Z4848,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1149 23),(R (R Z6040 u16 16) u80 80),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1992,(R (R (R Z7367 u16 16) u80 80) u94 94),Z1992,Z1992⟩,(R u120 Z2879 120)⟩,⟨⟨Z478,(R Z5128 u78 78),Z478,Z478⟩,⟨Z1315,Z6440,Z1315,Z1315⟩,⟨(R u43 Z2210 43),(R Z7736 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5377,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u31 Z1467 31),(R Z6849 u94 94),(R u31 Z1467 31),(R u31 Z1467 31)⟩,(R u109 Z2357 109),Z3619⟩⟩,⟨⟨⟨Z173,(R (R Z4504 u60 60) u124 124),Z173,Z173⟩,⟨Z1040,(R (R Z5750 u60 60) u124 124),Z1040,Z1040⟩,⟨(R u107 Z1819 107),Z7236,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2687 49)⟩,⟨⟨Z341,(R (R Z4895 u60 60) u124 124),Z341,Z341⟩,⟨(R u31 (R u23 Z1165 23) 31),Z6124,(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,⟨Z2046,Z7434,Z2046,Z2046⟩,Z2965⟩,⟨⟨(R u43 Z516 43),Z5197,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1341,Z6640,Z1341,Z1341⟩,(R u107 Z2236 107),Z3324⟩,⟨⟨Z906,Z5442,Z906,Z906⟩,⟨Z1527,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1527,Z1527⟩,(R (R Z2459 u16 16) u64 64),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R Z5470 u60 60) u124 124),Z922,Z922⟩,⟨Z1533,Z6933,Z1533,Z1533⟩,(R u49 Z2505 49)⟩,⟨⟨Z181,(R (R Z4544 u60 60) u124 124),Z181,Z181⟩,⟨Z1076,Z5755,Z1076,Z1076⟩,⟨Z1849,(R Z7263 u94 94),Z1849,Z1849⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4918 u60 60) u78 78) u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1201,Z6156,Z1201,Z1201⟩,⟨Z2051,(R Z7455 u94 94),Z2051,Z2051⟩,Z2979⟩,⟨⟨(R u107 Z542 107),Z5207,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1353,Z6696,Z1353,Z1353⟩,(R u107 Z2241 107),Z3340⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u87 87),(R (R Z5605 u60 60) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u31 Z1582 31),Z6994,(R u31 Z1582 31),(R u31 Z1582 31)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z4748 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1103,(R (R Z5836 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u45 Z1898 45),(R (R Z7315 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z377 u16 16),Z5000,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 Z1243 120),(R (R Z6280 u16 16) u80 80),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2087 120),(R Z7534 u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u107 Z3045 107)⟩,⟨⟨Z606,(R (R Z5265 u60 60) u124 124),Z606,Z606⟩,⟨(R Z1411 u95 95),(R (R Z6774 u16 16) u80 80),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u45 Z2301 45),Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z5651 u60 60) u124 124),Z1000,Z1000⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z7078,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,Z2574⟩,⟨⟨Z269,Z4791,Z269,Z269⟩,⟨Z1127,Z5972,Z1127,Z1127⟩,⟨Z1965,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1965,Z1965⟩,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z437 65),(R Z5079 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z6364,Z1302,Z1302⟩,⟨Z2175,Z7647,Z2175,Z2175⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z5311 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1445,Z6813,Z1445,Z1445⟩,(R u109 Z2328 109),Z3517⟩⟩,⟨⟨⟨Z146,(R (R (R Z4178 u60 60) u78 78) u124 124),Z146,Z146⟩,⟨Z1024,(R (R Z5706 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1775,(R (R Z7177 u16 16) u80 80),Z1775,Z1775⟩,(R Z2652 u60 60)⟩,⟨⟨(R Z299 u78 78),Z4860,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1154 23),Z6064,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2006,(R (R Z7384 u16 16) u80 80),Z2006,Z2006⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨Z499,(R Z5155 u78 78),Z499,Z499⟩,⟨Z1320,Z6480,Z1320,Z1320⟩,⟨(R u43 Z2222 43),(R Z7777 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5384,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1510,(R Z6854 u94 94),Z1510,Z1510⟩,(R u45 (R u43 Z2393 43) 45),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5478 u60 60) u124 124),Z927,Z927⟩,⟨Z1538,Z6947,Z1538,Z1538⟩,(R u113 Z2509 113)⟩,⟨⟨Z186,(R (R Z4580 u60 60) u124 124),Z186,Z186⟩,⟨(R Z1090 u87 87),Z5769,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1858,(R (R Z7296 u16 16) u80 80),Z1858,Z1858⟩,Z2742⟩,⟨⟨Z354,Z4935,Z354,Z354⟩,⟨(R u23 Z1206 23),Z6188,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2058,(R Z7459 u94 94),Z2058,Z2058⟩,Z2992⟩,⟨⟨(R u107 Z551 107),Z5215,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1358 u94 94),Z6719,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2246 43),Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u87 87),(R (R Z5614 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u31 (R u23 Z1587 23) 31),(R Z7003 u94 94),(R u31 (R u23 Z1587 23) 31),(R u31 (R u23 Z1587 23) 31)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z232 65),(R Z4752 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z5850 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u109 Z1925 109),(R (R Z7322 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2778⟩,⟨⟨Z382,(R (R Z5033 u60 60) u124 124),Z382,Z382⟩,⟨(R u120 Z1247 120),Z6304,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2091 120),Z7561,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z614 u80 80),(R (R Z5274 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1416,Z6782,Z1416,Z1416⟩,(R u45 Z2312 45),Z3455⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z5667,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7109 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2588 49)⟩,⟨⟨Z273,Z4806,Z273,Z273⟩,⟨Z1137,Z5992,Z1137,Z1137⟩,⟨Z1981,(R (R Z7357 u16 16) u80 80),Z1981,Z1981⟩,(R u120 Z2867 120)⟩,⟨⟨Z460,(R (R (R Z5099 u60 60) u78 78) u124 124),Z460,Z460⟩,⟨Z1307,Z6392,Z1307,Z1307⟩,⟨Z2200,(R Z7655 u94 94),Z2200,Z2200⟩,Z3176⟩,⟨⟨(R Z692 u16 16),Z5358,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1453,(R Z6820 u94 94),Z1453,Z1453⟩,(R u45 Z2333 45),Z3553⟩⟩,⟨⟨⟨Z159,(R (R Z4304 u60 60) u124 124),Z159,Z159⟩,⟨Z1031,(R (R Z5722 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1782,(R (R Z7184 u16 16) u80 80),Z1782,Z1782⟩,(R u120 Z2661 120)⟩,⟨⟨Z309,Z4867,Z309,Z309⟩,⟨(R u23 Z1158 23),Z6088,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2021,(R Z7414 u94 94),Z2021,Z2021⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z506 u78 78),(R Z5173 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1324,Z6552,Z1324,Z1324⟩,⟨(R u107 Z2228 107),(R Z7787 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5394 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z6892 u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u109 (R u107 Z2419 107) 109),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z5489,Z933,Z933⟩,⟨(R u31 (R u23 Z1574 23) 31),Z6959,(R u31 (R u23 Z1574 23) 31),(R u31 (R u23 Z1574 23) 31)⟩,(R u113 Z2515 113)⟩,⟨⟨Z190,(R (R Z4640 u60 60) u124 124),Z190,Z190⟩,⟨Z1095,(R (R Z5780 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1884,(R (R Z7302 u16 16) u80 80),Z1884,Z1884⟩,(R Z2760 u56 56)⟩,⟨⟨Z360,(R (R Z4963 u60 60) u124 124),Z360,Z360⟩,⟨Z1215,(R (R Z6244 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2067,(R Z7492 u94 94),Z2067,Z2067⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z558 107),(R (R Z5244 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R Z6739 u94 94),Z1388,Z1388⟩,(R u107 Z2269 107),Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R Z5629 u60 60) u124 124),Z992,Z992⟩,⟨(R u31 Z1591 31),(R (R Z7053 u16 16) u80 80),(R u31 Z1591 31),(R u31 Z1591 31)⟩,(R u113 Z2550 113)⟩,⟨⟨Z247,(R (R (R Z4765 u60 60) u78 78) u124 124),Z247,Z247⟩,⟨Z1111,(R (R Z5861 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1943,(R (R Z7327 u16 16) u80 80),Z1943,Z1943⟩,(R u23 Z2802 23)⟩,⟨⟨Z392,(R (R Z5054 u60 60) u124 124),Z392,Z392⟩,⟨Z1281,Z6328,Z1281,Z1281⟩,⟨Z2097,(R Z7599 u94 94),Z2097,Z2097⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,Z5290,Z618,Z618⟩,⟨Z1425,Z6793,Z1425,Z1425⟩,(R u109 Z2317 109),Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,Z5679,Z1008,Z1008⟩,⟨Z1754,(R Z7139 u94 94),Z1754,Z1754⟩,(R u113 Z2613 113)⟩,⟨⟨Z286,Z4836,Z286,Z286⟩,⟨(R Z1145 u94 94),Z6020,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1989,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1989,Z1989⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z472,(R Z5125 u78 78),Z472,Z472⟩,⟨Z1312,(R Z6416 u94 94),Z1312,Z1312⟩,⟨Z2204,Z7695,Z2204,Z2204⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z697 u16 16),Z5363,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1463 u124 124),Z6837,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 Z2338 45),Z3602⟩⟩,⟨⟨⟨Z164,(R (R Z4460 u60 60) u124 124),Z164,Z164⟩,⟨Z1036,Z5736,Z1036,Z1036⟩,⟨(R u43 Z1802 43),Z7200,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2678 u124 124)⟩,⟨⟨Z328,Z4881,Z328,Z328⟩,⟨(R u31 (R u23 Z1162 23) 31),Z6112,(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,⟨Z2041,(R Z7425 u94 94),Z2041,Z2041⟩,Z2953⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5190 u60 60) u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1335,(R Z6580 u94 94),Z1335,Z1335⟩,(R u107 Z2233 107),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z894,(R (R Z5416 u60 60) u124 124),Z894,Z894⟩,⟨Z1522,(R (R Z6919 u16 16) u80 80),Z1522,Z1522⟩,(R Z2456 u64 64),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R (R Z5507 u60 60) u124 124),Z960,Z960⟩,⟨(R u31 Z1578 31),(R Z6973 u94 94),(R u31 Z1578 31),(R u31 Z1578 31)⟩,(R u113 Z2521 113)⟩,⟨⟨Z194,(R (R Z4724 u60 60) u124 124),Z194,Z194⟩,⟨Z1099,(R (R Z5814 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1888,(R (R Z7308 u16 16) u80 80),Z1888,Z1888⟩,Z2769⟩,⟨⟨Z369,Z4993,Z369,Z369⟩,⟨Z1239,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1239,Z1239⟩,⟨Z2079,(R Z7522 u94 94),Z2079,Z2079⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z587 u16 16),Z5252,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1407 u95 95),(R (R Z6767 u16 16) u80 80),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u107 Z2275 107),Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R (R Z5640 u60 60) u124 124),Z996,Z996⟩,⟨(R u31 Z1627 31),(R (R Z7064 u16 16) u80 80),(R u31 Z1627 31),(R u31 Z1627 31)⟩,(R u113 Z2555 113)⟩,⟨⟨Z262,(R (R Z4781 u60 60) u124 124),Z262,Z262⟩,⟨Z1115,(R (R Z5872 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1955,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1955,Z1955⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z403 u80 80),(R Z5066 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1287,Z6344,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7619,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z628 45),Z5301,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1440,Z6801,Z1440,Z1440⟩,(R u109 Z2324 109),Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4040 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R (R Z5695 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1769,(R (R Z7173 u16 16) u80 80),Z1769,Z1769⟩,Z2626⟩,⟨⟨(R Z295 u78 78),Z4850,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u31 (R u23 Z1150 23) 31),Z6044,(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,⟨Z1993,(R (R (R Z7368 u16 16) u80 80) u94 94),Z1993,Z1993⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z483,(R (R (R Z5135 u60 60) u78 78) u124 124),Z483,Z483⟩,⟨Z1316,Z6456,Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R Z7737 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3211⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z5379 u60 60) u124 124),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u31 Z1468 31),(R Z6850 u94 94),(R u31 Z1468 31),(R u31 Z1468 31)⟩,(R u109 Z2360 109),Z3620⟩⟩,⟨⟨⟨Z176,Z4514,Z176,Z176⟩,⟨Z1041,(R (R Z5751 u60 60) u124 124),Z1041,Z1041⟩,⟨(R u107 Z1827 107),(R Z7239 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2688 49)⟩,⟨⟨Z344,(R (R Z4901 u60 60) u124 124),Z344,Z344⟩,⟨(R u31 (R u23 Z1166 23) 31),Z6132,(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,⟨Z2047,(R Z7435 u94 94),Z2047,Z2047⟩,(R Z2968 u60 60)⟩,⟨⟨(R u43 Z519 43),Z5198,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1342,Z6648,Z1342,Z1342⟩,(R u107 Z2237 107),Z3325⟩,⟨⟨Z907,(R (R Z5451 u60 60) u124 124),Z907,Z907⟩,⟨Z1528,(R (R Z6925 u16 16) u80 80),Z1528,Z1528⟩,(R Z2483 u80 80),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,Z5473,Z923,Z923⟩,⟨Z1535,Z6934,Z1535,Z1535⟩,(R u113 Z2506 113)⟩,⟨⟨Z182,(R (R Z4577 u60 60) u124 124),Z182,Z182⟩,⟨Z1077,Z5756,Z1077,Z1077⟩,⟨Z1850,(R (R Z7293 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z351 u87 87),(R Z4919 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1202 23),Z6160,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2053,(R Z7456 u94 94),Z2053,Z2053⟩,Z2982⟩,⟨⟨(R u107 Z545 107),Z5209,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1354 u94 94),(R (R Z6715 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2242,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u87 87),Z5606,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u31 (R u23 Z1583 23) 31),Z6995,(R u31 (R u23 Z1583 23) 31),(R u31 (R u23 Z1583 23) 31)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z226 65),Z4749,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,Z5837,Z1104,Z1104⟩,⟨Z1913,(R (R Z7316 u16 16) u80 80),Z1913,Z1913⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z378 u16 16),(R (R Z5009 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,(R (R Z6284 u16 16) u80 80),Z1244,Z1244⟩,⟨Z2088,(R Z7535 u94 94),Z2088,Z2088⟩,(R Z3047 u124 124)⟩,⟨⟨Z611,Z5266,Z611,Z611⟩,⟨(R Z1412 u95 95),(R (R Z6775 u16 16) u80 80),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u45 Z2309 45),Z3451⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,Z5652,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7086 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2575⟩,⟨⟨Z270,Z4792,Z270,Z270⟩,⟨Z1128,Z5976,Z1128,Z1128⟩,⟨Z1968,(R (R Z7349 u16 16) u80 80),Z1968,Z1968⟩,(R u120 Z2819 120)⟩,⟨⟨(R u65 Z440 65),(R Z5081 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R Z6368 u94 94),Z1304,Z1304⟩,⟨Z2176,Z7648,Z2176,Z2176⟩,Z3153⟩,⟨⟨(R u109 Z664 109),Z5312,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1447,Z6814,Z1447,Z1447⟩,(R u45 Z2330 45),Z3536⟩⟩,⟨⟨⟨Z148,(R (R (R Z4180 u60 60) u78 78) u124 124),Z148,Z148⟩,⟨Z1026,(R (R Z5714 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1779,(R (R Z7178 u16 16) u80 80),Z1779,Z1779⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z300,Z4861,Z300,Z300⟩,⟨(R u23 Z1155 23),(R Z6068 u94 94),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2017,(R (R Z7388 u16 16) u80 80),Z2017,Z2017⟩,(R u120 Z2889 120)⟩,⟨⟨Z500,(R Z5160 u78 78),Z500,Z500⟩,⟨Z1321,Z6484,Z1321,Z1321⟩,⟨(R u43 Z2223 43),(R Z7782 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5385,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1513 u94 94) u95 95),Z6874,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u45 (R u43 Z2394 43) 45),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z5481,Z930,Z930⟩,⟨Z1539,Z6949,Z1539,Z1539⟩,(R u113 Z2511 113)⟩,⟨⟨Z187,(R (R Z4612 u60 60) u124 124),Z187,Z187⟩,⟨(R Z1091 u87 87),(R (R Z5771 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (R Z7297 u16 16) u80 80),Z1859,Z1859⟩,Z2754⟩,⟨⟨Z356,(R (R Z4949 u60 60) u124 124),Z356,Z356⟩,⟨(R u23 Z1207 23),Z6220,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2060,Z7475,Z2060,Z2060⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z5219 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1359 u94 94),Z6721,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2247 43),Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5615,Z989,Z989⟩,⟨(R u31 Z1588 31),(R Z7004 u94 94),(R u31 Z1588 31),(R u31 Z1588 31)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z233 65),(R Z4758 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R (R Z5851 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2780⟩,⟨⟨Z385,(R (R Z5039 u60 60) u124 124),Z385,Z385⟩,⟨(R Z1248 u87 87),Z6312,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u120 Z2092 120),(R Z7569 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u45 Z3115 45)⟩,⟨⟨Z615,Z5276,Z615,Z615⟩,⟨Z1418,(R Z6784 u94 94),Z1418,Z1418⟩,(R u109 Z2313 109),Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z5669 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7112,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2602 113)⟩,⟨⟨Z277,(R (R Z4810 u60 60) u124 124),Z277,Z277⟩,⟨(R Z1142 u94 94),Z6004,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1982,(R (R Z7358 u16 16) u80 80),Z1982,Z1982⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z466,(R Z5116 u78 78),Z466,Z466⟩,⟨Z1308,Z6396,Z1308,Z1308⟩,⟨Z2201,(R Z7656 u94 94),Z2201,Z2201⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z5360 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1456,Z6823,Z1456,Z1456⟩,(R u45 Z2334 45),Z3581⟩⟩,⟨⟨⟨Z160,(R (R Z4360 u60 60) u124 124),Z160,Z160⟩,⟨Z1032,(R (R Z5729 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1784,Z7191,Z1784,Z1784⟩,(R u120 Z2666 120)⟩,⟨⟨(R u23 Z310 23),(R (R Z4873 u60 60) u124 124),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u31 (R u23 Z1159 23) 31),Z6092,(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,⟨Z2022,Z7417,Z2022,Z2022⟩,Z2942⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1325,Z6556,Z1325,Z1325⟩,⟨(R u107 Z2229 107),(R Z7788 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5395,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1517 u94 94),(R (R Z6901 u16 16) u80 80),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R Z5491 u60 60) u124 124),Z934,Z934⟩,⟨(R u31 Z1575 31),(R Z6962 u94 94),(R u31 Z1575 31),(R u31 Z1575 31)⟩,(R u113 Z2516 113)⟩,⟨⟨Z191,(R (R Z4664 u60 60) u124 124),Z191,Z191⟩,⟨Z1096,(R (R Z5786 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1885,(R (R Z7303 u16 16) u80 80),Z1885,Z1885⟩,(R u120 Z2762 120)⟩,⟨⟨Z363,Z4965,Z363,Z363⟩,⟨Z1218,(R (R Z6248 u16 16) u80 80),Z1218,Z1218⟩,⟨(R Z2072 u56 56),Z7502,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2999⟩,⟨⟨Z565,Z5245,Z565,Z565⟩,⟨Z1394,Z6744,Z1394,Z1394⟩,(R u107 Z2270 107),Z3392⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z5631,Z993,Z993⟩,⟨(R u31 (R u23 Z1592 23) 31),(R (R Z7056 u16 16) u80 80),(R u31 (R u23 Z1592 23) 31),(R u31 (R u23 Z1592 23) 31)⟩,(R u113 Z2551 113)⟩,⟨⟨Z249,Z4768,Z249,Z249⟩,⟨Z1112,Z5862,Z1112,Z1112⟩,⟨Z1946,(R (R Z7328 u16 16) u80 80),Z1946,Z1946⟩,(R u23 Z2803 23)⟩,⟨⟨Z395,(R (R Z5055 u60 60) u124 124),Z395,Z395⟩,⟨Z1283,Z6332,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7600 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z5295 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1427,Z6794,Z1427,Z1427⟩,(R u109 Z2320 109),Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4037 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1009,(R (R Z5684 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1755,(R Z7140 u94 94),Z1755,Z1755⟩,(R u113 Z2614 113)⟩,⟨⟨Z289,Z4837,Z289,Z289⟩,⟨(R Z1146 u94 94),Z6032,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1990,(R (R (R Z7365 u16 16) u80 80) u94 94),Z1990,Z1990⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z475,(R Z5126 u78 78),Z475,Z475⟩,⟨Z1313,Z6432,Z1313,Z1313⟩,⟨Z2205,(R Z7703 u94 94),Z2205,Z2205⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5370 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1464 u124 124),(R Z6839 u94 94),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2339 45),Z3613⟩⟩,⟨⟨⟨Z165,Z4466,Z165,Z165⟩,⟨Z1037,(R (R Z5740 u60 60) u124 124),Z1037,Z1037⟩,⟨(R u107 Z1815 107),(R Z7229 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2681⟩,⟨⟨Z331,(R (R Z4886 u60 60) u124 124),Z331,Z331⟩,⟨(R u31 (R u23 Z1163 23) 31),Z6116,(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,⟨Z2043,Z7428,Z2043,Z2043⟩,Z2963⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5191 u60 60) u78 78) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1336,(R Z6584 u94 94),Z1336,Z1336⟩,(R u107 Z2234 107),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z904,Z5417,Z904,Z904⟩,⟨Z1523,(R (R Z6920 u16 16) u80 80),Z1523,Z1523⟩,(R Z2457 u16 16),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R Z5595 u60 60) u124 124),Z970,Z970⟩,⟨(R u31 Z1579 31),Z6977,(R u31 Z1579 31),(R u31 Z1579 31)⟩,Z2522⟩,⟨⟨(R u1 Z195 1),(R (R Z4726 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1100,(R (R Z5815 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1889,(R (R Z7310 u16 16) u80 80),Z1889,Z1889⟩,Z2770⟩,⟨⟨Z372,Z4994,Z372,Z372⟩,⟨(R u120 Z1240 120),(R (R Z6268 u16 16) u80 80),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2081 120),Z7526,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z588 u16 16),(R (R Z5255 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1408 u95 95),(R (R Z6769 u16 16) u80 80),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u107 Z2277 107),Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,Z5642,Z997,Z997⟩,⟨(R u31 Z1630 31),(R (R Z7065 u16 16) u80 80),(R u31 Z1630 31),(R u31 Z1630 31)⟩,(R u113 Z2556 113)⟩,⟨⟨Z263,Z4782,Z263,Z263⟩,⟨Z1122,Z5956,Z1122,Z1122⟩,⟨Z1956,(R (R Z7337 u16 16) u80 80),Z1956,Z1956⟩,(R Z2808 u56 56)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5070 u60 60) u78 78) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1292,Z6352,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7623,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z657 109),Z5302,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1441,Z6806,Z1441,Z1441⟩,(R u109 Z2325 109),Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1020,Z5697,Z1020,Z1020⟩,⟨Z1771,(R (R Z7174 u16 16) u80 80),Z1771,Z1771⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z296,(R (R Z4856 u60 60) u124 124),Z296,Z296⟩,⟨(R u23 Z1151 23),Z6048,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1994,(R (R Z7377 u16 16) u80 80),Z1994,Z1994⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z488,(R Z5138 u78 78),Z488,Z488⟩,⟨Z1317,(R Z6460 u94 94),Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R Z7738 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z5381,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u31 Z1477 31),(R Z6851 u94 94),(R u31 Z1477 31),(R u31 Z1477 31)⟩,(R u109 Z2361 109),Z3633⟩⟩,⟨⟨⟨Z178,(R (R Z4541 u60 60) u124 124),Z178,Z178⟩,⟨Z1042,Z5752,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z7246,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z347 u87 87),(R (R Z4902 u60 60) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),(R Z6136 u94 94),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2048,Z7442,Z2048,Z2048⟩,(R Z2970 u60 60)⟩,⟨⟨(R u43 Z521 43),Z5199,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1347,Z6676,Z1347,Z1347⟩,(R u107 Z2238 107),Z3327⟩,⟨⟨Z908,Z5453,Z908,Z908⟩,⟨Z1529,(R (R Z6926 u16 16) u80 80),Z1529,Z1529⟩,(R u49 Z2490 49),Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20785 ok20785)
