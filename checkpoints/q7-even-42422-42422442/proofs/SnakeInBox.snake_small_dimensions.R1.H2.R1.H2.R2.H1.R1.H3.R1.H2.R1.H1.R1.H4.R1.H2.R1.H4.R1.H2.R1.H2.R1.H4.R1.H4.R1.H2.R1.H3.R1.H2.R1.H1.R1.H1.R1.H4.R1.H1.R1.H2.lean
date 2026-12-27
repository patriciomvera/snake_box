import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783975) (lf 8707709970787567370278) (lf 57349)) (node (lf 10478164998020038557708) (lf 1597486) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 31339772796967) (lf 98967589650476) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 122607492333618) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 40134926082057) (lf 3162383) (lf 8707746011679214305340) (lf 40134926082057)) (node (lf 127005875314855) (lf 98965710602256) (lf 127005875314855) (lf 127005875314855)) (node (lf 33538661785629) (lf 112162400469046) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810587) (lf 738665109437841416) (lf 1810587) (lf 1810587))) (node (node (lf 25840603766799) (lf 3408183) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403964941) (lf 109961363914776) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528711) (lf 122604673761288) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 7674611223571009454092) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509587) (lf 3539297) (lf 46731190509587) (lf 46731190509587)) (node (lf 91880723694654925561987088) (lf 10603577374) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535523139599) (lf 1098994317488193556) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438324271) (lf 8707655917696434176020) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1335435) (lf 8523833451) (lf 7674692304856976687146) (lf 1335435)) (node (lf 15100797073) (lf 1144021520621748288) (lf 15100797073) (lf 15100797073)) (node (lf 35737953558553) (lf 9150539918246993887276) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 129756532932664) (lf 1827033) (lf 1827033))) (node (node (lf 110511187435657) (lf 3473689) (lf 1099009158747635816) (lf 110511187435657)) (node (lf 57728185999399) (lf 9150512881256066826256) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953510047) (lf 7527172407557188288576) (lf 12953510047) (lf 12953510047)) (node (lf 6241820701) (lf 846751500763332616) (lf 6241820701) (lf 6241820701))) (node (node (lf 927820697673220230) (lf 3277117) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 130303739125925) (lf 1116985074618007580) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1004393985764278284) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 7231970430594467725324) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 3178869) (lf 117110136283269) (lf 117110136283269)) (node (lf 92487031319406406334308386) (lf 116558836432926) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 122606553202724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449944113) (lf 747687705076613156) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 9463472261) (lf 1040505) (lf 1062946276330897456) (lf 9463472261)) (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 94300641436780481776779288) (lf 13825065006) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 5973385289) (lf 950373883738456132) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403029131) (lf 3195173) (lf 10403029131) (lf 10403029131)) (node (lf 97318121808009) (lf 10200776728) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362575921) (lf 123158724870216) (lf 4362575921) (lf 4362575921)) (node (lf 15101305041) (lf 9002947931467330224136) (lf 15101305041) (lf 15101305041))) (node (node (lf 10035389090457605750796) (lf 3424585) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8707709976289488486540) (lf 1116991671687872540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 950350790370050062) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 6936723447322287325198) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159239) (lf 3539327) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299827) (lf 8264961092519480180776) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223433) (lf 1062965521677123622) (lf 6510223433) (lf 6510223433)) (node (lf 8255332403) (lf 6936777502612443775012) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 4764852231) (lf 3260675) (lf 846774590507515954) (lf 4764852231)) (node (lf 125906229502117) (lf 756683905322778640) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399648939) (lf 109963242962996) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 1099008065611399276) (lf 16711885001) (lf 16711885001))) (node (node (lf 81000834017446539126980612) (lf 3309867) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022219) (lf 7379508360984463310872) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131))) (node (node (lf 114910844559501) (lf 3424597) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 14227767324) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 1099000914155307022) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 8781532962685419290638) (lf 7315497005) (lf 7315497005))) (node (node (lf 972861642219094152) (lf 1144021517937393688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103915996995749) (lf 9150539916047970631720) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322190992) (lf 1071979318270083114) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 134705544077493) (lf 1062939679261524004) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 548883) (lf 8121131113) (lf 8781713119864653971494) (lf 548883)) (node (lf 1288081172555055118) (lf 12080144436) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 11437512781245968695318) (lf 100067101294636) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9002984002601856041108) (lf 116010422960178) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 79791760605869320014209030) (lf 3440913) (lf 9002947960054632546364) (lf 79791760605869320014209030)) (node (lf 1035920284480454790) (lf 7084387473004291375120) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11658630518499183001628) (lf 136351656640566) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1728715) (lf 6936723444023752441864) (lf 1728715) (lf 1728715))) (node (node (lf 43433863667727) (lf 3211577) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538393350157) (lf 9150539907251877609496) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503843527) (lf 950373879711924232) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 9002776796880513089548) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190542357) (lf 3178857) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751733905) (lf 9150404802561591132190) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929432590) (lf 1004396186398179364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 846758097833099284) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 7158066364012550996100) (lf 17114816699) (lf 9002857878166480322602) (lf 7158066364012550996100)) (node (lf 15101075609) (lf 1144024269602144328) (lf 15101075609) (lf 15101075609)) (node (lf 66524279136281) (lf 139649520484396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 134154579509304) (lf 1728711) (lf 1728711))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 9371954874934276915216) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114292407) (lf 109964048269376) (lf 17114292407) (lf 17114292407)) (node (lf 14832804045) (lf 1071931485487300616) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 819749693805658140) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 1004399483322499084) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577847527) (lf 8781496932788888633356) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087049461892) (lf 3342709) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816485367955) (lf 7084324435803647606824) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 1071979317867429924) (lf 5436465229) (lf 5436465229)) (node (lf 893033) (lf 7674611236765148987428) (lf 893033) (lf 893033)))) (node (node (node (lf 10000375941) (lf 1040449) (lf 846773493948710960) (lf 10000375941)) (node (lf 29140078370853) (lf 9150269686876188377104) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064422427) (lf 16643981358) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120967257) (lf 116012436226128) (lf 8120967257) (lf 8120967257))) (node (node (lf 11476787339) (lf 3326245) (lf 11476787339) (lf 11476787339)) (node (lf 92919873962120) (lf 756688303369289752) (lf 92919873962120) (lf 92919873962120)) (node (lf 1581245) (lf 116561923440716) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 6272532573176966791180) (lf 876645) (lf 876645))) (node (node (lf 9731956877) (lf 3375437) (lf 9731956877) (lf 9731956877)) (node (lf 26941189349391) (lf 12482723868) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1004399483456716814) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 6567833601843698991118) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 900827137522073616) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286629) (lf 8265006128515753967656) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858317001) (lf 950356289807319082) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056519836713138) (lf 846766893926121508) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8707709977384637136946) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9150341744470226436112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12550758555) (lf 9150539922645040398388) (lf 12550758555) (lf 12550758555)) (node (lf 1007709) (lf 6493884492663606050824) (lf 1007709) (lf 1007709))) (node (node (lf 112711552835723) (lf 3211569) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633913990596238000266) (lf 7084369463003828371480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713432342661) (lf 122608163643452) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 6936714439023520940044) (lf 1892515) (lf 1892515))) (node (node (lf 14027202705) (lf 3359063) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622121) (lf 756691601904173086) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510062301325) (lf 950352989795991572) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233612) (lf 6493992585651732906004) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3959644179) (lf 927828389891956766) (lf 3959644179) (lf 3959644179)) (node (lf 134702322573477) (lf 9371954888128416448552) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 122607358115888) (lf 696403) (lf 696403)) (node (lf 9150688575524852891828) (lf 8707628905994274553894) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 1204357) (lf 136905708437720) (lf 7674638261661448142890) (lf 1204357)) (node (lf 1302679) (lf 1144021519950659638) (lf 1302679) (lf 1302679)) (node (lf 16577388723) (lf 109962706092076) (lf 16577388723) (lf 16577388723)) (node (lf 729111) (lf 1071979318806954034) (lf 729111) (lf 729111))) (node (node (lf 110510650499207) (lf 3424531) (lf 8781713131959281877052) (lf 110510650499207)) (node (lf 26940786663461) (lf 9150449830861283524624) (lf 26940786663461) (lf 26940786663461)) (node (lf 864795044787683500) (lf 105565599039546) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1663131) (lf 6936741458422261956616) (lf 1663131) (lf 1663131))) (node (node (lf 81605370723245044590043146) (lf 3359035) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 59927477723173) (lf 139648178307096) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 122604674154504) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 8707655913298387664908) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 3342697) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105564995911824) (lf 7822284265248361283614) (lf 105564995911824) (lf 105564995911824)) (node (lf 131405666967695) (lf 116009483042852) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654017630414) (lf 8707709960891962720276) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 1071950177185366058) (lf 2483101701)) (node (lf 123158188507288) (lf 13826023502) (lf 123158188507288) (lf 123158188507288)) (node (lf 31339638497305) (lf 864793387331960878) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023647) (lf 1004417078730031164) (lf 2023647) (lf 2023647))) (node (node (lf 7379454317793767399556) (lf 3522845) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061833) (lf 756688302966538264) (lf 31339370061833) (lf 31339370061833)) (node (lf 139650863153334) (lf 8265096213702441074752) (lf 139650863153334) (lf 139650863153334)) (node (lf 1040479) (lf 8707709954294892953608) (lf 1040479) (lf 1040479))) (node (node (lf 26939175854089) (lf 3547567) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577741) (lf 98959536537628) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 122604942589964) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1062926485121990668) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (node (lf 8929061900174174208146) (lf 927833887449923624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223439) (lf 1004399485067329574) (lf 6510223439) (lf 6510223439)) (node (lf 892977) (lf 6567833613938326896676) (lf 892977) (lf 892977)))) (node (node (node (lf 13221666949) (lf 8120967233) (lf 8707746005082144538672) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 819734300642738192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11584825526706189451290) (lf 7527091336166825705524) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901657) (lf 1098994321514725456) (lf 8120901657) (lf 8120901657))) (node (node (lf 1155085) (lf 3260711) (lf 1155085) (lf 1155085)) (node (lf 32438747488267) (lf 9371702677753190219800) (lf 32438747488267) (lf 32438747488267)) (node (lf 565315) (lf 116562057658446) (lf 565315) (lf 565315)) (node (lf 942187) (lf 7674485122781442850828) (lf 942187) (lf 942187))) (node (node (lf 11879456911) (lf 3359055) (lf 11879456911) (lf 11879456911)) (node (lf 61026184060943) (lf 1008911876090232860) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 950362884998135822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 8781442890692871716878) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573028832560988180) (lf 756688304778575896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64325255864357) (lf 9150485872852442087464) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858284177) (lf 950362886877184042) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434528969722038816768052) (lf 1098968476816965668) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 936852081955274808) (lf 13356032135)) (node (lf 30239724216359) (lf 94567664025616) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026805) (lf 139650057355316) (lf 35738222026805) (lf 35738222026805)) (node (lf 679963) (lf 8707493781512778776584) (lf 679963) (lf 679963))) (node (node (lf 774698310208405636) (lf 3195187) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538393350187) (lf 7379535382582227583000) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670172896167502018) (lf 1004380791356112904) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 8781388846397831544844) (lf 1990851) (lf 1990851))) (node (node (lf 3422773267) (lf 3391835) (lf 3422773267) (lf 3422773267)) (node (lf 4362477615) (lf 92369580261406) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629901) (lf 122605479067668) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 8781388850795878055956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 837756402512576650) (lf 819747502097350696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 134702859460757) (lf 819749693805674540) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 1004410480854859824) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8707655927592038826022) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204359) (lf 16712122584) (lf 6936777505910978658346) (lf 1204359)) (node (lf 10671562897) (lf 918841539252813888) (lf 10671562897) (lf 10671562897)) (node (lf 35737953558581) (lf 112161729380396) (lf 35737953558581) (lf 35737953558581)) (node (lf 581655) (lf 116012436029496) (lf 581655) (lf 581655))) (node (node (lf 92918464454789) (lf 3326229) (lf 8781713142954398154832) (lf 92918464454789)) (node (lf 31339370061863) (lf 109960827043856) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565801316524) (lf 116560715481146) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510321749) (lf 792708304966385672) (lf 6510321749) (lf 6510321749))) (node (node (lf 113810124972175) (lf 3506491) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390292621) (lf 819747494782369820) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 1098994316682887176) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 846753699786588172) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (node (lf 30240126951443) (lf 112160789856286) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532684431) (lf 1004410480049553444) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976913) (lf 9002947938064399990804) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 4630618117) (lf 17114816759) (lf 6936777509209513541680) (lf 4630618117)) (node (lf 319523) (lf 15033720928) (lf 319523) (lf 319523)) (node (lf 66524816023577) (lf 12885426222) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 1062972120223285308) (lf 2023575) (lf 2023575))) (node (node (lf 5033271307) (lf 3473695) (lf 5033271307) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 819738698689249304) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 139650460467358) (lf 9371954901322555981888) (lf 139650460467358) (lf 139650460467358)) (node (lf 2089183) (lf 8781532959386884407304) (lf 2089183) (lf 2089183))) (node (node (lf 44531361882121) (lf 3260741) (lf 44531361882121) (lf 44531361882121)) (node (lf 130304812884109) (lf 376860) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 950340894765252622) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 9003074034455920082956) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671562903) (lf 3408255) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579237) (lf 7379508369780556333096) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 950367284655325222) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 792723701350400036) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 1062946276331290672) (lf 1006706695)) (node (lf 125905692598437) (lf 9663905808) (lf 125905692598437) (lf 125905692598437)) (node (lf 11585104749883086422042) (lf 102266661453876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368537) (lf 130856849883240) (lf 14564368537) (lf 14564368537))) (node (node (lf 42333143965709) (lf 3162411) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 9150359763266782461976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 97316510998665) (lf 3490127) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026049777679) (lf 1117004865827602460) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 1062965520066510862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 7674692289463813898254) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893333) (lf 900827138058944536) (lf 10268893333) (lf 10268893333)) (node (lf 64325524299797) (lf 112161460944936) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085556881) (lf 116009886089258) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641320629) (lf 8781496945983028166692) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 40133315338247) (lf 3178765) (lf 1098981670956531768) (lf 40133315338247)) (node (lf 88859811120685952419553314) (lf 9664053264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33539064438813) (lf 7600923349557583544374) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608356753915930) (lf 7674485120582419595272) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891447050372) (lf 3375413) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 24741897609229) (lf 9150449835259330035736) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 950352988990685192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6494019602851450667020) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (node (lf 35737416572945) (lf 7527046288075924013086) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132620) (lf 1004417076045676564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 6567833605142233874452) (lf 7449927759) (lf 7449927759))) (node (node (lf 10478020865789331144716) (lf 918828892922937388) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1098981675319574676) (lf 954857684640055340) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327672045589) (lf 1062972119417978928) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 1062940778772758566) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 90119) (lf 17114783927) (lf 8781496947082539794470) (lf 90119)) (node (lf 1302559) (lf 819754099167117364) (lf 1302559) (lf 1302559)) (node (lf 65424767508531) (lf 6863008545114027376684) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 950362887414054962) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 79790579942186610048679940) (lf 3293455) (lf 936852083566051388) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 7084369458605781860368) (lf 127005875298439) (lf 127005875298439)) (node (lf 95507501207548606221221916) (lf 113261912113206) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1827019) (lf 6936714436824497684488) (lf 1827019) (lf 1827019))) (node (node (lf 43432789811215) (lf 3424567) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538393350181) (lf 9371846792941266337816) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893181639) (lf 950362884595482632) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 765688909446594572) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801122323) (lf 3162467) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766697) (lf 1144001175226794014) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465414) (lf 950350791846445092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 8781442893991406600212) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1597579) (lf 8523833403) (lf 846770195413827626) (lf 1597579)) (node (lf 15101075615) (lf 918844288233209928) (lf 15101075615) (lf 15101075615)) (node (lf 66524816023607) (lf 116559775957036) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 129757338239032) (lf 1777863) (lf 1777863))) (node (node (lf 110512261177481) (lf 3490073) (lf 9003083094431732973676) (lf 110512261177481)) (node (lf 57727112241161) (lf 113259361976336) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114341559) (lf 7600959383852160712768) (lf 17114341559) (lf 17114341559)) (node (lf 6241755165) (lf 936823494652919816) (lf 6241755165) (lf 6241755165))) (node (node (lf 927828394321764490) (lf 3309885) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130304812884139) (lf 11274616860) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013001) (lf 950352989259120652) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 7674692288364302270476) (lf 7449927719) (lf 7449927719))) (node (node (lf 810731505810817156) (lf 3195253) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 92487031301390908245950482) (lf 123155906297886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 1062965521542905892) (lf 1712209) (lf 1712209)) (node (lf 909393) (lf 6494019616045590200356) (lf 909393) (lf 909393)))) (node (node (node (lf 10000343173) (lf 8523817057) (lf 1071953475719856176) (lf 10000343173)) (node (lf 1400995) (lf 17046986878) (lf 1400995) (lf 1400995)) (node (lf 94300641436780481642561560) (lf 1144027563506122798) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901717) (lf 116011630919748) (lf 8120901717) (lf 8120901717))) (node (node (lf 11476770955) (lf 3227941) (lf 11476770955) (lf 11476770955)) (node (lf 792726454291169416) (lf 6862900447727854010392) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4362543153) (lf 136352864600136) (lf 4362543153) (lf 4362543153)) (node (lf 15101272273) (lf 1062924286098735112) (lf 15101272273) (lf 15101272273))) (node (node (lf 10035389090457605750792) (lf 3457353) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8707709974640019669132) (lf 12080021532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1004393985898496014) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 8707610878401625505806) (lf 7449960491) (lf 7449960491))) (node (node (lf 6715326495144419672198) (lf 1597475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 100066832859176) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 1071972720931880998) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 7674647265562168016932) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 936846584397103154) (lf 9597689991)) (node (lf 125906229436549) (lf 7379454313390888255504) (lf 125906229436549) (lf 125906229436549)) (node (lf 12550824107) (lf 9150503893848021368884) (lf 12550824107) (lf 12550824107)) (node (lf 14564270233) (lf 1099009165123027054) (lf 14564270233) (lf 14564270233))) (node (node (lf 81000834017453136196747268) (lf 3326251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 837764100167843978) (lf 9150395792063801491480) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 139654620758136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351))) (node (node (lf 11879456905) (lf 3473749) (lf 11879456905) (lf 11879456905)) (node (lf 26941189365801) (lf 15033171996) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323589) (lf 950349691261059092) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 8781587005880947834894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080612379) (lf 116561319460892) (lf 2080612379) (lf 2080612379)) (node (lf 103915996995733) (lf 116559507521576) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322158224) (lf 1098994318964588586) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117027414004498644) (lf 8781713118765142343716) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121131065) (lf 792726996664057898) (lf 77978150488493595035746308)) (node (lf 1288081172555022350) (lf 13087703092) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11437512781245968597014) (lf 102266124582956) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9003002017000365523092) (lf 122607492726834) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605869320014209028) (lf 3457297) (lf 1062952873401057340) (lf 79791760605869320014209028)) (node (lf 8486322021408760414342) (lf 102264245534736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557187757) (lf 139650191573046) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403))) (node (node (lf 81604190059559036492267526) (lf 3227961) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59927477755949) (lf 116558433779736) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165191) (lf 936823495659749384) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 6936768482219049484300) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3211625) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995944616) (lf 100066161770526) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644899552838074382) (lf 950356289404665892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017663206) (lf 936830091722686484) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 1089541) (lf 16846315707) (lf 8707746001783609655338) (lf 1089541)) (node (lf 15101075601) (lf 954875284275494988) (lf 15101075601) (lf 15101075601)) (node (lf 35737953542185) (lf 12080021550) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 950367286131720252) (lf 2023635) (lf 2023635))) (node (node (lf 7379454313395251101828) (lf 3440925) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 136349106503696) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114292383) (lf 112163071557696) (lf 17114292383) (lf 17114292383)) (node (lf 1826911) (lf 7231970428395444469768) (lf 1826911) (lf 1826911))) (node (node (lf 9346855575561) (lf 3440961) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577765) (lf 837764092583575580) (lf 130304007577765) (lf 130304007577765)) (node (lf 972888033719779464) (lf 122604942196748) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911047) (lf 9002857861673805905932) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813060) (lf 3252619) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6863008549520194945170) (lf 7527046293573482151976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 1098994318561935396) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315726417) (lf 765702103586127908) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 11074117765) (lf 8523620417) (lf 8707709976285125509168) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 83572547584016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 67624059232299) (lf 17046683694) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288921) (lf 122609505992784) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476885643) (lf 3162407) (lf 11476885643) (lf 11476885643)) (node (lf 96768366002312) (lf 7822176175558769311768) (lf 96768366002312) (lf 96768366002312)) (node (lf 1581233) (lf 123158993305676) (lf 1581233) (lf 1581233)) (node (lf 942181) (lf 6493893502061884063756) (lf 942181) (lf 942181))) (node (node (lf 97316511015053) (lf 3391821) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060971) (lf 900825483422728220) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 950357387439915022) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 6936768483318561112078) (lf 16846266603) (lf 16846266603))) (node (node (lf 48932092846101) (lf 918841536031588368) (lf 48932092846101) (lf 48932092846101)) (node (lf 33538930286613) (lf 9150449844055423057960) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573325) (lf 1004399485335765034) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 936838887815708708) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 8781496953679609561138) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 92368640737296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16845856939) (lf 116560312827956) (lf 16845856939) (lf 16845856939)) (node (lf 761883) (lf 6936606350433440595976) (lf 761883) (lf 761883))) (node (node (lf 112709673787525) (lf 3244337) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 7822239225953552613400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111478853765) (lf 130856044576863) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891))) (node (node (lf 7674638247921714299016) (lf 3424599) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941189333009) (lf 7084306415907579953182) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323533) (lf 1004399483859370004) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233580) (lf 738671706507608084) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12550660251) (lf 10940039198) (lf 12550660251) (lf 12550660251)) (node (lf 134702322573461) (lf 136350717116456) (lf 134702322573461) (lf 134702322573461)) (node (lf 942163) (lf 950362887279837232) (lf 942163) (lf 942163)) (node (lf 1103514964915290292) (lf 792724797640802342) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335429) (lf 16712122612) (lf 792726999885283370) (lf 1335429)) (node (lf 1302671) (lf 12483584058) (lf 1302671) (lf 1302671)) (node (lf 12282290327) (lf 7600977387255553949740) (lf 12282290327) (lf 12282290327)) (node (lf 680007) (lf 1098994319501459506) (lf 680007) (lf 680007))) (node (node (lf 92919001325703) (lf 3178773) (lf 9003074060844199149628) (lf 92919001325703)) (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565801365684) (lf 109963645616186) (lf 105565801365684) (lf 105565801365684)) (node (lf 2056347) (lf 7674611221371986198536) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723245044522893318) (lf 3391803) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926403915789) (lf 1116979577059786780) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1062965519663857672) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 8781442889593360089100) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864788446778294416) (lf 8265006123018195828766) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405532717255) (lf 122606552809508) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712696983758) (lf 8781496937186935144468) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 4630585349) (lf 8523833463) (lf 8781713122063677227050) (lf 4630585349)) (node (lf 123158188507280) (lf 14228414548) (lf 123158188507280) (lf 123158188507280)) (node (lf 66524279119897) (lf 12482723886) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826967) (lf 116011094048828) (lf 1826967) (lf 1826967))) (node (node (lf 1138699) (lf 3359007) (lf 1138699) (lf 1138699)) (node (lf 57728186064937) (lf 774702701744455704) (lf 57728186064937) (lf 57728186064937)) (node (lf 1144019870952112286) (lf 116561118134336) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 778271) (lf 8781496930589865377800) (lf 778271) (lf 778271))) (node (node (lf 44531361898505) (lf 3178821) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915460010125) (lf 105557411610652) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 1062965519932293132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 1071933684510949388) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3691175955) (lf 3416479) (lf 3691175955) (lf 3691175955)) (node (lf 8929061901273685835922) (lf 1008898681950552104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 950357389050527782) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315529777) (lf 792723698129174564) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 13221798021) (lf 794689) (lf 936845486496284720) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 837748699420655632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11585104750433446281258) (lf 9150404814656219037748) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101272277) (lf 129756532932712) (lf 15101272277) (lf 15101272277))) (node (node (lf 15944059559947) (lf 3309863) (lf 15944059559947) (lf 15944059559947)) (node (lf 58827831894059) (lf 774702701878804504) (lf 58827831894059) (lf 58827831894059)) (node (lf 614467) (lf 123159127523406) (lf 614467) (lf 614467)) (node (lf 876611) (lf 8781289767206029213708) (lf 876611) (lf 876611))) (node (node (lf 14026940559) (lf 3408207) (lf 14026940559) (lf 14026940559)) (node (lf 25841409253391) (lf 12885426204) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1004406080526581774) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 6936777490517815869454) (lf 16040943819) (lf 16040943819))) (node (node (lf 84628054252196339615170568) (lf 878294296514854936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 64325255864341) (lf 109962437656616) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573265) (lf 1004406082405629994) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724904574675183108148) (lf 7674692301558441803812) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7305658333200028598407) (lf 3227913) (lf 103361072824376) (lf 7305658333200028598407)) (node (lf 25841275035655) (lf 864770297587679248) (lf 25841275035655) (lf 25841275035655)) (node (lf 35738222026781) (lf 102266795671606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1007691) (lf 8781280757807751200776) (lf 1007691) (lf 1007691))) (node (node (lf 918813498284261508) (lf 3227955) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131661) (lf 102264782405656) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 950340894362599432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 6494001588452941152268) (lf 1990819) (lf 1990819))) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719377) (lf 9371702681051725103134) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 950362885400789012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 9002749779680795328532) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 15944730714125) (lf 900827139132686376) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702322458773) (lf 837764092583591980) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 1004417077924724784) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 6936777503711955402790) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1335431) (lf 16712106200) (lf 846770192461004842) (lf 1335431)) (node (lf 12953313433) (lf 12885426211) (lf 12953313433) (lf 12953313433)) (node (lf 31339772813353) (lf 9371864818334892130348) (lf 31339772813353) (lf 31339772813353)) (node (lf 974871) (lf 122609505796152) (lf 974871) (lf 974871))) (node (node (lf 92919001325701) (lf 3375385) (lf 9003083079038570184784) (lf 92919001325701)) (node (lf 26940786663433) (lf 9371846788543219826704) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953542839) (lf 123157785346106) (lf 12953542839) (lf 12953542839)) (node (lf 6510321741) (lf 6936768480020026228744) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955783) (lf 3178813) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304007577771) (lf 837761893560287260) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877828) (lf 1004380791624548364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1099008066820014244) (lf 76972793724940) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439284424723) (lf 9150512888952648220702) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125297862) (lf 950373881590972452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976881) (lf 6494001601647080685604) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 2483200005) (lf 17114816751) (lf 7674647272159237783600) (lf 2483200005)) (node (lf 352291) (lf 15033172035) (lf 352291) (lf 352291)) (node (lf 66524279021593) (lf 13422362670) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798002143725928598) (lf 1071972722408276028) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2885804043) (lf 3490079) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824421) (lf 837753097467166744) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 936823496263729160) (lf 1826975) (lf 1826975))) (node (node (lf 44533509398541) (lf 3293509) (lf 44533509398541) (lf 44533509398541)) (node (lf 6936768500368374268044) (lf 819754091852234780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 1004384090293698574) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 8781316789903305113614) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268893319) (lf 3441023) (lf 10268893319) (lf 10268893319)) (node (lf 31339638579221) (lf 9150395800859894513704) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 1004417077253636134) (lf 44535388905489) (lf 44535388905489)) (node (lf 663601) (lf 8707655926492527198244) (lf 663601) (lf 663601)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1071953475720249392) (lf 2617319431)) (node (lf 99517145063557) (lf 1143993478645252112) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685107379) (lf 9150449850652492824628) (lf 12685107379) (lf 12685107379)) (node (lf 15101272265) (lf 134154579509352) (lf 15101272265) (lf 15101272265))) (node (node (lf 42334217707533) (lf 3195179) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 94568200896536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 6936642381429482881036) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 3539279) (lf 114908697043081) (lf 114908697043081)) (node (lf 11142049619144025096206) (lf 13690830876) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130306155323595) (lf 1071972719321268238) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 846754802251038734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893321) (lf 954870333587488792) (lf 10268893321) (lf 10268893321)) (node (lf 64324987297813) (lf 8265069178910537269288) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 122606955855914) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641205973) (lf 9002857874867945439268) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 22541666230281) (lf 3244301) (lf 1071971067906097208) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 1143993478645399568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738221977645) (lf 9150449851752004452406) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810643) (lf 8781289765007005958152) (lf 1810643) (lf 1810643))) (node (node (lf 918828891648401540) (lf 3424565) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926403964965) (lf 105563317338136) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 1004399483054063624) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 765688906225369100) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 8264916051025648255006) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 116008409694228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 792714902036152340) (lf 8523735119) (lf 8523735119))) (node (node (lf 10478164980977407000588) (lf 13087637548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1098977826827436180) (lf 1116987273641312300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 1071979318672736304) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 7231970444888118886438) (lf 16712130743) (lf 16712130743)))))) (node (node (node (node (node (lf 155655) (lf 16577781943) (lf 8781532975879558823974) (lf 155655)) (node (lf 10551960965571011592206) (lf 12080021539) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11437233557518980268054) (lf 7527091331768779194412) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8117540287063797563540) (lf 1004406082942500914) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 8707800054874742849596) (lf 79791760605864921497911300)) (node (lf 819747502366670982) (lf 9150404794865009737744) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11658630518499585720364) (lf 116560447045686) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056415) (lf 738665112659066888) (lf 2056415) (lf 2056415))) (node (node (lf 43433863553039) (lf 3506487) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941055082509) (lf 112160387203096) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 950367282642059272) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 8707628891700623392780) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944596496389) (lf 3228003) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318390276241) (lf 9150395795362336374814) (lf 97318390276241) (lf 97318390276241)) (node (lf 100948774286038799349235726) (lf 1004393987374891044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485263) (lf 6936777493816350752788) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1335443) (lf 17114816755) (lf 8707709972986590625834) (lf 1335443)) (node (lf 12953264273) (lf 954873085252239432) (lf 12953264273) (lf 12953264273)) (node (lf 31339772715033) (lf 123156845821996) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 130856044576824) (lf 2023641) (lf 2023641))) (node (node (lf 110512261243017) (lf 3522841) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 116557896908816) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114341535) (lf 7822320312737077985344) (lf 17114341535) (lf 17114341535)) (node (lf 15101305045) (lf 74773770469384) (lf 15101305045) (lf 15101305045))) (node (node (lf 927828394321764486) (lf 3350935) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739125901) (lf 94561087356956) (lf 130303739125901) (lf 130303739125901)) (node (lf 972891882211819716) (lf 1004396184787566604) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798631) (lf 846753702739410956) (lf 7986798631) (lf 7986798631))) (node (node (lf 954846693886673028) (lf 3228021) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031319405306755432466) (lf 136350046027806) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 1062972118612672548) (lf 44535523156041) (lf 44535523156041)) (node (lf 909361) (lf 765702100364902436) (lf 909361) (lf 909361)))) (node (node (node (lf 11074084997) (lf 8523817025) (lf 7231970450385677025328) (lf 11074084997)) (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 1531963) (lf 14227767342) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1062965523690389572) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 96768366002340) (lf 9150296712871999160344) (lf 96768366002340) (lf 96768366002340)) (node (lf 1441187618913452080) (lf 139651399532616) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1013431976714764496) (lf 6051171644292049518604) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10035389090457605734408) (lf 3539273) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8707709976289488437388) (lf 1116992771199516700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 950352989393338382) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 6494019603950962294798) (lf 8255266859) (lf 8255266859))) (node (node (lf 1253401) (lf 878294295977984016) (lf 1253401) (lf 1253401)) (node (lf 64324987412517) (lf 102265856147496) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1071979318001647654) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 8781451909986754379812) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 1071954575231483954) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7600815242275805528080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12550824091) (lf 112162266251316) (lf 12550824091) (lf 12550824091)) (node (lf 16711884953) (lf 5239505895649074839560) (lf 16711884953) (lf 16711884953))) (node (node (lf 95117487743115) (lf 3457327) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578930204834) (lf 98966247473176) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115943859833552900) (lf 116009617580070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 6493992581253686394892) (lf 1990887) (lf 1990887))) (node (node (lf 14026940553) (lf 3490133) (lf 14026940553) (lf 14026940553)) (node (lf 26941189365777) (lf 16643981340) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724033677) (lf 1004392886789505044) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 9002947934765865107470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3959660571) (lf 1335324) (lf 3959660571) (lf 3959660571)) (node (lf 134702859460787) (lf 9150593959243499175976) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229187940496) (lf 1004400585250062384) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1117027414004498612) (lf 9003074047650059616292) (lf 1117027414004498612) (lf 1117027414004498612))))) (node (node (node (node (lf 1106053) (lf 66528306077753) (lf 6936768498711723900970) (lf 1106053)) (node (lf 10671579287) (lf 12215148598) (lf 10671579287) (lf 10671579287)) (node (lf 11437512780695877238806) (lf 7527136367765052981292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729159) (lf 1062965522482430002) (lf 729159) (lf 729159))) (node (node (lf 84122371432583) (lf 3522833) (lf 1071960072790016060) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 7379562399781945344016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103916399665325) (lf 7379562422871689527354) (lf 103916399665325) (lf 103916399665325)) (node (lf 1728667) (lf 747672311913824264) (lf 1728667) (lf 1728667))) (node (node (lf 81605370651179753903570950) (lf 3277113) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 1004417075240370184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7231916387398939181068) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509573) (lf 3260777) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318323159184) (lf 102265185058846) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967755) (lf 1004399484933111844) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407344877774) (lf 1098959680723943444) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 8707800044979138199594) (lf 872488965)) (node (lf 105563720712336) (lf 13691805772) (lf 105563720712336) (lf 105563720712336)) (node (lf 35737953542169) (lf 864791188308672558) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 1004410481660166204) (lf 1728663) (lf 1728663))) (node (node (lf 7379454317793297612932) (lf 3473693) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114259615) (lf 8265069192104676802624) (lf 17114259615) (lf 17114259615)) (node (lf 794719) (lf 7674692286165279014920) (lf 794719) (lf 794719))) (node (node (lf 26939175854093) (lf 3473729) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915728511117) (lf 1116987273641295900) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211819656) (lf 950362884863918092) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 8929061901273753084066) (lf 94569274638376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465225) (lf 950352991003951142) (lf 5436465225) (lf 5436465225)) (node (lf 7315726385) (lf 8707628904894762926116) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13221601413) (lf 991329) (lf 8781496952580097933360) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 711647907975233552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 32439015923739) (lf 6863008549512073887796) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 1071972723750453328) (lf 8120901705) (lf 8120901705))) (node (node (lf 13624500363) (lf 3211559) (lf 13624500363) (lf 13624500363)) (node (lf 96768365985928) (lf 9150341748868272947224) (lf 96768365985928) (lf 96768365985928)) (node (lf 12953559217) (lf 136353133035596) (lf 12953559217) (lf 12953559217)) (node (lf 876647) (lf 639588116658765836) (lf 876647) (lf 876647))) (node (node (lf 114908697059469) (lf 3457357) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189316623) (lf 927847081589604380) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 116008006647822) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7674638246268285353998) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330428896601853558792) (lf 10939924496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325524332597) (lf 105564391079976) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858316945) (lf 950357389318963242) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528305913909) (lf 90166933258276) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 9371702673355143708688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9224218816401005428890) (lf 123157382692916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 680011) (lf 7674476113383164837896) (lf 680011) (lf 680011))) (node (node (lf 112711552868493) (lf 3309873) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 9150404799263056248856) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 1004379691844468744) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 738667311682322444) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3473751) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 7600815249972386922526) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629957) (lf 950357387842568212) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 6936714443421567451156) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12550627475) (lf 13087522846) (lf 12550627475) (lf 12550627475)) (node (lf 103915996881045) (lf 9372062974519473537064) (lf 103915996881045) (lf 103915996881045)) (node (lf 679955) (lf 1004406082808283184) (lf 679955) (lf 679955)) (node (lf 1117027413064843444) (lf 6936768496512700645414) (lf 1117027413064843444) (lf 1117027413064843444))))) (node (node (node (node (lf 1597573) (lf 136905708437720) (lf 8707655929791062081578) (lf 1597573)) (node (lf 10671579279) (lf 13087752250) (lf 10671579279) (lf 10671579279)) (node (lf 16577388711) (lf 7822338316140471222316) (lf 16577388711) (lf 16577388711)) (node (lf 679959) (lf 116011093688376) (lf 679959) (lf 679959))) (node (node (lf 110512261111943) (lf 3227925) (lf 1062963868517335120) (lf 110512261111943)) (node (lf 22542605918217) (lf 8265042144118633463824) (lf 22542605918217) (lf 22542605918217)) (node (lf 105565801365676) (lf 112162668904506) (lf 105565801365676) (lf 105565801365676)) (node (lf 9224371956932425629850) (lf 765686710423339016) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113809185431691) (lf 3440955) (lf 113809185431691) (lf 113809185431691)) (node (lf 59927477723149) (lf 10603446300) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 1071972718918615048) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 9002803818478277361676) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 3195245) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 105563719991326) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 950362886474530852) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976937) (lf 9002857866071852417044) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1409392645) (lf 8523833455) (lf 9003074050948594499626) (lf 1409392645)) (node (lf 123158188458128) (lf 14228676692) (lf 123158188458128) (lf 123158188458128)) (node (lf 35737953443865) (lf 954868679756480558) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 122608163815484) (lf 2023623) (lf 2023623))) (node (node (lf 1006739467) (lf 3408159) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128457) (lf 83565970948120) (lf 57727649128457) (lf 57727649128457)) (node (lf 139650863153310) (lf 9150593972437638709312) (lf 139650863153310) (lf 139650863153310)) (node (lf 1843423) (lf 7674728314962298044424) (lf 1843423) (lf 1843423))) (node (node (lf 44533509398543) (lf 3195205) (lf 44533509398543) (lf 44533509398543)) (node (lf 130304812884133) (lf 116553870065692) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 1062972117002059788) (lf 13893214411) (lf 13893214411)) (node (lf 8121032777) (lf 1098955282677825548) (lf 8121032777) (lf 8121032777))) (node (node (lf 3691241495) (lf 3359103) (lf 3691241495) (lf 3691241495)) (node (lf 1482805) (lf 11274666024) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 116009617260582) (lf 5436465169) (lf 5436465169)) (node (lf 860241) (lf 6936768495413189017636) (lf 860241) (lf 860241)))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 8707800048277673082928) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 864770297587531792) (lf 99517413531813) (lf 99517413531813)) (node (lf 11585104750433446281242) (lf 100067638165556) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564368585) (lf 129757338239080) (lf 14564368585) (lf 14564368585))) (node (node (lf 15944059559941) (lf 3326247) (lf 15944059559941) (lf 15944059559941)) (node (lf 90067113590792198824411146) (lf 7822194189957278826520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1614019) (lf 136353267253326) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 6124985642184786214924) (lf 942147) (lf 942147))) (node (node (lf 114910844559503) (lf 3440975) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049810471) (lf 1144019866924613660) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 116008007041038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 846754799298215950) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560988168) (lf 878301993096364056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33538661720085) (lf 9371846801737359360040) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 950367284923760682) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724918087123332661300) (lf 846766896878944292) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1122313) (lf 3293449) (lf 1062952873400696888) (lf 1122313)) (node (lf 30239724199943) (lf 1008885487811018768) (lf 30239724199943) (lf 30239724199943)) (node (lf 33539064504365) (lf 7379562420672666271798) (lf 33539064504365) (lf 33539064504365)) (node (lf 614427) (lf 6493893499862860808200) (lf 614427) (lf 614427))) (node (node (lf 7527046280383705464964) (lf 3277107) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416811) (lf 7822284261949826400280) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 950349690455752712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 6936723446222775697420) (lf 1597603) (lf 1597603))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 774706000413687838) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 950367283447365652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 6494019607249497178132) (lf 1957999) (lf 1957999))) (node (node (lf 33537050976269) (lf 11275624488) (lf 33537050976269) (lf 33537050976269)) (node (lf 846776247694688404) (lf 864785690750468140) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 122607358509104) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 846767993437749286) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1597575) (lf 2056315) (lf 1062942977796014122) (lf 1597575)) (node (lf 15100797081) (lf 12886237248) (lf 15100797081) (lf 15100797081)) (node (lf 31339772813337) (lf 113261241024556) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038938879508502) (lf 14160822328) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110512261111941) (lf 3408153) (lf 1071986461069115496) (lf 110512261111941)) (node (lf 57727649128487) (lf 9150503874056812068880) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953542815) (lf 136351925076026) (lf 12953542815) (lf 12953542815)) (node (lf 6510321693) (lf 7674638242969750470664) (lf 6510321693) (lf 6510321693))) (node (node (lf 711647915559436422) (lf 3195197) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915460059301) (lf 864783491727163420) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877768) (lf 950349690724188172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1062926485121597452) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3285391) (lf 117108257235077) (lf 117108257235077)) (node (lf 63225878437907) (lf 113260301500446) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191291231262545068174) (lf 1004417077119418404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909417) (lf 747687701855387684) (lf 909417) (lf 909417)))) (node (node (node (lf 4630683653) (lf 17114783983) (lf 846773490995888176) (lf 4630683653)) (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 94298575369917379513745432) (lf 1008919572671741998) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777753) (lf 1071979319478042684) (lf 1777753) (lf 1777753))) (node (node (lf 5033517067) (lf 3522847) (lf 5033517067) (lf 5033517067)) (node (lf 92919941079177) (lf 864774695634042904) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 139650862661696) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 8707800026287440527368) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398537) (lf 3342661) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709976289488486564) (lf 864790088797028380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 950349690858405902) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 6272631653468280750094) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 3473791) (lf 12282175639) (lf 12282175639)) (node (lf 64325255864371) (lf 98967321215016) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223437) (lf 116009617653798) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 9002803831672416895012) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 8781713125362212110384) (lf 1543626759)) (node (lf 125906229469349) (lf 9150296708473952649232) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685107371) (lf 105565196386356) (lf 12685107371) (lf 12685107371)) (node (lf 16711950553) (lf 1071986467847127148) (lf 16711950553) (lf 16711950553))) (node (node (lf 42334217805837) (lf 3244331) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431499) (lf 10200924184) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 7231790286609372577804) (lf 1990885) (lf 1990885))) (node (node (lf 11879456909) (lf 3375445) (lf 11879456909) (lf 11879456909)) (node (lf 11142328842871013457934) (lf 13825064988) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912724082829) (lf 1071979316391034894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 8707709957593427836942) (lf 1941613) (lf 1941613))) (node (node (lf 10268876937) (lf 10939990040) (lf 10268876937) (lf 10268876937)) (node (lf 93091568025198314593337364) (lf 113260972589096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322191048) (lf 1062965521945559082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905641205941) (lf 8707800041680603316260) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 40133852274697) (lf 3293453) (lf 7674728343549600366652) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 6715425569931664982032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738221977629) (lf 105565330604086) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810635) (lf 7674512142180183867400) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3506485) (lf 1171471) (lf 1171471)) (node (lf 33538124898317) (lf 9371810764144247308312) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198343) (lf 950357387037261832) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 6936741460621285212172) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 3288670225) (lf 94568603549726) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 1062965520469164052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 6936768486617095995412) (lf 8523735087) (lf 8523735087))) (node (node (lf 10478164998020038606868) (lf 100060054863918) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1098981675319459988) (lf 11543101484) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762089264516544363790356) (lf 1099000916437008432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 7674692302657953431590) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 155659) (lf 2039929) (lf 8781587019075087368230) (lf 155659)) (node (lf 1288081172555055126) (lf 12080930868) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 11437512781245968695334) (lf 9150404810258172526636) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9003002018649834406036) (lf 950367285460631602) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 79791760605869319544422404) (lf 3408145) (lf 8781587031169715273788) (lf 79791760605869319544422404)) (node (lf 1035927981128999074) (lf 100065222246416) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 11658630518499585720348) (lf 123157516910646) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1826971) (lf 747672308692598792) (lf 1826971) (lf 1826971))) (node (node (lf 43432789794823) (lf 3178809) (lf 43432789794823) (lf 43432789794823)) (node (lf 59926672416805) (lf 113259898847256) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 936823494854443016) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 8781415867995595816972) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004497941) (lf 3309923) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 98966650126366) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 950352990869733412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 7674647256766074994708) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1597587) (lf 17114816747) (lf 8781496949281563050026) (lf 1597587)) (node (lf 15100747921) (lf 13423370312) (lf 15100747921) (lf 15100747921)) (node (lf 66524279136297) (lf 136350985551916) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 130856849883192) (lf 1777815) (lf 1777815))) (node (node (lf 6198790635083801870468) (lf 3375389) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 123154966773776) (lf 26940786647049) (lf 26940786647049)) (node (lf 12550856863) (lf 9150485886046581620800) (lf 12550856863) (lf 12550856863)) (node (lf 15101305037) (lf 1062924286098341896) (lf 15101305037) (lf 15101305037))) (node (node (lf 927828394254614662) (lf 3375425) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915728511141) (lf 810742494416699420) (lf 103915728511141) (lf 103915728511141)) (node (lf 7969930299079227113608) (lf 950356287794053132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 8707709956493916209164) (lf 6912794663) (lf 6912794663))) (node (node (lf 954862087250813074) (lf 3277173) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816619602099) (lf 139648580960286) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 1071972720797663268) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449747505) (lf 6936741473815424745508) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 13221568645) (lf 1040481) (lf 7674692308155511570480) (lf 13221568645)) (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 33539064487979) (lf 15033172014) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 1071972722945146948) (lf 6510288969) (lf 6510288969))) (node (node (lf 10403045515) (lf 3309861) (lf 10403045515) (lf 10403045515)) (node (lf 792726454291169416) (lf 86871619387416) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12953559217) (lf 113263388508236) (lf 12953559217) (lf 12953559217)) (node (lf 843877) (lf 6124958620587021942796) (lf 843877) (lf 843877))) (node (node (lf 79724190736521) (lf 3244363) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189349415) (lf 12214255644) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1004396184921784334) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 6936741461720796839950) (lf 7181262891) (lf 7181262891))) (node (node (lf 31337759301653) (lf 878307490117713936) (lf 31337759301653) (lf 31337759301653)) (node (lf 64324987412501) (lf 7600923341861002149928) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223377) (lf 1098994318696153126) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 9002812838871671652388) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 1098976173398360114) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 8264898028930557345808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16845856947) (lf 113261777895476) (lf 16845856947) (lf 16845856947)) (node (lf 761931) (lf 5460866824533992112136) (lf 761931) (lf 761931))) (node (node (lf 112709673787531) (lf 3178801) (lf 112709673787531) (lf 112709673787531)) (node (lf 1053936882281627786) (lf 6863008534118911098904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 116009886015530) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 738667308461096972) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559497) (lf 3539285) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288719405) (lf 17046683676) (lf 3288719405) (lf 3288719405)) (node (lf 130306960662733) (lf 950350790772703252) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 8781713106670514438158) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3959676955) (lf 1597468) (lf 3959676955) (lf 3959676955)) (node (lf 99517816152213) (lf 123156577386536) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 116010288349232) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 6936741474914936373286) (lf 1117027414004367540) (lf 1117027414004367540))))) (node (node (node (node (lf 1138821) (lf 8121032761) (lf 7231916403891613597738) (lf 1138821)) (node (lf 1302683) (lf 13087719478) (lf 1302683) (lf 1302683)) (node (lf 12282388647) (lf 105564659515436) (lf 12282388647) (lf 12282388647)) (node (lf 974937) (lf 1071972721737187378) (lf 974937) (lf 974937))) (node (node (lf 92918464454791) (lf 3391763) (lf 1098981670956892220) (lf 92918464454791)) (node (lf 1384489) (lf 7527136352371890192400) (lf 1384489) (lf 1384489)) (node (lf 106115557138605) (lf 7527136375461634375738) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056395) (lf 8707610875103090622472) (lf 2056395) (lf 2056395))) (node (node (lf 81605370723237347941498886) (lf 3326265) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538124849165) (lf 136349643374616) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 116007604387848) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 7674638245168773726220) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995944592) (lf 7379562407478526738462) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967751) (lf 950357388916310052) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654017663182) (lf 846758100785922068) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 1409359877) (lf 1144052310303654074) (lf 1062942977796407338) (lf 1409359877)) (node (lf 123155906756752) (lf 1144026468625399884) (lf 123155906756752) (lf 123155906756752)) (node (lf 66524816023605) (lf 12214255662) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827015) (lf 950373883201585212) (lf 1827015) (lf 1827015))) (node (node (lf 7379454317793767399558) (lf 3490077) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 711652306021744664) (lf 57727112224777) (lf 57727112224777)) (node (lf 105565600006302) (lf 113262583201856) (lf 105565600006302) (lf 105565600006302)) (node (lf 778319) (lf 846751503716155400) (lf 778319) (lf 778319))) (node (node (lf 44531361898509) (lf 3506497) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304812916909) (lf 11543085084) (lf 130304812916909) (lf 130304812916909)) (node (lf 972891882211803272) (lf 1004406080392364044) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577781927) (lf 8781587004781436207116) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 8929043885775664726162) (lf 864783491727212584) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 1004396186532397094) (lf 44535523123217) (lf 44535523123217)) (node (lf 893009) (lf 8781415881189735350308) (lf 893009) (lf 893009)))) (node (node (node (lf 11074183301) (lf 991297) (lf 9002857881465015205936) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 79167924437008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 67623924949035) (lf 7084369478396991160372) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 1071979320820219984) (lf 5973286937) (lf 5973286937))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 139651667968076) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 6936615359831718608908) (lf 942183) (lf 942183))) (node (node (lf 9731956873) (lf 3490125) (lf 9731956873) (lf 9731956873)) (node (lf 61026184060967) (lf 954868679756480540) (lf 61026184060967) (lf 61026184060967)) (node (lf 59929625468941) (lf 122605076414478) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573011789929414664) (lf 13087408144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638464533) (lf 9371810772940340330536) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573321) (lf 116009885696042) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724918087124272316468) (lf 1071946878650089508) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 882808885621522488) (lf 11208417415)) (node (lf 1368103) (lf 6862963493724590800912) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 136351522422836) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 630578721601978376) (lf 1007699) (lf 1007699))) (node (node (lf 112711552835717) (lf 3162419) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 100065759117336) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 950337595827666952) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 8707601870102859120652) (lf 1925283) (lf 1925283))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622097) (lf 8264898036627138740254) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 116008409301012) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833036972) (lf 7674584206371291693076) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12550627467) (lf 107213658374184) (lf 12550627467) (lf 12550627467)) (node (lf 134702859460773) (lf 139649252048936) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 950367285326413872) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 792724800862027814) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 136905708437720) (lf 9002803834970951778346) (lf 1138823)) (node (lf 10671546511) (lf 900827140743299136) (lf 10671546511) (lf 10671546511)) (node (lf 1107986125593821334) (lf 9150503889449974857772) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974919) (lf 116011630624824) (lf 974919) (lf 974919))) (node (node (lf 84122371432581) (lf 3277077) (lf 1071971067906293840) (lf 84122371432581)) (node (lf 57727112241189) (lf 9150485859658302554128) (lf 57727112241189) (lf 57727112241189)) (node (lf 103916332548268) (lf 113262180548666) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810525) (lf 8707628889501600137224) (lf 1810525) (lf 1810525))) (node (node (lf 113809185431687) (lf 3473723) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390292645) (lf 92362064068636) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 1071979315988381704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 6936777489418304241676) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3244397) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439284441139) (lf 109961766567966) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 1004406082002976804) (lf 131405532717199) (lf 131405532717199)) (node (lf 909421) (lf 8781587009179482718228) (lf 909421) (lf 909421)))) (node (node (node (lf 2483134469) (lf 14093884496544902529118) (lf 801737494453698608) (lf 2483134469)) (node (lf 303139) (lf 15033172003) (lf 303139) (lf 303139)) (node (lf 66524816023593) (lf 1116998268757737518) (lf 66524816023593) (lf 66524816023593)) (node (lf 1630359) (lf 1062965523153518652) (lf 1630359) (lf 1630359))) (node (node (lf 2885787659) (lf 3440927) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999369) (lf 810731499300290584) (lf 57728185999369) (lf 57728185999369)) (node (lf 139650863120542) (lf 123158187999296) (lf 139650863120542) (lf 139650863120542)) (node (lf 1827023) (lf 882780300735184904) (lf 1827023) (lf 1827023))) (node (node (lf 26939175837705) (lf 3227973) (lf 26939175837705) (lf 26939175837705)) (node (lf 130303739076749) (lf 136347495284764) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1071979316256817164) (lf 15772262603) (lf 15772262603)) (node (lf 8121032745) (lf 8781713105571002810380) (lf 8121032745) (lf 8121032745))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286643) (lf 1144006672784932904) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750395977) (lf 950362886608748582) (lf 53331750395977) (lf 53331750395977)) (node (lf 860209) (lf 7674638258362913259556) (lf 860209) (lf 860209)))) (node (node (node (lf 1105927) (lf 3187075) (lf 8781587024572645507120) (lf 1105927)) (node (lf 95119098552453) (lf 1116971880478375952) (lf 95119098552453) (lf 95119098552453)) (node (lf 11585104750433446215706) (lf 7379535397975390371892) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16711885013) (lf 130856044576872) (lf 16711885013) (lf 16711885013))) (node (node (lf 24740957921293) (lf 3457321) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532267570048622626) (lf 8264916047727113371672) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1630403) (lf 139651802185806) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940489) (lf 3457359) (lf 9731940489) (lf 9731940489)) (node (lf 61026049810447) (lf 13422362652) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 122605076807694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 7231970431693979353102) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560971784) (lf 878307490654584856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 64325524299813) (lf 9150503887250951602216) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912724066449) (lf 950373881993625642) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641320661) (lf 8707709969688055742500) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13745036271623) (lf 3326217) (lf 1071960072789655608) (lf 13745036271623)) (node (lf 88858040197222780681601030) (lf 1116971880478523408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064504349) (lf 7527136373262611120182) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007643) (lf 6936615357632695353352) (lf 1007643) (lf 1007643))) (node (node (lf 918828891648401546) (lf 3309875) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538124898341) (lf 8265006119719660945432) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 1004392885984198664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8781397853597086302220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 6862963501421172195358) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 950373880517230612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960527) (lf 6936741465019331723284) (lf 7449960527) (lf 7449960527))) (node (node (lf 51129237020685) (lf 1144021519011135528) (lf 51129237020685) (lf 51129237020685)) (node (lf 1098981675319574692) (lf 918828887084220460) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 1062965522348212272) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 91266444886054) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1204363) (lf 8523833459) (lf 7231970447087142141994) (lf 1204363)) (node (lf 12953313425) (lf 13087801408) (lf 12953313425) (lf 12953313425)) (node (lf 66524279136309) (lf 8265096202707324796972) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777875) (lf 14966128696) (lf 1777875) (lf 1777875))) (node (node (lf 92919001391241) (lf 3424537) (lf 1099008059235991656) (lf 92919001391241)) (node (lf 31338833174537) (lf 112159850332176) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114341563) (lf 139650460008506) (lf 17114341563) (lf 17114341563)) (node (lf 6241820749) (lf 7674647250169005228040) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600770206283894702214) (lf 3244349) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 954855485616750620) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485861384) (lf 1004392886252634124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1098955282677432332) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 92484965266054652776169490) (lf 9371873817837565493278) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297806) (lf 116009483436068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944145) (lf 6936723459416915230756) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 4630814725) (lf 1148555360443678942) (lf 96764003024944) (lf 4630814725)) (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 94300641436780481776877608) (lf 1117005965339246638) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510288981) (lf 1098994320172548156) (lf 6510288981) (lf 6510288981))) (node (node (lf 9597722763) (lf 3178789) (lf 9597722763) (lf 9597722763)) (node (lf 97318121824393) (lf 1116976278524887064) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575929) (lf 116561655005256) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 8781587002582412951560) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10035244958226898321416) (lf 3408201) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8707655931444491223180) (lf 918833285130780700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634004080183119200394) (lf 1004392886386851854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 6936714440123032567822) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282224791) (lf 3506559) (lf 12282224791) (lf 12282224791)) (node (lf 33538661834789) (lf 7084369471799921393704) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 122606687420454) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 801730897383931940) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 9003074054247129382960) (lf 2617368583)) (node (lf 99517413499013) (lf 86871082516496) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685107355) (lf 9150485879449511854132) (lf 12685107355) (lf 12685107355)) (node (lf 15101272217) (lf 1071986468652433516) (lf 15101272217) (lf 15101272217))) (node (node (lf 80999653353768227677749252) (lf 3260715) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 7084360455804573614104) (lf 129205167038635) (lf 129205167038635)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 666609717644263436) (lf 1876163) (lf 1876163))) (node (node (lf 14026940557) (lf 3391829) (lf 14026940557) (lf 14026940557)) (node (lf 11142328842871013425166) (lf 1117009263874179100) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 130305886871749) (lf 1098994317085540366) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 8781496933888400261134) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877001) (lf 13087473688) (lf 14563877001) (lf 14563877001)) (node (lf 93091568025198314593222676) (lf 9371873823335123632168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 941365585509941392) (lf 1071972721200316458) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641074869) (lf 8781587017975575740452) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 40134926016521) (lf 3326221) (lf 882808888037507132) (lf 40134926016521)) (node (lf 100616656707719) (lf 7379508356586416799760) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738221912093) (lf 109963377180726) (lf 35738221912093) (lf 35738221912093)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413))) (node (node (lf 25839664226311) (lf 3359031) (lf 25839664226311) (lf 25839664226311)) (node (lf 59927477723179) (lf 9150485864056349065240) (lf 59927477723179) (lf 59927477723179)) (node (lf 6912811079) (lf 116007603994632) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 7231889365801174908940) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362477585) (lf 1116979577059917854) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 1071972719723921428) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7674638249566820237332) (lf 7449731119) (lf 7449731119))) (node (node (lf 10478164998020038606860) (lf 1335342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 116010422566962) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 846767996390572070) (lf 16577880247) (lf 16577880247)))))))
set_option maxRecDepth 524288 in
private def p31095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c1e68ead099a1262313cec1101a0a3c313815d01e1189e390801f017e39e485188cb10ae26840d485f70fa915de224823f2156112c73680c305cd112e3ae804f089208fc06885771d2621bc1368265089643bc36e87190e2e0aec18a8eb50a8a3ab42a690ed1d823a8c75d880d18c63a2c74f84010c4e3142437c5771d26013c2248ea3076a0fb41f383f31d5a3a7c7608315047a1efc381886f16f2265e14782bb1d163aec200880d0f9e268442b88cb11de21f62978005074521be7608e9f01a21d742248ea3047e3ad42a2854d10de09a415d8e8b1d7610044068c05182e189e3fd84170c4e205a437c4491d4608fc36c86db04ba3aec5d582a11d16165e144857d802e0b9a2bbc0b70602112c59f83ed1d59112e068875d009e1124751823f04da1b7438c87171d6a3b042a6844b1d5a15145ff83bd1d3e05e422d83b08a8b15f433e857688970f346004449847e0bb4195832706520c5c75e8ead1cda3a4c3a080b7181a165c75a8719089209ac14782bb070a0e0c7458ea31d761c842258e7d0a8a06a437d84d50bee180476083cd101a1f544d189a510b6217c4c589970e761d8c287854109e9151611d816d02f23a7c223840105b623744d583b711e60e7a225cebb0df63a8c26a8e6d1d5a0bb40be81f5006a0f2c225854109ea13e432a852d0c6e433459883531cf2084c116444b816e1d0443744498b2e3ad438c832b1d7a0c9c75683291cda0c5c7498c0d016e1d0417683b5167e39f46098e9f07d23b043818ec11d4639f401a81f5016e1d0411d82ed1a16341c6848c1b10ae236416d844b08921514437c76301c626642a7c97510f915160fa84d50a82153c2a284f509f219e432a896f0c0e21bc352897721be29641c384bf16a5437e5b1812921be2b0486684cb042208ca86fc1cb0d7d306e01a81f509aa21e4449891b1342038c244854109f217dc0ca84390fa9304e01a81f509aa02dc11d844702de0b6c46c885710f2224c07181930a8217dc27c4b3f876a1d0411d83e707e63a8c74f8ec1088e1c0c3df82db11b2237442b885f1236268447984850f9e108c1d04597865239b418b8e93016e0cac75e874104760c9c75682ed0e0a15342cb89931d3e111c16d8b3f11b1264e01c84d107ce0fa473e8ec103ea17ec07184e510f624de4d589368b2f0ca4736803906563af42a6870509a20c9c75683171d26303405b874104760bb411f859704d61b7438b8ec10ec6264c4cb885710be236449b82db09ca111422385fb1d3e43ac73e4597865239b41958ebd0a9a1c1419383171d261d04176823f051e0aec1c28e8b1d463aec3908597167f215c4c987628b2f3af4736854d0e0a136c26880b70e8208ec75688cb11b2260c85182d905b61b5c73c8355088a111c3de8ebf1d3e0ec400c801f02f2048473e859703ea0f2c2bb8b3e981b02dc3a0823b05da08fc008802b00a6097c0278eb51cfa1344382854d03ea038c43c887b10ae217c46c893705b6139422284470bf63a7c7608bf78f8a0ec2131c04f1cfa012c736802b001e134411f86db0df21c4c38b82631d7a3b042a685fb09ca24cc49b885710be236443d82e71d2608ec3a080b706020b6c071844503ea125c7564b79847e014c38c8268829702dc7368329017639e40a584cb071d27e65fb89f906aa0d647498e7916f203241714b798eaa3afc3ac8d0d05c22fdc5bc8c0d1d16437c74e84631d3e43dc60284a921ea306c03687830b36304a87bc4011d45230e4d588c2a1eb129c879c151023930363aa875917ee2de417086e313f201ac146806b08ba126c2538ead1d46303408e84bd02a23a725bccebf1a1a39e42cf8c130f06042460d84ab16f143c63ac80cd05d143be8778e7d1d460f2c1dd83d31d5a3a7c76084610e2e1f141d8801104d943be027826d0dba1c5c7518ec1079a0ef47568e9f21db1184875c1790761261642f89850dad437e74589f906c22fdc86f834d069e39e475f80c921d31d54173477388b60eac1d680110dba09b23b7c76f0db61dca851c23b00be0d4c13d50a1910a04964db88b28247048c00b8124a13f3ab425f8ea29d6f3adc8518797213d3ade85190a09cdf3adc761854d1cdd439e3d48ebca1cb016c390827aa1471ea43ce90a2a1c703243a782eaa1c31cb43a487929287267c4a150df9d163a741a38e92a1bb1ad42f786530c75436e35a85cb0a6a167286cc0c3063203c286bc7550f1937be6f88def0c75435623183b30dd60baa208c7c7048a10441d9846308ca033a869c6b9096d20b6236882b905a20ac37b452f8e4209f2294c52f0c4614a2868c4d50c021c5427c47538ea61d4434a50cf8a761a543a885a0a19b198c0f050cb9366257a864c6a10bfa07ec863c961218b26b445550c3915226cc4bc49598a62154a435c86b12b142fe32d86b50b9e42fc33e86c4a1831adc28185350b92167285fc5030d6a173c2ce50bd8d4a2e8285dc6b50baa1a9c36247918eaa0baa3c7c7910dc61e3a85cc1d5216f22cc4db889a937f22ec4bf89bea16b079423b8454a1670dfc2df80d9028142c635981e3215d31ee1cb840898b718d431280a50a55314e1cb847107b92bb65768c5318f6107462d4aed95f22bb420c8ae298a710b42108c52a15f06d410350ad8182031434a50ab8dde1b6c027826ca15305e41d750a7846e093a852c04901e5) (ReplayFast.packedGroup 6 0x428a5d4c4a30f152cfe375878a90ab215400549f98e9e0b9a4d3c12d0701268e3db8eba933708e420083a090b3216400549958e261daa4c9c7570d2913e626a856f09f1263626887090bf613922b6c23f009e0fb4136455f8ada157c34a493385da13443b887090bf6150442b84e491df26bc47748a583aa21b643688a491eb1a3c2bc48f191e626ac46e48cf89aa13e2449c0710c7521be40587ce90c724e442fc99d134d215e0b787bf047a24cc49c885710c623bc44b89a707461f44214819090b701ac1444773936223a23b6c285050e005c37182ea8e9b21a44cd4703935e232a37cc23f00a61c64135459990be233a036c4d700da1664395850c8a5f1da4248c74b0e9a1a52225c01f05ba0ec2224c23f0e2e1f141368011075d052e11f84491d46112c73e814b076a0eec1e583d31d3e3ab4760871704da004422d8bf688732334131c9b111b5052e2258e7d08923a8c11f814b05762de475a82630eda165c749849104d2003414283ff081e3aec74f86ff02de10e42238ead07de3b042fd880d0f7e14bc1d144398892052c2cb8e93057608fc2488269001a0a243968ebf0e860a142078e9f009639b405b83ff0eda098c5bc8eb5089639f421c848907de23cc756885f05fa237416d4491889639f438b8ec10892052c15d8b790a5226547518ebb101a1be436c85971d261db475a803d09a208fc143828900ae01ac73c80bb081e3a7c0b787bf00161f4424888548b2f0aec11f870304d21b6436d85968edb0aec1318449047e08ec11e8e931d3e1c0c13486d90db60a1c1d382e48e07003400782890dc60b9a131c44916f23ad411f826704c60992297c7d111de12464d789a0887339f476085fb0e1200f42688ea31d3e0fe40b787bf091223bc42b8893126626840c9819109ca1f4406e843b087213345d4448982de0e7a243c86311e9085e0fa80b705fa120c16a88d91235052e2438ec11d1608e42258e7d08923a8c2448ebd09223ab410b8e9305fe052c015804b00a639b475a854503ea02dc382854d17fe264c0718e9f10f205bc200844710ae23bc1cf414b890e3b0424484911d5a3af410b8e9305fe1d0438b8e8b0472112c73e84491d4608fc13683e91d3e05bc2008447073e23cc42f88dd02960b6a10bc4871d8212242488ead0e2e3a2c11c844b1cfa1124751823f0e0609a4136828f07d23aec74f816f0802085c05980c9018639e4736805f006a14bc466885b10b223c400586d50745085e73e8e9f02de1c8411c8d091a1a0b9c17186ed0eb21d5422284691d7e0e7c478885b119a09e4297835900ae39e4014817b0c6e085c2cd81268e073af411f800f0096014c1738e6d1d6a15143aa854d062a27e475f44919d7a1c5c224823f07de09b4007804b00a639b475a85450a9a2ffc1808e9308ba0b8a244c4871d821c5c7458239089639f42248ea3047e122475683ef098e099c1368491051e0034007844508ba116c75d8e931d3e1c840b78401073e23c442d88cd214639e410990f28913121c76087171d1608e42258e7d08923a8c11f84890c4e3a4c17e8e6d009609a413683e91d763a7c390816f0802111c1cf88f110b6233414790a30e063a8c75d880f090e3b0438b8e8b0472112c73e84491d4608fc17e8e6d009609b41f48e9f02de1004223839f087e23bc4d789068913112423784871d82427c38b84891d26189e3a7876a8913132c74584490c4e39e41a98bf4890f3a2c4c68ebb089221bc74f83ff090e08fc1f08772890f3a8c40686fd089639f4150872109121cec28789950faa269c4318939134a217c48f886f1d3e121c3b6499989aa014c38c84f48edb112487387130eda1d243ce8ebe890f112c73e8541090e3ad4268803d09c9121e224844b1cfa08fc38c87a91d7a121c375876a932b17dc2fd8eb50f7b1354029871909ed12262248ea3101a1bf44378e9f089639f411f898b10b624744ca89a30faa1f3c2fb85fb0da21ef475a84d500a61c6427c826d0a820f8475684871d7a1d8c18a82ff0f2a39b47498ebf0186118c3c844879d5a0ffc2b78e6d03ea427c2438489088a0bf41d98e93003e1d3c174498d9d1621bc74f844b1cfa1124751823f13320a3c75d86fd101a1c8459f85f70bf63ad426a80530e3213dc136850f07c21cec4c68863121a427c21f4b3f9d16266475d84491d46203437e828f04722cfc42b88cb0a5e017c73c8bab1212216c4d187d497573a8c21f84bb0c4d2cfe37e89a10fa926662258e7d08923a8c5bc8eb50e1217ec75d880d0faa0a844d1885b121210fc25d838a91b326bc46c49978e9e1db2437c239089639f42248ea302de1efc20083a311de215c4d0886f16f23ad438485fb10161f42437c4491d46100411c87bf089639f40b783a311e2216c46688ef10ae241c1478ebb101a14bc21f805f0e0712ec73c862782a20e3a225c449047e013c2258ebd0e2609a413683b507ce0fcc75d8e9f1d821bf43134577936223c2225c04f08923a8c11f844b1cda15dc1da83ed07ce0fcc7568e9f1d8208f43df87030c4e09a436c86db1d7620343e789a110ae232c477886f1d16265c1d08445088e3a4c06182e8932f0ffc143487d847a001402b83a307fe0a2a437c23d0542100443e46278f7e08f44cb8ea28aef112c736804f08923a8c11f826d04ca1be438b82bb1d763b0474585771d26)) (q (ReplayFast.packedGroup 6 0x267c4a6488b933e222a46bc99f11ad223e4d6888e82e726b40b948fb935a23ea448c9b31121219e4d98866929726cc4a54947936e251a488c9b7122124964928990927b249449e488392ea220a43ac97510e924364ce890c912f267444b46d7935e1b5a42ac9af10a922064d788808daf260c36b496b930e1b5a33cc9730cf1251e4b78678912325c433c461d92da1872447c96b0c3914ce4a3853282e722440b94867911e05ca005c86700152186430800a90bb217400551b98e4209f611c827c840f1acc10351b78c961afe35686be8c0719543548602a36b19948cb498d807a2632465c23b1195216e120885aa1d3090c87450e38486438a224c3e90891435e39690d68f23090c3c8426d847e09b2135c23f04d513c626a84f089ef135427b47c98be61f220bdc5f502f5099e11f826684d308fc1344265847e0992145c24105150a36120828c85c7090c17146c58d6a1b12144c24105110a1e1208286850b0904142460b8bde182a302c5ef0c0918262f786088a7f136429f44f389aa13ca27ac4d509e9167635b859c8a1b135c28642eb84860baa172c24305c90ba612182e885cf090c173459f8d6e167a2cdc6b70b35168635b85a0907f1ae441f43b1848a0ec21d9c24507650ebe12283ae875709141d543ad848a0eb2854c245215143c612190f08b2f0c5c2cb50bb8cb642ea8d9c5050c7546c610286750b0946be28185d10a5943de0d8864b0d5a075489e90f6a35b14d42bc51ab8082029a8d4c165015d469e0d8840aa34b1adc281863a87b70f4c1ed8fc8a3471fdc40c494f92fe253a8d0c7cb102524fe3e588148a3724fc28d519f8a6a467635385cb0ae5466e2ec822ca31f1acc0d78206a22f1a840c4912c928326b44a048bb9176445c2624931a31e1312458c931116123ce4d588f2a33322ac89d81cca22311dc1cb90389227444448951978ff620628cac8232291464e07580288bfb17a42fe519181b207fa887c1870d421f34887518f915224a28c6c4fd0a3923964cf88e506bd462e4a88884a2bf1a8c8af51898cca2052884c18f2211461e3fb8814a30b137428d5183831e07f28c0c8b71206102a432c00b12ea21928bfc1af03a145f603d81d4a2f717a40be85fea15f1acc85751799152221a4b2c97f12c92236498888ca2ef073489d888892a326dc4a849f9808203c20ebc24313f107360eb8611039945d633b866903f945ce89d892aa2e31844307840aa2df17a4321818f0f9a1a842ff46038bde180a8b6c0d90b56050287ac5ef21e9452e322914aa2d740042a58ef4a2d309c42055167933e23928b2c18903f9181e2f78606a18b44a40e8489f8d46036444f90c503f5066e0d0819b0051458e39a851ca2c3079423b818703f9457e06c81faa2bb14d434a515b831e1a843e69108a2b316440914097812e023401451578812455622a89019202454e4d9891291ff26dc47f515189fa25a64db89690c3920063fe88010ded453e1ca8408937b26f44abc99f12ad453603e81d4a29706240e84c7b8fe2107c63d5149872e42d2303c19f0c0d451e1d383f8a28b046486051438ff620528a0c07d039d44fe32385c30d7d3a7e2f78e9e917b24c445e4903935a240a89ec97b227726b444f51398ff21fd437b49a59356269288dc1b12271446635681e70d7e25dc4db81af223122ce88d88b2a273192c35681e7224a081a89bc827104a1bda89ac357209944ce2f786a90c0d44c62f786068c07139c301512f8bde180a896c1e508e607f2895c1fd225322a444e512783c606bc8808206a24b42dc0e840b1835e257a057c0af001a02c2891c7d90fba1bda890c189221317a4884511f872e22ec85a897f1231447620e8408a23726dc4bb51199166081a887c6450bd2443a88bc97f125d26d64db89b4a22b04ac0fd51138a0614b24afc6b303ce081a49fc95f136624fa4b0c9ad12c144464d989b8a21f17fc0e8910d92be26cc44e510b92be26cc45a51098bfe25844d688ab03f9441e2f787db0ea61bda882c97f117522a64d988a8a207078c858910183fa43fe45989b7114d43f63fb90fb8fbe43e632b8814a1ef192c35f424f807e093a87ac6a909ce1812874c0c321d143ce398872f0c7543be3aa878aa1db1bbc3718067051103e602480f8914725fc45150eb818603c2873c8ef117d437e176876aa1ab1c3c3b547738ee62302868cd0d067542ae0658694981b1d3c17240fb848a303207bc0f7001e03ea84fc6e30ed53b060d281c508853af633281e08afb1cb43aa857d05193aee3e3881491b71c543f248cb8e860d5c05d82d88d8f017c1a98237119609ec36386cd049a39e475a48cb846e232c46689af136222fc46d824d0d923ad2490c99d1241242611b8701101e093421f88c11362242275ac0bb06a60b62751c213095d3a7e35286069d27198440b4e8b848a103c1d990d50dca005c1464e7d89a215342724e7991b222fa736c00d023924ee4ba893a9a1b15842b886949a1705e4683c049034531462838028983713442fd84e297ef0d2405d8bf69827091437186eb051a00641d94c0d802e007c14686e50765301611b870b07ae09325ffc0b5025a037a5fbc23705de0b525fac6550c7526a60288601035121a602890d0903721a44d448139026189440d49a38e921daa0a5c14b13463a720f7c1ef03da00a25d5c8dd0b32) (ReplayFast.packedGroup 6 0x3ba2951d04f1e2a0bf480b52a1809e4a7e38b826ca39f06bc892918e8a371a7c298851b0f52473a900c07d24014a760da81b115894a6e34f85fea5331a642ff5297835e449294ac69f0aae47342ff52938e260cdc13652918d761ae425c528f83620742946c4dd0bf94a2e3e68a80a51302ec1a482d4a50f0c940eb528587060d124b2c96511f94a0e3e68b0a920306c41cb87f3232a2404204528184c623a2934d2690a4949be0c3926ea4ff06bc05888b7101644ec8a541ab9166497a0d3c1ab0022069a537ca6f1845472e85b920c95af003c0544a6f95b6303c5978ad714de088c8e58b7d108229bc1158a71184e44543e592038cba450a88ac1af03c619140c486a1237a17fc4ae8967024a22c488a8204a397303c2518c289807078c32281890d4219743fd88150f9617fc4ae8125231d2fce103910b0bfd29be56d86a10bd2088c11581890c8a2fcc5378a7116fa302435981e3035e48143f8889b113a04944b488a9040a13ec0fd80fd0206036460e90db18312fce32281890d4229c45be8c0903c606bc3f990b1116a22dc454913b03f6073c06c91cb183242ec6084a6f984e1974614864503121a8424f87f714de480c40a4b77a16e42c2537c95d024a29bc5be920d181129be5bb8c0314de06bc5f95259a4b2229a005c0d901a6138449e800aa4fb012c07852758a86251a56bcad724f52dee1b9814295af308c56d9275181e2b5c93e84a116f549f66078847185249262528b7c95af49d456b8b2f184a06243508c0f18122df40d8821f14e2171c92f897912f6432c89d85ff039e1f2c03e92490cc2304293ad27524f526563a78994a4f7494c612527598462cbc56b8adb181e49d42519278a4eb303c93a849f24f330a493bc847184949d66048c25035e49d49068c0aa4eb062435088b5116e0494865913b12ee17fc2fe81cf224e1f2c26d80750b8243dc6085273a3e21622938c67d0d8949be20e81d0a2fb10ec8be526d81860b9a935c8ff113549a602388cea4cf136434a52658e2e1f8a931c1090409498627e81050b11497e34c86bea4bb04944bb897ea4b70dcc080814297e7495c9068bf2a4b3049490652578202082a92ad137107d494e4268c26a4a3079c104524f809609b2926c1250161492e38787490ded4926612884d108e309c8c38c28a417040c9058586983f040c1024ad795ae2b543258c1e95af191431f8ad6a48f24f446452458f0e1e1437b5241907e1dd49208588a487078c103450d8a1a18ea920c95b117a0822907d20f040948fe8b6879b0aad48f60928208a39717a435981b5215e22d48e588b6a477261448f52398f861f9291bc0bf01e148d60b4859ea467140c2cd523183c607f2917c09303763af2916c04d09e548ae02692298e2a13da913c4fd227d489627b87110af1488e035828ca44322cc35f521f8fee20fa90ec20f0d29486e311863703c1486638c88cea19b0294866521792ae25f2909d2130bfd48562fe9213a19648464bc86bea41f18642c2520d83ce42ba905c6750409482603382c4a40f22a40fd513da27a449a902c1b10852452a2a9c4db0aa5480e3e585fea40306bc08181cf23ff44ec4d951fd89fa040c8fe89b2a37b46f42ff51fd928214728fdc4db02fa18128fcc68f0af547de02380a8a3eb018c05451f3815200640d151f192ae22e28bdc7cb22f547be2b9804d09ed47b633a8552a3d7012407851e9808602a28f3c01f034547960208574a3c71b943f149b3916e25544d951e1808203d400b80a8a3bf14e42ba51dd836210a40ea51db808e13ca8ecc70f102d475e29b8694a3ab197436251d3835e078c10251d1814619848d751cf89ba17f42a891cd929a258a28dc69f09ba146c2fe516389fa458a8e5d0cb111e14442fe51c98e2a13d28e3c5350b351fb63bf85888fcf1fb436e87e6a38b19d42c251c38e5a0a328e0c60b13320ff2884c6a30312452c26e910892d721944b551bf8cb61b128ded10d039d46ee35286530d8946c6029871904d944fe2988582a24f1a748db51218c6a206288cc5350b39442688685fca20f215448350f78cc214ac31a8816a1cb078c8c750d38ab61a52867c6a70d8943263bd85829d6b109487b4e8b8086011c3024e7d838201a431d4c5389da44ba606c5510b0625444a44933877a24ca4dbc7d7220d26ce35791b093631a8488449af8d66449a4d6c6a12241215e1de885692130ab4484487d848221f210bc23b042d26ae2f490c8933f1fcc8b4499d8c9644624c8c6b7219d104600f8410930f1aec86949838832314a1edc3d907b525fe356913e849f1c34127497588c63a2a3b6c2430ed925ce1218c0c92e308e475a496f8e0a39f22bec2430af9112e010844a891308f4244496d85464392104c6b3041109de11c8276874708f41d143a1847a0e821d2c23d07490e7e11e839e84f708e413d4279847209e216cc23b05b10b5611d82d485b708ec16d42d784760b5a270c4d109c1138e26884e289cb1344272424d846e0932129c23704a5161635785848bff17a42ff42058d660812105c6b3041520de35888368b171abc2c545898d5e16222c1c6af0b05161e357858684a308dc128424b846e092a33cc97f0cf122be4bf88ae90bb26ac42e489593562252439c9ab10e5242e4d5890a90b326c442c4935936224d248ec9b1123923064d888c0929b))) (q (q (ReplayFast.packedGroup 6 0xd8411b82ed067a0cec68b8d370f260b5c1638a650e921adc35c86b50f121c746c2896d0f7236ec2b5815f0bc1299668d814914ca2fda68dc129027a2fde35d86b7017e047c02b87490d721ad43c4871d04f636ec2b592bc85af1adc35c86b50d76371402d827704f60ffc36682d7088a12cc25d8381025204f468d47938d6e1aec99586b90d761e4c71e8d5d02622fdc1c08445088e12ec708840f096534de35b86b91bc2376c4b690e11b5d345e35b86bb1a4205240914ced94c218bc1b0932719da0cf468b833a9a431adc35c8d2121c234dc6a383471a8534de1a4834d1b5d34866f083491ab9345e6218d1702ae1adc35a8e590f72346e97b8e4e8f271d2435b86b90f2533b6530862f01ca0bb41da9337064a34dc6768d310e02093445f87032672346c9948d209a371adc35d872104f6015c02f8d1b0192049a99cc6b70d721aec8708d21069a346c0649338a66f298499b862ea67b12f4713533b8d6e1aec99cc063024d4cde6218dbf9cbe1eb472c4d859b7e36146ab53338e860b62995c06b017e049a530c7a50c5f03941da862f14c222fc381932b06360c6469a93331a424ca43cb8d36a6670c6435b86b92666346c98e933580be0d64998533386321adc35c86bb0192048c093838700ae12dc3c783ff1a6e1c8c13e532b8c5e37f62658b828c5f039499382ed076a1adc35d8d291bda37f419e8dcb0c5e22fc38188d9188637ec4658d49017e049c03580571b620d549984dfd9a52039417683251bf93f0e03380289bfb37b47e183b51bf21c1c12688c51242030c6f68dfd1bf21e443cb8dfa9f8712fc6f44dfd888a12126f7d329058930163ca8df48c5f08dc31786310c661884127824b180a37bc01d8dfd0ade21a46b54a6185da0934380870714c1361602f827a94c339541988d3081cb4c9c68f932b0d721aec0728a610d721aec69fc48d09692e0e35c86bb14c32e0c4c340e59b121adc35c86bb0976123c07283870706048c3c78d3f1b520d5c98f8a6081cb362417686b70d6a1aec6c6833d188636a43a1834b01ca048c69f80bb1f8604d497b8d9c81cb0d2c3a182ed0d6e1aec09480e51f860e0400180bb11d634fc2cc812700d63614998c72304f5310e35b86b90f1d2e0e99084b494f71adc35c86bb1706310c0818a7aa65f1d9437b532d817e047a995d3271a3e0c646c6832526563692994c6b70d724ca2995c7ad1b414ca63aa879294cf03243c84a658d6e1ad453285b114cd4c86343868526414c9e12a9323108e4c9635a8be6a6171f7c98553238d722fba92fc63f24bd4c861d3846ca63f1adc35d8b6902062ec23c9c72d0f254c763c78d369f873f0c1c0531b8e5a216a98cc0370495364e35b86bb019201ac0934407880e387c6f482a91b254c5e3328818a62b0f2c1e78fda880f101c6fa82ad1b19101e15282b31b411016203861b08094c4e330866501594c461fb860107e94c3e01890a6a50301c4035859ca0c71d2439685910f193f2e01b90a69f874a0416c4fb1927a21da7c5c0b7068e0b62480c41d12013dbe7b78f8b1f960f0c8314f87879e0eec7d84f6f9ede3e1c1e78fc29edf0ee41dd8f6ea61b1d243b4530b8cca450a863c5ff218e457a984c60d0c321afc4598206a60f3c2c7da831320953a9617282eb01860d124cdc7bf13353a360ab81650ae93a167468fcd1f420a7c7424e8d9d4a0a4c1558e8c9d4b3a9414a8ff697731cd45dc4e6d9cda03ca982d30520463f541779048a60b4c1417883031f554c167dc82f720254c0e02180ac9dd73bac7e982f91e453bae17e82f71dd53c068108f01061e3ea2980c3fd02f20eca97fc5fb17c14b9697f92e51dfa0bec77452e586024b9297fcf271fae0be481252fda5fa0bf41878faca5fb3c1417b8eeea5f7003c00f81a4a5f3003400c81a4a5ef15ac2f052f583ba029a400c01b003a2002979c04525e31c4c13452138c7e484a977c80f1e314bb690681ab8c7e06aa4d8c47713614bae06c8144a5d3172c36252e78e2e099a972c3131f4d4b8e85691eaa42322a490852e18eaa0b9296fc2c104c9496634e9259246143160d8864b21894b7600f81a8a447190c8ad42018e5a488a0fcc1f90cd6080296dc5870cce1afa96cc0b300514b5e02680bf01e54b56027860aa5a7013c0298604a5a331943b08c008cdb19b42c152cf9172255c45b86b3020613f4447866d0b09481e90388b4a59722d406c86a3240d4b2632881d0a153194c35292c90f8a42a496552cd83d608ba965c7e50e2a1812964d131225e05e402881a2a1eb195487a52c780920134302408f8132023c014529380964a4a962c0bf024144f689e914aa587142c08b859ca583491c270400b81aa002a1eed16f031e11dc1cb83dca57f21d44c750c5830e1a748629160a57b16442f052bb8a62161a95cc84115514ac695892ad241943262dc853109fa4322892c1890c8a078c8925155872e4554958527389fa49ca95bc84115594ad623b8c72a2a31abc8a852b38ca201f48ee52b1836a31ea957c53f0d294ab68828904a4e70424900d273040944960da9125215d259627e920087bb25941ee52ab918621ea952d2a5255a4aac806830f1df14ab6177830506063bf2955c2f705f23c2a952d2a51f6a3b9417e8fa2a54b4a9477183091f4d4aa6177830706064092953c2f705f6412a952c2f305e2) (ReplayFast.packedGroup 6 0xab420383f506360c641ce806700860a2437380291caa34c4705816d0e0e00dc1cf90e704a51e4e2ee89868f03338c4258cde8ee730e465e8783195d1cfe39682868daf312c62388431891177604b83b50d6e1ae435a85dd0dae354c6f683870f1e38f439f8dd306ae1dca39fc6b70d721e3c71e82ed062e0c6c18c873f1b2d1b5e2ee84bb012e0a3c17683b50dae132c6a484071bd21e046fd8df5056e33ec03382850f26372c19087951bf121ce2a789228f27232c46f8921090a111c2078de48f03132c2ee8d490dae025c14786b70d764ca43968dcb050e4c842078de5088e325c619810917191d8e3bd8c408e9b1e5c6d2473f8d6e1ad43c08e231a561cfc383803704a623243a687630a82152c2f08e1a8f031adc35a82ad1a62395401b873f0e0e094c464874d0ec615042a585e11c951b5e26586d68ee729ec3bd884718791b5e04b8de91b620a846fa45dd812e1adc35d80fd02460e1c2ee468780d60a122eec6b70d7617746a481231bea37a415b814f19f517762ee8d570566353a2eec6b70d76048c0a786870bba3442343c2b50562387a2eec2b3056a34021cec39d056e0aac6d0439d9a220ab467b4171806a07d45e740ff80ce0a22072c0670509025e072879301fe025c1ce86d70ee61a1c35b86b90d6a05c43c78dfb0f62211c72f8bb3064234820b8c6b70d7217740b88bb68daf03943c980ff012e0e7436b8a6b02a621cc07280ff012e0e743188621164607d43c08d6b0f7635e2439c793012e37b43dd8e308f030fcc40a86b526462fac4218be68daf1adc35d81290dae048c3b9cd530ee60fcc4fb8d3a8ee7353c31886211ac2205453240978996025a36bcb6d263d0e7607f809709761e4c07280d105da1adc35c86bb068a0cec1ce812321c60324093933b0252111423186d70ee60e043c7817102a61eec72741718d6e1ae40b8477380ae04a425d83b511d623a44618873123a4c646cb8cf7090600b4041808503ea07146b2815325f20fdc6ce86010a2a366236bc057025212ec1da8d8d1bda33ec01b9319118a231c49088750906020c04281f5038a35ac0a992f907ee37cc30085151be10e7607280ff012e0bb41da86b70d720e7434386d70f1e12ec35b86b50d761dcc4238b6f02122f6a36bc39d0d0e2ed435b878317b91a1e35b86b90d762dcc5ef8109176d17763be877b17610e766a48d5718861e846ae41718efe1a1a07fc0970f26039406882ed076a09541c1833b1bde2fdc07f8d5d0f4a352207fc17101fe0d443db8e5881ff05c405a8bcb2632231c43a854f118a248445f8703006e034435b86b50d7637ec6f693351b6203fc67d812b00b2021407080830a1e15040e2822f0bba05aa07fcdfb016a00dc11b84bb0d6e1ae435d8df513de1c0438f848301be1114080810501fe4a445cf89e9081e1e0442a8de5073a1b5a0b8cbcb2632230447488c710ea153c4628921006e12ec3b989a71bd237b40b88df513de120c222929107fe24224f7cdf503ea35ac0ee89ee82e3269c67d812b00b2020c0e2817097ef364c064933b05852f2e6d48d8d0f4236823b9c7731bf52f260958059010526fe4df883696db1adc35d810502022db25b5cbef108e2f9a532c80b17d527de0fa8b228ee736a46ae93190ee6269a4f7c6b50d7608bc0b2879f1be505c60b88d4919e204dc1c041718d6a1aec11780b501a21adc35a812902d60e040708cfb0a820164042850f0bb9025e0b8879301ca034404b89ef13ee1a0c1c28853264927de5e689f7070a1a0a4fbc171012e1e4c07280d113df0cec192c463064905c60b886b5196e05c435c8975908e32f20b8c171130d1aae38587bf0f9d1a1e3be8bde82e305c43c98e05097e38020b8c6bb0d7212d4222879317060ffc04b80e505da0ed435586310c660fd41fb841702fa364c994868302521a1c6cb8ce91aa600dc98c80b5117e231c477854f07420e7c07080df0f8205c42a086a303fa21a445392751c591a1e34384bf098237a2343c31b097e388c3cb8e268d071ad435d8232812f2dac1928255047e1e4c07280d10d0e1a1404b846d07ce0ea434386830d6a18cc35d8621046208cc0e281e10252053c0678a6513ed025e192809708c61f2631886b90c661aec20b84b6812f1a1404b8793064a0b7416f825504c2097c11f86310d721ad435d897507f21f2425b89ef0dce0a0c0148197046127be144801d0ded25d61d48974812f2dac192844504aa08fc3c980e505da0ed434386850c621ae431986bb07d20fcc236831705ba12dc1ff84171b264ca45e486870c6605ec35a86bb0c422f2c6f68d53046208cc1a881e113de025a5e5c6b50d762f2c6f28d6b1a9205bc1cf8233006a07d405a88f702522f3e2a780de979712f46a78d7106a207d458b4bc99c7a4cf46fd4b6b864a09543c986b70d0e1a1431886b90c661aec5b58bcf178e2f241f4846d175e12dc0848783082e364c9948d5c9793095435a8bc90c421ae45e78631108620545e54a658d6a212c5f349f78d7218cc3108a6d15a227dc04b81e094c3016c998484580ce1cb414440e581ca1e4e246848f064918be429884919c10c9635c86bb0969039635b86b914c24c7435b86b90f1e039216bc05b04f90b1e422885119c10396176862f14c233b41da80e50062092c45f8703118223a499388d9058e0c946df42c780ea)) (q (ReplayFast.packedGroup 6 0x40c2d58df3040a184c937c891116949362e786c4a4730ff43878d6aa46321944694dfb8b5204246fd52198b52042410291f11bf5485683c83d51fa1484e14685090e5a1682904d0f305153f1636c8fc49a6f1bc437684d91a6d348637384d70dda136469051dd80c604728e5c053243147063a782eaa33b10cc2148c5484d7013c1355191a6020fda8bec0bf023945560bc83b0812b389c04a82cca1cf0a14143806f21e54386849905f06063f92861c6531d3e472450044f58a423a2c27a5097819a0baa2acc23f04860cea2aac5550cce156284ac25525092ee639b8bb8a0df04041b98140a08b1c4c1354fcf8e9e1da27e2c6e30ed13e2e36d86eb0fc93d9608185849eaf1f0c41786db24713c5603180a69e031b6c37587e293df1c5c19489ee9dd7103c1d94ed98e2a01344674e4f9caa393a752c1af183d397e31086949cb31f147084e558dba1bac3b44e4f8e1e1f8a725d1cb1b511c7e38f898497eb1adc2818bf49c7b09fc0144e279c4e0b32718cc7f00fa2a1a716cbdf04aa389e90480a89bc337848174e2382020d940a04e1f8206490208ac5030229386e03380aa9c231c5c3f24e0b8b3e168428185e49c0b44c432a91c09c0308fc1fa4dfd820208226fdc77f257537e6006800f023937d632d85cf222537ce2988103040a47c42c24df19f76365c80a4def98ba1f346594de99ca61e8472e4de584aa0b0a6f0d01d101a40d23afc2e90db609b20ddc4d70be218ea0bdc3a902f506de78a85fb1db105ee0db817a80e706ec039469f848a090420b45518c5617cc1d884168117411482785fb1ef902262f4869f1121000604480010115137e2dc875f09be15426edc3fd07ea1f141d94dc593d627b40144dbf8d3e4a326ddc1e722a936c635191909b5f06c49374da98ca245f26d2c2f31f15368602192f493370ef44cd4d9d8d32484a6ccc3d32629365e17792a69b2706d492b48678ca247722f6c69d246105ce2f681728a6717b443344d389a614ca6b2c6b91ac9114e38a84529b1b1a9c9744d89808a4b7a6c2c65d230d093e11b824e92df00e44b74d798c7e1a6490a4a018ca628026b8c3f325412fd62f78bf48b27437439585930f1930362988c0c9ad70ff41fa87c50fc52dee03e8b7a9acb17c426b86650fee18ea6b0d0751e3215348374d5da05a4154178908493f727ec3b08a2c9aaf040c7b24d5389aa13648ce4d4f8ca61a948974d2b89b21bb426b86e70ba634aa6a4c4d509b21a9c2ec85729a8f135426b865b0bb614926a1c7f7262d34fe3bd92009a77135437886df0cb21814897819f0fc934de41786949a6b0bac19d4d31a12a414c3cd90969a571e2c2cd4d218f16168268fc2c104d1346e7758f009a2f49344ae4d11848e4b9418892fc9a0311a434a4cfb9d4a0cf25f9c6a117e533a64018ce8980b41147ab8349203d2f2e37b8b6f1796214c4238c051482287c52287f721f628d467d86650cc2277c51385c11a0212944f64d018d32127c4ce8a1499f71ae43fb85f109ae18ec25289ed146a127c50a86b919f6089467689cf141e171c9764cfb804e007425181c299ef07944d64c059796211c42986f716de3012678c6570c0933b633285f109ae1fec674c1bd0c75301637b8a1f180a291261ec47703ca07f2602cc051482086c11286b90be2135c3fb86650c7620540de81d91416127c26a89ed139e279c50a87eb141e078c34e84770c0a483435488b5145a22a48c84c05980a087c4e78a0b13be279c24f85c70d3a285489390c322c1301624f89ed142a282c4ef89e708ee061c34e89ae835706ac1034bf3831e078c5f94bf7831226ba5efc25507060b325eec66110312f6e3329186979f2f3c5ed8fcf077e41da5edc3b9076e3f625e7cfc520ca0f248354bcb947a1bda5b7c84d147914f6246825507ed045608a853d0b392db698687690e9620fa500c6a50c09114e30084f688a3114c33b8450935b19144d649ff81921d363aa82e6864b025c192874c91d30424104474d8d7230a435a9276864b0c94474874d17621f263e489ff1ba60c0c6c449ff85e22dba3e4cded1b1a0bdc6e5474d96da1d3418183111bf11d366c6830b1b4913e6026871109f11a0e4238c9e8c6701d40a24325864a37f2313c9ff14021bda192c4cb064a1f242658325012e18cc607859707ee1a0c0ae86270e992ede0828b9c8e9b1d346978d1f062234d2313c70f0c4d2ec60619286973f1d6c37b496d847225b25c1d0e707492dce03380a696df0bbc6cb4b6d9c7237b41838d9694f7012c9784a658db609a24fbc0c305c527be025826893d339e498c498785862eb248ec151024523ae3df83a491d323a46948d2f0606347a474c8e91b1a0c246cb48e9860a0c3c6f648cb808a09a23a6c74d06260c3c71c484b918e21d4041479390ea231a3a6cd97062a3692319c6b90d6a18ba2eec975196d101e4218b66873f1094892416d8e820b6204bc6b90d76025c2478d3e812f05b41cf836d012d0e7e35c86b5073b312c4238c4682db18c431985dd0f262e0c1928417265205b46f48e2706361e5c711416d8bba2e0c3c986330c620c9420b932902da0c5c1908dfb180a37e20b6c16d0bba2e0c3c986330c620c9420b9329012e101c6d4831b0e9905b63c986330c6217745c18325082e090c35d86b9096a0b7422283ff012e0a3c17683b5048e) (ReplayFast.packedGroup 6 0x25c25c1c6c90da22e0c1294b9f8be217cc344868b173d218e38488629973151c28a84e090c717ec60d88630fa91f462fd8c1b10c61f423c0c8dd118623cc98f42c78f020b1c426884119714ee63a082daa76f078c8c053b59892311c4288c3887270cbc1c940ab802e003c05552b9a572210c55652fd802e003c05352e5a5ca4bf418a82ff1dc54ece3df83a2a74b005c14453538e020942947c4012749477e1498250a37f1084947514d8bb646fa628c64f229906663f7888e8143254409281e326a5015605086630d52139c87a85d700aa149c0cc8c5101ce477a07ac023002a03d29d8c6610cba179229dc53b0b414ebe1008123095a1e3a3c0c78119754eb60bb81f0a75721345f553a9847e090416152118d46332a5f6c0c905d52fa6324869d242217b25f2cbe917ca211c5f64be9a75221045f453a990862fba9d3c2cd058a019c14653a58e0623bc16b86cf07453ec637f851700023ec4270533b85aa10e413c5307a08a0d04132527f909a31b2836c0c905c5419e2fa85ef03513f4670e880b1cb51f163e283ac9f8f079c99d426b87e609aa774c059005a04ac042496d8dfe25b427089351199345e9838ee88c33184430c851c8c0f196430347e58c8a1a8493f8d1726990efe1df8fc720da0f2483343bf877e3f6c1dc9078877f0edc1df8fd08ebf166c2cf850b023911863f58cf10fc90ba61f0831d08c20ba41d8801f0ebd4e8e01a81f501bd4e8605a80e084f7017c1a6827aa73f3ecc7e6829d1f394c1e9cf930706060c147935307a73e3c441879306a73f0c4418983071e153ba69cf8ee91dca0c549834ee986163ba29cfcfbb1dde0c247eb450da1e614329cec75705c9483e0c389aea2db2544092920e8b0f14c42d581050b0e462c8b6539b82ee068a8d2c5ef27352fd68d28bf5273717cc3f54b7b8b8a2dea9ccc7f1084e45a29cbc4a910060bac3ab883e937b082c10486190c3619d433b858b137a20da91fc5310b56040c35180d903c608149a088b51172252c445923ea72b20a441f42e98022003c230831d05d21bac1d85393805a1bec2a693918a2e13827c4c4630f210eae1d583ad00321b941464f6b9f123e341eb8f6aa71f063c2408eda936307944d847598eb20b9a9c6c189239d499693283f8a71706f43fd869ea5b71064262520b92a20494905529991724b6c4ab860d0b11314e3ed865718a5425e31f92989b7f19046df4c138eb2425a07dc40f08c603ec60982ea926700e44994d3f836a34fa863c6a1218d146e2d6851aa59f16bc96751098c8a44228dec6452379185e30b8836a243188c8904c3f8206040461f534182064d042c35389895231f29c3c829243d4e161b7810106bd2396080836b04e2239445c45058a0a14929c1c85319654e064298cae8cd70424335537f831636729bec84719894dee216841d18f94de687a8cc29dd30c347744f4d8ff22062768ced1026e3d329bbca6900fa2f429bac5f50be60eba9b9c84718e1267e212899ea6e3211c588536f908e338a9b6c5b102121dfc96d820a978f2ebc0848bc699471704651536b8b9a05aa0eac07b03a944ce32b91329d6b020475a41d5884a07528e2c951024a040c10582090c324712627cc4f15be107c57452e982024ba208ac5d10229499e2f89266a6d348e41a15367a1ea2c02932d26507e92a362e085c715194d96849902905ea413a700c2451c014d8e29a859ea6c301d40f0515d8d6e4572277c4ef0c094d7e0848aa2a6bb0dcc080877d06b94d6e068906ea6b324d44c5520b8206482c30c8588a6af04045bd535583ce37f22e4c5350b9248ca90bc20906ba459c45c466b907e1dd496d82090cd619d435f92170b0d4d4e298920f8206483a96dc8b9024a255c4bb92da994716c4651535180a2149a9a7c77b16994d360c485fea21f06bc219910ea697004c01281a28a87150c0445131a262182c32a8998994317042de8ca0a3931c444674453809e06a20cec05108a5065e30291c9226105ee0cb817a80ab198c0ce8054a693078c0c391cea68f0a6c530532388fe4c8a8b4c1b522d14d16388870f225d46060da90af04e246029a1c04903494d064ad88bd04094cde2d684fd02124cda99fc255070a0d1299ec5cd2231154e2988552a67706d410253398dde1daa99bc77f24011fb627e87eca17306bc85c8204a66b175c2738574a657018c01453298b3e320a993c1af036a2bba0f6c03104a105ee0f6817aa44b48942ba532586e20dfc53c46678cce07fa916c56524594c8e35180dd03fd299602580c3063e29941734c419882040c53c5285a50a0822990c70104a54c7e1d286cb04a52ace559825515614c7606b81fea62b01ac08e44eba58e03ca02ac4eb1d164b1c9698054a44f1694913409189ce195462880910a4d13b62768d4ea60311f45a4523da47a249a46dc60511b644c2946c4db25194bde458895a90d721ac4974437886e10bc5de51b3911a259a402c805236513c638884f0a5eb042492051858b724612978c65b249914fe3ac853e92b316ac4ac52e986de050283ed07d0a9a3c8a96fc62b107d4a9e36c878c9d3f194c74f52a18cb6140c2e7852698a3135c6284c4f886610a4627528d82fa2802934c653258e430a8ffc4fd23fd37d62e785030cb649a46fa528780ea37d2942d0a1028149d63599274a4ef200c41f52758a62)))) (q (q (q (ReplayFast.packedGroup 6 0x145c60d4c27829e084c8ee4c238e82369260ec4a504460e72598c4772292063c8ba43d983ea0f645984c198842108c56c4c119cfa3a2c0534c0b852640fa604c00f04d92ff626d895896fb06c41cb911c8c13067c3044b2f833e4fa256dc07d0c9a06bc8fe880f181129c60c48dbe906b20d44208bfd185120d641a8c2724f647fc1118c0a906b309c5be8835183249ec4248c0f165e078c6118c0b0cba1a9c85d8d8d0d8a08ac60885a314e22b6c60e8df389fa1dec9004adb835e2b6a338d2cf111e19c460f4c23a4f649346054835981620d46118c0f045629c2611c84924f53006216818b22fd20d65979141035e078c41a88b5248520d606c8541115236c48af93e508de05f40c38c0b1846300435287df1c09184e35181e30d6214c42d58df3183e4d0430988b5106a22420cdc1e30336457a926c22923ff21246075141a4f62124607943315b53b36327914097fb20c493d8bfd2812303a5fec83124f62ff46134c09820606bc2e291ff18a12ff6a178a71181612945be8c0909762ff408094372176306459780f701b23b341148a6f249a048aa1bc4a516fa50bc538810118123044326943315b601f485c81e3165d50d60d79108984b06bc0808c25040950ce1148c0aa863189441f4c09981220c493d8c269813302c2518c09085208a456d542f8456302aa16d39b001e4eb2a15c6a122c950a632f8d8ca83f495c25f8bf6a827084c091450d91261432a02c4ab092946ce0c4807d1b7e46cc975534b83c60404a0f531f83c626b293dd27b18514b9e009934b218549ee9dd8c0aa4f3078c2f690ff040d244e3f98823232a244c41b5253a63e0b62924c3ef25cd302e6059278a3e744a40e7499f8362267a862c41d2189444602191f2984b42845bd43dd8f9a107c1ee4c0b984a4444a0992491816494c2e080911821302e24f8c0b24be25dc092920d09463022888d405181e128ca028c0f2492308ca148c23181250ac5978c0124f61fdc87c9405181e089424f84c909962ff45388c0b0f8a0dcc888542b840608c4a15849f181550ae6128adb165e1a74611920d116a22a48b08c01285343f493d54278d3a078c91090aea84b1084a11c1b1222f445ca10d12922954e460199390a83f0dcc06c9284a83b1814a0dc7df0345506600e8027038606eaa0bc4251fd5505632b8818a31701f427e81050b5e050c8c58588a2e745cc6284ff79fee0aa47f55413a80a303aa08c20512ee503e30886bea7d7175c2bc538d9fda3d2c1a9900ca55b1ae439f93eb21cd495e0f18645271907560d881d4a2d306c44cf92ad24ad3f1e8b492ad1b25241648291051f8d5036882920ca76f1fcc9db52678046009c0f89266a47b48f4262540b83ce42e25fbc6a117ed50264278c26a80f155c30687970b054f2603e93c8a80b214c612540383c6473a8abc60f22ad500634d86be8ebf1e0c2c34215877a4eca063c215018e1d7c09153ff839200bc04353fd82c2159407b53fb888a0eca475c85711d6139260dc03d18354a3e0b7928e93431c0c4d053f981524fde00b80f0a7eb0ffc1d948eb8a8203da385c16f11d507b63858517055e07b446288c910be24943e786cf0e75347e0228d1ea57f1bac3f54b598e764afc0434a9d953a035c06d8b58a7e74fcc54f80dd14b14fce06b80db16b52a7654e80dd14ad4fc6176876ea53f0bb407b516d87de4a7a1bac10303c6035c1ba81410ccf2214443916d1152199a938cb790c1145ce8b984c4a467196c2e79271246519de4dc88b524ae37f43be861b0cee20da923c661232d138e38684e3248e093a96ac05325a944962109124a7df1a840c48473135d082e2e2925b0202221444481251282186410553d5836a1fcc9ea53ed89fa16bc2c453eb8d16487a72bc79b0f5a395a2fec1890bf94d3632b9186a52b1a849a646758cea4a528ccc187233207e2863c1890c8a431a926c6a50ca649329f4c7df22654f9e00b80f2a7cb1a840c481faa5d31fdc7495179a2f207e24acc6a301b22562303c7df0c0d1a060c7909689d337f485092e88337028445340eb8316473a048c6612345015607586910d02175c87a933500aa05dc9cd80e70122066a075c6910d02175c27480eb0ae94f8e29a90c10a0615d40a38526a5af159496b53e18b221e3a135c71704d54e4637f9390800f001c001840107461b3c13e53dfa0463ffc1a98f5aa7bb0db43bf835ea7b7213465d53d9818203ca61bca9106e630da9ebc37318714f569678204a7a71bac1d94ce98d7233a29e8c3011f45427e36c909ea79f3c0486a528b95564a2c5524def9bde32ea0f6c70b03d94f3632791bea7971fec87d53c989fa1abc32785e903121a848de81cf0f96226c4b487ef102d4856254939d25c220fa6cbd2152552365c80652159f6a3f5c17a8fa6a11f19140d781e3031e483c8e783cd17e53efe407908e9ed73ff41498fd287b73dac1ed921487af0f5c7df43c187820efa7e0d3c9077a0f447e053c99f920f14830508f9016423a9e3c4fd0b5e48060819200a3071a848c1491d842624729acc02f0dfa145c2fd84e326b21cea9e2c70706263f2a9e1c25505894f068eb86f6a77f172c9b153bd80e20a229ddc65d234507460d8842903a14c7e43288e09177106445d90ae975718b430f81e081df1a9474590c281d309843b3833f01d203bc01449719756) (ReplayFast.packedGroup 6 0x33429f4759819a1d62517c6a918a528ae6a9802694530e0c716400b89a2002a04ac00d0129146e320851a8aa318b42a84a258d524cd2511c6a524d1139601f84e4944343fc6d84893a5220a340378892942b1fe498b4a0f8db21b943fc89e3a82a1faa044c69d0111278623f931c93bf345c4edc345106927660e48086849f1c34960824e93ab275495593c493ab00dc2a5812f01c127267e682a31f3913be35484ee938b27244e2939f05320a847dc49c993923fdc15282ad1fdd27267ce8f9b05663e824e2c291052e302a4e1cea70f2e3aa24b2c6db257d1c1e383930e8deb1bd480483511e851bd61a7834d1ecd182e186860b069e0d34769460b9dee0d4476345259de63c4c1ac8eca85173fc482e83591e9d063612a82cc81ab11dc1cb81e7036a107490794030cd2455a03cc6a101aa06340fd4027804e01e44278a1e80f3149411586f10dbe009c40386f509aa1f8c500817d00f234ec3528653093e1b1437686e70f120a2c00e82030046047c0138a31002a25942ea80a9256e040c305877b137239ea305ca2913c2193430549658b46279c145802714624adc0cd8841145d1bd64f38079051628c437a8d47139e126c85d8a0f145a06d491f46f589aa353c51a89e700f228c4013828b09361abc2f48643144e13f450787f10c2706d444788b72161182e2d789648c0b197c11645a581ae0502292cb6f004d133e89783f30c090f661f383e90c15009e013828b9a221bd2013ca3f00f2009c1458d4914410a2e0138079093e2912013c079147e44746888a4114620054376802700461b9c00e88310c261a9435389d5099e14942d2811f01e608a436081a509361e2426483d9138a0a2c3bd8015003a02a475f907b200e0a7c4e149c58dbe1bb43b490950ef627ec84c43d98de21b7c3f5877b1ec63cbc7cb9087213604241ec49c3938627122d2d11d04562752292d11d0c26290432e84d509ae1b0429244cf8cba135426b85a3045614942d284cf0b5e288a2d2c5ab0b4a27224eaca3f143d184e51f8a1f1482447432e8a31045608a436292010b4627544f18aa513b6078c0d78613217637cc512461393c6184c51549d593ce447411589cf03c6005488e8a410452009c90081a50cba1b142d1801d1a22008c115811f1462275451680a101b2229c9f289de93ab28c408181e31062447452086ed0dce42ec3c48a1513b237cc32093d5035a47f44ea4a15820606243bd8f3a80f301e450a4a3f80f2285451f8d4994821bb437387f70f1a4e5269bc1e3041126fe3f989bf216134466888079147e12ac50a4d1180f2285424e8a1e99db05f49b04b7b820a2dea60fc739231928663548cf0942f06248df49f3a23a135426c86ed0dbe17646a486a713e615d24f6c1af03c6498a2d9c69d03c616cc0819299241650423bbc1b5035501e603c87771481274e34e91648eef274c5188b6f0452279c26a8777140246ec0be89df044608ac2d1865113da273c0d7923f12ca28b485d8a268eef21044ef8a45146a1944252818913da08ac4e791150eee202c94b49f381da1daa4ebd02120220c0c7d446638cc633a24e9c079143e213c52049c39386274a4e5ca011ae2353a4e3c1e7266d270e03e807b13e526e64ef807d144d26d63ef86028377040c41185b503751dde0f38ea48c2f26d430d88368b4f20d468892e487af18c440a4375877e0dd41eb8fc086eb0efc1e68fc0811348849214079a23a01e450f8229240228d41ba8015004e008c00e8dc5146201e450f85a713ce19742528f85228214c435781e5011226e45228a0f0ef61fcc41b45a780f2287c2228a2d04461dda1bac07914620dd450f89df04561ad42d382030c2d169e0118027040611140f881e70be23e1469b86970b4e273a30bc65d0d6a185a2d3c1af24e90dd60f3820300f2111451885a7020628b43bb89d7035e16d460f88b912ae222c85d83748eef1a9c32e86b50be2009c01181f11a6e185e3fb84a32831169e516865d0d4e169c88b89c68b4f08ac4e744cf943208ac4e54375942e13f403e85890f4a050a0ddc8bd138222e44ab877b0c2e162203cc1bb13be01e488e86b519da283a03cca310376169c37a911d13be49ec0da865d0d6a079c22284cf1386279c51684732162089c35390bb219e22d445c89cf24ce289c2d191531116040c1bf8375103a4f1c22b8455250a050c3bf8777073602dc06a807924a549ee11381b513ce48fc4e751178bb21b127c2c8231489169e0dd89df0b4e28fe4248a448deb00740118015004e37122d3c1b91ac906ee37886f50dbe1bb437385a703762f2a508c3971f0906ee0e29201037628d432e9141222d06ee35e81ad036206ec3fb88491421282e26a8015004e195c354941d225d169e0e289ed0b4e48044f393ef1469169e058812512ee06bc5188a3d0c96169c51689e708e64fbc34e9279146a483c0be93e91415169e2d39400942328fc50881bf23f9493692689aca22f283c4f38421222d49363e58d84a403135400a80271402506c6a751ff83c644ac8bf51fd8ff606ea8eec4a909565062304c7df0c1134ee3528d3aa2bf123c84a46098cb218220ddc6b50cba06ea8a0c7fb0d7606fc0dd511d8de21bd436f86ed0dce2f2a81fc1e32596490a342c68b0d0a18ea78fc48f106909261248fb29cfb3c7c4078f349c0b057c07b4c298dfa)) (q (ReplayFast.packedGroup 6 0x37749c98dd8800300ac2f781a7038a17d40d4804319f20aac0288dd50e1a0124691803704a223144868003118e21d42a780010931000e25d880b088500064ca8d450bde0bb41978dc9026e020c00080030a2a03846eb84dd1f4100ae1da83cf07a20ee46b48de31b9a376415680491a4617d44d481cb1baa00ac67c40498092419a015ce451bba376428b83131a01001e1378007076a0f241dc8f430aa2374422d8dcc800f3d9c0c9813f052600ac463887509e6375401f80071a46051c2008dcd048a064c79d8cf900b6053405f85f307fe17d41d9845b1ba209bc1238dc905860c0c16b8bad067a084c2b58e6c8327001c691819302ae00ac0a384011b9a17cc1ff85f50766116c6e88445118a24841f18dc9097a0c0c24243e38056051c2008dcd0be60ffc2fa83b308b6374422288c512420faa0c9c02b09e6375401f8d4500be051c2008dcd0be60ffc2fa83b308b6374422280071a46231c43a88c5124233e40c983e3026237241f5c4cb071e0bb479743e38526212c7c2808283270a4c2f785f50252212c0418d69038a4d0a0a3c0071a4600ac45f87030526091c0c981471ba10b5e67c8dd50c52187c6eb85270a2a04f4531414d8252053404285151bad051e137862b0c5a376439091b905ae017c67c8d451e76051c34f89f1058a131c196838e832711bc0038d230056231448688bf0e060a4c25f843d038a3bbc6b48a03039233e479d8d4500be46e46ec4007805613cc6ea803f118e23144868897117e23bc3818293046e0f8c00383eb1bc6064c1ff84bf101610fa0c9c3e3046e0a4c01588c7117e1c0c47788c5112e13cc6ea803f000e11bc12383eb0bea17cc0c98dcd075e0ff402185ef1e190fae1238293005622fc38188ef118e13cc6ea803f07c608dc4628897000e0c3c0c98dcd124217cc2fa81cb07d635a41ff81f50766111425f848287d7091c149802b117e1c0c47788c709e6375401f83e3046e231444b890d000e0c3c0c98dcd01a217bc0e58d6903ea0fac25f846f048e10fc21e8807038a4da453743eb88de17cc33d8b2706861c3c23041cb8bde17d402183eb0351064e237826f0d1a1a2c2f785f50c5618b41ca8401082e11b40c9886f1ad1071e0219066832711bc2fa817d03ea376c59d40079ba201d4268893b19ce17cc2f385f50992261c6b4800708b63f041d98de307fe26342fd8fb101b215240ca8193038e072c002827d23721c9c392861d1286147453d400784de18ac31684171b9a1004003816f09122194222805f1d4635127e0c5f30bea116c1f283b09f6317bc4c685fb0a922a940b28dd6930f17bc2fa886f80863c321f1c02b09e6375401f88c710ea153c462885f052609bc2f78cf900b63e744258083010a35a40e28987034e0fc41f18de31b9a1efc437498799f214546eb8f9d01a200fc12385ef1ba20c3c4c38169027e2a946a284dd2741261e19d89869f43054c5524f73868620d2279c8c710ea13cc6918fa10bde3dcc7d88cf90a42476c6ec85630f5237727d8c037052617bc2fa805b1f3a212c0418d69038a06927cec12b1f393e86149804700a233e46b4805b0392212c4ca8f9d826e351409f8dc89ee7375c3da8dd889e72324492829309e6375c7b98dd89f3727647c2c1c51dde35a2279c04d0bde15946ec8ed909e61c846f1850f101a1cea7b9c5ef09f21eac6ee402b80563d9e3808dd88057477c0158031007633e47898d689e870ed41dc93751b993cee02085f10bea02fc9954f2f897e1212789c5ef0bea3c360ee81a4940718ac31682450482380434f8dcd1b5a10045014ef386220bdc6ee4eef8bde17d49a14ee39ae607246814e5f8c3e397a425c29500620f3c0e4884b23bd3b1e94788709d530bc47934ea59d4a3aa477c82ff1e153aa618a830120193a96788901505fa412a73dce7b060a0c341798fac9cf739ec77782ef1e0939ee17a83071dc5165662286b71741031e2cd80c70b29391638791a49c5b1b6436d878a9be7152c7224dc59fa2203c714491d803a008c08e44b79092338a09fc4cb02a2084c11684b704260544265891d06c203f4119865f1b1a2e545498c3916a632ac0f180d91bfa4a1445c85bb111632a4943813e916722cc9aa4d5380fa502a25bc21302a22474265822d0466197c6c684b71aa5366631a883d0b3512de25b88189aa7213c5b28ccd15562e946a4cc490d6f16fc9a545958d6e18a42ca869487b70f6c6a38d991eda0f447ca43bf99521374659437586ea3f041df43c198de213c62e437587820dd26a3c3db1b320f241e68f728f2700c41258793010d34ae8ac86c4896b12bc93b84b49a0315341274a618e860d5453044b78ff61fdc25b4a6194c210e416c446b88d63402690c2bf10890eae20783aa82f305e40d24d1186fe0dc453a41b7836e3c3265cccb920b61ea482e4cb98f2e1e7482c4c41988204049af45a586ee1692629c43f090a0ffc9fd4121817e05342c8806b0241218e01e886298371a84847496d806625b25e4c0331f61146e27e851a849f00fc1274995805a2f220e8c65103a1138e01f84e28bfb19142fe40ef8ca603ba382c80324291aae3828cb8878b0f1435545518bea1542272c70d09c91c2e1908994878f0f1c3854c0b829a4b5a5b7c645252929ee3848c1a947f1a749084a359a42009a518cd2b004d14fe19b8a7a819b) (ReplayFast.packedGroup 6 0x33e40008d8700660aec6d6805b1bb200bc12a828f0652348c016832b1bba0c9c346868b0be617bc2fa846d1f3a0ebc1ff91b9119a234c49a8875272602146ea850f0f7900ce0008d87005e0cac6ee83291a46051c67c86890cf600cc7ce8a6b02d2375c2bc854b17b100ce6e78147039633e2017c14719f200046c3862d0c3e00cc6b88d69005e49244f78dd11a4607d46e781e10392072c558402f828e33e40008d87006635c46b4802f051e0aec6d68dcf1bb2016c39080491baa145c4ec88710e0609f41ff840108923732024c05b0002361c6b88d69005e17bc3de91b10a1e0ed41f489d91d8e3732019c1470002361c2f786290c56187c6f181ed00920a3c15d8dad1b9e376440b86fd101a00cc8e587bd0e3214b42b685630aca37446ee8d23062a20d2019cdd90e4233e402d80011b0e18a430f8dd50a5600cc28b873b1312263c381887504fa021c20e840118be0f9c6e640498002361c6f18cf90c5218ac30f8b791baa373c6ec88170a56203415b804883db373c0a38cf91ad200bc0008d870bde18b430f81c903c207b414782bb1b5a376402d87210dfa20349ac8dd50f7a143c5ac41ed828e33e40e480011b0e17bc5bc8dd50bf62b2c0e5c2b71bb1051e09f8dcf0002361c160862b0c3e07b41358de3028e347c36c8dd9102e20340e58bea828f00046c382c103da09ac6f18dcf008a08fc34686890be217bc2fa867b06520c9c19580cf1ba200a41e68067028e36b46ee8d231b9e00046c386890c5618b433d8dd50af6153463283e7082e37342008c8083db373c0008d87008a0b0411f868d0d1217c42fa8d6903da0ca41938d23019e37440fa802900ce36b459182a11bb107b66b48dcf0002361c16085ef0c56187c68f8b790db21c5c6ec8dd51bc6205c2fd880d17c2072e15080ff1b59051e8e587bd0a4215e2028c72104f500ee1a79346805717bc12840078bf6153460a40038a2e25b2000cdcf000637240008dd10606091c003833d1069001e00385ef007e00dc6ea84f91a45001e0038dad00a233e403380031b920a9401580011ba20c0c6ec8701049a231c2a782410be217bc2fa8147008e00ec29091c909f200a46eb85411a4602cc09d80e0828f014467c80031b9200046e883031bb2091c6ea8147029b0cec41a4147800e36b403380031b920a9401580011ba20c0c380824d118a243402081571e2635a40a3850f015207140a6414780063724152802b000237441818701049a231c49d80071b5a09042f985f10f4229ec6ef8de30e5a492a028cdd90006372415280011ba20c0c12385ef00ea0b345d681cb0676145c27c8dd4800700ac0038dad048217cc2f880511bbe1cb46908cf900061d2437b870f0e2237646f18dd5101a07b2001c2470002001c6d680511bbe348467c80310556000c6e88ef30056092c7b988c510be248448684bb028e17cc2fa8dd9072637541e48de3101a0f146298dcc879317bc30f8ed9009a159488992288727001c6d680511bbe348467c803100560aac0008dd11de6092c46388751276377428b93930d56348c6eb81211a8a01641c940038002374425f80071b5a01446ef8d2119f21cb412085f30be218a4315861f00061d2437b870f0e2237646f188171baa14ac4068517194d0e4e7cd8792828f001c6d680511bbe348467c82ab0e5a00046e884bf05ae3bcc41a8393179a0e140a3439387061cfc251878e85af1d243c64147987232bc5498105275e3512028c79d1bb100060008051065a0574266838e80a300040158d23006e051c67c82ab1bb24d4c463887500a235a40e4899505ad01466ec8cf900a20b5e09f8d4480a317bc2fa8ee9132a145c0e28dd500a206920a3c00102c613346ec80071b5a00046908ddf057e1e541c98ddc800337240008dd9028e1ee46eb4147828e020a128c50f0a2e14646ea922d1bad072e018802b054a092c4638875000e36b43d081cb1bbe4c6c6a241cb80b204c40424147867215ac70240019a4600dc0158dc9054a0c1412588c5121a3764000814c8077011c2f784f70e22020a000cdd91b920a9400082470bde17d4314862b0c3e071401d8cf9059a07246b483f1034a378c40b8051101a375429580498a2e2f4201dc1c51a46001c6d682410d1a1a242f885ef0bea019c01d80491baa011c01480cf029e47d455285210276375a024cd23006e00ac15283050496231c49d80071b5a17bc271896f0a2637746eb8165154a04b46a29063028d00ee4c38d69038a00dc01582a5060a092c463854f03122ffc6a2814f009200ea0a3c7a11bbd01261098df8807700dc01582a5060a092c463854f17fe35140038dad00ce09042f885f5005247d405980df01c61e8409d8ddf1bae14848318dd50a9a3772000c02b0bde18ac30f80011ad200ec6ec80491bc6205c4068c6903122d02024c0491b92051c6ec4193867e20d201dc001009237241528d69007600ac6ec9353118a24346e48dd9029b203c26184428093012467c802b000e36b469082bf1bbe3764156814d1c8a1e546ee414d9bb218ac30f8de3102e20345dd41479c8a020e3d68ddc809300046b4802b0c5a187c03a81c903c201246f1862b0c3e376440b880d15c5012672280039bba1ea46ec40018bde17d402481a90086014467c80031c8a00046f140039baa1c340158d23006e0aac12888c71276))) (q (q (ReplayFast.packedGroup 6 0x37341de8c62839717cc2f7862b0c3e1c5c1f78250828f00046c385f30bde18ac30f81470396378c38b825190321fa20e5c1c71baa00ac4c38d690bf61f2c0a38dd90bde18ac30f8dcf102e09420a3c02b006600bc6e4803d1a46261c6b481c71baa00e46ec86ff0002361c2f7862b0c3e0fbc1f08de31b9e205c6e685fb0566203442b8be1131a095406d8c20807b37640e38dd50dfe00046c3802b008a00cc199916d1bc6051c1f683e10396373c6b48dcd025217ec01e88ea84a30f4c4068c68839700046c3802b008a00cc199916d1bc637640e38dd50dfe17bc1da83ed07c2373c6b48dcd101a17ec01e87bf154a1f440ad85131bad071e6ec80011b0e00ac0228033005e372411f85ef0c5618b430f87bd0e3214846eb81cb06663cec927826922da35141f082bd0146378c40b8135038d072e2f780011b0e1ef401585211bae1c648e58dd9008a00cc0178dc90d1218ac316867b0c3e348c2bc813b066a46c4134916d07c20af40518de3102e071e6e78dcd082e36b44068401150900ae0158dce810715345e4402b99f200cc0008d870c5a187c0e58d6903c207246ec82510106348c0258333038e00ac8b68ae107a6378a041c2511bb200046c38033005e372413591b1066a020a135c02f1b9233e409b82511bb200046c38033039635a40e4861f0c5a078415886291baa14ac5e485170a9a2b846ee83d31c8a378a128cdd919f200046c38033039635a40e4861f0c5a07840178dc9056217bc314862b07de378c40b880d16122b342fd82551baa2b648e587bd038e14b46918563061a37720e5c5ef0bea013c1f681a8809317cc2fa845b076100ce0008d8700660124128825503960d3c6ec41cb809200046c381cb00963c4a128c2510002361c6e780491ba200bc6e4853f1bba0c2c1354251851e37440178dc90002361c01981cb1b9e12f41f98de307ce37343df804900960ed42f785f51bb21bf440687cf1036243c76041cb84a200cc6e8802f1b9200046c383271bba0c2c6e784bd181e09540178dc903962f321a7ccf9005e37240008d87056a00ac0e38bd2864f01240008d870a7e09440198dd1005e3724315862d1b9e12f419383e91b9a0d3c15e8dad082e100463e434f9ad209446e8802f1b92373c25e862d0c3e33e40f081c915f50c9e6e8802f1b92373c25e80490bde13e46ea80011b0e14fc1288d690c5a187c6f183270bf61c2457a83af03c109466b480011b0e012401985ef0c5a187c6e7825107d2378c193834f1baa17ec38483930a7e0ebc0f08b0a875f0a3c0248033076a00bc6e480011b0e08fc79d82bd1a8a37646d6880d00a226843ea43939ad200046c3803304a20fa46f18327069e37542fd8dd1005e37242f78ddd06162c2c41a822504aa2a941be8be2869f00046c38049005e37242f791cb09f215946ee87b31bad0c9e6f18dcf009200bc6e480011b0e08fc2f7862b0c3e072467c8f3b02ae35141938dd50f7a14846ec88171bae203409a8aaa864f01240e48cf902ae07146f180011b0e012c0198dd1005e37242f785fb064e3774185883504aa029c5f18067053236b2193c02f1b9200046c3823f0092072467c8f3b1a8a055c2f785fb154a04d46eb81c500660ed419b856b23c23764287880d10c5094601985f30bde18ac30f881924c901260008d87009201142f785f51e1a00bc6e48dcf1bb20acc1288d231ba218ac30f8d6903ea20644078b2084d700bc6e481cb17590946024802f1b9237446918309006600046c3862b0c3e095415e8dcf1bb209446b481f504d60fa46f18817101a2cb2135cdad1b9e18ac3168dcd082e100459442519bb236b46e780011b0e18ac316861f07e60f9c6f188171b9a105c4068401180d01260178dc91ba2348c18480330002361c02481ed84aa20d2024cd2319f200bc6e481370092374418480330002361c2f785f50c56187c0f6825f1b9e0ac412883f31bc6376440b880d14d208940d2425199f200bc6e48dcf056237446918309006600046c3862d0c3e35a40f081f503922aca0f6c02f1b922eb41588dce809300bc6e48dd11a460c2401980011b0e012412f8c0f097a373a024c5ef0bea01240d281ec849b053c78a41ed809200bc6e48dd11a460c2401980011b0e08fc34686890be217d46b481f51b9e12f46078abd04aa072458e8cf9053236b40338029014e07760a780ce8093374469180491ad207d40178dc9061200cc0008d871b9e12f46078255163a072e1598dd88093348c0ee80011b0e00cc0178dc91ba20c246e784bd181e095467c82b1179900ce0008d870bde17d42298dd10bea17cc345868d006611b41d7849b028e348c0178dc91b9e12f46b483cb03ea2cf2019c5f30bea0ec401981471b9e348c6e68dd1005e00046c3862b0c5a0edc20b804919f2011415e9306806700cc0a38d22838f17bc314861f0a5614b42b291ca828f00bc6e480011b0e4a4c6ee87ad1bb100ce2f985f5076237346e8802f0002361c068803319f2011498382bd1b5a373c20083b71ba2071c6b481f5167500ce2f985f5076237346e88033009301d46e880011b0e18b430f8dcf009235a40f081f503922ada024c5ef0bea114a019c3b71b9d00be0008d870be617d40a38cf9005e0ca41938d231ba200cc15d838504aa36b46e78049076215446e683b708023e7453e4049828e) (ReplayFast.packedGroup 6 0xed40ca80091ac605bc0678d83068e10041d8848707461b443678da508720e4a067c009032a0e5406782159b4e1e846cf40cf85e60b3c1b080d1019e019c0c981ed8eba1d2412640cf9b3e0acc6b183610c5a187c67a81e1059a072498d8ac9069234f2004c195072a0bcc167836101a217cc2f8862d0c3e08fc0048263019e07b41fc8e3b0e2e1cb437b83350e920784771834115a507b60ca800904c6033c1da83ef03da08543968251066b0af407f4251819e0bcc12884c9098620d412a8bae84a30acc1588d0e842b04b417980b70bde35fc73180350f7e085416c88dd11c226942a780e10a82472c72387090bf61f4a10ac74104a239720f6c3ef032a002413180cf007a1134227844505e602dc2f385ef074a07b46758d7f1cc605bc1db83ff042a121c46f816d05b239743a38213066a2dd45fc92510bf249ba1d2c3ef088a0e5417980b7047634e46ad8d5f006a05bc39683a507fe085424388df079605b416c827f0e7a0932067c23f007a11141ca82f3016e0b3c11d80d10d1a1a242f885f506920edc1ff83c707de0f240678d391ab6357c01a816f0e5a085424383cb04b638f21e5cd390c5a187c14480ff00ae07846778861056207244e843c98d1607b42648213096907b617981ed26350f1e11f85f30be20fe471d87170e5a1bdc3a483c59c661eb471b43b7874a38ec1008d50874b09ac6ad81ed0e7d098e01e8445072a18ac316841704c60d1c1a48db707433504135c4c91d45098e0ca83950c5618b420b8009076a09ac14c840107420e941d88487276600140b782771afa23341318c228763234446f83af87261b346d243a58742100417982cf06c203441da83a507de0d045f843a588023604730816f18462374479859907461b3c1c943a1880208fc1ca82f3076a17cc2f8871307420e943a486f70e3a0e4c466857704c6369436883a302de35cc1f78d80874b38ec1f78e6287431f2c1fc83350f9618ac30f8817180e20347e8426b85e636dc13587ad1b7900260ca82f3016e0d2c01588dd0b3200241d08db704a21e6c6e043a185321004391827887270a642008278869f09843ba823f059e18a43158733069e0cd45cf400980120d3c19a87a10f36394a004c009016e0bcc01588e111ba1d0c5d68b79056602dc11d83b51af638cc721803502de0fbc1c98e5a8013095415e8bab00120fbc1a7c7a11c65002617980b700560d3c46e8743047618ac30f8817183200243d08e5a801323cc3df8215001205bc6bd86fd0e3d0d3e2f78a6e832b0bcc05b823b076a06546c8834f0e8600ac46e88e11ade385401a816f07de38a40f683931c2e2de419a879b1c410e4e3df88f309a21c2443289850e3a21f21a7c34f05e602dc11d83b51ade3854712803502de0fbc3968e2903da0a24143805707fe4ecc47b848710ca237c36982d8869f09042f985f106960d247128d4d0e5a4c6c12e86f71c3a1d24199c7ad1c410c9e34592de832b06546c841c7853a367a0cac03d088a0e5417980b70c5618b470a84171b6a0d1c0ca816d04a238820cac3471c2a02dc4708883099212bc10182131a9a04b402f810a807b0bcc05b803d032a071c6c88d6f1c2a36d41f783471c520f1c47882d4838f00f417980b7076a00dc0e3816f1add065601e82f3016e0ed40ca8d6f1b2200d40b781c797061e0416d4195807a35bc123803d072a0bcc05b803502de065424388df00560c9c712419582de00d417980b704760ed41e383a509121b5436882db11ba21740ca825504b638548b68e28832b0ffc02b8284807b0e5417980b704760ed401e8195117e051c0e3803502de0c9c1e383a509121b5436883ff08020b6c46e885d00ae470c0244327847623dc24388df27720b6c16a873d0da60d1c4328057049a36dc6c1826b9b82094619a8834849b17cc2f882410e5a0a2437b825d07f61c3c6d141c7876a0bcc05b803d032a22fc0a385f30be235cc6b1823f07de071c24388df27720b6c16a8d7d0e7a0d1c3898d6703971cb437b41c79b021efc1da82f3016e065445f81471ac6239c315861f13360e846b383ff04021cfc69c828f04aa0d244d3881708462fea0cac8d911de0b6c16a92890da20d1c1d083a507fe05bc69c82011acd00f601e82f3016e0ed46bf8e3b02de06546d38147117e236447782db0da20e920cac2f3016e0fbc73183c7090e237c9dc82d51cba0cd42648371181d051e01b82a5049501266db8dc707de360a01ec2f3016e00ac3d088dd11e6230c1da803d1af638cc72d803502de0fbc1d28d9f0d960a94853403d878e1e846bd403981a219ec26d86890af617bc2fd8ad5182a07242a68e20800f034433d84db0d1215ec2f78d13000e33ca019c2f3106900be2fd8039000202dc2f781f5005e24f453d850f00664e8c43d8879112a23640ca802b038a46a47264033963e0dac59a402f816e21fc44c88e317fe06540158d5b038a0932015c34b266500060008d87006600ac0e58de3028e071c6ea803d1a4600e46ec86ff1b9e00bc02483ed07c235a46e685fb10ae3ec2017c0011b0e00cc0e58de31bb2373c406802f1b920acc30f862b102e00f469181c71baa1a2433d87131bba15ec186854d17ae096460b40498002361c019802b0396378c6ec8dcf101a187c3158817007a348c0e38dd5008a1a2433d826d066a37742bd80490a9a)) (q (ReplayFast.packedGroup 6 0x81c08883710f1610f42568189172100ee6d187ad1b3d00ce0028001001200be22e92e080130014000836107ea4b841d3857d00120c141848d9480130b144e28bac800b023c01d8009000a0f84023802f00660d1c12987b71b7900ce1f080330f6e367a019c3e105e602dc1b083b50be617d40a382a5117e231c38188d90a9e0b5416c84450d9a1d143a383b307fe09e478f803304a60b145e6403388de179c1bf80df03ee07cc22a89190cf2094c6724005800a00be3db8d7a800b00f4068808f005e00ec1228005059e0d842f985f10bde0fa4019825504c20d043a486f70e5a033c0fa80e31cb636f414c8b1f0bf6390c2b191ca81c7187c315881705662c844068dc4819f187c31588170bde38fc0678e331c56203415992fe819f17bc8e585630789023e3db8e1c807b0bcc16780e2805f00ec17982cf06c2034401e83e1005e064a023c037006a358a017c03b007a0f941f08245000a0bcc05b82cf01a20ed434485f30be217bc315867b0c3e1d2440b80cf006a085c7248d9b1c3239440b882a92642203446388c90a9e24ec492808f026e34240ee8e410e2200bc02386f7244a1c74287873a83bb26342fd80d916bd023e724803501a21a3434485f10bde17d40708541005e39042fd8c29154a2f8468481dd011d00be2f786290c3e00ba10bc2f3016e17bc314861f02761ee46cf8e1d028e231c2a780e10a8215240178e4283230acc6c841718e021bf46d5403d807a033e6bb87b91af500f617982cf06c2034401e80ce829b15246f9403d80760bcc167862b0c3e00f47178e4903ea038c1f48e19102e3944159880d165a095459040e386c203440a6403d8076001401e81f501c500f601e80e38f7238ca01ec0b7006a04ec17980df0a9e23b40688835048a1d2416783610be617c419d82610dee1cb43dc8e1d1b7a12f414c8347070100ee00487b71c1100be8e484f1008e14b2015c5410a9a3834387930c800b002417980b7076a17bc316803d047600bc23783e107de383c6b68db31bfe384c1a58743005600d4391829911ba29844b88599112a33f46a59331000a13240a78213045a07140c885fb1c0e1ef4866834f175900be0048171047600f417980b7059e0ed42f783e90066095412f824d042e35bc7128db51c5200d40fa802b11ba23842cc854f00764e8c0718cff0276150401791cb1c2d085e01e823b049a00cc12a82171afe370c0fa834705322c5a10bc03d0f4236f4179824d097a0d2c05b802b0f4223742cc83b50be617d4391829904f20ffc1d98445042e35ea126c24d1c6508ee01e800905e60b3c1b080d1076a098c11d814c84c70bcc05b8e0f1b66363c015829113d108ee17980b7076a17cc2fa823b1b4e36446c1834b00560a6439188dd0b3209e41ff845b076508ee179803704c622fc0a3823b0495098e17980b70be617d438188d9005638946e182a5068e369416a86cd088a4fd413c403d801200f40b882f3016e0ed4131826b07260f947318e2906f236aa1c9c2f3016e38ec70a8d9506f300ac73c814684d70fa41f08e3e84c7002401e81710f6e098c1f08e3284c700243e5817107fa094e2f985f508b63baa126c7a11c7505c61298e0e807b002401e84bd1ade37fc25e8e2503ea00d425e846f05e602dc167836101a20ed42f7834b005623842a793a301c604ec09b854102e20fa48e58cff1c52385c15e8045005d05c619d8b24807b00240ca803d088a09340b882538f423822126c5f30bea093201ec1f5006a11bc17980b7059e0ed4346868b090600f410b891f1236248c23683a706960d2446188d90a9e356c16d93a30d0e1b2409b82531a2a0af46d3424d9dd6383a0b8c5f30bea3baa004c2cf0d1a1a2c1ca800908de111c236803d02e206563d28d7e82e30024223868d01a211bc34582cf072a11b401e8d6f1c020fe417980b706c205c438e872d1af6359c159834708024cea0b8c251019f0d0441a403d88de0bcc05b82cf06c203441da81f516560cec12a8b1b007a0dac1b493a310e6120a01ec2f3016e0b5410b88e106f205c2004c03d0012091c1ca82f3016e0b3c1b080d1076a35bc1fd8147117e1c0c46c802b1afe033c6b3824104c5033e1a383ae807b002401b82f3016e0ed4067803d00562374461824b02db0aa470e403d819e002401e816d088a0e54315862d032a38546a6841704d506560ca823b852236d20cac2f3076a1b1c6da416d819e05bc00483b50d12389411d816d1c2a06546a6423b8e5a0a3c15380ff19fd05b61a480fd0e5a00dc17980b704764c6445f88d911de0b6439e86d30da221541d1878d00ae0ffc90940cf82de002401b8247007a11141ca82f3016e08ec1da85f30bde18ac30f814707ea0fec45f88c70e062364477854f0056033c126816d05b21b4c36888550746015c1ff91c31cba1c3c40c87e2849b0d2401e8445001200dc123839507ea0fec1da82f3028e22fc38188d9118e153c05b80cf048200ac167836101a209346ad82638e5a064c128c5f30be2492a126c009048e0e541fa84c9007a11143458213096a065610984c90c5a19ec30f8195029e054c0f086c504610656109867b0c3e34ac11940cf872a18ac3168417019e0d1c1a483a0819f0e54315862d082e02dc179802b02da0b6436683931b86370438780cf025a0e82067c2f3016e03842a0930c8013) (q (ReplayFast.packedGroup 6 0x245456e913b1206015e6d7860f16f9011e20c8047193608741108af3151606c40c3836f25b624a449588a9227607e462880d9192642ec64a4047872e011c8354051985e015c0288aee80af20a463981e5085a061c4298c8704422a1c1b784c5125224ac454913b230636c40e68c85190238c42ea91ba80a30874024c853190d00ee1ac83551ea62fb480c4039905200ac25d8493104a2d2401c83ad168e0e5c41d906b00762c5459c8047872e084c7a9835106ae4b6c2288911124d00ee4148b49072e00ac40e81e708aa503448c4039905200ac25d84930cfe2ce44278b65095a00ec32e86c5236a2b04116842d02a6174c01c8b5c8077214c5b14039895a2c540848f54806b3a6c151904880670abc7cf402b88e24c02004c5cb0a6a47bc8d64007872e4182002c02b00660d84068803913b600e4004800509820932002c009032a0ed4003802b008e00cc01a824b118a24840048005088a01741264005876a00140008009000e00cc0158047006a092c3a788c70a9e438c17580b3007604b49d1824c807700243d28d5a807300cc002800100721ec40048de8806b00ac0048214806700ac0048305042900be1868e36805700bc0048de9000a1c2c0004007800a00040158033006a001a01cc3231069001e02880068057001c14c830d1c420bb4003829b05220a641478d9125e633fa003c007051e001400085f31ace00ac123803905da0c241868b791b6e01246e08db905d21d3c3898db3126636d201cc00700723704004879b1b8500e60158005000200d619088348057015c003c007005606446cf402b854a05b2003c035066a00ec0028001006a018414780830056340c6898d19063a0c345bc80071a0900ae01d8083000a000401a806100560a3c316861f0562385418e8b791c5207847108e17061a00e2041c3ef1a060ac470a403b800a000401a802b051e002401d81f504864e940418d1510b62ce41a88cee810717c42fa80451f85018612185f30be21d3c38986f6806b00d401dc2b1056a387201ac0351a1e0acc67f40358db20a3c0028001008a09a41908033805e394c1598e20805f002472b402b9af60acc6b74009801200ac6b7400980560014000800913fe299c2468e15001207d4260802f000a0004121836113fe0344533848d068a00ac02382ed088a00d40198051076a120c01d891e80a30a440e34033876a00cc6c1824b118a24842608482806b1cb412883fc80670a3c98d8056801300cc23781f5006a0144017800500020d840688061068a0022030c24307fa094439680579b060aa46de4051861200bc023802b076a35345ff887b0077230c98c8d90806b00ac3ba802f008e0c2401a8291076a092c463854f117e1c0c440803b1a9900d61848d3d17fe21ec2cc8d9f053a0142019c02b000a000401a8032807702d4096834d00be09ec5ff80e104ee042c0878727216214c42d491f10b0500d670a83230f623882019c033005f0014000802b1c3a35bc0178e15061207d401a8321066500d60178755048617cc2f889ff25c22c946a68463069a0fe46da8717039500be18e802e8057001400087550c5618b4015824700760bb4184830d13fe4b84173845d08c6005c0598d731c6e35447198e0303da00d4159823d02de36dc20b834d00be014420089fd246100ee0158005000200ec18e8834807700ac00280010eaa090c2f985f100761cb437b825d04c21c5c39f914725c100ee015800500021d5412185f30be2015c37b825d04c200ec5d640578056001400083b5019e111402b8db71ace36f404781f5006a248c2a78bff1a8227fc19080b680af033c38e802b106a00ec002800104860ed42f885f50642095412f82dd0052015c030806301be044430f862d03c2034434485ef0cf607d47198e371a063b8c09b8083148e38ac0a985792395037e30f862d03c218ac5588463082e2c642008d6d039233f2030c44502220f1403081f5123e166413e83ff08c6037a067c03b00560014000862b0c5a299c970832104aa033c08883c503ea2c5c1a68d5501c60fa420b80de822335ec3d68d7c81bf2c6458b8401069a352a067cdbd016f1eb46e0403b85320acc6de402b805600ec1fa800508c60002047cdb71ace018625e805d83ea120a01dc361000a0004121802b07fa00cc068834504a21cb44e282c50e3a0bb402383b50bea299c6ed83ff0076051c45f88c70e06153c02e827b17fe36dc0fa8d6680bb35446aa84bd121100ee6ca8d631a7a360c0fa834d162d00ae015828f05320ac41528d83108a33d2015c033091e00ec1b082c50056094c1fd403d802e1e4201dc4c3179900ae002800100661234247832305da011c1b083b507ca00ac16289c5007618ac31684170002299c0a388bf118e1c0c2a7805d016a04b4070803d00c236cc0288e0880c315042f784011b8215346dc87910e2a003c467405d8c5618b420b8d4b1a82100401ec4c3177d00ae002800107ca00cc2468a67091e0c8c1768047076a1cb43c8801701660a24146828f007600ac6ac87ad1aa900ae0a388c70a9e00043aa82430be217cc37b8715025a03840a6805d007a00ac703405d9afa15346ba403d828e231c2a78bff025a0384462890d117e23bc440823707fe00043aa846f0eea17bc0f9816f09120e8c36a87c110ca115c030805d122e24644ab9105227e) (ReplayFast.packedGroup 6 0x195c31d424d9892213c61c424b8cc2149a11ecc470417214c61c41d9a46e003496241c7916605320cac1e522024d52019c0331d1106460c7818715e9062e00791e6821f4f6c65a41078cae1f6c40840df883a001a05bc18b169d02ce4268b62807710cc0c587cd1f1900e601d881d020e20a45a480b3158220ec412803916a6128c1d68b471672129458a81e7072e10748c788b5116e454c4818459080a0d5483240b3807620a45a4803916a6041c2528b1509462d1c9588d4316c900ee05984a5020e00e44148c9108ee124c06f80b3037220ec4128827103a1a2c35c84ad075a31f41cb906b107242d461c803b122a3fcc481810f080a199420f8cba8167037c0838039104a20a433f80b3016e06540ec819122aa071a0ecc829192220748da804718f9071e0598039020e037c05b8195196e19fc1138a930cbe20a4648847703c6209440e868b0d7232ec0c88dbb03b231f4401841718724d5445a88a91b6232ac85d8d8d0a190646648847703210656414881d094608a46a181c6816f2e541148ba28167037c05b8839038a213405940b781be20ec0838195104a20a4347881d0cfe128c1058d43016d08de2e09426816f02dc23b8184816f078c2f6918302fa02dc66d8c991b763212105c1e30d3a229c454812512f234dc92190af01fa184461786bf0212168c994419583c61a7435680df1076041c01c882510521a3c40e867f192211dc0238c7d236a32ec324915b196602dc0be85ed17d249e445385a30c2a04944a38d370b0203f42cf8cae81bf041c01c8829041608dc06f869d032a32445ca81ad88ee483a0cac0df046e082c083864b0d3a061c41484a3032a500c4d7841d256906565c680e3a18a2e2a06fc237020e082c0c38829047a037c0ca8c9a81bf08dc083820b030e20a4251822b01be11dc5c68c73151610740d781ac81bf20ec11b81070416061c07184cb0992037c7c987a51ef9038e25181871052092c3288433104e20a426584c9280641dc81e80e31701092e0c38c9d174a0354644423d846e041c1058039196e20a46488b95035e11dc33f822d047632ec32e914d0d8a32a49078c390bb2174c35189c7198d08ee0c386510866500a11bc20b020e00e441484a50926324423b84ad1052324441283ad18fa4dec0034217894a08562568c7c8417041c01c8afb04161294563420b90522bcc40e84a3008e2bba0fbd38b141907ce26a8d6503b233c20f6c84d1911071e64d8ba319be071c64341dd909a336a0e5c84d1749071e23b8dba832302dc659818f032106b681f9403192a193c85d8c9283231f9c0c84195974603542518c86832710cc9644191892637bc7ca4185909a32720bfc5c724bd041e5a18039020e31720b8c1b50c8e1704044416f909a31ba083c4a5170e30ac251883b105231640f2810715024d5435b812518ca25dc0b78c61012242ec93f8c6e82df30945728229029a31b20b6c73900fe082a0a6c69d12fd041e6158c59044a31540da8ae5045631b434e864b133a4db42e085bd18ce31842e48c64807300e4083814790a631b2083c039028e2a041108039028e2a044148c591686207433f8b870d6607942398a09140a089c8a68ae518c22fdc0588c6b116a22e48dd88a922a6252c4ab85a30bb2174c22b8c6518ce1a8c298922709fa1de489681ff1122161426f874302fe061405a85eb020e25aa0a3c03909760f0401c8b43105231642398c2b10a631b41b7812903ca12ec0a3822d236a12ba0a3c4ad043a3154572842103621314494892b115244ec6d88c510223319485d8c60821f43cc449410b8cba206206fc7f7282a069a019c0331ffd033e32988da816f196446d4051a29a08b2023d11f216100e6023803900a22e0441481e3097620e4257884f189246d456e8819085a061c31e91ce80a320ec02840b3974a4c5c5634051905212ec249802b0072011c05984c3085e01444128827107202dc5f6813f209a40341aa8fed075640e41de83bb0772413c7be8fb51ae2384412c89e2816f20a42578493104a209c05b904d1e960d5c1ac900d1fda090c9cb82e5081e0a0401190390dee0ee412c8fb4816f20a42578493019e3d7c05b9027011e0aec2078bce819f20a42578493104a209c067810b1e820d547a3939705ca0c5c22580de82170aec20780df9e7e0ee47a940cf905212bc1ab8359016e3f9c15d840f1f4e0ee480c40b7905212bc41382e5070a08b48da8ba502022aaa059c827105202cc071883b20ed02ce414868f207a02dc0f1923d01be02ca05bc829103a2e340f280b680a3011c01c8829005612ec249881d00a22e345c08b7103ca10ac1b480b7907641dc81e84c5027e249c0678f5480a312ec414881d0d161ae40f180b700a22ed42158839095e042c26289271252049448888a90162257c85a918315ba06b41ca8c45082e196487993bd19d1042e0f1805106f62ed2028c37100a1038e1a5835120362fb47aa4051816e22ec06f842b085a01445e191b5159d037e40e923d098a20ec4939077019f24441ab8456816f20a43478c33178a0da4215923d207a02ce07e8109020220ec64b92351515023e1a983572005020e7f683592099011e256804680c30cec952883480bb1c4c38783da80a310ac21b8bea808f00e4414802b0976124c412881d075a20ec0288853008e30cc6239149043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191423e868c8cf3100c0cc86c9044e19e2309c7f30d62184a364c849191519e6110867888ab333c5888455198919e64248b11224a2e9a2f3c645142d11560d884212211100e0cc862e841303648bc90b2833319e40cc86c9095a12a40de85e70d42089c20186bf193a2e9422a81e50cbe433c6c685a3187e082445a88b91152222c8968ced0285100e33c86c9044e179c55541998cf21b2432f85e708061b34644882909561b445d28aab03c642c40da88b7033211566a48ccc83331acc2f490bb1b1a330c66a864109fa066429544038bce322436986790d92197c2f386d50dca2aac64e8ba506fe079485881b5116a22e409288a922a6255c4938db1098a333485d90cf1b1a330c2d18cd50c8213f49678f65080619cc22a46e5843a19e236ac6d10d911b4e36485e7191219e4255865f0bce1b445558ba503c642c445a88b91152255c6d88ccd219e1b3c62446d1844e19e2367c5cb0baa335427a8cc28d9b11cc64e46cb8ece4cba364c5e70d8f214c66f46bf86e20dfc53b46ad821213f42d692408cf3179c33c8b0e8d1b300489491828cf3179c356868d095219e2356c4ad0cf3179c33c8b0e89eb16b427a468b8f962dba33cc6790bce1a2a33cc5e7095619e2355c6a70d3f172c8d6468d974a4fbc64e468b974a449464446799912108433c46898842322233ccc8928463272324c6a1229644342fe463385ce003c134462d9e9644d4806408381063d2a1f8c33d07e118a62d185b5219e331a30ec6b71906320429590bb18fd185689b921e83eb05f40fa86331d7918467ff87a92001179e6a185e68bf30dc462345f588e6326a2f3d3bb0bcd17c65638add14961adc58245ed83ca49322f3c5e710a617b4a0f8ba28bdb214c25684ab19365094643411982324cf22f5c8531745179e4298b0c8bc3176486745c988fa2e1a2dbc47d18d916a623e8ae48b3301f42dd92ea8b2b04149f6458588e6326223fc47f10690de61b983788b030d8c2c045838b524aea2c0ccb3109e336a2bccdfb23e227b225fc65100fa458a226c44d010222944a24363897e2d82102ce2302020812124c41b06c60922261c761106912fe261821b097e15e45528595199115e611284c389862d822bbc00d27cd15b62df8471820211c483744c38986088c2618ba1097e33241158aa50d6e3112286c7f7099b47645b644c38986133466c44f99c161782261cb6119322c2c66c84f9094a130a27cccd909f212fc664850d024a25dc293c5bd224d12fe25f8527045233622aad0bb197d154640987f50fd514ae08184fd0b5e4902293c52704562a9411190bb16c22c2c5d08cbf09063112293c4bf19b114762e284fd27da25544ad8941111a14743db81428a33061c7664427884e4602289d39d243d12fe0ee8b6084f3029413c41dd897e07746a184c28a1b32149068ba089f3128c26144bf897e4e0c0ee84c316161a7427c84a5174113e64ce85c1012232fa27bc4a5045d13d608487ec858749746fe409b84b6026c16144f388fa31aa278c5b12531138e2d08026899b127c261c84719b9039e0739192898315941a244bfa706211c66e849f193112f62d78ada891f2ddc433448998f649ac0c9448783c610b40c3864f239d120e2e2810126ae11c685091d286d30da45f5431388e20c4c7ea83151dd90c4e18883131e4911c67988fe1061e422a22dc2971d0d0cee1a2833b268a3f3a22bc0cd08d5114e2478cfa882b113c3f084f50599104e20984150a19113e4cc84ce889b193c0408c1e8897112c66b877f1895112e3be8762887b033434a443980fa10b48bb81448037004c00d86650cc202a221bca01085f15948dd442b83223172211d2a506762eb20c8cb4308e6316205bc191016e2af21fdc9d708460bdc1fd442388463f4a1a8d02706a23d1a211c9d705e23eda1fdd02105de411a1f9c4d709b2166c01343f1906a0fae6cb83eb07e20bc41858fac87e33eec17f8fa287d7365c95483111be10f2e1e5883487cb059416543e383c606bca1093e487c32dbc88590e487a716dc04443d1a5460f4479582f320510f4618482f11e110f3e1e78ded1a520bf46e543cf879e374c1848d24879f0bcc1788d2e87973a941e583cf05e63aa21e7c3cb204a0c2478243cb86160c3417a8efc869b0d347f340d5830e03521e4c019001a06a21e3c5b909ba1552135ce7b04d50f1617282e30db63022135c26b078a0c4c9e843c59dca0bec77c43c3814a0b321dec7cb22850ee61de83b91ef60f0c81b43b9879e0ee47bc43bd9f663e1c7b443bb803e004407843b7801e4b721d8c4dd0b6e35e21d7c361027a04c476843ab8db2478a1d2d1bb0d4a194c2f786b51d1602a42ea92f10a4228041d1c18b27364aba1d0c5c707010e4ea1890e6870306bc325808886f71e3c7168df486f31dfc2c343698e6a2f4a1a7c6e5167d0b7616e8bbc866b171ca134333a7562f9a191c68f1076168218ec6a90cae44ba174ca2121610b765918bc516e22f9c5e190c5008e2b3c4118d4317dd027e04f838905950b661d687c50f8e462216ac6a322050a960c4889f229509f61c4825b059909ee05190f684f33af40dc8232840b2214445812512fa503c10242778cba3632135ce7b1f76405417c8f1084c70364457894f23da36c20bcc1a702f20fda130c31313a9096638082af214d094e354915c84a3) (ReplayFast.packedGroup 6 0x4b4c19f41f38d122c3a0ccc3851069041e26b84d909c501b683b901b06ae3d5202bc6c700a3041c8da805700da07fc08381f31092066425d91bb045a17642e9805118962c44667857919ad01463ef92010d4a1ad401c81f7237601442548a0f096a08b42ec92e7218650b44db41f78022004c00787df0d4a1ad401c84a9141e12d40f889b683e701b490181068383070413f8416833346d425d93cb158e2e1c5c0842d030e0dc44248ba7095246ec5c6822d0bb2100c3518b98820f01b40ff80570332082410886c903c61a9430387f7007207cc6c2883f020e089c0fb87d7248a2a1c30e8c2e8423350c0f186a50c0e089c108847d117621241bf8aac842321246384209841221245d34209971636143eb87f70d4a181c01c883f0eea1724113810703e627ac52f8b87248a0dfc5c08b9d25b6161c08289271732254485d93ed172d066603681ff00ae084410486a503321b2425d90b1116e44ec424805118e22c440c3828083331a942f7865d0d6a12ec3fb81072376014411685d302be17840b48b6d095e115c0cc8c5515de121c63f41998976066416a817d1402266419f849900c10b5685888b722764f342d482d5160906660f18c61187611f40cc428196224f346624211841207fc0368057097621245d384af237612ec11685d30cba178435280510fee4e543ba8b8b0b922e041b88b99172e2e745c3922710d64b6a104c27903ff01b40ff810b8ff6042a0ffc0c703fe350c14041ff80da197402b80c70976082414081ff06de13cc1088b0b030e31aa0ffc1e30cba1ad43fb941903fe16145198b0b10524e546228d850fb21f749228cd10d5a15e420c41ff83fe10e625d84ae83ff12ec32e836f0fee361464287dd03fd0dbe34b86a30d8a466c66441ff83c642c445a81251152249c0ff80d116161084262836106fe2a942f08cc916da4c8c41a848d068a472c6b04211a20626bc575420980ae031c5d0406d90a6082403680570b6e17ac0f18c6d0bf222ec8da80488413015c25d823083330dc445d406d8d1a43f4317405780da0874063819900da08241b7821100ae4c943688849097608442398b112796124c6388187085a1314494892b042622a489d8f5503f204ac0e6405780ae1b42202c5ef1821015e4248473193e2c4464581e506fe10840d884c5124e24a449588ff115244ec02b8db118a231c466789b51989084635285ef0d761fdc87e8039107e083c10887530b261a521b7c0c7033201b41048aa5161631141b78405193207942c2842103621314494892b115244ec6d88c51083315546644405990a12b4140c84919b90826424821d09562c441408405240246ec2d184ab06fe106466786a301b209e4638847d030e08240fc843901fa229c45588ad198a129c85f8951227625346458cd7237e14c4a0344198956290c35285ef03d6197435d8a2f21761b94662807d21f631c40c3842d039a226c4a88628880b12ac55642818956337213cc7df102501b636a868d0c5e214c03684ad190d01b62fa87f70cae17bc0cc86bb09761c340dc863b21f6124c1408c9b188e31b41cb841925b6249c49488ff122222a4202914908a209c48ba835506a62f9c0be827920ee01b47aa470d8e1a17d40cc8d1119362c340f28421036213144938929125623fc454913b1b62015c6288ccb18da26d4660470d83322a9a346c0c70d191bf62f78a2f0d5220ac9e046e58ff244e441591d68dab12ac317419984420662297c5ef268a14ba0ccc62f0332031c2558a3f0d1a43f425688530092326c36a821916191b562108c4718da0dc40c384028da7214c665468d89764e0c66c468b8b3a009a0ccc0c7044218bc110819921fa350c42984bb095612b402484930d162c3464d868d22661f14369818718d91b4e5088c6c8d1b05f49a687cb18da260c47c88fd11fe228c02b468b90a617d20ccc221033119e63b28d348a0b175c28241dd89221daa0ccc1dd19b1031e42480c70332338a2ddc5bb2365157634583f688e711cc64f44b18e264e9a23fc5bb00fe4baa201c473126230f21dec55d01ed0d6e16f83408503086468841bd84e205166f390e71fd503a600b828c818f031c201847f033203a425d91b5096103a60cc80e9109211cc0f2865d16222ab433c89ad077a322a074c1991092327a063c145080611fc0cc8849018d00263538008818f1b440638c7108fa08745d381e32306229c0928dfd1895031e5228a430da20dfc350817b043a2e9c0f186d30ff606f41d3841704de312c08086b71bfa333c45a88b90d4e22a48b389e1270a0d6c41a877508960b3c9df868d0b9614d409f80c700d60a04074882a8da72e9c32e8c8b216222e44ab8c4b0d6e18a466746d190922ab2346c5cb0a6a4a0414485090e5a471a345d17b07e9179e2e591c6886b43cc9de4145833210d4201847f033221240a2445582f20ff20a2c65d1622322c55685e7036210841bf889b114219244a8888b09b6312c3148ccf08aa03642df90b3028a041403a92a119ad18a662585411b1a42ec66b844b0c52498466246798bce227445481b1031219740fc80d9199e363485d8cd72792331223fc47f044e100a23fc849080611fc0cc8c9f16224fbc1108ba688ff100c11381990cf210d6253884916222e9c3468c71074e2fdc92b90e508fe10d445a8bef21961a2c29e468d83c6)) (q (ReplayFast.packedGroup 6 0x217e42f861090d74dc4586486590c64dbc66f486390822134670486190ae422c3cb908c90bf4f7c3d4902506a63d7242bc79d0f5242421c9c4a307252146251873e9097212c3d78fd720020a4c83a484b9ed641c217dcf771eda0bec7c84845a03641d417d8fc8903b2aac4268aa6903731244268c46902f1cac2ce48118e4e337c4278cb6901b28744298a389003200484287a9210520063d787b521151f4629a92808b4f3a443e88eb2852f169c14b907305263f523f4cfd905f6409a3e7cead1cd604bc73b4701a116408c1808f2484c3422c7ea82611e491bee37d87011fad1f1e3f4908a852f0a5c2d347638ec642123a2c7451faa3a0c15b8fc88e8b1d1415582ad1d5d1d1683982af1d411b36846902306ae3d6a14bc2a1052e3f222a5cf291dea0d5477e42a38f8e0a8c3a290008a8f04fc04742df8a8e42142a58f2685471f1c36682a32116153479242858eda0a1414382df272a1b6440040338f9e00ca1acd08d06b23d6a3f6c83f272a4e72289d3870a251fa67ea82fb20451f3e3e7829705463a0a3f0cc4117011f56909828d0d1e1cbc41f47d39d223acc1ab8e768fa30d5474447cf9faa3abc14a8ffe84a317bc12847c7a0fe3aac1518ffa8b4f3ffc7cf82ad1fe9152e2a4908086870d0c2d34547a0fa152c2a38f20811f023c8018fe706ae3d02047c7c7011e0d547af47c7a04e0d647a34763a0420bec7e947258e4a1d8c82547c196ca1efe4208b668f37212457d478196461e0459c479396c61e0e4298b528f0309c45a347798f0a2f2a369c6d3195515f62be92470e391d8e3d4904888a311447854761a07a3fb420090388ebb04cc7a54747893a08ba0edc1df03b618ea056c017001e02b23a2c54d1de917e63eb90f888af033422b85f8896f0dcc59c42a9909e12da14ec2a905220a747ea42a99f3e0aa47ff47438e522062132c26504d21d063ee88128e7b12a4533473385da0b92393c85327b51c963d887b721151c8e50788128e0b0c7c874457d8b0646d438e42b5856a2a4a1a6c7050af90d1e1a68f47068e3d021a6c34906991c7e73b83491d211a363468ead026a39da38ec2c50e5a4e9a2c1c58305991c560228b728bcf179c3118d8c8af7012c029857a833b4fac0ce470d8d8e0dba36ac843174d021601680848d9f188c312873324a903260649314814f01940ed80a6800b0014696440796ca101c5b146cd9cd63ac42a68eaa826304c4735812d1ced0f2e1a083ca8d934ae45554131826204dc76746c79026487c3fb882513c50a6614c8ea085630ac47fa46bf80fa2f4a1a8c07d19850ad65558851154d0ace1598eaf056241ca159c2b505663a821a5c35106960d247af46bba0920ab481e469f860e422a153c2a71d060ad47ea42a785520a9c75746978a2e093a346c13d02623d62344c28109564f82317c75506330c64936462993221a54191878a8c3b1c4c1958d1e8c33059c2f2403d807a470a306d34f16a90dc61b88b3306fe293a1b8c37306e22952303c645253517f63a78c130bf342ac17545f594aa040c5a644cd8fee4ec426645eb83ce49ba2eecc131325130e2618cca87df035c06e8a9e87db0fbc1f691308b931d5c41745b7800e1a8c655447d991a01f42e2873508f916a63b08f268b2b14dc17345939f920be480d458580824fe22c1c0411c4d155606e8f108aa70bb424b44c585da1312279d283161d13a600380d701ba2a3a271cfd91e520be481344c59a2e4a949a28996896b432497b81fc818f17bc063447f86fa11fa197c77b0b050cb6353832f065a1a7a243c17d031244cc1b1447d8c323b32239c60d227636ba073c5350b9a4b0c07344519d3604ac7a54439a5de3c92216d0cb09b60cf220cc553140103be88880ee882f01f403f8ad0882b194c35292c701e6062c511419b8b56066a0c8c6bf186d00ae0158190880711bc6a34261816a09821e0c15525790dbe31785dc814316ac05042598062096219fc3e91cb10cf635085fc850305548ac427f8192309a075c64501d5098e2e29356849b1ae48ee42118ba24f8a0f9c6a50ca60d1419e80c309d5031e85684ea800f213c0034057a362272a028c6530bc1001e00380c700a21602003c27f0422015c003821d0871001e02b800700a209fc36691bb0b461a94329821103e60934666837f04c5093632990bb1b1a04a435f84bb098a24b4445824d161e33545bd8cc2800f014413f86cd00ae46ec35286530bde084435a84bb193a322455582210bb2176c0b4929d174a257c45a88a9000e113c66686a3225a05f45008e9f032e10540068011038648244e28bea800f124c8548aed000e0f02131c0d90d46098c262427f84fe0a040288057042246ec2d18c89189212ac5d281e3216213a445c80d912ae1b3c66642d5987e2dfc0828b9a85030a0402b822700a22aaa140c05100ae46ec25d82d5095608b45d285d3050242c445c8957049a33546fd8ccc85ab46ec25d85d9095608b2140c21100a232220d0c1a109dd039e073816a84ff014425b4263925224bc454826323f607e2108c051018e16040288c490422014413f42118422015c352865300a22e940f186c50bc21b3c555895b117a37f2108c05118920144108827f895a12da108c0570d4a194c0288ba5199a1adc55586c5044e174c587857919a908263c1859483ff25fc9bc41f7a58e) (ReplayFast.packedGroup 6 0xe24130401b827e0a5c1598031020e023c00d881a856704fc43f429d8f6a1e8c846401b8fee0b24160881900361b3a14bc2fb0566018414b829d17690bee1598297176a0bec14043178ad6133217dcbb506e629aa160c70f10250ace14b854717690a9e7ea8f2505f2408a05dc06301750a760a4834685033fb480683552099021614e80851fd9098609f862884b3001c3c942518ab616820ecc14903b103a607487ec849f127c251876c84730d2c316403180621c920ecc06b042645f20aac2b3209240f415b8e9a821b039405a40c98d763ed205ac2a71f6a3a6c157904880bf084c06440598e3e3a6a01bc68d00be3a6a018c0370062165c0aa82bf10c218bc86b872d0afe43bc1a682ed070a0e0c11c81d91fae422c75882331e4e3d7412c8059040602d409588bf1102043211cc73d040107660aa80370062218439690ef069a0e0c1c290d70afe18bc15f828f0f523c947578f5b00b221c20e4c513102105862c687ce82ab00dc018886102431cb443790ee80e346d443c406f8f2e3aca018c03700620d0c15d812110c21cfc0e48161006e21846908eb100623c9c1a182bb26363d74095872d051201bc0388019001a1cfc71c881d236a1fec12881a51496055483a4161806e00c41a182bb10c21cfc090816103930e1c408836f236a12b4118416180620d0c01b82bb10c21cb498d873f051201c403781611886006400687a91e4a3d6c095881d0ff646d412881a5149641cc0e48f8e82c300dc4308d211139048601b803106860aec430872d05120034134838b10a238b2043d313103100c60ae8161006e08e417683291fae076414782bf0706422c75882590062231c43a8861100204847ae80870a1e145c2f285652101021e02c8087038a08d20ecc16104720ca47eb82ed006e21843968d2105123ac41c885770a8207648458565055e1a5c840423982c200dc430824f04723d72127c161006e21841c7908b071a0aec41a81830e5a0a34422880f051e12ec1ff8d211d6203dc2a083bb00b220049fe90812722145c49c893d121a21dc21f844127fe0ed40e28d0705f50586265816083b31cb414488510fa21e3a0b0c03710c205840ec8239824220020b0c1611001076601b88611a421cb41c8838f051e0aec17688010f5238cc7ea8eaf1eb600c43838059118e21d42b441a9a36a28541464183801a4fda098c13108a105560e48f908227030c18f927c8197191c1e940bf8d2a11ac065879081770d1c11e4037806e1c9202fc75d208d00de01b8610807f3af431c9316806f00dc0b48800806f132c01f81551002218401b868914cd00de430838f062e0bb43178801051e08f405f908b1e4e3d747eb87210df6017c01b8fcb117e231c46487030a9e21d449291b902263ac483a880f08021cec834850f1f12005c00780bb015102fe430838f062e0bb43178801051e1ea47ad8f251faa02d49e28037118e153c43a81131d5e060c05f80e0830715042a686190a4241fa089c0b502563ba4070850f0a82179205dc811262e1fe405d40bf851e38cc71a8f5b1e4a0d64130812b210608d41198eaf014a06e40ef85e30b1e18ec39480bb907a43ba01fc03f1002218414085910bc61e3c04884a5102100fe0aa803f06860b0405d8383106a1c0442f87a91e4e3d74758812b14f102ee0aa803f06860b0442f80bf1e4e3d7405d8eb0817f0d0c16087a9113a3d6c79280bb8256225201fc155007e02ec1c181d91002164443040bb807e02fc0898155051e02ec7eb880110c2302c2c883c1071e42042f1854105da093a05dc155007e1ea405f80bb02270ca493e40bb851e1f1c7ea880110c2302c1e08591112e41fa01fc155051e226484590251eba1c8485188cd126a044c1c180f70a8200fc160884b1d6100fe07b8541077620d4812908b0e423d7485188cd126a23041a9805f017608e47eb880127fa42042688003007e1394758935310b217dc02083b5030606a417d4113851e409484587212146233449a811305820ca475880f70a82212e9c8908127fa2002089c28f204a422c39090a311aa2494469888306a6017c37d88010226143c425873a8227409405d85e30afe044c10182329133132c44c489d8f523aba44cc7a927be08f2438c12b016a08d411981c504062654086888110e1225e2a085e3049f143c127489594e6001c5274629811e08f22c6c58d1e4604ac7ac458d827204cc7674569988608d411981c5041e021c28785e30bca16342c785690c51212e4038810868f0d1c9c642b19bda37ac0ed415582aa1c92042c0851f690a6e17680f085333fb41588e8885232e8c643839f161900d601a829b0531021614982912079016e02d8084902f1c5c40946f9852e2daa2d0c5a10bc50556265815482c71d643c790ef13fe205a0aac16306de20443fb815510320b7e32b86610f79059e33f88f482ab0e440b38163112a15140aa838b062e217c11e42a38cfe47e20b3c36f10221fdc43e8163112a0b7c1c881670df20a8c36946f9a396266432a881885bf204443e8163112a1b4c16f86f923964f2c11e804904e245ac7fe40b7816e2b7a0b1c39110fa05a4425403382c600ca44ac15d110b132c1c8487f811e0e72024c04918f921f65e6885317cd03a639780e905c521be396873f10de0a2243cc8190cc202ba439c4a301c921be00b84a90f21))) (q (q (ReplayFast.packedGroup 6 0x144c051c321059901660988033065100f60988033026e04c4019881d00620b0400d872d0e9204c4147803306521dac3c6930d093e1fdc25185410a6a430401e881923861c744098bdf0cae0b7c94087cb14f22a9460285a30146016428b8bc9152a4dfc53f40bf82620e3405f83328147028c82440bf86561d1205ac79d09c502b638983370ee101b6098853f016900d6019803106de04dc01b8317026100ce018801b006a01b40198159066214fc1c58121050a1d145b54033806200d4036853f00362ec401980ad047208f45da84a3021902b6018803500da14fc00d82410e921cb43c680ff0512006400e80e7016a0bec199406d817e00d400d8031015a093c142838b047a0c6c195828310fa01b415686cc850b0c9c35c838709460e4c143867f0d261b640ee424f849e0dba141c2831fb1093e127886485073cfc1ab8fa6849f02b41c380bf006a006c01882c101f60e745b5876b00da1b8c87682890fa6003415582b704d23f5207dc74f06a902b605f8035015a08f411c824f1022006c07d8031025a041c12085130582021c048828510fa1c348da82830e8a4c0c1fa424f815a0dba096c74f06421c4c31940ad817e00d400d80ad0946093c072823902aa2ed2056c225017e041c01a801b048200c4432839d16d60b0411c81550e9e039489c88190936198405682ea817f006c0188035017e0484018801b07160cac690874510f90486396874910a21e2a05fc01b006a00c43a480bf0e5a1e3407f936a817f04841a58060815f0a743ce9086806b00d40ae8035070a20d41c4801b057600c405780bf0e9e0d5440840bf89c61e7415340bb9e8e0be479f40af806a0e1441a801b057600c43a4872d0f1a1e2c1a682a7015e17343da8d1a815f00d41c2876f0061028e7ad8349204500d601a81070066006c12080310146204411e87f7243e0b040438239272a1d2c50a870b01f60bac40986c707ea003c00f87df0349028e018801b006600d400b86d90dc61cbc7e2883f0cfe1a3c01c876b01da09545ef8061014602640b28e8d01f64c4491240178946127c083801b048200c4043828d1036005c8e08238810f0b0430a40358066006c018872d0e9200d440882c1261a1e342e68535010b44842ce40358e5a1d2412084a30f1a470c00c801d00ce039c25887688067006c0188a3504c209043a4872d1c5a0d3c37b401b815e006c0198391006900ce01a801b015e21f4018838b065600ca01ac2b3015e20443fb801b10fa00c404280350e1602ec043401b856602bc40887f7017e006c0a882c4803702fc15980af10221fdc018801b025a0b143a483850ede1dac36c91d905ae188c88c412d80360acc0578811017e00c409687f7058b4c5c11a41379526214c553412d8e920e1409640bf871e02fc05788110062006c3a485910f1a1b643b593c30e4502fe1c780af102200c400d874906aa0f9401882b3015e2044266855b0ace006c3a48767047a0d1c05f81370bc61e343308742826f20343c38778817f17cc05f40af899602ba096c76f0ed6173495340af871e0acc018801b015e0b94162812d0ab6159c2b584a522b204dc0428423176a02fc40e83731bd504b600d82e505664af41628031015e127c25183c1010a2ed41a38bb10f22007c72a881d27560ecc0968bc08783006c018834b8e921c4c3b440bf8d7220ec05f42c585ca00c400d82b3015e0b142529159026f1c2c09b42e587ca02bc0b28035066502be15980310036350c172834b078202bc04885e2815f15ac2c890c1015e00d40988a6a87831334018434b85ca0acc018801b0696159c6a1849f0fee168c35c80311032129441d815302ca187c01a85fd068e2ecc5648b6907022c5a1a5c03100360bee3a483c085cb0acc6a182cb094a059411742b385660d2c17282cb02ca0e3a159c34b10ca0b94018801b0e921e2c39482b305960b1440c9317008a19848fa42b380620d2c17282fb058904b61598761025a1edc7ad43c185821da21a5c2e50062006c3a48e2d06de0e0c3b542e58062006c3a4886506961be41728063010e1fe43c542e585ca00d45b5438f871e1eec3da9048871f411c3db9082869700c437c82e505f71c2c1a542e589960dba0e4c2e505f607221acc4d709b21a2a172c38f1d9d006e00d826083933d2c097904680370d64018801b0e9e0c6c0e4849f05c90726018801b06b20c6c0e443598062006c3858359058a0d640428b6a871f3c2c09a8f2286b3006c018831b0e9e21941aac2c10ed50d4e00b8ad6860b4dcc63642fb827604b47ac42b39dea3c642008f16811f36546f583051a59006e00d8031011e187413040f797ba02a2047c08f0062006c15980f704c3098417d42b3856600d41658b6a86970d1c1ce4329955a0c7e4238aa6810f0114043428184aa00e207bc32b0e261ae4193921f0cfe1a4c0ee408f811e03dc140881b029e0d1a140c08f103620741b9828085f741343ce904884c31e943db908c81ef023c07b82fb10360d1c0a98260826f0d1c40d40f781ee0bec40d854b0b4e04dc40e42fb811e0a0440d40f78036023c018833701ee206c1b9881c81ef0bec07b856b208d0a6676d8f210bf63caa01ac0350531023e09f808e852f166c6cc850924a9023e047881a84c30bec130401b80360b1414b42fb8f461eec82642618f4a421a00dc2970036) (ReplayFast.packedGroup 6 0x1c60038c90806b07249dd8035045201c40b080fe839303fc00380350452089c54980350cbe3634114815501fe07240f1800700e21a9c01a865f0d8a168c11490bb020632ec1048ca909fa32f469f8c7c841346d401a4201841247c447441df800e2e5207fc03501fe08a403881dba776064207fc1c90d4e00d432f86c50b4636341148227217603fc5a58b4d0bea2d5430684fd0b12256c45e89bc839300d410e8229027501c603881df0392001c35380350cbe1b142d18d8d0452089c85d81db09262a4c0038caf0952001c0818ca9038631f20edc071000e00d411482271526077c03880070d4e00d432f86c50b46363411490bb08de076c607848d195e001c0818ca91922039c61c41db800e076c65741df80e2001c01a821d04522e520edc10303c6035c33385a4839301c401a8229000e210465e41c389fa193435981b50fe219c44d94071909e00d41148b52806b01c401a822b158206a60038afa80e300d42f0865d045601c40c8cb6502c3001c65d4071806a08ac11085e10cba11bc2ec91bb0b0204ec038931f02b3213c5a940718b02213c405807116a505565ae8007195d04ee5ca8007162904c663084bd18cd03ee07d8b0e81cf13d48f89250806b132401a40ab883a500a01ac0ab045a00d40738afb095611bc24990fd02622a9452a85ed014d04c6255849321fa19746c690bb08de04c409d8caf00fa04e40aa81e502b206c40568c3482b312b46164155895630c209cc373027104ee5a68371166604e63bf918a8263124c32e846f169632340f2918721fa1f2c4d68ca481cf001c56080e7025b001c52c40e7806a08b425690bb08de0dfc09080e7000e2d1a090c00716ad046e49f8b6e806b046c01a84930d4e02ac32e822d0d8a168c6c690bb020e129c0038caf197a32a463e8c5d0d5e1dec27e864f03621fcc6d7889b12a219b44b44035806a046e5608007021b1e6c57e4035815608b408380070cba42ec01a80b584f232ca01ac007152632a403e846f021a02d463e8c0f0362123401a80ac821b001c3fd84a7102a32443e58cf6820f2d4c07fc84916cd03ee4208b108157132405540e990822e9a073c421036245ca055c6a7217611bc07280e701d2172c29a8d8d2376188c116858121b612ac08d8495065a02ac26d91f716a603ec5488af9194e06442e2807d1d3903ee57d8189067a258c4b3894310da22c4a1581e508fa2a22074c22d01ce2bec0738cbb01ca039c85d8a93195e32a42e284bf128a21b4959821481cf001c4278b6481cb0aa465e82a9108232ea05acafb152632a463e807d016903268fb91e480d301a486d40658ca63a2c054806500d2437205ac1b101ae02d205fc0d9191d02d6322818923e607e2057c6450312073a056c645285606248f940ab8ae60ce42ba40a79512001c5294097a33a025a051cc5d26f62bea04bcae5083e2bba043cc4f15d901fe2ec8a9280e32bec5ca81af03c61a840c4912b229501b63f891a680d704d409d8e6480b304e4765403583ca3242019c03300f601fc57f4033952e02045244031a6ee2b3200dc41717a9005e31b8434800b001409f8016800b006c00b80310066016442d868700d6053c6d080350e5e1cc436c853f008a232c38a90451c36029c0ef82b1012e00144024059806601640aa887c80b3006c00b80330d0e128c0aa8b6a8067006c00b805900660b32033c49f10c900ce00d80310e2600cc00b806b102221942518067051a1b8c397876b050220fa033c7490e5a1e2c251820080b30af401ac27f03b20182019c01b002e00cc0358213035208ba019c01702a60e3a00bc01b006600d400b82bf072200d400d8017057e00cc439803d10c9005e01a80330036005c07f80e50e5a1cc402c8067276a0b1c11c8327272e4bf433180aa80cf006c01a801701fe1cbc072803300e1016600d8035002e03fc39680e5006600c4251803d0dae2f94364823906d604b4064403d81fe1cbc03381a910f1005e01a801b00ce00cc018803d00b2206c432881d102208e435c8327002e128c24f874f17620bac398872f0faa12940e4801f107e076c2f181c30a461a1202cc031003600cc01a803d00ce06a402c836f047a1fdc90f809104724e543a5835305d5016600d803500ce06a401984f7003600d48908031058200cc01e810704820e7419482390e9e2ec489c876903922f74128403d857a1d24396871d0f1612a401e84a3102100f638e91b5248e15f41a982eb00c100d601a803d0066221201ac261007a00cc018803500b220741c68331017d016640e806d066500d601e801b0e5a1cfc0188749006600d45d48390807b021c02c801b007a0aec018881b10ca20441c184a3093e20d43b780e90145021e00d803d224200c41608059020e00cc12080ad010e024490f86e306461dac2f183830662058409b40ad80b2006c01e82bb00620e741b78383106a1dbc07d80a38d9a02d42b580ae80b300f402c84cb10210166018874900361cb401e878b00660b043fb876b262e0e0c11a403d84c200c401e80330e9200d440e80370ad602b41664035803600c40198059006a1fdc39687490482127c16084a50946470c00e86f70be6224c332822e80b3006c39680310e921e2a01ec033003600c4098803d00b20ad43648a790946127c11c80a301d1016601e8131006600c402c8a790472)) (q (ReplayFast.packedGroup 6 0x168c3e590cb2276205419e81cf0c6a136c03a824a829b211c9b883810b823312038cba70017002c255814c8017002c18d807083eb1b9c376878b07e506e6883844280171af418d84450472002c35e831b04f220420a6c31b05f1002e35e831b088a08e4005880706361c9a005c2190636001c0c8800b012225d2005c007063632cc13d814d130222342e1800b0cca1af40568005063606e40038975230e1f2c1058d9d06e607d210cc31b0016001c10c8a928643067c3ef8609165e2664154431b8436002a18bc79520ad0afe35e886484a70afc0ed40778bde094a005c0770956002c25280768017002c35e8239800e0a04002842b02cb11dc6484077800e25d424e84a126e2002c9b988471916431464f400b82ca1af4408816504720be425584ad0fee1af4003869d15f6324419081370c9607940d88a1b0b8e449c4bc897b21f622a4865913b27060cf40c485ff27ca046c76681cf0e1201dc005423984720594393427b800e32a211cc31b062e05943fb823921f64e0a11cc007095a31f40d88189064632ac2de83b11af2367489e8ca909b61f2c13d82388647001c19185c10b6232a48a29380864706248d08d9c8643001c63e431b82ca0be218bc16503510bee056933e8237060408d42f9800e25d2174cc8b084a2fba172c3950561059625286bd02c90b7e29c859484cb012c13242d78c824612163c5f709e5093e315824e858b02b48c841e9815a376a08dc1e9023501b6214806c857f02b42a942b58cc21412159c7f50bf10ac605683f8855302b41fe429d815a0fda143c0ad07e90a160568496850702b424c4281815a124a13ec0ad0649098631586e484a302b42ae424f8c3e206211bc0ad24c908d6056923883f302b46b540cf8d4a033a0fbc0ad02fa06241fe87df06c5059634e821f10d6219419485c7236e25e486581651025028e87d87cb0145076e23c800483a3211c64540e78212039a0e4ccbd000e2d9a0dfcb1503122b1a0b2c7cb0fbe028a04cc09904f9056687d836282370e6c0b940ad815a00d4264836e815b02b400384bb006a1e4a05fcf8120a217ec82f40ad815a350c05f410fa70632c2056c0ad094602b40878159023600d45c98af7279632c4237816482b302b408793cb02364e0c254924702b2324208dc4ad0159043e08d8035021d056657d803508de1e4c0ac88a7115204944bc80b1224e17045c741978b822672056c4c9015905965fb8b50815b02b401a8cb6815b13240568035046102b605684ab192104662e081aa815b4f6c08c8afb21fa00d423780ad0f964e0c67b8792815b43f401a846f25d231f49c18793036205640f280ad114e22ac454812512c225e4906833d24be14545c74119a7b62bec87e803502321f2c3c9846f03ca26b49c14119a1fa00d4237918725d24e0c3c9862302b222a44bc925f151a328c08c8ca082c32aec5788ac3046e2b9a0acc1e513a503fe07f8cb68237201c05f40ff800e2d8a05fc4c9006a2042051cb6f06c5021e4078f30806b132407f80a3017e00d423784990926046c255808708be11741138039243e197428681590276001c62e8afb183632ca043c227095612a40038087027606442db800718ba2bec32881c8823703fc05f8493014600d412781bf023502fe05f81db014502fe07f8807032e16048dd85a30d4a00d41f68161000e02fc113914d0ba605a40b282cd15f632a40aa8bcd0ca206bc21d844c837f001c05a8a92832f065c11380bf817e058407f846f03c6001c54980d91b6216fc456888b20de30e20cbc0ff02c211bc0038bf715f5058640380ff000e05842c08b95014612b42558221043a03fc23780bf0d4a001c6488afb152631f40f28db1115622b489d894d25660744654817d25e228045fe815482c303fc003816104422e520b0c0ff000e2e5410e80ff000e065c607848d017e028c25680ff000e058457d419781460bb4a0240bf817e03fa082c1051871058607f80071922079463e8161152500ee0e285f7007505860d884290549056635a85ef23761a942ed85d302d21d4c0fb83a3032d03fe26480a3277603fa08dc4ab027503fe0ac8190816f168c8dd83628147132405140a796b6320463289011929028e0838007197a00d408385b7000e11bc05380a31956317405b8227000e1e6c0c38251196646ec2ed85d3000e04ec6548caf03c612d205bc00719560824003813b016b1adc61c40a38442041c05381610412087401a800719560364249846f0f3602d42538007195201f405140b58f3600d40038cab01b211bc05a80b7196646ec2d185cf01b2001c63e8caf18ba03fc3bd818712a207e489f8473115502de05b881303f21f2c455896116dd02d63cd8035000e32ac23787fb037e02d4659912121b902d606c865d016e07e445589610235028e0038c5d01464662053c0a7044e041c11a80a7043a00d4237824f03be078c0038a9305d231f2053c79b02c2041c00380b5020e029c237825197ee04ea053c221014d093e0038caa814f1e6c01a8161020e093c00387cb0fbe029c659424f9026058211ccbcd084a31f205fc007006a32aa053cb6f12ce22c40c4800708de26b40fc81e509d2303c24680bf014d08d6085816084131b4454941c9830e47fa05bc5f7000e062405b403b834e1f9c01d41618992039207fc0d9114e25240fc928d12b1) (q (ReplayFast.packedGroup 6 0x294c5268a51149e295c0f3834886ff06bc45b913b015d0dc695b8aaa83eb078c080843b03e90db61aa8b6286d7128c1aa435791ca42c21aac84716cd0d4e25187c0869b1294432434b97ce01dc59143498fe2109a1a3cc81185e1adc54343399746022458a433799be326c9588c86866b06bc6d490b7040d0cce9cc8101120907fe34d81fe866303545d1432d98c233144808c7e84bf454444d41ff8b7a26720e9c645031207fc92b81d28343097c00780350ca61a940d08194864f235c450432594b22b045a38b15036a392a191cc9b19c2321c636890116190be600282e5993611dc63642c58b3a167c28490ee84330db41be8a7484230db41be8a4e841745fc85b91d283a7297c5c58b8100f606c44cf926b03a507fe645839f174d07d632890b883db158c26041c38206070a0e5c6bf14d5071e8c08c2a837f07b464340b381662d92074c0e9174906ce5888add14962c041008b06832b13ac19d418d923a28d20b7d3d90a5d054e5dc8bbb0e72317a04cc19f0cb21f7c1908099219a18e474940998552026415840e3946a054c0fa409987ce49c203bc0710016072c426809900e201dc66682251a922aaa04cc0e3013201c403b81ed241a04944bb884d199a149c58740e3909a01c442384a319c502660c280718112002c02390fd094601c45c68d4301c501c60238d4300e2022402390fd094601dc34e9327248622d4454818d019616f402384a3264e1fdc03b838117ba0262065cc6501aa2c12038c04709461fdc03b8c9518e606d40658bdd1925011e341808900ee05bc038819504f207949b981d108ee48340238225116a208c55688a91b62333a0cac07102de06549b981d101aa4dc20cac07102de022435e87df21f6094c15987ef106a0b1412a93270d7a07449b88b6b241a109445b911b120605f4172840882df01c48da808927960c8a055c5bd199d01de03b816f030901de0b781b3015601dc04486a9001628bc0ca86b90072487c93387750b66284c64b85c7248a0e043eb8bdb15e506560b78682830306bc28c416f830206cc055807701121a740ca816f094611dc0f692b1241a06d4092927912ee05f40ff41818302350c0cac0ab26e611dc04481b300ee1a7435e8195036601dc35e937d038e0e720c0c0ab036601dc044869d0646128c9939243024a25dc4bf81bf08ee0604907817d26cd06fe1d08ae4832b43d40be8195073906ce0058b8d0156002c5c384770d7a06b62648004815701dc04486bd037e0be413c8219033e43d440d81c7109a330a03bc07701560224354800b0d7a20741948a2f0d7200e425182b324ce487c3ba8a5f139a2a1c0f19245215e2a8c62084f080ef089403b40ab811201dc35e8b2f044a207203bc1b304221a7403b8a8b149606b4540407780ee2bcc62c864b030e211c64f84a3015631ca03bc0890d52002c19186b90072499c251820b064600e4251932703c6022434e8a2f0fee487c92188b5115201dc8b08c3d13ba2b740be90f505662c0492286ad160d01de5728a071856192c1c0936d0b82319c630805500ed0c8e34e9373035a4dc20d9c21101121af40d9881d21fa0ca217cc18521fa1a0a0d9c08904f221343548b0f070216c42e08cd50366330a174c4a310c908460058b8d037e038c2518160837f022400581bf21fa05820d9c65509ce084208dc1b30235060661e8477114e0654092920d185d05fe0c08532811305fc24f808906c618fc17482bf80160afc0b042e9893605fa15fc33503a105fe17482bf01120d8c31f817f066a31ca0bfc2e9057e078c044836302fe30bc2e3877685d3128c15f808906c61af41ce868302ff4d54092897702fd0afe15f800b02c2350c0e541bd86d606f215fc08904331af40058129045d022610c8089093e0afa10cc089093e1af4194822504310b7666b81151989086604483630432126c42382dd093e126c0da88470c7e4dc4625942724ae4db42e082e919ae474466242dd893e322a10cc089093e01c20b0c847174d053636a8ba481332c040658b04811302240c28089029a02641b182190fee128c31f816117b61f2c62c8bf3036a31ca0b0c63f00160b7460d8bdd02c10b7631f8c4d284e17045ee8c56843302240058b8c8113053404c84a306c602240df816f03da063c23b9258811302246a1814c8113053404c80890946082e426820b02de07b406a8b0e8417002c5c28ac5218a2e22044c099029a0d8c251863f00161a7435e80e3264e490c04488b50b6217044549153031a2cc45728c6718c20e7c16e91d115010636577916118a9038e0058b8701c62b1a04cc14d06c618fc04c818500162e342518c73284e17040488c9281331af40a683630c7e0264112881d0016128c52f8a87284e170410540998d7a094c41a814d06c6026425181bf0d7a20740f68387241a22dc89d863f264e07b44268b0f03120e7c0e7818d275506fe00581ca81331af41298835029a0d8c31f800b0d3a128c04c9327011217040df820b81222a620dfc3870c7e4c9c04485c101224c9c92188b7227631fc580839f0312073c5e9818d80ea063204cc7f706c62b1c5c581bf14be02645ee8b96813302b41b185c11d6a36745b887cb04aa026422a4071908e01c20a6c6bd108e01c443286bd029a0894194414d86c618fc35e814d0cc221ac0c490e5070206bc1f088b5116e) (ReplayFast.packedGroup 6 0x25e052849f093a050c06981ab012e21046448ba5161e06d420e8187269240fc32781ad999a42ec66141ab9916338c6388b11174e107c0d540979556292c52f8a81012e06ae3289348828700f41c180a5093a127c52c8b6716862c54114849b15824c9c5a38b39083a1fcc0808d93116e22e489d8903111631442058b5704de42ec1658b5b00ea0dcc2df814282e72d9424f87be81a708a4052c0a501a606b40d58b6318da2a9c64d8b0d02e6491c66081f509422e8a0fac0b1216e06020b9c17310c906ae0b980d3035506b60528173236a21920d5c07706a905ce25180a481a7126c052c0a501a61d1c0b9807706d905ce1918b6281a7029424f81ab0fee12945ee80d300ee31b46438c9b06622c32069ca59168e2d8c5a18b4915822ce458a8b570c9610740808d52814b06b405280d300ee31b46438c9b19c246544898919220a42c45d1877d1839034e0d6836c814b06b401e8445091612740fa872306da08446368c87154e33845d18c47216222f44e088b922ce222c45a88a9116e04040f187f3036a28ec51b8a3d14720e0c17683730efa1adc9ae835f106e332c16782750cd220840698363056602943658cc1079617149ad40d3831e01e40fd80d305b6237442e839902e508461b6803d0112029419482bf0c8e4df2052d317014a316c40986390c023af20fac865035b00f41c18039093e06ac252921f05b207d403b82e5035907d652c8b4716c62d0c5a48b151672171c1cb810106e63d248ac903a8357127c0d584a503e907e603b82e483eb07d419b8ba283eb01dc0fa41ab968606ac63641f5968e2d945a18b1525622d220f6cb6318362c320e0c08906a906ce5a1808918d9068612a81a1016e42ec71341958ca61a948dd85ef006a1ad40d98257019e062c9cd82110d6a42ec6c681f8819f095c8dd86530bde033c74f86eb0ffe1f0c19f81c1074a065435a90bb1b1a07d20d9c035016e06cc0f68a008423429429783410bba0baa0fcd11103e906560ca85cf218507d620982ca836702dc0d99111059907ce01e8383045209547808453046a393c97c90bb23d20b320bcc2a9053a05e42078043059507561c187f7059a2f748f440f7844608a412a81e909720066008801907061fdc07b82cc83a71acc2f580b0838f0eb43e28eba837b1eac82441958d4a194c2f780350d6a033c74f86eb0f86395422b80c7068102de3528653006a02dc0078194836717bc01a86b521ea180c0c58f8b1eae4eb417590d119f505be32e8f4d274d05161598383093e1ad413b8a2f274e1e3c11f86fd0d9620ac37b869108d21d6a04ec5511031025601e8383013a02540d08a28812b00f412a838317be02542c191e9046a457a04ec03d04aa0e0c32d809d034242ec05bc6a5006a1ad40f9816f0675027601e8255006a0e0c5ef93a7013a1b641d5817903f102be00881e8807b00f45918a6b015e08a41118acf16e22ed424186b717a642ec5ec40af97ce06ac5b5403d807a00d4057822304521ad40a284a302b202dc0748a5f17022e9c32e92030ff601ec3be87cb09362e34411816d06c642f49e58405170e10c423b8ea082db1a840c48b6f237a185c4ae40b7828a00f41148223015e128c0ac810b06e202dc03d884103e9056607d8a4b158e2b7432e81e30d6e2c1485d8d8d036502be0ac803d028a05b40e38223015e06f20e3c223045203ec5258af315de2b1c588920d0376208c4df88b9160e1dd4445827724662c1423f8b0082db056401e8223028a05b49dd81bd837a01ec0e38b8b17022e941be8737036210941388da9064e0ae20e3c1bd00f6078c19a81f4837b2aac1c78a8b14be2a1c53c87f103ca46020b6c03d044608a40a28ac714962b742f890bb02da2c020acc03d044608a40a28159093e0844057c0af0452088c108865d0d6a10940e9836304f208640e38b81099606f20e3c07b084a078c87288b7227607540e6860f030e071a10cca5f155a4edc53c421195de2b1c5258b1104222b720acc49f01f603a41b880b702b22104644415980f6123c8b48c48815f2e2c5438c2f00f602ba01ec159045e12840a28159045e086418d8b0d190e2a9c03d842506fa132c60e8e9904e200f47f5421982b206fe1a6822e82b305640a281bf093601dc432832904360e7410c84c9000a0be498583630bd21a8464d8ce1174628dc51d81e510461df433b86b70d6237f40dd8101242e22a444888b9117a0b4c168844700f2459c4e084d306be20dc139861b02fe21720dfc1590652086c0a281bf02c22e8a0dfc39d10ca06fc6708c8704231df41ab41bf8112074415f82790c1e4dcc20d8fc682b3350c10d8145094606fc40d8159216222dc481939919be06ae24f807682b3127c03b8ba2828b05140d5865d232e06ac111822902b22b0452c8b67070a2d1a0d5c36d02b3128c0a281590452132c32e92ad04222b045a38781282d056625184f7028a1994956821b0fee127c1088a5909962d2458a8b63168e1e040f381b51fd6171c20d81ab02b22d0a0a2c7c1094602cc1118229093e1ae42658349066601ec5a48211064a2d1459b8b13084a09c408081450c7a502a199cabb157e2ae455a8333155d07d60578c48816f01ec6258ba703ea338a057c1af0202474c45b88b92276222c05780b724b50e3e21d842515090e2e3fc8bdc870b2c548b48b388693))))) (q (q (q (ReplayFast.packedGroup 6 0x11c00c838701da15641158225007a127c0718ba319c22c3462390e5116a22dc86589030936321c4cf8b6b04aa457c3a080610eca118c89c80a30a79026e0388047003203b4112803d070e01dc04487df141643e43fc80ca80e300641158b63003208ac1b68047003208ac112803d093e43f41b1869916922b0419c899d0b8202445ab4047803208ac01e8071008e01c400c80ed0456089401e8387016e1c8c07180cb0112026a065c559145e0acc365835b0ded026e04d8362816f02dc038c0190456089401e849f0fee2f74a0a807106c62d8c34c8b4915820ce40cb8b56817b127c05bc019014f08ac1b640a589ce0ad2023c04706d901c603882f8813706cc0f68338812f19e41a24047808e0be204ac37f21c900f600c8095044a08ac43280b3093e128c03b8c871036337c64d8ba3161a1fc40da8429241a07943289403230222dc0be803d0695025600c822b000a2194059849f03f1024e33a90c680f3296c0448aa880db1ce4661403d84aa032a00cc06d012e025400c803d04521284901849b2796491c3e584a306c605641f08a5f171a2e9c5c08b9710461df403e816c807b006404a8097007a01b412a8383093601dc64d8aa7014a0794056930b0942128c1e1833919c233042e28c4702020dcc3be9285242e034416780608033024c04d803d012a088c03680790972095487e801903d24be40ea409b812e024c03b8079012a00f403682550706326c6438aa7161a06c40fb84f719c2208c3f9822f183a1df441b89bb22763b34660838b274d024e04a803d00da09541c1816f0e8e01e604a8807012e00f40368255076a0e0c14784bb038a0f0c332832106c602242f486a10452321c6608aa7146e28ec0498641193607943a08f4d04360ce435981b5215e22d445b88a922a6432c481811b00f209441ca809b19c2208c3f98613112211642048501017a06e204dca3d14721fdc5ed91370a561854891878519a5024e04a849f007a01b40bd849d012e09541c183c306420d8c35085e90112071440383b5051e12ec6438cc1067228e45538a3d146e28ec670864103c606d485887f30c2622d445b85011152432c481807904a20e54204840d02fe110c13789070136379442a809325b1025601e809500da02b406780b7014e09541c181a103e605e2067c49b012b02dc04a80a6816f08a4053c2e9037e025c01e806d04aa0e0c10d806700ee326c66f8c8717461fc40da920d116a22dc8658903016e067c0538286816f1fc412a838306c61a843218251014f0e54206826f2785025e036803d14b2025c5a480a7019e08a41118ac1162a02c445c888b016e05f407b924716ae098c59c40b7807a0e0c05380cf04522b041118b15012e2d2403680b1116e44ec45a90cb035e296412a8ecd16ae42ec5ad80b710260d8c3e58606819f033c251836c819f2d8c053809714b201b401e8b47019e08bc2528354819f2d2412a838307860c845ab83630b86086c9768b14814f0d4c0598b65012e2d2401e806d04aa2d1c3f880a71582194421481b104462c540f380b1239e22dc0be80cb9206453c14340a7845202ca052c4a1045d025e01e806d04aa0e0c0b98097093605ba04bcb6302e6127c03682790381025604a806d814a025c067806d0452088c0538ae5150231645c381e501a6032c9238c61184a30aa065cc5918e2208c5c38ae521ca22f44e0865d18aa1fcc41b877518aa31c445c888b15ca06ec3d28c671b1a48cc06585990659034e05293bb00d9029e052806d021602940368223045219740678097006a071c0538ac717162e3423b80de814f02940368229019e025c0f1932701d6081c45a88b72276034c0c38181207e4eec0fa80a721760cb464940d3a2a602940368229019e025c5778af3232a4eec588406d819e025c052803d0706034c03684a102222b946378c59170e128c3f28144822300f41c180a500da128406980cf012e050c5d28b8d03ca04420a1c03d0706029403684a101a6033c04b81430946306c0a2c19506c5050e06781e3007a0e0c052806d0942034c04b8b0f15e6044623b922306c6128c0ca406d81a6033c04b80a5007a0e0c0888ae518aa31bc62c806d04462e1a036d20d116e44ec4818867041601b2088c11104462b1c5c58ba5171a061c0d8848882234c9c0759243116e44ec0888187030240fc0c981ac82232bbc58792b115e503ae5258a8701aa2a2a067c097014a29645a18b4904522b040678223162a079c0d780b1116e44ec48180eb168e491c5ab8c25167103ae20e8b7d18a21fbc5ee8b56819f025c5a4803d0706029452c82290222128458a81e716862b045b284330ca200d459c837301d6473c81e836302fa0f540678fb282232d0c5608b6508662d245a3803b072e0d8c85484b7206d025e052849d028608a404b8ae515022e1c61586b70906044204bc0a5012e00f41c1849b0452050c24e849f028a2b1c5c58187083a2e045d38a5f0e46197401a816f04ae1df41b990431ef61e3c877878b0e92062c6c680f30681051604b80a5007a0e0c1148143093e127424d932702b2306c1b19201030e490c45b890322761c8c0a283471b5e10748b881cd041709bc03a82ca83eb490c45b913b155a2c440c38181207e331485d8cce812f126c04b41ab830e1944219820a812f050c24e849f01a606ac04b884118dd) (ReplayFast.packedGroup 6 0x4bc73a40a98152415202cc12b00b102a61888fb6814b056c236406b80d60ebc0a5406b875e01aa034c4c903250156052826b00aa05ba031c063019202a2031c06300d104ce00c8035046219948d1826c825f04d40978e68825704cc09540599da204f402c42718fa20a32137c56721a509b601a801906dd09ae3eb860284d309c49ee412b875e3b440958f0e84cf1c4c86f426581d60a0205cc71304c102de2a285750e2614dc86f40ab817202ac3d680b684c711e464d426185da268a039c2ed00e503de17680f6805b0bb4016409985da026200cc0191069095e17d883484ab0bb42c2425385da427a128c2ed13f1058e176816283070bb40c1424d85da1fb2124c2ed1195091617682de84870bb41de424185da099210fc2ed23d5015e176805683bb0bb40ee41d785da075a10dc2ed25c5086617689ca84270bb493e421185da0f12105c2ed0775081e17691b083ff0bb49e741fd85da493a0fcc2ed273907de176906c83eb0bb43ac41f385da43520f7c2ed12e507b617692e083d30bb43a641db85da48da0eac2ed1b11074e17692d0839b0bb46b840f985da03e20e3c2ed16f1070617690f0837f0bb422441bb865620d20dcc2ed04d906de176826683670bb413441ad85da0e320d0c2ed05c5065e17682e6832b1d9c41a419385da0a0a0c6d0bb03170dec9194185898a0cec41a40ed81da20d20c0c2e1005105fe1f483e7011503ae255836e817f000405f82f105de365205fcdeb05ee362a019c0eb1e7100c6019803080073b7476a8e6700063b7a04ac0950302416204ac2f1061640ba048c17f012a0c241858f2d1e7217ec770408b87a20244045829905e63ddc2fd901e812b02fc18a81b68123024404a81b683030bfc809417f81160a641868f91210217ec8494179a10a3f4c1839046814f029c1158ce0814f05e40bf822b014e337c3be81810cd226fc24d8c86830308941158b0d21ca22e48b38019106a0d9c0c2846f090231b40c0809701a20bf41ae80fd0212334c2e6853526c60b1471689a309960f2a0c0c17d031206020c2d0e5116a22a40f18bf703fa483c1b184870fbe31b20c0d3e906c505e61158179014d05fe115836d04562e8c115849d02f3006441a828503b6326a00ac015052d05ce00a826082df005437e416d802a44e202ac01500a9056e00a81ee82b300549224151802a448a0a2c015226d050e00a882a823700544164029802a00a208bc80704562192088c79d1d5d01b61b4873700d903de370933881670c440598ea705263a3a059c2ab052a3fe2013c0b304a6009a07ac0f51fc20bdc81740f586220bfc7d540f381e63f5434f904881e703cc181831120b103ce7f0830b1f7103c600c926c81c73f6c7f2830b1f7900f600c803d1069038623d8b5281ab130c5b18019000e32da069c62b0c62343204fc62107ad01ce00a909f0ed61bbc3a4861480873ebc1878f06804f061464d402580321dba010c04326a1004e0098a1d000e2792009ca07004e01cc00c823f004a004c0108241048a4ea406980f1013e056c0d18f6f0f760ee2069c23f003220d437782430dc21dac1354027804e01cc00c88350de61bbc11f86e90dc227d41248626804f009c00c8a0d09360a12039c4c7004f281c0138019106a001424089e4804f132c00c8835048608fc009802101c24a92011c50b022e01ca00ec30f1f55005606a8a4101a6035401384d5002a1bb401186df003a447432991bb1b1a174c2e78d3b0ed228b44e78a2701e602a44dc87351cdd034e0698a1f003203d488e86ed0dbe038a07ac111139e03dc50f8019106a1bc406a86df0fc61bb43b88a2d01ea036c4fd8f388223287c115911c81ef287c88e822b139e287c00c883501aa290488e86ed0dbe1dac51589fb145a03d406d80eb90163c72071c76b1455038611580f081ab03544f9911d01aa009c37686df006a174c32e8a3106b20fcc3b487f7044e09340a4815114ce0f2a06ac0d5031a084c51a40d58fee206432e911c81a7001c4f340cf8ad6433a065c537092215ca055c361015602da05ec5b10cd502e605c905320b21e6482d40b981721eac3cf905c81730c5c82a40b79a621e9c3d9909c81571e843dc909881371e943d8909c812b0bc476b85fb1dfd024618482fd1eea17ec807404786d6126c03b403d9a2e27dc1f5402d9a2e43ac1f5401b803629b200cc4c90032087c01e8019044a08ac0168047147e02540028ba319962c3435981e321ca22d404d82e519360244670882301460d8c9e584b88147432c45493e50a860cf204dc01921ca22dc481913b116a252c0d781e3147628dc00282ed0976111424f849b19c2321c623877d133e48644df8b6b19a619bc3398821103e4744660864f09be36bc309848509fe48ea04bc1e3240e4392048c0b1094622d464390cb01aa31b487e809106c629c46604095808e00b400c822500ee127c0b0937100e30e0442380aa808f00641158b63017a00b400c822516922c5456081ff16b500b600c822b044a00f4403812905da12ec2a08047076a01c404d80a3012e2e8c64d8ce1161a078c0588823116a22a4865827906c617a4350864524ae02549f28b6f067a074c01680b90e12038443d890b126e138404085110c2610fa04bc01901da0e1c87e83630946025c12a829117cd025e04b801f25f607a2051c09b00e2)) (q (ReplayFast.packedGroup 6 0x2a4c0e480cd8276033405ac0b5195503360f180e50cba001c85d8d8d195205541008c3880cb072400380e50fbe3174086818700ca32448dd86a50cba1ad4066815525e2174c6c68ca9152608b4655841501de01f40f580d90a5e399c73886010f5239ba066c0e5000e043432e877b019a32a408285e1044232ac09d857918710416003810d0c9e2a4c03e81050a39033600391bb0b461a9485d914d0b6e32ac54980d90a620414197895312b6252c44685570f620502032c00701ca1f7c62e86a50cba00d42228179152611dc03292f11b1a32a4066810d082a03bc03e8e6b01b232aa066c445019901962228065019b087407291b50965019600380e50fbe317423b844502f21f5c3ed91bb0bde1ad411680cd033a01943a4930d0f121cac394826f041a4372032c0e5021a2a4c3ef80130fb600d40d0816d0ed242ec654806500fa04420d0c6a50bde1ad41078490833b1d2c41740cd800e03943ef8c5d08ee11143eb8035019a20bc3a8886080df01bc75840cd800e039408687df18ba11dc22281791526004c3ed91bb006a06740668ca90bbe01f429b816d00ca227475840cd830e11dc3e586a50cba00d435a90bb0b6e031c066916106860f2c455824706c223ec1ef9247083a08220cec0e5088a05e411686a50bde1ad490e419b9a0e10da0bcc7d70fbe46ec35285ef0cba00d435a8227229a17842e9816902be06144cc92d319e24e6c29783cb0b9210f20a9d0bb233e172c8dd922a827b15ac9f840a98c721894128821f03c102860bc80a906160c0c7ee40818d4603640cd80a102fa252420c407b8d1e19fc0ce82a28037006c0408a9b00f62c0a09ac291026a0bfc1888fae8103006c20b8081149504d63f4829081b70a8415b8e7e80b7145c4c5898f126a21d49c880db00b502ee94f8018807b129400c93bb006a04f431287fd100608ac01e8025019e433c6c68563093e07bc09a80bb0e1e1a9c0df81cd043208dc2304135807a006409e8625004a363424f81ef0d4e433c2b193bb0452033c115862b094a00d435c8d4f06c604d438981dd0996022c97d93ac826b02ec00c403d893e04d401a84cb007904d609e81530d4e08ac3158019006a1ae424f81f9099620e41e590ad0269054e24f813d003208ac94f87fd277600d411484cb079607dc0e081a104220a0c2088292827b08ac09e406d80da0a9a09ec4cb02a600d40f686db04f21b7424f801927761ae41f883cb027a128c114871704261c6410583b3253e353c14986a7007242b213cc49f0e6600620a9c49f003207bc0f6870f004a13b485d82290e261c4400c93bb006a132c03093050306082c2b5858302a509367658ecf05e23b220f6c49f003200d435c8279099608ac2518229007a09340f6883b079604f409a929f0d4e42b2126d3bb006a20fc126867f104a00e41e58135253e082c1d9828105274bec11b42818ca646ec2b284ce84f3437c1308827107d09b63eb81588413001c5418ae918f230b409c877f18ea161c85d8c768407001c09d8c3919561adc549409b99721edc04d411182223aca047c2b9011e0c241878d8a812f025c4188208812f20c4101809706e1080e0bf8a4a812f0c7c111831f04062a0452f827914b2197455285e90c8a025c6c690bb15462a6427e861318062a1a04bca59154a0624350801927e6025a101c203063e088c52f4203840605fc00c822f006a19741368a591b1a12041f78025253e0a02136c20302fe08bc01a801914b22a8c240826d153242ec012929f27e60a062d48a9e84db1dec52c81e3035e16b49398a7882ff08a418f414ba64a4f5c549412398fa10a457d402f805e34b4699830b1a4d00be091802f1bd5048e18483151bed000600081231a5a0bc4693412385fa0bcc6f540bb803a048c0bf80bb029610e4407859282ff048c136880f02960a0417e817e84db09b417e829285730ae4047417f861e3cf2056c0ad02fe018215ccd2706063472021c04309c5014e030801925aa014c027808b06c5010e02182fd05ee3bc2159c3fb0f6a4c120a9c2b3268646ac154852902a50ad623384651a190ace1da83751a160f6a136c26d1e3103260648c4114bd0a9e7618eaf05fe3a5213bc27721150a663b1829905fe0c447d44299a05a0bdc7ee40bb81760a0214bc713009e06ca13bc2771e060c54817427785fe0bf4798401d854e007417e827685273e9477d830f20350a46819909105ee3f8a142cf3721220c3c7f142838d6a17bc35281f885033b2476282f71d9d09de17b8eec84eb201c42080fb01d20dc43e08c4b199e035c2b6427383ea11ac0fc40f581ea1f1a135c26b1e6a202c78d426b901239f2043c26b010e0c5417e8de0810f021c77d82ff1e39021e13982ff010d09ce4078f0284db3bec17b8ee684d73efc839880920f107e60fa81f92156068200ec01d1e0509163a7816e82632b945408b87026231ba120cdbf239a0f1a032c6a500c908c619c813a838716bc0e140e1890203820b9c24500310236120801880470234011416f832e00620adc63102e5052e16a8aa114ba042453b413d800204f417882ff1bed04f66f582f51c6d04d61e5821307e1018e29a86a700c504be13d8b56819304a43f08c41176d01ae0358d8b1b460c2c6ca406b80d60c0c1888df680d738dc1838dea80b301640a5806b019104ae30286c48193) (ReplayFast.packedGroup 6 0xc114822b0032082c0cd929e802300b496389de800708a40d380110006008402e80190372003c4b2816e8043017400c81b9001e08ac01a81e903ae065c75b8021102600ca010c6a70159000e02e8019002206dc0dc804503fa081c11481a706c6088c01e822b006a00dc01086a7016e1b0c001805307962594133400383fa081c05b85a30a8206e402281b7034e0aec04e80fb06e21f04074818901ae11c40014021851e0064103802507960aec010827504ee00a442b879d05fa3cda01bc03d00ba00640fe8363045600d4130834f0f1e1fac3558813010e031c63740118996017400c8035002203340088025003200d42b58bb105650046008822b003200d401683f1001e25940cb40118452069c111822b003200d405a802d13be016c0068041009a4a7c353919f21764cb400891d5251604c4201803680230064115803513be4a7c353802d0022003c1f8806b04461ad412180d10eae1a5423481f081a300d44ef80f107e102d602e8019006a009405a856b019b01bc03040b5803200d4159801900df1d3c86f405d8032017402b806f0452069a019c019253e0d8c01987cd018d00ce00c929f03a631bc9f9803280df00f405a803500ba1c5c3898019040e015c36d86d90456088c1148363019a4a7c8cf90bb0f12095403740cd8032017402b83630452088c01e80b5006a1c5c38982070db61b64115809103aa03348cf90bb0f1201be75b928b00de04c416387cd06a103360668c6f27e609aa066c0c70f9a021c8778eb6818f2a749c78b64816b205c02ec0b5058202d4387802509da1b6411481a7006a017411190bb007a1b6c115878b0bce04c205ac6db007a006411580c7253e1b6405a81530f1200d406680f5063203ca066c0190f6e1e7465c83190269031e36c80c6816b1b6400c80350e3602d41158019006a013494f802d21b2159414c87b501e9031e00c8035016b0c4c01a8343007a0064877879d0f520a12037c9c30f82202c037848118dd00863d487970041029e053839c80f305fc03c40ad8a6e15ea051c0350146064c1328132814701a400c409582ba057c04a80ad0f6a3572041c0a30c16020c18a852481471bd414540938146024a056c0ad012a0c2c17f87ab202102b605687b3037902b684187ad208d024e9b2809320bd028e9b2830b05e240d2049c2ff202d02161268f4505fa3d2a040ca19063a1f7c683407f803201fc056836280ff1aa41ec405ba1c2038c1888307209d00a674b8f05205e40ac7f486ff00b5008e74282ad01b5008679983012061004e08a85030ba2004c01081a3004600a2032ccb702522d4c00582328077002c1c0813a807331745a993bb032200e48dd8cb30fce37bc0c7808102aa00ec23b8c9100ca2a4c2da8f99076e0f24255813b023e355a032cb5318ba00ec23b8c912776064401c91bb1966089c2558afb221e04ea01dd3bb032200e48dd8cb3010205545a98c5d031e37bc3f3803521123e540d385b5044e2a4a01cd3bb032200e45a980350d6a00ec04085d30b96173c6598a93195632a43528653010a036439a80c71e4900ee62e8155007632cc9dd819116a645bc4ae818f0b46019409d807f238a2a4a03fc5d90bb632ac28d8ca880cb12ac64883dd042900ee9dd819100fe08749dd81910076324462e813b2562024c63e403b80fe00ec0328154812701fc09d82271526028c0498154814717bc329807f19d213ec401813b044e2a4c5a981e30b4600e470f409396a6172c05a407f810a201c62e8b5315f6061c3288433012612b409d91ff00fe16dc2e5815480ff10cc328818723fe06ac2db810300fd024e62e8b5315f6061c01a8c7d2152037c64884ab027647fc8cd85b6810b46ec62e8b5308ee324401d815500ca2bec255823b027501965a984ab0276089c54980651956175465481c327110206040880701c902063218c5d0f9a2d4c01d89b1192100ee62e8b53277606440408cb300762bec32f84ab1b1a089c101408198ba2d4c9dd8191095604ec11d8afb044e46ec2e5820280cb16ac040405b8a2e1c8402d873a80870dbc00bc065000e010c54980e50cba1784042818b044e043411081df035e32cc0c4914d0cf6176c65586b50f1e1dcc04980cd00ea03bc06880dd02d6066400b84db23960cf4324895d024a474c4098869178e0aac7b840178496005c05140ef83c619140c493e5135622ac26d896104962dbc31a893e819b06bc0f186450312001c0e7889b02aa30e409288e8814706bc00380a3178e03bc0668649200a0a7c75c40ef87c63bdc14f8e72819b15342a49099200e3afc0dd82951fbd028e7b18f610a923b4a049c1af03c61acc322850f0bd203f40a791d30a5a22d445b88b909f6141c051888f12ae049c33988330b160b72042c00701ca19740218a930bc232ac0328cb31952137404982270ba6088408686c503be0cf433e895d024a474c07e80848127001c0328cb301ca19740218a930bc232ac35081c909ba16e40aa90c909fa1dec4aa8c0d12821ea416b4043800e019465980e50cba03340868189012632a40218cab1b1a055409c8c3881270724003806519660334086818901ca42ec65585bf031a055440987cb01261ec43af8c38819b072410e80070199024e06c86450125010e06c85bb0f62090200ec0430f3a0072032c0e51026001c032821d044e))) (q (q (ReplayFast.packedGroup 6 0x184047809708c609141398025001e007c35481a5050d000e00680030012004426580468023000c008800900324a7c265809680231ad400180090d4e132c00c806b04e5000e0048019004a006c0068003045200743a7801100de065c15484ed25f5007600c803d001200843a4801c8043094c3c5801c8037006c006c00d006d006e01280090ad615c400c8003045247548dd823504164d0a006c021004a0024002800d00320b04130806f04a603dc0a180310ade15c4409824f004e006c10581830102259413e849b215a0a3412882c88063007400c40278042001400c825301ee0b040a1806f04c20094004824f262e18c400e8571043642b4128803e804300242658047012e030c00c800d04a20b32006c005001a1d1a00dc2c121bd003600c81ad000a1274004800d0036025c00c82c100dd006e002849d001a19940048019253e030c054821f053613bc23180f1102a0a1c4b2400d800a127c0048019008e018401282c10ac215ac0c1809d22fa098419485c70b3e014a004c4cb001a006c00480210e16006440987170366003c013875501350086004808d00350036004801900421c4c0d9800f001a006c039824904a602e41338297011a00c411f8043000a02ec043849d09964b3408e8079243614ec04240438042006c00480190e2601cc0d9800f001a02e4012808d0446179c08f84cb0131008600d8009011a132c051401b803200240e380370452008429f811304264a7c02180c50d4e15cc2ea801b00d9008601b80190012071c10c83630042132c0e380a3052e07fc0454021801200640e38037043208a438584cb06c600640e3802100321c5c78081b3001e009a01bc067000900c60018094805700c4203402782de028a010c0910146013c97d81b30db605ba004c02b003200240608212801300ac08980210012001424e849b099600ac025805f0032009c01781bf1026013436486d7006e0d9408081db00ed009e00c8021099600240268027000a127402f823f00b2050c4328a15045d0166026825d0e2e0c141e68092804300ac012857117621c4c9498009000a127402f823f003208bc10980c110ca056c50a8665102a0fa404340098056006435a800304ba084c94f80c10d4e002405e80ce8013017c00c802b09964a7c001825d009602dc85d81db044600243c78021089603241bb8f508057132c02f801900b2020c001802b2176096c03f8223282602663858021010b0ddc06480848107017c02c8019000a025424e8083017e02940638231013200da063c0950032031c1b681e301121a7404c819f189243d41618cc2818f201c20380950032035c0f180890d3a067c87a88070dae210c10285c31989029604a80bf0106001424e849b0002017c5d1886304b60974002823f0032311c6438cdf16c6364c04c80a501ae078c45a836302fa22a435081fa814b0ac40bd8a15245e050c0a88181014902fe3a3800481070254002849d00be08bc03cc0190d92026403c405f807a127c0024059804a00ac00c80a3073a21941948059057a09fc041816321de4ec43a14059814607d402c805f0595016602c84f90bca0e2c877402b8032028c01586b504e61b040b1809a817b187c0ee40b7885e086203fc6a71b1a172c29a86532449014e55385b519a50006002809507520e9c00084cb0032014c0514001812a00142658025074e0ea400c805308ca119c00080b70abe01fa05dc09507d2204a04ac019009a001424f836d09020c1201ac0350129020e01a8082803b00d400e4085806a0212049c0350125000601a8000811f00d4047406b806a01aa036c03500d902de01a83ce814b00d405240b5806a02fa045c0350115028601a80a0812300d404840ad806a0612051c0350795027601a83fa812f00d44ef4061806a0182043c0350235011e01a83f0805f00d4236402b806a00ba013c08705fe0bc48204005806a0014013802b1691009e01a8005003211e423a8b63008e2d1c5a1802706da129487e87f7162a2d845ee81e7036a04645ab4087a0160c2c80e40779e9e0bfc7a2402d850e132c016407580ea3e5c3dd8f8280eb1e943d18f7e80bf00d40ec805f079501160af86c48063022466f402d806a0734016801100c100b601a81cd00224fc40f9813d0f9202fc2b785710e96032c10d802d00622044432849f004d00c601a81cd00221c3c09e81f30e961f2405f93f10ae2086c2b780cb02ee00b4039836f044a02049a1402d82ee089c8dd93428057006403b8262804710ac015802c803708a400d80bb2176011200dc019253e00f485d801b0046197401840238032060c01e90bb003601d40118031908200c2011c6b5011a206408580230c7218ac9044031817608a485d803080d34c2497a405d86de203440880ff0fee487c3c180570472016c3ef87d90fba4e0c0ac863f02aa02f411e405b81fe1e0c02b836f10221fdc02d8381231206a202dc0ff10220dbc2e092e9025d015e3c1800b03bd014e23193d30e65013601a8004808b072c5674043a5fa0942020c7bb0f5e3eea01ac069003200d405188108047008c742804108b63a02020c2af139100de0a68ba28067010c083402d82ca2d4a014c14718b9008604b8aac80231c3c03740038032000c02b805d006a0084008806f09960182008c0030d4a006402b8653045600d426580108043) (ReplayFast.packedGroup 5 0x4635e8002801f04840008ca88013000432986a5045a01442278008801b0004091400b8002005a004c6530d4a46ec02281690159000e00088110006204c3ee800880070004005804d01c2000a005c00100b6003400881950013000400d8cb700020dbc3fb800f00164e54414823d0092006c002880d00ae1a740f190b1024a25dc009925f00d20022009c001001e0124005801b000a015c0b8812f0cc20dbc3fb93950f96203400685a30b8e16c409b93810f0e00545fa8271003a05d4009400b8002006c00280ff001612ba007c001003600141b7880d0952017407f8145236a0e2c00785c104f500460088001026e006c03240118002006c00287cb001a03b4008801d0fbe095c08780210b4617342eb801f00ba003c15191b524521ef4057401f800221f400f836e8043000400680ed0f96004400e825710fa006c3ef810f06de20340b3801500ba007e075823d09520124000801b000a007c5d18cad2162042445c916704d1007e00080570c7e06d49b68154803b000400d800506de00340268003004603ac2548cb7027601240b890b1025e22d487a90cb0d02043a008c001001a03b400d80050f960dbc35c880d02fa01ec02e80eb0952012465b813b02e242c409788b500aa432c84b810e801b0004369800d003616f465b400d80360034008401b8002096200ac7dd0fb2056490f868f0029006600083be80230014007c001035200ec07f400d80020dbc6a18810801305541369382800b00045a9400380520006000800d000a127402f8003044a00641ce836d10d60d9c265800900e20582004c001004a0034007801901aa15546654001801a00240078001000a0044347869102e600ba008c05f001a003c0018117000a126c24e801106da058442381d102e202245128cc4801f0024001800f14ca1c145d8838902be02aa008c00d014e000a007c00f001a000c00c80350099003e02f800900060064012853f252615ac1c4800f0022006c0e687df06c60034001822510d60024006801901720db40c480748037002494980250ae2000c2b787130096089400c831d0562027c0d28eef02ee0772008c00d006d003e0018009004a15bc94985610ae2003400283e907b2119423381171cbe034c40a802a801300342658008801b08ac00140098032001404a827d0012003c2f78011001a0092008c005012a003c2f78009003209f40238463018609cc35480f9050d003e004800f008e03c4371800508c60064026805f012a000c112828702ae057c97c80a1059a0a245b580b30081003e0048019000a025413e8025176202d4006c2b5005a0a72004c005012a09f400182250032)) (q (ReplayFast.packedGroup 4 0x3c01b80090952009c00a801f005e271c011401d800a00c432d85e1000a00c411080050062089c0008007004a00b400b801d005e15e4011401d800a007401840058002001c01c802b000a00b409493bb003600cc00781c3006a00bc35385cb004100e601c8033800a00b4000800700461adc0194039800a00b400080070046003c24180170952005435b80e7004a50a40174033a1760092002c001000e085c10e84ab0002001c00b81b107fe4eec00d800d002600540f290bb004a0a942c086a525e200bc1bc80228003000c002884f0002006a00ec65b003900069dd8000806304b401840098d4a45340044001800200ca01bc001007100d6000820280630004549402f80020552016c001027500ae0008c7c8053000465b4027800232ca012c0011955008e0008c3880430004095401d803a42fa00fc5d30d4e14d486786230b3a03f40a491d30aea10b445a401d829e46ba00dc0010321004e000801316a60004009800f0006088454985c5277632ec3268735003607940a58c39043a2bec09c807d02aa00746c685cb0c46018c74e813f21b50076000807d0b6e32ac06c85bb25d632cc4438889115225040fd928d0a3d004e4278012803712ac00d80071691006e2558014802f000457d401580023242009c00700222d9400393bb16c5) (q (ReplayFast.packedGroup 2 0x3c00f8025002600b49dd801b000a00c400c800d044e005a006c007004e0714a1a833d001a257425481250162005200fc01d0026000400380050062003c9dd801b006e008401587f1005a00040038227002e06bc3268009004e17a400f920504be00ba010c01d002600b40008007000a00c41138017035e) (ReplayFast.packedGroup 1 0x400380110052002c001801d002600140188001000e00dc0068227001100360008007003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31095 : (runProg 6 (evenMask 217) (s31095,get4 s31095 0) p31095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3212 := (m.upC 62 0 [63, 60, 58] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h80 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3042 107),Z7535,(R u1 Z3 1)⟩,⟨(R Z697 u16 16),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1362,(R (R Z5441 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2201,(R Z6496 u92 92),Z2201,Z2201⟩⟩,⟨⟨Z161,Z3382,Z7778,Z161⟩,⟨Z971,(R (R Z4836 u62 62) u126 126),Z971,Z971⟩,⟨Z1536,(R (R Z5685 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u109 Z2317 109),(R Z6783 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z308,Z3574,Z308,Z308⟩,⟨Z1105,(R (R Z5027 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u43 Z1793 43),(R Z5992 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z6965,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z466,Z3764,Z466,Z466⟩,⟨Z1222,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1222,Z1222⟩,⟨Z2000,Z6226,Z2000,Z2000⟩,⟨Z2802,Z7234,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3119 45),Z7599,(R u65 Z29 65)⟩,⟨(R u80 Z812 80),Z4588,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1419,Z5496,Z1419,Z1419⟩,⟨(R u107 Z2227 107),(R Z6554 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z185,Z3436,(R Z7846 u116 116),Z185⟩,⟨Z998,Z4886,Z998,Z998⟩,⟨(R u95 Z1604 95),Z5753,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 Z2336 45),(R Z6839 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3602,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1128,(R Z5085 u78 78),Z1128,Z1128⟩,⟨Z1876,Z6048,Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z7002,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z3842,Z505,Z505⟩,⟨Z1276,(R (R Z5301 u62 62) u126 126),Z1276,Z1276⟩,⟨Z2048,(R Z6332 u116 116),Z2048,Z2048⟩,⟨(R u56 Z2847 56),(R Z7406 u116 116),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u56 Z3269 56) 64),(R Z7648 u92 92),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4724 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1438,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1438,Z1438⟩,⟨(R u43 Z2244 43),Z6630,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3489,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1027,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1027,Z1027⟩,⟨(R u64 Z1640 64),(R (R Z5809 u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u80 Z2476 80),Z6872,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z377 u16 16),Z3654,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1145,(R Z5124 u78 78),Z1145,Z1145⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z7086,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3886,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1314,Z5358,Z1314,Z1314⟩,⟨(R u56 Z2066 56),Z6386,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2911 49),Z7435,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,(R Z7688 u92 92),(R u1 Z101 1)⟩,⟨Z927,(R Z4785 u87 87),Z927,Z927⟩,⟨Z1497,(R (R Z5623 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2276 107),Z6694,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z270,Z3524,Z270,Z270⟩,⟨Z1088,Z4982,Z1088,Z1088⟩,⟨Z1754,(R (R Z5868 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z395,Z3710,Z395,Z395⟩,⟨Z1201,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z1979,Z6164,Z1979,Z1979⟩,⟨(R u56 Z2750 56),Z7155,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z615 u92 92),Z4120,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R Z2099 u120 120),Z6440,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2992,(R Z7479 u116 116),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3063 64),Z7561,(R u1 Z16 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z4463 u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1383 u31 31),(R (R Z5452 u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2205,(R Z6514 u116 116),Z2205,Z2205⟩⟩,⟨⟨Z166,Z3394,Z7785,Z166⟩,⟨(R Z985 u87 87),Z4849,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1545 u62 62),(R (R Z5705 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2322 109),Z6797,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z320,Z3582,Z320,Z320⟩,⟨Z1109,Z5044,Z1109,Z1109⟩,⟨(R u107 Z1827 107),Z6006,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6969,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z472,Z3793,Z472,Z472⟩,⟨Z1244,Z5255,Z1244,Z1244⟩,⟨Z2021,Z6300,Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R Z7248 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3147 109),Z7603,(R u65 Z34 65)⟩,⟨(R u80 Z822 80),Z4620,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1423,(R (R Z5508 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R Z6562 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z189,Z3452,Z189,Z189⟩,⟨Z1002,Z4897,Z1002,Z1002⟩,⟨(R u95 Z1611 95),(R (R Z5759 u62 62) u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2360 109),(R Z6845 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z353,Z3615,Z353,Z353⟩,⟨Z1133,(R Z5090 u78 78),Z1133,Z1133⟩,⟨(R Z1886 u116 116),Z6056,(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u113 Z2612 113),Z7006,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3849,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1286,Z5317,Z1286,Z1286⟩,⟨(R u56 Z2052 56),Z6340,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7417,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u56 Z3273 56) 64),(R Z7655 u116 116),(R u65 Z66 65)⟩,⟨Z894,Z4748,Z894,Z894⟩,⟨Z1474,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1474,Z1474⟩,⟨(R u43 Z2248 43),(R Z6654 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z4938 u87 87),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u95 (R u80 Z1654 80) 95),(R (R Z5826 u62 62) u126 126),(R u95 (R u80 Z1654 80) 95),(R u95 (R u80 Z1654 80) 95)⟩,⟨(R u49 Z2491 49),Z6888,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3671,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1151,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1151,Z1151⟩,⟨Z1956,Z6124,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7107,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,Z4016,Z579,Z579⟩,⟨Z1318,Z5377,Z1318,Z1318⟩,⟨Z2076,Z6402,Z2076,Z2076⟩,⟨Z2942,(R Z7444 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z7701,(R u65 Z118 65)⟩,⟨Z932,Z4796,Z932,Z932⟩,⟨(R u95 Z1506 95),Z5640,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2300 45),Z6719,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z283,Z3546,Z283,Z283⟩,⟨Z1093,Z4992,Z1093,Z1093⟩,⟨Z1770,Z5918,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6937,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3716,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1206,(R Z5194 u87 87),Z1206,Z1206⟩,⟨Z1984,Z6182,Z1984,Z1984⟩,⟨(R (R Z2781 u120 120) u126 126),Z7190,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z637 45),Z4227,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1342,Z5411,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6456 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2996,Z7497,Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3099 u116 116) u128 128),Z7572,(R u65 Z21 65)⟩,⟨(R u95 (R u80 Z756 80) 95),Z4512,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨(R u95 Z1399 95),(R (R Z5479 u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2214 43),Z6524,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z174,Z3405,Z7791,Z174⟩,⟨Z990,Z4865,Z990,Z990⟩,⟨(R Z1567 u126 126),(R (R Z5715 u62 62) u126 126),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z324,Z3589,Z324,Z324⟩,⟨Z1113,(R (R Z5056 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1841,(R Z6012 u116 116),Z1841,Z1841⟩,⟨(R u113 Z2554 113),Z6978,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z3800,Z483,Z483⟩,⟨(R (R Z1252 u87 87) u120 120),Z5271,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2032,(R Z6310 u92 92),Z2032,Z2032⟩,⟨(R (R Z2838 u87 87) u120 120),Z7261,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,(R Z7624 u116 116),(R u1 Z38 1)⟩,⟨(R u80 (R Z826 u78 78) 80),(R (R Z4668 u62 62) u126 126),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1427,(R Z5532 u87 87),Z1427,Z1427⟩,⟨(R u107 Z2236 107),Z6580,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z193,Z3458,Z193,Z193⟩,⟨Z1006,(R Z4905 u78 78),Z1006,Z1006⟩,⟨(R u95 (R Z1620 u87 87) 95),Z5774,(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6852,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z359,Z3620,Z359,Z359⟩,⟨Z1137,(R (R Z5102 u78 78) u87 87),Z1137,Z1137⟩,⟨(R u45 Z1892 45),(R Z6084 u116 116),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R Z7027 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3868,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1305,(R Z5333 u87 87),Z1305,Z1305⟩,⟨(R u56 Z2057 56),Z6356,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7423,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3283 64),Z7669,(R u65 Z70 65)⟩,⟨Z907,(R Z4756 u78 78),Z907,Z907⟩,⟨(R Z1487 u31 31),Z5590,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u43 Z2252 43),Z6666,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z247,Z3503,Z247,Z247⟩,⟨Z1056,Z4951,Z1056,Z1056⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5841 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),Z6895,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3680,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1158,(R Z5152 u78 78),Z1158,Z1158⟩,⟨Z1964,Z6134,Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z7115,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4059,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1322,Z5387,Z1322,Z1322⟩,⟨Z2082,Z6414,Z2082,Z2082⟩,⟨Z2970,(R Z7451 u92 92),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R Z7735 u92 92),(R u65 Z130 65)⟩,⟨Z941,(R (R Z4811 u62 62) u126 126),Z941,Z941⟩,⟨Z1520,(R (R Z5652 u62 62) u126 126),Z1520,Z1520⟩,⟨(R u45 Z2308 45),Z6727,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3555,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1097,Z5003,Z1097,Z1097⟩,⟨Z1778,Z5960,Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z6943,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3735,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u56 Z1210 56),(R (R Z5206 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1989,(R Z6196 u92 92),Z1989,Z1989⟩,⟨(R Z2785 u126 126),Z7199,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4266,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1352,(R Z5419 u87 87),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6468,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),Z7508,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3103 u92 92) u116 116) u128 128),Z7579,(R u65 Z25 65)⟩,⟨(R u80 Z808 80),Z4560,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1414,(R (R Z5486 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u43 Z2223 43),(R Z6546 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z179,Z3420,Z7837,Z179⟩,⟨Z994,(R (R Z4874 u62 62) u126 126),Z994,Z994⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5741 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2330 45),(R Z6819 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z335,Z3595,Z335,Z335⟩,⟨Z1124,(R Z5076 u78 78),Z1124,Z1124⟩,⟨Z1856,Z6022,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6992 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3816,Z489,Z489⟩,⟨Z1257,(R (R Z5290 u62 62) u126 126),Z1257,Z1257⟩,⟨Z2041,Z6324,Z2041,Z2041⟩,⟨(R u56 Z2843 56),Z7281,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u95 Z3250 95),Z7634,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4702 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1432,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1432,Z1432⟩,⟨(R u107 Z2240 107),Z6588,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3464,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1014,(R Z4909 u78 78),Z1014,Z1014⟩,⟨(R u95 (R Z1624 u87 87) 95),Z5782,(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6866,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z366,Z3637,Z366,Z366⟩,⟨Z1141,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1141,Z1141⟩,⟨(R u109 Z1925 109),Z6102,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2647 56),Z7032,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3882,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1309,Z5343,Z1309,Z1309⟩,⟨(R u56 Z2061 56),Z6374,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R Z7429 u116 116),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,(R Z7678 u116 116),(R u1 Z89 1)⟩,⟨Z922,(R (R (R Z4766 u62 62) u78 78) u126 126),Z922,Z922⟩,⟨(R Z1492 u31 31),(R (R Z5606 u62 62) u126 126),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u107 Z2272 107),(R Z6680 u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z262,Z3517,Z262,Z262⟩,⟨Z1065,Z4963,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5855 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z391,Z3686,Z391,Z391⟩,⟨Z1167,(R Z5169 u78 78),Z1167,Z1167⟩,⟨Z1969,Z6154,Z1969,Z1969⟩,⟨(R u113 Z2726 113),Z7139,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z592 80),Z4088,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1326,(R (R Z5395 u62 62) u126 126),Z1326,Z1326⟩,⟨Z2090,(R Z6430 u116 116),Z2090,Z2090⟩,⟨Z2976,Z7458,Z2976,Z2976⟩⟩⟩,⟨⟨⟨Z148,Z3372,(R Z7739 u92 92),Z148⟩,⟨Z958,(R (R (R Z4824 u62 62) u87 87) u126 126),Z958,Z958⟩,⟨Z1527,Z5665,Z1527,Z1527⟩,⟨(R u45 Z2312 45),Z6742,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3563,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1101,Z5018,Z1101,Z1101⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨Z2522,Z6959,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3759,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1218,Z5214,Z1218,Z1218⟩,⟨Z1993,Z6212,Z1993,Z1993⟩,⟨(R u56 Z2793 56),Z7227,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z692 u16 16),Z4338,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1356 u92 92),(R Z5425 u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2174,Z6480,Z2174,Z2174⟩,⟨(R u107 Z3033 107),(R Z7527 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3044 107),Z7536,(R u1 Z8 1)⟩,⟨Z724,Z4422,Z724,Z724⟩,⟨Z1364,Z5443,Z1364,Z1364⟩,⟨Z2202,Z6498,Z2202,Z2202⟩⟩,⟨⟨Z162,Z3388,(R Z7782 u116 116),Z162⟩,⟨Z982,Z4839,Z982,Z982⟩,⟨Z1540,(R (R Z5691 u62 62) u126 126),Z1540,Z1540⟩,⟨(R u109 Z2319 109),Z6784,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z309,Z3575,Z309,Z309⟩,⟨Z1106,Z5028,Z1106,Z1106⟩,⟨(R u107 Z1815 107),Z5994,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z6966 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z469,Z3765,Z469,Z469⟩,⟨Z1238,(R Z5234 u87 87),Z1238,Z1238⟩,⟨Z2017,Z6294,Z2017,Z2017⟩,⟨Z2807,Z7235,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3121 45),(R Z7600 u116 116),(R u65 Z30 65)⟩,⟨(R u80 Z813 80),Z4592,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1420,(R (R Z5497 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z6556 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z186,Z3437,Z7849,Z186⟩,⟨Z999,(R (R Z4887 u62 62) u126 126),Z999,Z999⟩,⟨(R u95 Z1605 95),Z5754,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 Z2338 45),(R Z6842 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3603,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1130,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1130,Z1130⟩,⟨Z1881,Z6050,Z1881,Z1881⟩,⟨(R u49 Z2588 49),Z7003,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3843,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1278,(R (R Z5305 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2049,Z6334,Z2049,Z2049⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7411,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3270 64),(R Z7649 u92 92),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4730 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1439,(R Z5571 u87 87),Z1439,Z1439⟩,⟨(R u43 Z2245 43),(R Z6634 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3491,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1036 u92 92),Z4926,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u64 Z1643 64),(R (R Z5814 u62 62) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u80 Z2479 80),(R Z6874 u116 116),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z378 u16 16),Z3656,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1146,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1146,Z1146⟩,⟨Z1950,Z6116,Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z7091,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z559,(R (R Z3966 u62 62) u126 126),Z559,Z559⟩,⟨Z1315,(R (R Z5361 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2067,Z6390,Z2067,Z2067⟩,⟨(R u113 Z2924 113),Z7438,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,(R Z7691 u92 92),(R u65 Z115 65)⟩,⟨Z929,Z4790,Z929,Z929⟩,⟨(R u95 Z1503 95),Z5629,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u107 Z2277 107),Z6702,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z272,Z3525,Z272,Z272⟩,⟨(R Z1089 u87 87),Z4988,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,(R (R Z5872 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6933,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3712,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1202,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1202,Z1202⟩,⟨Z1981,Z6174,Z1981,Z1981⟩,⟨(R Z2759 u62 62),Z7160,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4168 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1339,(R (R Z5406 u62 62) u126 126),Z1339,Z1339⟩,⟨(R Z2100 u120 120),Z6442,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2993 u126 126),Z7483,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3065 64),(R Z7568 u92 92),(R u1 Z18 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z4464 u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1385 u31 31),(R (R Z5462 u62 62) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2206,(R Z6516 u116 116),Z2206,Z2206⟩⟩,⟨⟨Z167,Z3395,(R Z7787 u116 116),Z167⟩,⟨Z986,(R (R Z4857 u62 62) u126 126),Z986,Z986⟩,⟨Z1547,(R (R Z5707 u62 62) u126 126),Z1547,Z1547⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z321,Z3583,Z321,Z321⟩,⟨Z1110,(R (R Z5045 u62 62) u126 126),Z1110,Z1110⟩,⟨(R u107 Z1828 107),Z6007,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6973,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3794,Z475,Z475⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5256 u62 62) u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7251 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3150 109),Z7614,Z35⟩,⟨(R u80 Z823 80),Z4628,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1424,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1424,Z1424⟩,⟨(R u107 Z2233 107),Z6574,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z190,Z3454,Z190,Z190⟩,⟨Z1003,(R (R Z4901 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u95 Z1614 95),(R (R Z5766 u62 62) u126 126),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2382,Z6849,Z2382,Z2382⟩⟩,⟨⟨Z354,Z3616,Z354,Z354⟩,⟨Z1134,(R Z5091 u78 78),Z1134,Z1134⟩,⟨(R Z1887 u116 116),(R Z6064 u92 92),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u113 Z2613 113),Z7007,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3854,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1301,Z5319,Z1301,Z1301⟩,⟨Z2053,Z6342,Z2053,Z2053⟩,⟨(R u56 Z2852 56),(R Z7418 u116 116),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3274 64),Z7656,(R u65 Z67 65)⟩,⟨Z904,(R (R Z4749 u62 62) u126 126),Z904,Z904⟩,⟨Z1475,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1475,Z1475⟩,⟨(R u43 Z2249 43),(R Z6656 u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1040 u92 92) u116 116),Z4946,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨(R u95 (R u80 Z1659 80) 95),(R (R Z5830 u62 62) u126 126),(R u95 (R u80 Z1659 80) 95),(R u95 (R u80 Z1659 80) 95)⟩,⟨(R u49 Z2492 49),Z6889,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z382,Z3672,Z382,Z382⟩,⟨Z1152,(R Z5148 u78 78),Z1152,Z1152⟩,⟨Z1959,Z6126,Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7109,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z581,Z4020,Z581,Z581⟩,⟨Z1319,Z5379,Z1319,Z1319⟩,⟨Z2077,Z6404,Z2077,Z2077⟩,⟨Z2946,(R Z7447 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,Z7702,(R u65 Z126 65)⟩,⟨Z933,(R (R Z4797 u62 62) u126 126),Z933,Z933⟩,⟨(R u95 Z1507 95),(R (R Z5641 u62 62) u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2301 45),Z6722,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z286,Z3547,Z286,Z286⟩,⟨(R Z1094 u87 87),Z4996,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1772,Z5943,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6940,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z402,Z3719,Z402,Z402⟩,⟨Z1207,Z5198,Z1207,Z1207⟩,⟨Z1985,Z6188,Z1985,Z1985⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7192 u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4246 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1343,(R (R Z5415 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6458,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2997 u126 126),(R Z7502 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3100 u92 92) u116 116) u128 128),(R Z7573 u116 116),(R u65 Z22 65)⟩,⟨(R u95 (R u80 Z758 80) 95),(R (R Z4546 u62 62) u126 126),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨(R u95 Z1403 95),Z5481,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2216 43),Z6526,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z175,Z3412,Z7792,Z175⟩,⟨Z991,(R (R Z4866 u62 62) u126 126),Z991,Z991⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5723 u62 62) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 Z2327 109),Z6812,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z326,Z3591,Z326,Z326⟩,⟨Z1114,(R Z5070 u78 78),Z1114,Z1114⟩,⟨Z1849,Z6014,Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z6979,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,⟨(R Z1253 u120 120),Z5272,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2034,(R Z6312 u92 92),Z2034,Z2034⟩,⟨(R Z2839 u87 87),Z7262,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3212 64),Z7627,(R u1 Z39 1)⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R Z4686 u62 62) u126 126),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1429,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1429,Z1429⟩,⟨(R u107 Z2237 107),(R Z6582 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z194,Z3460,Z194,Z194⟩,⟨Z1007,(R Z4906 u78 78),Z1007,Z1007⟩,⟨(R u95 Z1621 95),(R (R Z5777 u62 62) u126 126),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6853,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z360,Z3632,Z360,Z360⟩,⟨Z1138,(R (R Z5105 u78 78) u87 87),Z1138,Z1138⟩,⟨Z1913,Z6086,Z1913,Z1913⟩,⟨(R Z2626 u116 116),(R Z7028 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u43 Z528 43),Z3875,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1306,(R Z5335 u87 87),Z1306,Z1306⟩,⟨Z2058,Z6358,Z2058,Z2058⟩,⟨(R u56 Z2856 56),(R Z7424 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u56 Z3284 56) 64),(R Z7673 u116 116),(R u65 Z71 65)⟩,⟨Z908,(R Z4757 u78 78),Z908,Z908⟩,⟨(R Z1488 u31 31),Z5595,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u107 Z2269 107),(R Z6674 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z249,Z3505,Z249,Z249⟩,⟨Z1057,(R Z4952 u87 87),Z1057,Z1057⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5845 u62 62) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2500 49),Z6898,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3682,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1160,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨Z1965,Z6136,Z1965,Z1965⟩,⟨(R u113 Z2719 113),Z7119,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z589,Z4060,Z589,Z589⟩,⟨Z1323,(R (R Z5388 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2084,Z6416,Z2084,Z2084⟩,⟨(R Z2971 u62 62),Z7455,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z139,Z3353,(R (R Z7736 u92 92) u116 116),Z139⟩,⟨Z942,(R Z4816 u87 87),Z942,Z942⟩,⟨Z1522,(R (R Z5661 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 Z2309 45),Z6728,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3557,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1098,(R (R Z5010 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1779,Z5962,Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z6947,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z429,Z3739,Z429,Z429⟩,⟨(R u56 Z1211 56),Z5207,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1990,Z6198,Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),Z7200,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z676,Z4280,Z676,Z676⟩,⟨Z1353,(R Z5420 u87 87),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6472,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),Z7513,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3104 u92 92) u116 116) u128 128),(R Z7588 u92 92),(R u65 Z26 65)⟩,⟨(R u80 Z809 80),(R (R Z4581 u62 62) u126 126),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1415,Z5487,Z1415,Z1415⟩,⟨(R u43 Z2224 43),(R Z6548 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z181,Z3432,Z7840,Z181⟩,⟨Z995,Z4875,Z995,Z995⟩,⟨(R u95 Z1599 95),(R (R Z5745 u62 62) u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2331 45),Z6820,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z344,Z3598,Z344,Z344⟩,⟨Z1125,(R Z5077 u78 78),Z1125,Z1125⟩,⟨Z1858,Z6032,Z1858,Z1858⟩,⟨(R Z2574 u116 116),(R (R Z6996 u92 92) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,⟨Z1266,Z5295,Z1266,Z1266⟩,⟨Z2043,Z6326,Z2043,Z2043⟩,⟨(R u56 Z2844 56),Z7399,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u95 Z3252 95),Z7637,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4703 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1433,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2241 107),Z6590,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3465,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1016,(R Z4910 u78 78),Z1016,Z1016⟩,⟨Z1625,(R (R Z5786 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6869 u116 116),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z369,Z3639,Z369,Z369⟩,⟨Z1142,(R Z5115 u78 78),Z1142,Z1142⟩,⟨(R u109 Z1930 109),Z6104,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,Z7050,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z547 107),Z3883,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1310,Z5349,Z1310,Z1310⟩,⟨Z2062,Z6380,Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7430,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,(R Z7679 u116 116),(R u1 Z91 1)⟩,⟨Z923,(R Z4767 u78 78),Z923,Z923⟩,⟨(R u95 Z1493 95),Z5614,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u107 Z2273 107),(R Z6682 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z263,Z3519,Z263,Z263⟩,⟨Z1067,(R (R Z4964 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1731,(R (R Z5860 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6908,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3688,Z392,Z392⟩,⟨(R Z1169 u31 31),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1972,Z6158,Z1972,Z1972⟩,⟨Z2731,(R Z7140 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z596 80),Z4100,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1327,Z5398,Z1327,Z1327⟩,⟨Z2093,(R Z6432 u116 116),Z2093,Z2093⟩,⟨Z2986,Z7459,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z158,Z3375,(R Z7756 u92 92),Z158⟩,⟨Z959,(R Z4825 u87 87),Z959,Z959⟩,⟨Z1530,Z5669,Z1530,Z1530⟩,⟨(R u109 Z2314 109),Z6745,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3566,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1102,(R (R Z5019 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1784,Z5984,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R Z6961 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨(R u56 Z1219 56),Z5217,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1994,(R Z6214 u116 116),Z1994,Z1994⟩,⟨(R u56 Z2795 56),(R Z7228 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4364 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1357 u92 92),(R Z5428 u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,Z6484,Z2175,Z2175⟩,⟨(R u107 Z3035 107),Z7532,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3045 107),Z7549,(R u1 Z9 1)⟩,⟨(R Z746 u16 16),(R (R Z4461 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1381 u31 31),Z5446,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2203,Z6500,Z2203,Z2203⟩⟩,⟨⟨Z164,Z3392,Z7783,Z164⟩,⟨(R Z983 u87 87),Z4846,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1541 u62 62),(R (R Z5696 u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2320 109),(R Z6788 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z310,Z3578,Z310,Z310⟩,⟨Z1107,(R (R Z5034 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u107 Z1818 107),Z6002,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6967,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z470,Z3769,Z470,Z470⟩,⟨Z1239,Z5244,Z1239,Z1239⟩,⟨Z2018,Z6296,Z2018,Z2018⟩,⟨Z2827,Z7239,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3143 109),Z7601,(R u65 Z31 65)⟩,⟨(R u80 Z820 80),Z4600,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1421,(R (R Z5501 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z6558 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z187,Z3439,Z187,Z187⟩,⟨Z1000,(R (R Z4892 u62 62) u126 126),Z1000,Z1000⟩,⟨(R u95 Z1608 95),Z5755,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2356 109),(R (R Z6843 u92 92) u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3613,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1131,(R (R Z5088 u78 78) u87 87),Z1131,Z1131⟩,⟨(R Z1884 u116 116),Z6052,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u49 Z2590 49),(R Z7004 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3845,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1279,(R (R Z5310 u62 62) u126 126),Z1279,Z1279⟩,⟨Z2050,Z6336,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7413 u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3271 64),Z7653,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4732 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1466,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z6638,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1037 u92 92) u116 116),Z4934,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z5816 u62 62) u126 126),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R Z2482 u128 128),Z6886,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),Z3660,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1147,(R Z5135 u78 78),Z1147,Z1147⟩,⟨Z1953,Z6118,Z1953,Z1953⟩,⟨(R u49 Z2699 49),Z7095,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z565,Z3988,Z565,Z565⟩,⟨Z1316,(R (R Z5371 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u56 Z2068 56),Z6392,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2928 113),Z7441,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R Z7694 u92 92),(R u65 Z116 65)⟩,⟨Z930,Z4792,Z930,Z930⟩,⟨(R u95 Z1504 95),(R (R Z5630 u62 62) u126 126),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u107 Z2278 107),Z6713,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z276,Z3540,Z276,Z276⟩,⟨(R Z1090 u87 87),(R (R Z4989 u62 62) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,Z5899,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6934,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3713,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1204,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1204,Z1204⟩,⟨Z1982,Z6176,Z1982,Z1982⟩,⟨Z2770,Z7161,Z2770,Z2770⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1340,Z5409,Z1340,Z1340⟩,⟨(R Z2101 u120 120),Z6452,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2994 u126 126),Z7484,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3067,Z7569,(R u65 Z19 65)⟩,⟨(R u80 Z751 80),(R (R Z4506 u62 62) u126 126),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1386 u31 31),Z5465,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u43 Z2212 43),Z6518,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z172,Z3399,(R Z7788 u116 116),Z172⟩,⟨(R Z988 u87 87),Z4859,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1550,Z5708,Z1550,Z1550⟩,⟨(R u109 Z2324 109),(R Z6801 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z322,Z3585,Z322,Z322⟩,⟨Z1111,(R (R Z5049 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6975,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z477,Z3797,Z477,Z477⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5266 u62 62) u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2025,Z6304,Z2025,Z2025⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7255 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3151 109),Z7619,(R u1 Z36 1)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z4644 u62 62) u126 126),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1425,(R Z5522 u87 87),Z1425,Z1425⟩,⟨(R u107 Z2234 107),Z6576,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z191,Z3455,Z191,Z191⟩,⟨Z1004,(R (R Z4903 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u95 Z1617 95),Z5769,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6850,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z356,Z3617,Z356,Z356⟩,⟨Z1135,(R Z5099 u78 78),Z1135,Z1135⟩,⟨(R Z1888 u116 116),Z6066,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u113 Z2614 113),Z7018,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1302,(R (R Z5325 u62 62) u126 126),Z1302,Z1302⟩,⟨(R u56 Z2055 56),Z6350,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2853 56),Z7419,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u56 Z3281 56) 64),Z7657,(R u65 Z68 65)⟩,⟨Z905,(R Z4751 u78 78),Z905,Z905⟩,⟨Z1483,Z5587,Z1483,Z1483⟩,⟨(R u43 Z2250 43),Z6662,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1041 u92 92) u116 116),Z4949,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u80 Z1665 80),(R (R Z5835 u62 62) u126 126),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 Z2495 49),(R Z6891 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z383,Z3675,Z383,Z383⟩,⟨Z1154,(R Z5150 u78 78),Z1154,Z1154⟩,⟨Z1962,(R Z6130 u92 92),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7112,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4042 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1320,(R (R Z5380 u62 62) u126 126),Z1320,Z1320⟩,⟨Z2079,Z6406,Z2079,Z2079⟩,⟨Z2962,(R (R Z7448 u92 92) u116 116),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,Z7703,(R u65 Z127 65)⟩,⟨Z934,Z4798,Z934,Z934⟩,⟨Z1517,(R (R Z5645 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2306 45),Z6725,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z289,Z3550,Z289,Z289⟩,⟨Z1095,Z4999,Z1095,Z1095⟩,⟨Z1774,Z5956,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z6941 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3721,Z406,Z406⟩,⟨(R u56 Z1208 56),Z5201,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1986,Z6190,Z1986,Z1986⟩,⟨(R Z2783 u120 120),Z7193,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4248 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1350,Z5416,Z1350,Z1350⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6460,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2998 u126 126),Z7503,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3101 u92 92) u128 128),Z7574,(R u65 Z23 65)⟩,⟨(R u95 Z764 95),(R (R Z4548 u62 62) u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1404 95),Z5482,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2218 43),(R Z6534 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z177,Z3415,(R Z7833 u116 116),Z177⟩,⟨Z992,Z4871,Z992,Z992⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z5730 u62 62) u126 126),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 Z2328 109),(R Z6813 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z330,Z3593,Z330,Z330⟩,⟨Z1115,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z1850,Z6018,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z3811,Z485,Z485⟩,⟨Z1254,(R (R Z5275 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2035,Z6314,Z2035,Z2035⟩,⟨(R u56 Z2841 56),Z7263,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3213 64),Z7628,(R u1 Z40 1)⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R Z4688 u62 62) u126 126),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1430,(R Z5545 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2238 107),(R Z6584 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1008,(R (R Z4907 u78 78) u87 87),Z1008,Z1008⟩,⟨(R u95 (R Z1622 u87 87) 95),Z5780,(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6863,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z363,Z3633,Z363,Z363⟩,⟨Z1139,(R (R Z5109 u78 78) u87 87),Z1139,Z1139⟩,⟨(R u109 Z1918 109),Z6088,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2645 56),(R Z7029 u116 116),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3880,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1307,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1307,Z1307⟩,⟨(R u56 Z2059 56),(R Z6362 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7425,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3317,Z7674,Z87⟩,⟨Z920,(R Z4758 u78 78),Z920,Z920⟩,⟨(R Z1489 u31 31),(R (R Z5596 u62 62) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2270 107),(R Z6676 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z258,Z3506,Z258,Z258⟩,⟨Z1063,Z4960,Z1063,Z1063⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5850 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2502 49),Z6903,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z389,Z3683,Z389,Z389⟩,⟨Z1161,(R Z5156 u78 78),Z1161,Z1161⟩,⟨Z1966,(R Z6150 u116 116),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7128 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4076,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1324,Z5389,Z1324,Z1324⟩,⟨Z2086,Z6422,Z2086,Z2086⟩,⟨(R Z2972 u62 62),(R Z7456 u116 116),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨Z141,Z3357,(R Z7737 u92 92),Z141⟩,⟨Z953,(R Z4821 u87 87),Z953,Z953⟩,⟨Z1524,Z5663,Z1524,Z1524⟩,⟨(R u45 Z2310 45),Z6736,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z296,Z3559,Z296,Z296⟩,⟨Z1099,Z5015,Z1099,Z1099⟩,⟨Z1780,Z5970,Z1780,Z1780⟩,⟨(R u113 Z2520 113),Z6950,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,(R Z5208 u87 87),Z1215,Z1215⟩,⟨Z1991,Z6206,Z1991,Z1991⟩,⟨Z2787,Z7215,Z2787,Z2787⟩⟩,⟨⟨Z688,(R (R Z4306 u62 62) u126 126),Z688,Z688⟩,⟨(R Z1354 u92 92),(R Z5421 u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6476 u116 116),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7522 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3105,(R Z7593 u92 92),(R u65 Z27 65)⟩,⟨(R u80 Z810 80),(R (R Z4582 u62 62) u126 126),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1416,(R (R Z5492 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2225 43),(R (R Z6550 u92 92) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z183,Z3433,(R Z7843 u116 116),Z183⟩,⟨Z996,Z4880,Z996,Z996⟩,⟨(R u95 Z1601 95),(R (R Z5750 u62 62) u126 126),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u45 Z2333 45),Z6823,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3599,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1126,(R Z5078 u78 78),Z1126,Z1126⟩,⟨Z1862,Z6042,Z1862,Z1862⟩,⟨Z2575,(R Z6997 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,⟨Z1273,(R (R Z5296 u62 62) u126 126),Z1273,Z1273⟩,⟨Z2044,Z6328,Z2044,Z2044⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7401 u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u95 Z3255 95),(R Z7643 u92 92),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4704 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1434,(R Z5567 u87 87),Z1434,Z1434⟩,⟨Z2242,Z6592,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z213 1),Z3467,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1018,(R Z4911 u78 78),Z1018,Z1018⟩,⟨Z1636,(R (R Z5788 u62 62) u126 126),Z1636,Z1636⟩,⟨Z2435,Z6870,Z2435,Z2435⟩⟩,⟨⟨Z372,Z3641,Z372,Z372⟩,⟨Z1143,(R Z5117 u78 78),Z1143,Z1143⟩,⟨(R u109 Z1931 109),Z6110,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z7069,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z548 107),Z3884,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1311,(R (R Z5350 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u56 Z2063 56),(R Z6382 u116 116),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2893,Z7432,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,Z7682,(R u1 Z99 1)⟩,⟨Z924,Z4781,Z924,Z924⟩,⟨(R u95 Z1494 95),(R (R Z5615 u62 62) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u107 Z2274 107),Z6690,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z267,Z3521,Z267,Z267⟩,⟨Z1076,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1076,Z1076⟩,⟨Z1742,(R (R Z5862 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z6910,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3707,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1172 u31 31),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1973,Z6160,Z1973,Z1973⟩,⟨Z2734,Z7141,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4114 u62 62) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1330,(R (R Z5401 u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2096 u120 120),Z6434,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2987,Z7475,Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z159,Z3378,Z7776,Z159⟩,⟨Z960,Z4826,Z960,Z960⟩,⟨Z1531,(R (R Z5670 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3569,Z300,Z300⟩,⟨Z1103,Z5020,Z1103,Z1103⟩,⟨(R u43 Z1789 43),Z5986,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6962,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,⟨(R u56 Z1220 56),(R (R Z5220 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1995,Z6218,Z1995,Z1995⟩,⟨(R u56 Z2796 56),Z7229,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4375 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1359 u92 92),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,Z6488,Z2177,Z2177⟩,⟨(R u107 Z3037 107),Z7533,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3052,Z7554,(R u1 Z12 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z4462 u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1382 u31 31),Z5451,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2204,Z6506,Z2204,Z2204⟩⟩,⟨⟨Z165,Z3393,Z7784,Z165⟩,⟨(R Z984 u87 87),(R (R Z4847 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1542 u62 62),(R (R Z5700 u62 62) u126 126),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨(R u109 Z2321 109),(R Z6796 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z318,Z3581,Z318,Z318⟩,⟨Z1108,(R (R Z5040 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u107 Z1819 107),Z6005,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6968,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z471,Z3773,Z471,Z471⟩,⟨Z1241,(R (R Z5245 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2020,Z6298,Z2020,Z2020⟩,⟨Z2830,Z7242,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3145 109),Z7602,(R u65 Z32 65)⟩,⟨(R u80 Z821 80),(R (R Z4616 u62 62) u126 126),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1422,(R (R Z5506 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R Z6560 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z188,Z3451,Z188,Z188⟩,⟨Z1001,(R (R Z4896 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u95 Z1610 95),Z5758,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2357 109),(R Z6844 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3614,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1132,(R Z5089 u78 78),Z1132,Z1132⟩,⟨Z1885,Z6054,Z1885,Z1885⟩,⟨(R u49 Z2591 49),Z7005,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3847,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1281,(R (R Z5312 u62 62) u126 126),Z1281,Z1281⟩,⟨Z2051,Z6338,Z2051,Z2051⟩,⟨(R u56 Z2850 56),Z7414,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u56 Z3272 56) 64),Z7654,(R u65 Z65 65)⟩,⟨Z883,Z4735,Z883,Z883⟩,⟨Z1471,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2247 43),Z6642,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3495,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1038 u116 116),(R (R Z4935 u62 62) u126 126),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u95 Z1653 95),(R (R Z5821 u62 62) u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u49 Z2490 49),Z6887,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z380,Z3665,Z380,Z380⟩,⟨Z1149,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1149,Z1149⟩,⟨Z1955,Z6120,Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z7098,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z568,Z4012,Z568,Z568⟩,⟨Z1317,Z5375,Z1317,Z1317⟩,⟨(R u56 Z2069 56),Z6394,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2934 113),Z7442,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R Z7695 u92 92),(R u65 Z117 65)⟩,⟨Z931,Z4794,Z931,Z931⟩,⟨(R u95 Z1505 95),(R (R Z5636 u62 62) u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2299 45),Z6714,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z277,Z3545,Z277,Z277⟩,⟨(R Z1091 u87 87),Z4991,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,Z5903,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6936 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z398,Z3715,Z398,Z398⟩,⟨(R u56 Z1205 56),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1983,Z6178,Z1983,Z1983⟩,⟨Z2779,Z7167,Z2779,Z2779⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1341,(R (R Z5410 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2102,(R Z6454 u92 92),Z2102,Z2102⟩,⟨(R Z2995 u126 126),Z7492,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3070 64),Z7571,(R u65 Z20 65)⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R Z4508 u62 62) u126 126),(R u95 (R u80 Z753 80) 95),(R u95 (R u80 Z753 80) 95)⟩,⟨(R u95 Z1397 95),(R (R Z5471 u62 62) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2213 43),Z6522,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z173,Z3403,(R Z7789 u116 116),Z173⟩,⟨Z989,Z4860,Z989,Z989⟩,⟨Z1556,Z5709,Z1556,Z1556⟩,⟨(R u109 Z2325 109),Z6802,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z323,Z3587,Z323,Z323⟩,⟨Z1112,(R (R Z5054 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1837,(R Z6010 u116 116),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6976,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨(R (R Z1251 u87 87) u120 120),Z5268,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2028,Z6306,Z2028,Z2028⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7260 u116 116),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3153 u126 126),(R Z7623 u116 116),(R u1 Z37 1)⟩,⟨(R u80 (R Z825 u78 78) 80),Z4648,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1426,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1426,Z1426⟩,⟨(R u107 Z2235 107),Z6578,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z192,Z3456,Z192,Z192⟩,⟨Z1005,(R Z4904 u78 78),Z1005,Z1005⟩,⟨(R u95 (R Z1619 u87 87) 95),(R (R Z5772 u62 62) u126 126),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6851 u116 116),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z357,Z3618,Z357,Z357⟩,⟨Z1136,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1136,Z1136⟩,⟨(R Z1889 u116 116),Z6068,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u113 Z2616 113),Z7024,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3866,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1304,(R Z5330 u87 87),Z1304,Z1304⟩,⟨Z2056,Z6352,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7420,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u56 Z3282 56) 64),Z7658,(R u65 Z69 65)⟩,⟨Z906,(R (R Z4754 u78 78) u87 87),Z906,Z906⟩,⟨Z1484,Z5588,Z1484,Z1484⟩,⟨(R u43 Z2251 43),Z6664,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z244,Z3501,Z244,Z244⟩,⟨Z1042,(R (R Z4950 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1678,(R (R Z5837 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2496 49),Z6892,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3677,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1155,(R Z5151 u78 78),Z1155,Z1155⟩,⟨Z1963,(R Z6132 u92 92),Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z7114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4044 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1321,Z5381,Z1321,Z1321⟩,⟨Z2080,(R Z6410 u92 92),Z2080,Z2080⟩,⟨(R Z2968 u62 62),(R Z7450 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3341,(R Z7734 u92 92),(R u65 Z128 65)⟩,⟨Z936,Z4802,Z936,Z936⟩,⟨Z1519,(R (R Z5650 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2307 45),(R Z6726 u116 116),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z292,Z3553,Z292,Z292⟩,⟨Z1096,(R (R Z5000 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1775,Z5958,Z1775,Z1775⟩,⟨(R u113 Z2517 113),Z6942,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1209,Z5203,Z1209,Z1209⟩,⟨Z1988,(R Z6194 u92 92),Z1988,Z1988⟩,⟨(R (R Z2784 u120 120) u126 126),Z7196,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4260 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1351,(R (R Z5417 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6466,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7507 u116 116),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3102 u92 92) u116 116),Z7576,(R u65 Z24 65)⟩,⟨(R u95 Z767 95),Z4556,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1410 u92 92),Z5485,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6542 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z178,Z3417,(R Z7834 u116 116),Z178⟩,⟨Z993,Z4873,Z993,Z993⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5736 u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨Z2329,Z6814,Z2329,Z2329⟩⟩,⟨⟨Z333,Z3594,Z333,Z333⟩,⟨Z1122,(R (R Z5074 u78 78) u87 87),Z1122,Z1122⟩,⟨Z1853,Z6020,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6983,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3813,Z488,Z488⟩,⟨Z1255,(R (R Z5283 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2038,Z6316,Z2038,Z2038⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7280,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3237 u31 31),(R Z7633 u92 92),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4701 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1431,(R Z5548 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2239 107),Z6586,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3463,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1009,(R Z4908 u78 78),Z1009,Z1009⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R Z5781 u62 62) u126 126),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6864 u116 116),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z365,Z3635,Z365,Z365⟩,⟨Z1140,(R (R Z5112 u78 78) u87 87),Z1140,Z1140⟩,⟨(R u109 Z1924 109),Z6092,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2646 56),Z7031,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3881,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1308,(R Z5339 u87 87),Z1308,Z1308⟩,⟨Z2060,Z6366,Z2060,Z2060⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7428,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z7675,Z88⟩,⟨Z921,(R Z4765 u78 78),Z921,Z921⟩,⟨(R Z1490 u31 31),Z5599,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2271 107),(R Z6678 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z261,Z3512,Z261,Z261⟩,⟨Z1064,Z4961,Z1064,Z1064⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5852 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3684,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1164,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1967,(R Z6152 u116 116),Z1967,Z1967⟩,⟨(R u113 Z2725 113),Z7138,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4084,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1325,Z5394,Z1325,Z1325⟩,⟨Z2088,Z6426,Z2088,Z2088⟩,⟨Z2975,Z7457,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z146,Z3359,(R Z7738 u92 92),Z146⟩,⟨Z957,(R Z4823 u87 87),Z957,Z957⟩,⟨Z1525,Z5664,Z1525,Z1525⟩,⟨(R u45 Z2311 45),Z6739,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3560,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1100,Z5016,Z1100,Z1100⟩,⟨Z1781,Z5972,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6956,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1217 56),Z5211,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1992,Z6210,Z1992,Z1992⟩,⟨(R u56 Z2790 56),Z7218,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨(R Z1355 u92 92),(R Z5423 u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,Z6478,Z2155,Z2155⟩,⟨(R u107 Z3031 107),(R (R Z7526 u92 92) u116 116),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3117 45),Z7598,(R u65 Z28 65)⟩,⟨(R u80 Z811 80),(R (R Z4584 u62 62) u126 126),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1417,Z5494,Z1417,Z1417⟩,⟨(R u107 Z2226 107),(R (R Z6552 u92 92) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z184,Z3434,(R Z7844 u116 116),Z184⟩,⟨Z997,(R (R Z4881 u62 62) u126 126),Z997,Z997⟩,⟨(R u95 Z1602 95),(R (R Z5752 u62 62) u126 126),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u45 Z2334 45),Z6833,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z348,Z3601,Z348,Z348⟩,⟨Z1127,(R Z5082 u78 78),Z1127,Z1127⟩,⟨Z1863,Z6044,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z6999 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,⟨Z1275,Z5297,Z1275,Z1275⟩,⟨Z2046,(R Z6330 u116 116),Z2046,Z2046⟩,⟨(R u56 Z2846 56),Z7402,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3258 u128 128),(R (R Z7647 u92 92) u116 116),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1435,(R Z5569 u87 87),Z1435,Z1435⟩,⟨(R u43 Z2243 43),Z6594,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1021,(R Z4918 u78 78),Z1021,Z1021⟩,⟨(R u64 Z1638 64),(R (R Z5805 u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2457 u16 16),Z6871,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z374 u16 16),Z3653,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1144,(R Z5119 u78 78),Z1144,Z1144⟩,⟨Z1939,Z6112,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z7073,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3885,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1312,Z5353,Z1312,Z1312⟩,⟨(R u56 Z2065 56),(R Z6384 u116 116),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2902 49),(R Z7434 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,Z7683,(R u1 Z100 1)⟩,⟨Z926,(R (R Z4782 u62 62) u126 126),Z926,Z926⟩,⟨(R u95 Z1495 95),Z5622,(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u107 Z2275 107),Z6692,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z268,Z3522,Z268,Z268⟩,⟨Z1077,Z4981,Z1077,Z1077⟩,⟨Z1743,(R (R Z5866 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u113 Z2509 113),(R Z6912 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3708,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1173 u31 31),(R Z5180 u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1975,Z6162,Z1975,Z1975⟩,⟨(R u56 Z2746 56),Z7142,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4116 u62 62) u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1333,Z5402,Z1333,Z1333⟩,⟨(R Z2098 u120 120),Z6438,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2988,Z7476,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z160,Z3380,(R Z7777 u116 116),Z160⟩,⟨Z970,Z4829,Z970,Z970⟩,⟨Z1533,(R (R Z5678 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u109 Z2316 109),Z6779,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z306,Z3572,Z306,Z306⟩,⟨Z1104,Z5026,Z1104,Z1104⟩,⟨(R u43 Z1792 43),(R Z5990 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6964,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,⟨(R u56 Z1221 56),(R Z5232 u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1996,Z6222,Z1996,Z1996⟩,⟨(R u56 Z2797 56),Z7232,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1360,Z5435,Z1360,Z1360⟩,⟨Z2178,(R Z6494 u92 92),Z2178,Z2178⟩,⟨(R u107 Z3041 107),(R Z7534 u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31095 ok31095)
