import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621122665) (lf 1071946878650089508) (lf 57349)) (node (lf 8412490009117514285188) (lf 3342703) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551833759) (lf 138546787123228) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 122607492333618) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325703) (lf 9445872510601273245884) (lf 8781496953679609561138) (lf 92919001325703)) (node (lf 15906218125) (lf 10939531328) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147913) (lf 9150404808059149271080) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957193) (lf 3293449) (lf 9445804926912800079934) (lf 1140957193)) (node (lf 64325524299813) (lf 113254932676624) (lf 64325524299813) (lf 64325524299813)) (node (lf 100949364644900102929432590) (lf 9297996782744185028662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 8781289767206029213708) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3959676955) (lf 3440961) (lf 3959676955) (lf 3959676955)) (node (lf 33539064422427) (lf 954846689523925016) (lf 33539064422427) (lf 33539064422427)) (node (lf 729159) (lf 1135039055815114848) (lf 729159) (lf 729159)) (node (lf 17248952557) (lf 9445579720543152078862) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1335435) (lf 9445854497302812360920) (lf 9003056033251550101540) (lf 1335435)) (node (lf 127005875298439) (lf 3506553) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 116554675683356) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537232) (lf 140752454680632) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5033517067) (lf 9445881518900173848766) (lf 1062952873400696888) (lf 5033517067)) (node (lf 16040583339) (lf 1134990677302771728) (lf 16040583339) (lf 16040583339)) (node (lf 1663051) (lf 1080956277062631464) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 765686707202113544) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 46732801122323) (lf 3293461) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319574676) (lf 138546787385360) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 44535523155985) (lf 1144016568389730362) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855504637150434525356) (lf 8560054939110678544396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 999886538786652302) (lf 3391821) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227823600260169882) (lf 86867861291036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827015) (lf 936823495659749384) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 9002812830075578630164) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 17114816747) (lf 8560145025396877279270) (lf 11074084997)) (node (lf 15637749927) (lf 3539327) (lf 15637749927) (lf 15637749927)) (node (lf 7822338331541218279556) (lf 94568603975710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1071972722945146948) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 70926889525345) (lf 1099008059235991608) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 139646432673808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928820162629) (lf 918834391085056054) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 1098953083654176776) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 810731505810817156) (lf 3326247) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161190) (lf 927825091356753944) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 62128917192721) (lf 116554675683392) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 8560136003903971360780) (lf 16175194319) (lf 16175194319))) (node (node (lf 6509797401) (lf 3473751) (lf 6509797401) (lf 6509797401)) (node (lf 11658900736126696718364) (lf 11543511068) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 14564368585) (lf 950362885400789012) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576181) (lf 9445669795834234535956) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13355786375) (lf 141304224768189) (lf 8560226092389193351210) (lf 13355786375)) (node (lf 102815948431499) (lf 102265520603164) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 1116979577060065310) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 6936606350433440595976) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593089371192508422) (lf 141304157634800) (lf 9002947960054632546364) (lf 9961593089371192508422)) (node (lf 31339638579237) (lf 11543248912) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 837768493180338228) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 8781587002582412951560) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 3178809) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 837764098891923480) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728659) (lf 954873078608461896) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 9445831921022773657612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1351717) (lf 3342691) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 1080963973643681820) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 950352991003951142) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 9002776810074652622884) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 155655) (lf 113643749955258445950943320) (lf 8560136017098110894116) (lf 155655)) (node (lf 30239321546759) (lf 3482023) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362592317) (lf 954873077803057180) (lf 4362592317) (lf 4362592317)) (node (lf 8389369885) (lf 1062965522482430002) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261243017) (lf 115457138711704186634616894) (lf 9445588747533616136242) (lf 110512261243017)) (node (lf 1400999) (lf 136352529055808) (lf 1400999) (lf 1400999)) (node (lf 128107668906181) (lf 927833887450071080) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 6936714436824497684488) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389073414974177288) (lf 3244301) (lf 9003056050843736145988) (lf 10035389073414974177288)) (node (lf 103915996995749) (lf 136347495432208) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405666967695) (lf 100062001102902) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 8559955859918876213260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12550627475) (lf 3178821) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 7822347312344609701912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974919) (lf 1144052852273938528) (lf 974919) (lf 974919)) (node (lf 17248952529) (lf 8707800029585975410702) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 872488965) (lf 1153058410315186392) (lf 9445831934216913190948) (lf 872488965)) (node (lf 22542605918217) (lf 3391869) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 131948912312348) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 950373883201585212) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 70927023841393) (lf 936853181466918968) (lf 13624254603)) (node (lf 1417385) (lf 98959536390160) (lf 1417385) (lf 1417385)) (node (lf 99740291179273090748661770) (lf 9298239969427482083368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205353373736) (lf 9445498652451324379144) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 46732801187861) (lf 3359007) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930803) (lf 1144046255204073488) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192783) (lf 9298276008120105762874) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 9002812825677532119052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 8191210140077751713934) (lf 3359055) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 1144001175226662940) (lf 68723839311931) (lf 68723839311931)) (node (lf 1630359) (lf 950340894631034892) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 1044916484390191124) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221601413) (lf 9372081034555501134010) (lf 9445669805729839185958) (lf 13221601413)) (node (lf 128104447385737) (lf 4295254032) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 6863008537417445982238) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1044951125986181200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797112474236461060) (lf 70926621089857) (lf 7674701321951836094524) (lf 9887797112474236461060)) (node (lf 102816485367955) (lf 86865713807376) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928551661581) (lf 11543511104) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 8560136001704948105224) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954862087049461892) (lf 3260715) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 1116976278524887064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178579145) (lf 131948912312384) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 7674701295563557027852) (lf 17114718439) (lf 17114718439))) (node (node (lf 4362280977) (lf 3473755) (lf 4362280977) (lf 4362280977)) (node (lf 139100905971885) (lf 819754091852234780) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564270233) (lf 1098994317488193556) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028021) (lf 9445831925420820168724) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11208417415) (lf 141304224719069) (lf 9445831937515448074282) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 13087014940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 1080950779504492574) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 9445363544462503018504) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706443) (lf 3219847) (lf 9003056046445689634876) (lf 13892706443)) (node (lf 33538661834773) (lf 837768490630152208) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306960629901) (lf 1080962874132135988) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 9445777875628221857800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759285257) (lf 3391803) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 1135001674298916888) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762089264516544363790356) (lf 9372081006510169096264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132323242064) (lf 7674584203072756809742) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10773348921001831055364) (lf 3260777) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216705567) (lf 102258876825628) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 950357389318963242) (lf 2056403) (lf 2056403)) (node (lf 8121147447) (lf 7231925407792333471780) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1138821) (lf 113643749955258445145505848) (lf 9445579732637779984420) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 3277173) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575999) (lf 954875276826345500) (lf 8657575999) (lf 8657575999)) (node (lf 794719) (lf 116011093688376) (lf 794719) (lf 794719))) (node (node (lf 7379454317793297612932) (lf 141304358985919) (lf 9445777898717966041138) (lf 7379454317793297612932)) (node (lf 1564839) (lf 131952334995552) (lf 1564839) (lf 1564839)) (node (lf 128107132035209) (lf 1134999473396121640) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 9445471630853560107016) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3211535) (lf 9003056057440805912656) (lf 10134659219)) (node (lf 134702322573477) (lf 109957605818384) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191291231262545068174) (lf 9298077847537477845046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 9002749775282748817420) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 4093878293) (lf 3293509) (lf 4093878293) (lf 4093878293)) (node (lf 138001394393267) (lf 756691601501437980) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777875) (lf 9372081032898448162936) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 738671706507608084) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409392645) (lf 8389615675) (lf 936839987327336486) (lf 1409392645)) (node (lf 57727112241161) (lf 3506557) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 1117024657037197340) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 1098994320172548156) (lf 876611) (lf 876611))) (node (node (lf 13624500363) (lf 70927023808609) (lf 1062957271447273528) (lf 13624500363)) (node (lf 16107536552) (lf 109955994845200) (lf 16107536552) (lf 16107536552)) (node (lf 15772278987) (lf 819754099771097140) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 9002812823478508863496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840616371656237060) (lf 3260709) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 756688302966538264) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843418185) (lf 1080973869248479296) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573198) (lf 936825693676175372) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 6509813789) (lf 3375445) (lf 6509813789) (lf 6509813789)) (node (lf 35738221977629) (lf 92363272028188) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510288981) (lf 116007872430092) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 7231970434992514236436) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7231862348606289805445) (lf 70926889492541) (lf 936842186350592042) (lf 7231862348606289805445)) (node (lf 1342104577679573002) (lf 10939531280) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13893181639) (lf 837756398552432670) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 1153049062116687976) (lf 7047258181) (lf 7047258181))) (node (node (lf 112159649513604) (lf 141304359002353) (lf 9445588753031174275132) (lf 112159649513604)) (node (lf 133602945163411) (lf 1144001175226662928) (lf 133602945163411) (lf 133602945163411)) (node (lf 100344827939109294114897932) (lf 116559776055380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 9445579717244617195528) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268893331) (lf 3195187) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136309) (lf 711652310450946072) (lf 66524279136309) (lf 66524279136309)) (node (lf 131955422773452) (lf 1117024657037197376) (lf 131955422773452) (lf 131955422773452)) (node (lf 1974385) (lf 8560226075896518934540) (lf 1974385) (lf 1974385))) (node (node (lf 303139) (lf 3408225) (lf 303139) (lf 303139)) (node (lf 138551150198956) (lf 1116991671687872540) (lf 138551150198956) (lf 138551150198956)) (node (lf 761883) (lf 950357388916310052) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 6936723459416915230756) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 22541129293829) (lf 141304224522429) (lf 1044932977064607794) (lf 22541129293829)) (node (lf 15906218155) (lf 11544060000) (lf 15906218155) (lf 15906218155)) (node (lf 99135754491495030974873608) (lf 837764099965665320) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547813) (lf 6936615357632695353352) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892837519) (lf 3293443) (lf 9445795918614033694780) (lf 13892837519)) (node (lf 64324987412501) (lf 900819985864507408) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 8855355988668131672116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 9445831918823750402056) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84122707067016) (lf 3178813) (lf 84122707067016) (lf 84122707067016)) (node (lf 94300641436780481776877608) (lf 9150395792063801491480) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 119311307415701) (lf 1080976068271931468) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194349) (lf 9002812826777043746830) (lf 16175194349) (lf 16175194349))) (node (node (lf 95119098552453) (lf 3195245) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325111) (lf 1144016568389681180) (lf 12819325111) (lf 12819325111)) (node (lf 2056347) (lf 950367284923760682) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 8781451909986754379812) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1138823) (lf 141303956300009) (lf 8560226089090658467876) (lf 1138823)) (node (lf 100616656707719) (lf 3408249) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806492703664705601592) (lf 1135019264605519900) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827023) (lf 129756532932664) (lf 1827023) (lf 1827023))) (node (node (lf 1006739467) (lf 140204578824383) (lf 855787287454646328) (lf 1006739467)) (node (lf 1958079) (lf 83564762955792) (lf 1958079) (lf 1958079)) (node (lf 8560226109437932765320) (lf 918826689403387944) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 7010510420318724866056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 3178773) (lf 9445831958406169002064) (lf 12013756563)) (node (lf 134702859460757) (lf 113256140750864) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 9298276005921082507318) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 8560036924712169029644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3457353) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 900806791724777500) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777815) (lf 74773166489608) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630683653) (lf 16980599027) (lf 8560136018197622521894) (lf 4630683653)) (node (lf 57728185999369) (lf 3408255) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 774711505487986718) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 950373883335802942) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 70927023611969) (lf 1098992666072973368) (lf 42333143932939)) (node (lf 63225878470707) (lf 6442680336) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535388921925) (lf 1116991675178090548) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 936823494652919816) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190661) (lf 3211559) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 837753097467166744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418129) (lf 1080976068271767616) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 1098955282677432332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6509813777) (lf 3490133) (lf 6509813777) (lf 6509813777)) (node (lf 11658630518499585720348) (lf 1134999473395925020) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8120967257) (lf 1062965519932293132) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 9002857866071852417044) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2617368583) (lf 114852675792889672658288700) (lf 8707709972986590625834) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 107212584779800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165191) (lf 927828389891932190) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1153055659991761012) (lf 7315693605) (lf 7315693605))) (node (node (lf 112161729912964) (lf 1157564759124410608) (lf 9445615774628938547260) (lf 112161729912964)) (node (lf 8929061900174174208146) (lf 1116985074618007568) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130305886871749) (lf 1117024660526923888) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 3506485) (lf 10671546515) (lf 10671546515)) (node (lf 31339772715033) (lf 756688304577249304) (lf 31339772715033) (lf 31339772715033)) (node (lf 679955) (lf 1144050653250650176) (lf 679955) (lf 679955)) (node (lf 70926084202601) (lf 8781695091172493295628) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1351843) (lf 3514795) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 900819985864507420) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 1044951123033391140) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 9445480653445977653284) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 79790579942186610048679940) (lf 9445872513900345131196) (lf 1153019369732112434) (lf 79790579942186610048679940)) (node (lf 11611185293) (lf 100066497396790) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147973) (lf 1116987276863143976) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 666607515399782408) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 3383707) (lf 8707800055974254477374) (lf 44531361898509)) (node (lf 31339638464533) (lf 102258876825616) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806735) (lf 9298276004821570879540) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314408012) (lf 6936615359831718608908) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 118757524684936) (lf 3211583) (lf 118757524684936) (lf 118757524684936)) (node (lf 1531963) (lf 837753097870065688) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 9372026965513663807564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 7674692289463813898254) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 125906229502117) (lf 3162479) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 116553870213148) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 1071972721200316458) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 855774093315080228) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 70926621122617) (lf 1098968476816965668) (lf 90117)) (node (lf 8412526037914533249156) (lf 3375473) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 139646432968732) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 846774592051052594) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370119) (lf 2089087) (lf 9002857882564526833714) (lf 110511187370119)) (node (lf 103915460010125) (lf 6442999872) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 837761893963087912) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 6272631650169745866760) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3326217) (lf 8560226106682844512324) (lf 44531361882121)) (node (lf 64325524299797) (lf 116553870213136) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967755) (lf 9371783759039157452854) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 9445372553860781031436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671579283) (lf 3506497) (lf 10671579283) (lf 10671579283)) (node (lf 67624059232299) (lf 83569326686232) (lf 67624059232299) (lf 67624059232299)) (node (lf 974937) (lf 1144046255204073568) (lf 974937) (lf 974937)) (node (lf 16175177937) (lf 7674701296663068655630) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1597587) (lf 1153058410315284712) (lf 9445777891021384646692) (lf 1597587)) (node (lf 8486322021408760414342) (lf 3187075) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1080980466318344220) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 950363987596787772) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 9408965512754617893054) (lf 1071960072789655608) (lf 9597722763)) (node (lf 16040419471) (lf 86863432089616) (lf 16040419471) (lf 16040419471)) (node (lf 5302231115) (lf 1116985074618466344) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 6936741458422261956616) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29139004497941) (lf 3391773) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 139646433230864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412361) (lf 7822338323837052616762) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 9445498654650347634700) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 999903581552459926) (lf 3440973) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 1080950779503951900) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 1004417075240370184) (lf 2023647) (lf 2023647)) (node (lf 68727597867123) (lf 9445534687845413175316) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 13221568645) (lf 17114816699) (lf 8560226090190170095654) (lf 13221568645)) (node (lf 128104447402121) (lf 10938974224) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 1080958479173025822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1098994320709419076) (lf 1892547) (lf 1892547))) (node (node (lf 9887797105876965343236) (lf 70926889525313) (lf 1153051255569743928) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 756691601501437968) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535388872717) (lf 1080963977670688822) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 1152996279987929096) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 954846693886673028) (lf 3162411) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161174) (lf 954846689523630104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 114912858317001) (lf 1117009263874179136) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 8707709956493916209164) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 4362313745) (lf 3359067) (lf 4362313745) (lf 4362313745)) (node (lf 103916399665325) (lf 136350985551900) (lf 103916399665325) (lf 103916399665325)) (node (lf 16711885013) (lf 950367283447365652) (lf 16711885013) (lf 16711885013)) (node (lf 134706483601589) (lf 9003056024455457079316) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134610055) (lf 139105067245805) (lf 8707800044979138199594) (lf 10134610055)) (node (lf 129205167038635) (lf 10939269148) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1134993975837982750) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 7010393326728413020168) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593097067773902854) (lf 3162371) (lf 9445669817824467091516) (lf 9961593097067773902854)) (node (lf 31339638579221) (lf 11543511056) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 9297996781644673400884) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 9002947931467330224136) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 3211577) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 94568201060376) (lf 66524279119913) (lf 66524279119913)) (node (lf 1744981) (lf 1080973869248675912) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 7674512145478718750734) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 55528894308389) (lf 3178857) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956063) (lf 1116992771199516700) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 950362886608748582) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 9445498667844487168036) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 155659) (lf 113643749955258445950943288) (lf 8707709969688055742500) (lf 155659)) (node (lf 10846928731713944436742) (lf 3178869) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 70922862583869) (lf 109957605818396) (lf 70922862583869) (lf 70922862583869)) (node (lf 14832804045) (lf 1098994319501459506) (lf 14832804045) (lf 14832804045))) (node (node (lf 756688309476966532) (lf 115457138711704186097745982) (lf 8560172053591711318066) (lf 756688309476966532)) (node (lf 1564843) (lf 138549404860480) (lf 1564843) (lf 1564843)) (node (lf 119310502109321) (lf 92365419708456) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 7010501413119470108680) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3260685) (lf 9445777908613570691140) (lf 1204243)) (node (lf 103915996995733) (lf 138546787123216) (lf 103915996995733) (lf 103915996995733)) (node (lf 113813078204559) (lf 1116992771199598646) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 9445399575458545303564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12550627467) (lf 3195205) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559987) (lf 8855392002071987912728) (lf 105016045559987) (lf 105016045559987)) (node (lf 581655) (lf 9298276037806919712880) (lf 581655) (lf 581655)) (node (lf 9445818464107210014928) (lf 8781587005880947834894) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1409359877) (lf 1153058410180968664) (lf 8560054953404329705510) (lf 1409359877)) (node (lf 57727112241189) (lf 3416479) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 136347495694364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1044951124644003900) (lf 876647) (lf 876647))) (node (node (lf 10403045515) (lf 70927023841377) (lf 1098982770468175928) (lf 10403045515)) (node (lf 1974445) (lf 100059182235664) (lf 1974445) (lf 1974445)) (node (lf 13893214411) (lf 9372026945722454507560) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 801715504221143048) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83417800140907063963435012) (lf 3178789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 1135043453861691408) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412305) (lf 927851479636181056) (lf 53331750412305) (lf 53331750412305)) (node (lf 110621361578709332567834702) (lf 9445534683447366664204) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080612377) (lf 3408207) (lf 2080612377) (lf 2080612377)) (node (lf 33539064504349) (lf 94569274605596) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023575) (lf 950350790235832332) (lf 2023575) (lf 2023575)) (node (lf 66528306045013) (lf 1098959680723943444) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 801734195918815274) (lf 11074183301)) (node (lf 15637749897) (lf 10939269136) (lf 15637749897) (lf 15637749897)) (node (lf 5302198343) (lf 819741997895434270) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1044957723055947856) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 70926620958785) (lf 8560145037491505184828) (lf 112711552835723)) (node (lf 133603213615283) (lf 86867861291024) (lf 133603213615283) (lf 133603213615283)) (node (lf 100344827939109294114947140) (lf 136350985551936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 8707709954294892953608) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954862087250813060) (lf 3309867) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 1134990677302804504) (lf 35737953558581) (lf 35737953558581)) (node (lf 1080978823360118984) (lf 136347495694400) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16040911055) (lf 8560145011103226118156) (lf 16040911055) (lf 16040911055))) (node (node (lf 6509764625) (lf 3490139) (lf 6509764625) (lf 6509764625)) (node (lf 103916332548268) (lf 837768490630152220) (lf 103916332548268) (lf 103916332548268)) (node (lf 16711884953) (lf 1098959680724262932) (lf 16711884953) (lf 16711884953)) (node (lf 136905641205973) (lf 6272640672762163413028) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13356032135) (lf 141304224719037) (lf 846774590507515954) (lf 13356032135)) (node (lf 11611234469) (lf 131952334995484) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 1134993975838244894) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 6051171642093026263048) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3227907) (lf 9445777904215524180028) (lf 10671480967)) (node (lf 64325524299827) (lf 98960341893136) (lf 64325524299827) (lf 64325524299827)) (node (lf 8707854109071898132676) (lf 1116991671687970868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 9003074032256896827400) (lf 1941613) (lf 1941613))) (node (node (lf 3825410057) (lf 3440955) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023577) (lf 810731500105793560) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632852) (lf 927853679867445324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380161132323209296) (lf 6936723447322287325198) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 88255274414891845003001860) (lf 3309929) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 102261024309276) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 116009885696042) (lf 1728667) (lf 1728667)) (node (lf 8523800631) (lf 7674647265562168016932) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204357) (lf 113643749955257345633878072) (lf 7674701308757696561188) (lf 1204357)) (node (lf 10847144912192639614982) (lf 3309941) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575929) (lf 112156629106716) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 116011630624824) (lf 778319) (lf 778319))) (node (node (lf 900812294652502150) (lf 141304358953199) (lf 9003074055346641010738) (lf 900812294652502150)) (node (lf 1368207) (lf 138549404860512) (lf 1368207) (lf 1368207)) (node (lf 128107668906121) (lf 1144006672785080360) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500754985) (lf 6272640657369000624136) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 3293455) (lf 9445777915210640457808) (lf 10403094675)) (node (lf 134702322573461) (lf 1080973869248479248) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297806) (lf 1080963973644025910) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 9445471633052583362572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 4093878285) (lf 3342661) (lf 4093878285) (lf 4093878285)) (node (lf 105015911276715) (lf 810734797835190300) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 950352988990685192) (lf 1827033) (lf 1827033)) (node (lf 8255332403) (lf 6936714443421567451156) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 2483134469) (lf 8523833403) (lf 1044926379994841126) (lf 2483134469)) (node (lf 31338833158153) (lf 3539325) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 1135039055815114780) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 1153024867290472508) (lf 942147) (lf 942147))) (node (node (lf 7453250302387237781643) (lf 70927023808577) (lf 1153029265336860728) (lf 7453250302387237781643)) (node (lf 1466419) (lf 112155286536208) (lf 1466419) (lf 1466419)) (node (lf 13893197963) (lf 98967589748788) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 846751500763332616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 94568200765464) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535388905489) (lf 1135017065582231616) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541540430) (lf 1044912086343680012) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 4362330137) (lf 3391829) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311925) (lf 918826688060915740) (lf 68723839311925) (lf 68723839311925)) (node (lf 5973385289) (lf 950362884863918092) (lf 5973385289) (lf 5973385289)) (node (lf 112434676557187077582389300) (lf 7674692292762348781588) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1105927) (lf 68727329366077) (lf 1098971775351849002) (lf 1105927)) (node (lf 1342130966965346338) (lf 13087014928) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15503794375) (lf 9371783745845017919518) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1099008065611399276) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 141304358969585) (lf 7674728343549600366652) (lf 918828891447050372)) (node (lf 6863008549520194945170) (lf 94569274605584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724082885) (lf 131952938975328) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 7674701293364533772296) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 3227955) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558569) (lf 774711505085333528) (lf 35737953558569) (lf 35737953558569)) (node (lf 131955422773448) (lf 1135039055815114816) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946281) (lf 8781587004781436207116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 319523) (lf 3440993) (lf 319523) (lf 319523)) (node (lf 1135011022429913260) (lf 1135006070465789980) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1007691) (lf 1004400584444756004) (lf 1007691) (lf 1007691)) (node (lf 139104664461493) (lf 7010510435711887654948) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 22541666230281) (lf 139104664527037) (lf 1062947375842525234) (lf 22541666230281)) (node (lf 130303739125925) (lf 13087637600) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877768) (lf 94569274802216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 7010402333927667777544) (lf 15369543845) (lf 15369543845))) (node (node (lf 927828394254614662) (lf 3318163) (lf 9445804925813288452156) (lf 927828394254614662)) (node (lf 33538930286629) (lf 918834384642424848) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854107422429315212) (lf 9298077846437966217268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 6051171644292049518604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 972861642219094152) (lf 3195197) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94300641436780481776877592) (lf 819738699360550936) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 134704738771093) (lf 1135019264605683788) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 846754799298215950) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 125905692598437) (lf 3244397) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309471) (lf 109955995140124) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 950373881993625642) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130743) (lf 9002812838871671652388) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1204359) (lf 141303956283625) (lf 8707800041680603316260) (lf 1204359)) (node (lf 12282290311) (lf 3424633) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 113256140750876) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 134154579509304) (lf 2089183) (lf 2089183))) (node (node (lf 2885787659) (lf 9445881521099734106334) (lf 882808885621522488) (lf 2885787659)) (node (lf 1958031) (lf 711652306021711888) (lf 1958031) (lf 1958031)) (node (lf 8560262138234951729288) (lf 9150503887250951602216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 7674593206973476683784) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 9445795942803289505896) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 116554675683344) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523156041) (lf 102261024358458) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 9445480640251838119948) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 4228112399) (lf 3490121) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029098) (lf 918821190502694940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728711) (lf 122604673761288) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 9445471637450629873684) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 16980599019) (lf 8707709970787567370278) (lf 4630814725)) (node (lf 11342766245) (lf 3441023) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 756691603112132638) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 950373883738456132) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 70926889590897) (lf 1153035862406725688) (lf 42333143965709)) (node (lf 92484965266054652776169490) (lf 131948911755280) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388921869) (lf 1135006073687605300) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803241) (lf 1044909887320424456) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235077) (lf 3227943) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 83567178907672) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192777) (lf 1135019264605519936) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 1152998479011184652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6510092319) (lf 3539285) (lf 6510092319) (lf 6510092319)) (node (lf 11658900736126696767540) (lf 1144006672784883740) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510288921) (lf 1098994316951322636) (lf 6510288921) (lf 6510288921)) (node (lf 136905641320661) (lf 9445579723841686962196) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 9597689991) (lf 114852675792889672121417788) (lf 9445579735936314867754) (lf 9597689991)) (node (lf 12550774955) (lf 11544059932) (lf 12550774955) (lf 12550774955)) (node (lf 15503777927) (lf 954849988058808350) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 6051162634893771505672) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 141304291885304) (lf 8560226102284798001212) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1134999473395925008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510062301381) (lf 1135039059036438640) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846266603) (lf 9445615746041636225032) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 3359031) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 7822176175558769311768) (lf 66524279136297) (lf 66524279136297)) (node (lf 1745107) (lf 1144052852273938496) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 9003056020057410568204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1368227) (lf 3162467) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 918834384642424860) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 1098994318561935396) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 6567806592340562624548) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 79791760533807327459983364) (lf 9445872513900345000124) (lf 7010609522600271380530) (lf 79791760533807327459983364)) (node (lf 15906218149) (lf 102265520652346) (lf 15906218149) (lf 15906218149)) (node (lf 110514274869385) (lf 810740296198815784) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 6936642379230459625480) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973577) (lf 3178761) (lf 8781587032269226901566) (lf 1140973577)) (node (lf 64325255864357) (lf 102261024309264) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 837769590544482358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590604) (lf 7010402336126691033100) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 118757524668552) (lf 3350935) (lf 118757524668552) (lf 118757524668552)) (node (lf 34638710399027) (lf 837753100017549336) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002018649834406036) (lf 1117009263874277460) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952559) (lf 8560136005003482988558) (lf 17248952559) (lf 17248952559))) (node (node (lf 125906229436549) (lf 3211631) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200551866527) (lf 6442975260) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402717) (lf 1098994318964588586) (lf 8389402717) (lf 8389402717)) (node (lf 17114783927) (lf 936838887815708708) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 155653) (lf 66528306077753) (lf 1153011673150717988) (lf 155653)) (node (lf 8412526040113556504708) (lf 3441009) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298398) (lf 918844280247222300) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389369933) (lf 950362887414054962) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001325701) (lf 70927023726655) (lf 9445579740334361378866) (lf 92919001325701)) (node (lf 130303739076749) (lf 13087014976) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 900812289283194920) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 6567779555349635563528) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957261) (lf 3178765) (lf 9445669822222513602628) (lf 5435957261)) (node (lf 64324987297813) (lf 6442975248) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967751) (lf 900819985864589366) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639757) (lf 6936642381429482881036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671579275) (lf 3522881) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 1080947480969347096) (lf 34638576115755) (lf 34638576115755)) (node (lf 729111) (lf 1135043453861691488) (lf 729111) (lf 729111)) (node (lf 17248952553) (lf 9445588727742406836238) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 7158066364012550996100) (lf 1153058410315284696) (lf 9003074047650059616292) (lf 7158066364012550996100)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 1117009263874179100) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 950367286131720252) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 2105473) (lf 1098981670956531768) (lf 10403029131)) (node (lf 16040386703) (lf 92361661317136) (lf 16040386703) (lf 16040386703)) (node (lf 7181279307) (lf 1134999473396383784) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 7674611221371986198536) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801155093) (lf 3490077) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 1117024657037197328) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 62127843434569) (lf 1116994970223116346) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 801717703244398604) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 999903581552459918) (lf 3457357) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738222026805) (lf 1116979577059786780) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826967) (lf 1062965519663857672) (lf 1826967) (lf 1826967)) (node (lf 66528306159701) (lf 846758097833099284) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 10000375941) (lf 16846315707) (lf 8707800042780114944038) (lf 10000375941)) (node (lf 11342749833) (lf 13086457872) (lf 11342749833) (lf 11342749833)) (node (lf 8412670170696942895236) (lf 810734798640676894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1153037516237963332) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474236461066) (lf 70926889394241) (lf 1153055653616320568) (lf 9887797112474236461066)) (node (lf 100617462112403) (lf 810734797835190288) (lf 100617462112403) (lf 100617462112403)) (node (lf 59928820162573) (lf 102266124632122) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 7231970428395444469768) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087250813074) (lf 3195179) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107986125593821334) (lf 83569326391320) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 132505178595533) (lf 1135023662652096576) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 8781496932788888633356) (lf 17114718443) (lf 17114718443))) (node (node (lf 6509797393) (lf 3391835) (lf 6509797393) (lf 6509797393)) (node (lf 139100906021045) (lf 138550008840220) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564368537) (lf 1044951121959649300) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028069) (lf 9445777882225291624468) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11208351879) (lf 139105067245757) (lf 8781587021274110623786) (lf 11208351879)) (node (lf 12550758539) (lf 13086752796) (lf 12550758539) (lf 12550758539)) (node (lf 44535120437257) (lf 1144001175226941470) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 7674476113383164837896) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3187075) (lf 8707908141265799938108) (lf 10671480971)) (node (lf 64325255864371) (lf 138550008840208) (lf 64325255864371) (lf 64325255864371)) (node (lf 121509793800333) (lf 954862082686713908) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 9445669789237164769288) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893641) (lf 3277113) (lf 1677893641) (lf 1677893641)) (node (lf 66524279119897) (lf 94568201322520) (lf 66524279119897) (lf 66524279119897)) (node (lf 64327135043605) (lf 1135017065582428232) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 6567779558648170446862) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10773132748219717271556) (lf 3211625) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 34638576148511) (lf 1135007169977434140) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 950367284655325222) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 801730897383931940) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 113643749955258445950812216) (lf 8781496945983028166692) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 3195253) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362592313) (lf 1080973869248479260) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 1099000916571226162) (lf 16980353237) (lf 16980353237))) (node (node (lf 900803497552822404) (lf 115457101795695841518534718) (lf 9445669812326908952626) (lf 900803497552822404)) (node (lf 1400975) (lf 918844280247222307) (lf 1400975) (lf 1400975)) (node (lf 128106595131529) (lf 1080956277062369320) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 7674584199774221926408) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3293453) (lf 8781713136357328388164) (lf 3422724115)) (node (lf 134702859460787) (lf 139646432968720) (lf 134702859460787) (lf 134702859460787)) (node (lf 131405532684431) (lf 1135007169977516086) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 6567779557548658819084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 33537051025421) (lf 3227973) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648939) (lf 9371900836136794882072) (lf 103916399648939) (lf 103916399648939)) (node (lf 974871) (lf 9372063014101892137072) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 9445777878926756741134) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483101701) (lf 2056315) (lf 9002812839971183280166) (lf 2483101701)) (node (lf 31338833174537) (lf 3441021) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 138546787385372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1062965523153518652) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 70927023841345) (lf 936856480001851448) (lf 11476787339)) (node (lf 1974441) (lf 102258473926672) (lf 1974441) (lf 1974441)) (node (lf 15772262603) (lf 9298275998224501112872) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 6936777487219280986120) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840614172431630340) (lf 3195173) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 1144050653250650128) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434513) (lf 954873077803057216) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503584177088541573222) (lf 846753699786588172) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080612369) (lf 3440975) (lf 2080612369) (lf 2080612369)) (node (lf 68723570860085) (lf 819747494782369820) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002143725928598) (lf 950352989259120652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528305913909) (lf 1153002877057695764) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221666949) (lf 70926889558125) (lf 9002812842170206535722) (lf 13221666949)) (node (lf 1044928033423917192) (lf 4496818192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6912811079) (lf 9371765731446508404766) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 1062965524495695952) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835717) (lf 70926084087873) (lf 8707718990081450033212) (lf 112711552835717)) (node (lf 102816619585683) (lf 1080950779503951888) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344237589254090412032012) (lf 139649520484416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 8781496930589865377800) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 3326251) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813353) (lf 1143997876691763224) (lf 31339772813353) (lf 31339772813353)) (node (lf 114912791199944) (lf 138546787385408) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114718415) (lf 9445588726642895208460) (lf 17114718415) (lf 17114718415))) (node (node (lf 6510092313) (lf 3318163) (lf 6510092313) (lf 6510092313)) (node (lf 1135011022429913260) (lf 98960341893148) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 761931) (lf 1153037513016737812) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 6567788577942053109796) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 7305658333200028598407) (lf 141304224653533) (lf 855781789896474674) (lf 7305658333200028598407)) (node (lf 12684992683) (lf 138549404860444) (lf 12684992683) (lf 12684992683)) (node (lf 99135754527527676485877828) (lf 810742502201393192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 6124958618387998687240) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955783) (lf 3252619) (lf 8781713131959281877052) (lf 113810124955783)) (node (lf 29140480991253) (lf 98962489376784) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 1135006070465888308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 9445795890026731372552) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84122774184073) (lf 3506491) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279021593) (lf 7822230218754297856024) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762974726246480931749908) (lf 954875277631717452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577380161132188991568) (lf 7674593210272011567118) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10773348927598900822020) (lf 3342697) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11732417495893935570974) (lf 1116994970222805020) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056395) (lf 950362886877184042) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 8560090981101837107236) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1335429) (lf 141303956300021) (lf 8560145024297365651492) (lf 1335429)) (node (lf 12282306727) (lf 3252619) (lf 12282306727) (lf 12282306727)) (node (lf 70922862567481) (lf 1080976068271767580) (lf 70922862567481) (lf 70922862567481)) (node (lf 1040479) (lf 116012436029496) (lf 1040479) (lf 1040479))) (node (node (lf 900812294652502148) (lf 141304358953151) (lf 9445795913116475555890) (lf 900812294652502148)) (node (lf 1958055) (lf 1135039058432458864) (lf 1958055) (lf 1958055)) (node (lf 8560262142083443769540) (lf 900812290893873192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 747672308692598792) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 3457297) (lf 9445795929609149972560) (lf 12013707411)) (node (lf 103915996881045) (lf 112156629106704) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125265038) (lf 1116992771199860790) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590605) (lf 6936723446222775697420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537050976269) (lf 3408201) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911276699) (lf 819741997224149020) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777863) (lf 74772361183240) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 7674584206371291693076) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 8255266875) (lf 1153012772662345766) (lf 4630618117)) (node (lf 57728185999397) (lf 3359103) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 1135043453861691420) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1153037515701092412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 70927023743073) (lf 1044949469739221048) (lf 1155085)) (node (lf 32439284441139) (lf 113254932381712) (lf 32439284441139) (lf 32439284441139)) (node (lf 8634004080183119200394) (lf 918833291573428276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 855758700152291336) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108257235091) (lf 3326245) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 810731499300290584) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192781) (lf 1144024264971190336) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584176538450182222) (lf 1062926485121597452) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6509813785) (lf 3424597) (lf 6509813785) (lf 6509813785)) (node (lf 68723839311901) (lf 92365419511836) (lf 68723839311901) (lf 68723839311901)) (node (lf 8120901717) (lf 950367282910494732) (lf 8120901717) (lf 8120901717)) (node (lf 112434528969722038816768052) (lf 8560136008302017871892) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1006706695) (lf 68726792364093) (lf 1153014971685601322) (lf 1006706695)) (node (lf 1342130965958639626) (lf 131952334995472) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13490512007) (lf 900806791725056030) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1153051261139943532) (lf 7852630117) (lf 7852630117))) (node (node (lf 112161729912970) (lf 141304224751857) (lf 8560172059089269456956) (lf 112161729912970)) (node (lf 8929061901273753084066) (lf 92363272028176) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306155323595) (lf 136350985551968) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 8560145008904202862600) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 3277107) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 6641584554839210524696) (lf 35737953558553) (lf 35737953558553)) (node (lf 131955422757064) (lf 1144046255204073536) (lf 131955422757064) (lf 131955422757064)) (node (lf 70926084202605) (lf 9445669791436188024844) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 352291) (lf 3473761) (lf 352291) (lf 352291)) (node (lf 138551150149804) (lf 837769590141796380) (lf 138551150149804) (lf 138551150149804)) (node (lf 104576584825608356753915930) (lf 116009483042852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 7674593222366639472676) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 40133852274697) (lf 139104664395965) (lf 1071954575231483954) (lf 40133852274697)) (node (lf 130304812884139) (lf 138550009159804) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485861384) (lf 918828893258481704) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 7674485120582419595272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 3350935) (lf 9445831947411052724284) (lf 9346855575561)) (node (lf 33538930286613) (lf 100062001020944) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707854109071898083468) (lf 1116991671688233012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788193594314408036) (lf 6124958620587021942796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 118757524684948) (lf 3244349) (lf 118757524684948) (lf 118757524684948)) (node (lf 94300641405253634983526424) (lf 819738701508034584) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 134704470204565) (lf 1144026463994642508) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 936826793187803150) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125906229469349) (lf 3309933) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866551) (lf 112155286831132) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810525) (lf 1044951123436044330) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 9445534696641506197540) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335431) (lf 136905641238745) (lf 9002947946860493013028) (lf 1335431)) (node (lf 15503646887) (lf 3449251) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 1080977167783411740) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 134155384815672) (lf 1826975) (lf 1826975))) (node (node (lf 2885804043) (lf 9445881521099733975230) (lf 936852081955274808) (lf 2885804043)) (node (lf 11476983951) (lf 83567178874896) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443769480) (lf 927833888658145320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 8560036922513145774088) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3227925) (lf 9445831971600308535400) (lf 1220629)) (node (lf 846776247694688404) (lf 131948912312336) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53331750412365) (lf 1116994970222854202) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 6936741460621285212172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86441664369572064459407374) (lf 3244363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150619963546) (lf 927828389891653660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023635) (lf 936823494854443016) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 801722101290909716) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 9463472261) (lf 16980598971) (lf 8781496947082539794470) (lf 9463472261)) (node (lf 128104447402149) (lf 3473791) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 756691605259616286) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1044951125180874820) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 70926889590881) (lf 1099005860212703288) (lf 42333143932933)) (node (lf 92487031319406406334308386) (lf 136347495137296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928551710789) (lf 1144013272942362676) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 1062924286098341896) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136316053) (lf 3260711) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 900803493189877784) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750363153) (lf 113256140750912) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 7231970430594467725324) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946361873) (lf 3359063) (lf 1946361873) (lf 1946361873)) (node (lf 95509714830349899919687708) (lf 11543248924) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8120901705) (lf 950352989393338382) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 8560226080294565445652) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 10134560903) (lf 141304224768245) (lf 9445588743135569625130) (lf 10134560903)) (node (lf 11611234443) (lf 13087637532) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 86867861569566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 6124949611188743929864) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 141304291885296) (lf 8707800054874742849596) (lf 43432789811215)) (node (lf 1482805) (lf 1144006672784883728) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 1135043457082949752) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 3408183) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136281) (lf 9150341748868272947224) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728707) (lf 918844281589432392) (lf 1728707) (lf 1728707)) (node (lf 70926084202577) (lf 9445777877827245113356) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1400995) (lf 3228003) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 954863182198259740) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 1099000915631702052) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 765702100364902436) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 79791760605864921497911300) (lf 9445872513899808129212) (lf 7674692309255023198258) (lf 79791760605864921497911300)) (node (lf 12684992653) (lf 1135009371618508858) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035271) (lf 6863008542915004121128) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 3211529) (lf 9002947961154144174142) (lf 44531361898505)) (node (lf 64325255864341) (lf 109955995140112) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 7527109351664846848054) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314358860) (lf 7674485122781442850828) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1269787) (lf 3375425) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 900803493190172696) (lf 34638710399019) (lf 34638710399019)) (node (lf 9002984002601856041108) (lf 9372062998708729348180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194321) (lf 8707709957593427836942) (lf 16175194321) (lf 16175194321))) (node (node (lf 6641602578041397330052) (lf 3244399) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 131948912050204) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 1153037514493132842) (lf 6510321693) (lf 6510321693)) (node (lf 16577781943) (lf 1044925280483213348) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90119) (lf 70926621024313) (lf 7674692301558441803812) (lf 90119)) (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (node (lf 35738356260921) (lf 927851479636181020) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241755165) (lf 950367285460631602) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 115457138711704186634747998) (lf 7674701316454277955634) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 131952334995520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 918826688061112360) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 738665109437841416) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3195149) (lf 8707908145663846449220) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 131948912050192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858267791) (lf 918834384642506806) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 7674512144379207122956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12550660251) (lf 3547567) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 1116976278525181976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974931) (lf 1144050653250650208) (lf 974931) (lf 974931)) (node (lf 16175145169) (lf 8560226076996030562318) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1089541) (lf 1121531563521933528) (lf 9445795905419894161444) (lf 1089541)) (node (lf 31338833174565) (lf 3375485) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1135023662652096540) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 936852082156765244) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 70927023841401) (lf 1153024867290284088) (lf 11476770955)) (node (lf 1071961176328683662) (lf 11542954000) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5167996939) (lf 1144006672785342504) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 8560054936911655288840) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 46731190509573) (lf 3522845) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 1135039055815114768) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 1135009369001033786) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 8560090967907697573900) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552427150) (lf 3490125) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738222026781) (lf 1134993975837704220) (lf 35738222026781) (lf 35738222026781)) (node (lf 2023623) (lf 1153037512211431432) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 936830091722686484) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074117765) (lf 16846250171) (lf 9002947947960004640806) (lf 11074117765)) (node (lf 15637749925) (lf 92369915805712) (lf 15637749925) (lf 15637749925)) (node (lf 8412670172895966150788) (lf 810734800788160542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1044949469739245648) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 70926621089889) (lf 7231979464182001549372) (lf 9887797112474035109892)) (node (lf 133602945179827) (lf 819741997224149008) (lf 133602945179827) (lf 133602945179827)) (node (lf 59929625468997) (lf 1080966176693944378) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150634525732254580904) (lf 7674692286165279014920) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230218758660702340) (lf 3244331) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 1080947480969052184) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 132505178595529) (lf 1144030862041055296) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 9445579719443640451084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6510092317) (lf 3440987) (lf 6510092317) (lf 6510092317)) (node (lf 139100906021037) (lf 139649520484380) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711885001) (lf 1062965520469164052) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 9003074038853966594068) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13355835527) (lf 141304224719085) (lf 9445669807928862441514) (lf 13355835527)) (node (lf 15772115115) (lf 10939531292) (lf 15772115115) (lf 15772115115)) (node (lf 57730333745221) (lf 7822338308443889827870) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 8559919828922833928200) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3195139) (lf 8781695117560772362300) (lf 113810124955787)) (node (lf 33538661834789) (lf 819754091852234768) (lf 33538661834789) (lf 33538661834789)) (node (lf 130305886822541) (lf 98962489475124) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 9003056017858387312648) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825410069) (lf 3359035) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 1080958478770372632) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632900) (lf 1144024264971386952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991999184976) (lf 6936714440123032567822) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10773348927599102173218) (lf 3228009) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 69823216705591) (lf 1144014369366392860) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 1062965521677123622) (lf 1728715) (lf 1728715)) (node (lf 8523817079) (lf 6936777502612443775012) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1106053) (lf 113643491687329514818043960) (lf 9002857874867945439268) (lf 1106053)) (node (lf 10847144904496058220550) (lf 3228021) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 70922862583865) (lf 927853678659469340) (lf 70922862583865) (lf 70922862583865)) (node (lf 16980353229) (lf 1153044112099770418) (lf 16980353229) (lf 16980353229))) (node (node (lf 900812293645844612) (lf 141304358985967) (lf 8707908135768241799218) (lf 900812293645844612)) (node (lf 1958059) (lf 112161125564492) (lf 1958059) (lf 1958059)) (node (lf 128107668971721) (lf 1116985074618204200) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82814444134824463330082835) (lf 3326221) (lf 8707908152260916215888) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 918844280247222288) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125297862) (lf 1144014369366474806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091597) (lf 6936714439023520940044) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1946329101) (lf 3260741) (lf 1946329101) (lf 1946329101)) (node (lf 103916399648923) (lf 1134990677303361560) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038938879508502) (lf 9372081028500401651824) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8255348851) (lf 6567779561946705330196) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 4630585349) (lf 8523849851) (lf 846767993437749286) (lf 4630585349)) (node (lf 57728185999399) (lf 3473789) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 139646433230876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 1062972120223285308) (lf 942187) (lf 942187))) (node (node (lf 11476885643) (lf 70927023808625) (lf 1044942872669356088) (lf 11476885643)) (node (lf 16174653609) (lf 4295196688) (lf 16174653609) (lf 16174653609)) (node (lf 13758980235) (lf 9372080988917983051816) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 7674647250169005228040) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371454885892) (lf 3227941) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930775) (lf 711652306021744664) (lf 34638441930775) (lf 34638441930775)) (node (lf 53331750395977) (lf 109957605818432) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995278) (lf 882782497342423052) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 4362330141) (lf 3457359) (lf 4362330141) (lf 4362330141)) (node (lf 68723570860061) (lf 837761893560287260) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 950357387305697292) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 7010609506107596963860) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 13221798021) (lf 70926889558077) (lf 9445534699940041080874) (lf 13221798021)) (node (lf 1400875) (lf 13086752784) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 837756396404949022) (lf 4899528711) (lf 4899528711)) (node (lf 7852597349) (lf 1062977069569114216) (lf 7852597349) (lf 7852597349))) (node (node (lf 94567463469188) (lf 141304359002361) (lf 9002866895261339729980) (lf 94567463469188)) (node (lf 133603213631667) (lf 1134993975837704208) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827885064449117683724) (lf 1117004869317623884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 9002857859474782650376) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691175943) (lf 3162419) (lf 3691175943) (lf 3691175943)) (node (lf 31339772813337) (lf 711652308303462424) (lf 31339772813337) (lf 31339772813337)) (node (lf 1080978823360118984) (lf 139646433230912) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017742) (lf 8560172032700990390284) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6510092305) (lf 3375457) (lf 6510092305) (lf 6510092305)) (node (lf 138551150198964) (lf 98962489376796) (lf 138551150198964) (lf 138551150198964)) (node (lf 1007709) (lf 950352990869733412) (lf 1007709) (lf 1007709)) (node (lf 136905641074869) (lf 747687701855387684) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1122313) (lf 141304224653501) (lf 936846584397103154) (lf 1122313)) (node (lf 11611234445) (lf 89620801388574) (lf 11611234445) (lf 11611234445)) (node (lf 99135164195684672269221896) (lf 819749701456150568) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 639585917635510280) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892706439) (lf 3285391) (lf 9003074060844199149628) (lf 13892706439)) (node (lf 64324987412517) (lf 100059853537296) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 9150485879449511854132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930661) (lf 9445804897225986129928) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 119307280490633) (lf 3522875) (lf 119307280490633) (lf 119307280490633)) (node (lf 94298575369917379513745432) (lf 810731502253277208) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 134704738771141) (lf 9371900864724097204300) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 7674611224670521081870) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99517413531813) (lf 3178861) (lf 99517413531813) (lf 99517413531813)) (node (lf 11732696719620923932726) (lf 1135009369000722460) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1663131) (lf 950363986388828202) (lf 1663131) (lf 1663131)) (node (lf 17114800375) (lf 8707664933691781955620) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1597573) (lf 136905775554793) (lf 9002866882067200196644) (lf 1597573)) (node (lf 15503532199) (lf 3375481) (lf 15503532199) (lf 15503532199)) (node (lf 8657575997) (lf 1117004865827602460) (lf 8657575997) (lf 8657575997)) (node (lf 778271) (lf 127557509644344) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 141304358887615) (lf 9445831941913494585394) (lf 1138699)) (node (lf 1564815) (lf 1144046257687216240) (lf 1564815) (lf 1564815)) (node (lf 7969930299079227113608) (lf 9150485872852442087464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 6936723444023752441864) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3522835) (lf 9445804936808404729936) (lf 12013723795)) (node (lf 134702859460773) (lf 1080976068271767568) (lf 134702859460773) (lf 134702859460773)) (node (lf 8781650092016033906830) (lf 1135007169977778230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 7674593209172499939340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85837127663780156267462668) (lf 3424585) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 86865713807388) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023641) (lf 116007603994632) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 8560027921910960783380) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2483200005) (lf 17114833147) (lf 7674692302657953431590) (lf 2483200005)) (node (lf 57727112224777) (lf 3383707) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 1144050653250650140) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 950367286265937982) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 70927023743041) (lf 1062963868517138488) (lf 42332338626571)) (node (lf 63225610018867) (lf 116553869918224) (lf 63225610018867) (lf 63225610018867)) (node (lf 1679437) (lf 1080962878159061044) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 882780298319167496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283283) (lf 3162407) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 819738698689249304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395921) (lf 112156629106752) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 1071933684510556172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4362330129) (lf 3473749) (lf 4362330129) (lf 4362330129)) (node (lf 68723570810909) (lf 1116985074618007580) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288969) (lf 1044951121422778380) (lf 6510288969) (lf 6510288969)) (node (lf 112434676557187076642734132) (lf 8707709960891962720276) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 2617319431) (lf 114852675792889672658419804) (lf 7674692304856976687146) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 89620398735384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 918821190502973470) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 1153055659186454644) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 1157564759124410608) (lf 8707746011679214305340) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 92365419511824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 138550008840288) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 9445588724443871952904) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282175639) (lf 3391797) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 6715371531134182948888) (lf 66524816023607) (lf 66524816023607)) (node (lf 696403) (lf 1135043453861691456) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 8707908114877520871436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 417827) (lf 3490145) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 100059853537308) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 122606552809508) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 8560036937906308562980) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 40134926016521) (lf 9445872513900345131228) (lf 1098976173398360114) (lf 40134926016521)) (node (lf 12684992677) (lf 138551552737404) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 94569275064360) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 9445372551661757775880) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 3449251) (lf 8560226103384309628990) (lf 1140973581)) (node (lf 64325524332597) (lf 1080963973643681808) (lf 64325524332597) (lf 64325524332597)) (node (lf 1695823) (lf 1135006070466150452) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 6272532573176966791180) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 972861642219094152) (lf 3277117) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94300641436780481642561560) (lf 9150404799263056248856) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9003002018649834406084) (lf 9298239989218691383372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 1044913185855307790) (lf 16175194345) (lf 16175194345))) (node (node (lf 99517413499013) (lf 3342701) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325087) (lf 113254932676636) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1062965521945559082) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 846766893926121508) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204363) (lf 141303956185305) (lf 9445669804630327558180) (lf 1204363)) (node (lf 15503515783) (lf 3473785) (lf 15503515783) (lf 15503515783)) (node (lf 614467) (lf 1117005965339246620) (lf 614467) (lf 614467)) (node (lf 8657838161) (lf 140751649374264) (lf 8657838161) (lf 8657838161))) (node (node (lf 2885902347) (lf 9445881521099197104318) (lf 1044938474622779448) (lf 2885902347)) (node (lf 12819193999) (lf 83569326358544) (lf 12819193999) (lf 12819193999)) (node (lf 8560262142083443753096) (lf 9150539916047970631720) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 9445480638052814864392) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46731190509587) (lf 3277077) (lf 9445831973799331790956) (lf 46731190509587)) (node (lf 1098981675319574692) (lf 136347495694352) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62127843434573) (lf 1135009369000771642) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 7674611223571009454092) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 105014032031887) (lf 3375437) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 954849988058529820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728663) (lf 950373879711924232) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 6936777493816350752788) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000343173) (lf 17114816755) (lf 9445579733737291612198) (lf 10000343173)) (node (lf 11342766217) (lf 3506559) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172896167502018) (lf 810742501530304542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1062965523690389572) (lf 1925351) (lf 1925351))) (node (node (lf 9887580933094851559428) (lf 70926889590849) (lf 1153049056546455608) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 138546786828304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928551710733) (lf 100067101376566) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835670185) (lf 1071931485487300616) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136283269) (lf 3309863) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 918817891967795224) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 62127843385361) (lf 1080977167783411776) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114734831) (lf 7674692288364302270476) (lf 17114734831) (lf 17114734831))) (node (node (lf 4362313753) (lf 3424599) (lf 4362313753) (lf 4362313753)) (node (lf 11658900734477227950108) (lf 112161729380380) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8120901657) (lf 950352989795991572) (lf 8120901657) (lf 8120901657)) (node (lf 139104664576213) (lf 9002947938064399990804) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11208302727) (lf 141304224768237) (lf 8560172049193664806954) (lf 11208302727)) (node (lf 15772000427) (lf 100060054863900) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 1080950779504230430) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 630578718380752904) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961376916589078724614) (lf 141304291852528) (lf 8781587031169715273788) (lf 9961376916589078724614)) (node (lf 33538930286643) (lf 102266124582928) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912724033677) (lf 837768491032854580) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 3424567) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542185) (lf 810742501127651352) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990867) (lf 8855355999663247949896) (lf 1990867) (lf 1990867)) (node (lf 70926084186217) (lf 9445795892225754628108) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1466531) (lf 3309923) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 100062001020956) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1153044111160246308) (lf 1810587) (lf 1810587)) (node (lf 9150688575524852891828) (lf 8560054952304818077732) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 79791760605869319544422404) (lf 9335178535360133824700) (lf 8707709977384637136946) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 6442975267) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614601) (lf 819747495453573160) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 8559955857719852957704) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 3227913) (lf 9445669818923978719294) (lf 5435957263)) (node (lf 33538661720085) (lf 112155286831120) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 837769592691966006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 8559928838321111941132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3959660571) (lf 3408193) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 918817891968090136) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002017000365523092) (lf 1117024657037197408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177961) (lf 8781496933888400261134) (lf 16175177961) (lf 16175177961))) (node (node (lf 8412526040113757855906) (lf 3285391) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 136347495432220) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 116010422566962) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 1062939679261130788) (lf 2039929) (lf 2039929)))))))
set_option maxRecDepth 524288 in
private def p35234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc36686c30ffe1edc12a8a0b232f288c4a1486d8dbe1c7c134886d058615fc5ee518f9d8e196c75c8ee51f6a213c40187b7141e23b44ba83c0999f399476c877f177f3b7c27a84c9177d32ee0e981f51cfa243475c810d0f220cac15f894f11ca26245058cbb23163b6420d865b007215943da842d0ffe2014401845f1dba3b943c286c899773ae419581d30f2207d473e810d057e253c4728961044a091c76e880518eb44a41ba41f5921a3ae40ec804b03ea3b7c3368201040a089411d824705ba0c54187831b1d363b747638eaf1dc6074c33c832b0c9e1e4465d884b109e3b943c0871f0dbe3a941bf820d057a2d2e49c8a2512a107d6025890d1d7207640fa8e6516960b7418a830f06363b1c7578ee310a6075c3c886551976080431c86671dba20143d98a0b11ca24dc4a78c751d36333c15e837906fe3a940538268999f0ca4660c2911da531d60eb822f065631d265dc79103ae330475c4b4b83ea3994025890d03b2081433986eb019e036400f80a90292182c27541f5969632ec752804b121a3ae416e8315061e0c6c7638eaf1dc6214c0eb87910caa07d48c58cc1844a08ec1238e9b1dba0cac40287b31416239449b894f18eb127c00482be83eb3b8c75780b50dd6243475c81d91db213d426481f5040208ec1238e9b1dba0cac4028cc1199e1fcc1a28599104d07d64868eb90cce07d476e8c75045e45e61448e9a9977026c5a59197062a3b1a5a5c0b50dd6012c4868eb903b208140fe863b0cce19cc338823b1dba3b6477184c9100a2d2c76384f5196a333c1728eaf022a448c16c87f30716209c2cc834689eb13d42ed84ee96971bac42982f7197632d430784f4921b076413d827704f209ac76f8ec71cca3a94369809b231e45e476c86731696080c112823b048e3a6c75c8edd0cf2243473e91a30292193421085630aea3b8c42982f7100a1edc5068a0f11d223b44f289f30d4a1bec22f84b70885468e0ea810b022a3abc1bf832b04ae251c50a82df12a60aea8d0c4af09e1243676e864d1d7210847328ec7023a065401882f5121a12dc22184470b8212742d4915122522cd2486c09b0da607540638905121a2394479894313ea095c37d83a917992d2e8bc8ed90ce609ec76f82771d8e09e4732826b1d4a463c04d86d305ba465c73e91991d5e0c4477186551dc6214c73e8031032a026c3698d9f1696467e37d80c7233b27d48cdc9cd12192d2e0ca8421096e110c22385c10af6183455f8c2d039605c45a5519980620654210809b03aa0dfc0868257128623944828919018e04bc25b8563088d465e16e86d303aa0c3c18d8eb91d5e3b8c1bf865510a61e4412b8943128e239447689711416254c1dd87b306ae0af28bcc2791cca09ac752809b04f63b7c36981d504ee3b1c32b84c9006a45e48ca8eaf06fe095c4a188e5120a27bc06386fb032a214c73e831b1dc5465601a841b061e0c4473e8ee3032a1594063842f232724248c8ca15131945e613c8e65006a09ec76f84c90cae106c13b8ec704d63a948c7809b0da607540ec82a9040618ec3388ee310a61bec4f789f311ca23b44a1898d04ae10bc1bc837f0aca3abc8bc8e7ca31f026c36981d503b2004c013804f03ee012c76c8e7d0836195c2648195018e241448488e511da250c4c68257085e0de41bf85651d5e3b8c8c6c79905b107ee0258e7d008e399401380130836076431d864b0cce19b433881fb1dba3b7c77184c90aca10bc4c4898d11ca23b449b894313b624244f9918d1d4a0754369809b04ae031c37d8379032a212c1e98ec6a31b0a3c14682891dc239d474d86cf0cee01640e9863504261e4419382d71d5d462e0ec804f0ce608028c4c09b1cca025c13c8047019d461e4f99185942a24ba8c1c659006e07b28c0c799071a0b628bdd17b1cfa3ae417a82e305fa3b1c7578ee3071a45fe338917d8f320b640098204a2f7012c102863b0ce23ae477182f705ca3b1c757838d22f3045416c49dd91da277431a51778dee45d64a18a2313dd45ce1c582d305aa004c31d82048e471c8c31c8724a2e3075402c820e925328dc494516f8cca1b028b6c66b10ed45ae3cc83110fbd2d5e1b4835706d62d5a1b6c35b06da2dca20ac4152152427420590ba882b1054871840721fd1056207841521913ed67638ee5082a3ae27cbcfb51f2e0c0c8044fb586020c147da51679002459a8b4c0570cf2083a8b3c75f109a362a8b2c0b10be5458e3cc86630fb1458650d8a1d1301266650f86cb94122662364c6cb0c6e1b228afc61922851226053826f019d11e624484790b5945761cf915b908e21143245159a26e06a48abc1850049127e33c82108933127c2ca8498a2ab10842ba866f088d454e37186e10be545462e48176a29f17240bc514d93a21aa651589b28d4f1aa431186a6a29728ac4e844cd894613328a4c13d02ed451e30c84510956150c2885145907a096c1e3839ca287114428a51419086227a89fc83d10fd44f62e5817887371ff4324417b82fe0eac1c3417182f616640b84399873617c41cc513b8da61bd289cc6770daa1cba89bc159030606a289ac6630d811c1638287150c9144ce38387170c9144c60c381a2a25f0ad419b512d856a0e94183512b8eb61d5c87251299cfa059c75c5127814a02a42f9512583aa0df41295123822a0b5a890c1d103d1) (ReplayFast.packedGroup 6 0x3b1c04e840710a623cc1dd43bd83ea39f40978eb91cca0ef41948eaf06123b1c203828911ee3a921dece6503ea39f4486812f0476462c76c88f91dc6159432d8eb912420c247638407177e06543368725077a25d44768a0f0f6e1ffc4028edd0d061dfc36149219cfa3b8c2b280391d5e0434509894f11ca24648d248f9825e08ec0fa8e7d121a3ae40ec8671040207fc0238311062e39947578ec7032a04341bd8329080e0aec4b9894e84af0a24752412f83ea39f44868eb903b23a6c0e9812f1dc619c412b8ed3065a23e4763831703fe081411282470022004c023804f1dba399433c8921041a24e4474894512a227c47528a1323023aba509c10d057527c604d82590d9a1b543698ee11dbe1dc4439871e92433b647328379231a3abc1c28ea504d21b7c37282ad1dbe13d477084c90ea633c247cc2571da604bc7718671121a076447c837906f63abc188917c91f33a6c12b8ed312423a9475c8407065a074c0fa8e7d11f239940ca828f051a3b8473a867b00b2084c49b897391ca25c41dc48f99d36243475c82571da60cb40978ee30ce2074c0fa8e7d03b223e2490c90d1d72095c76984071d360cb40978ee30ce2074c0fa8e7d03b20df447b8e6511f3011c1008205044a091c1888edd1d5e19e4086820d16960aea47bc19501360ee4479c25106e3465c4b84257825e3b8c74d81d303ea39f44868eb906e23b7c4798ec705163a9412b8027008e013c7328ed909ea065404d8657099232d48ca80c71d5e2414086832b06fe23944a782ba84af04bc771837111e63b1c76f828b1d4a1b4c3388e9b03a607d473e890d1d72076410283111d5e0434195837f0576254c47689472312095a479cedf0ce224340ec8317040a011c0278e651db213d42648cb486e304bc771890d06e23b1c18b886d90e60f523c7c2971ce90dc61d18e9b025e3b8c1b88fb510da04bc7718e9b121a3ae465983111d5e0cac1bf8cbf07e233121b8c67103a6243475c81d90f02219c38f86cd0db21b7c7708ea50cf60a5c73a809d00b209544a288e9127245c41098225065607fc1888eae825f3a6c0fa890d1d72076465d8eaf025e0c9c1968ed30f1e3b1c1b88edd048e199c8c58201008e2efc477c77f056111868cb890486e3243465d8eaf064e3ae41968ed30f1e3b1c0e98679045e0dc44258853109e3b7c772866d0f021c7c36686df1d4a0a5c73a809d22e224e4474894504a90dc64868eb9045e19e4402864f19763abc193832d1da61e3c0fa8e7d06e21a9422f89730f6e282c472893708c11e3e0ec830922e5118675c88050c9e07d473e822f0cf20dc4352845f12e61edc50988f312422844477898f0d420ccc198832d0f423b1c4f8846708c23b62233c421009e19cc221446183ea39f422f8973121a3ae411788050c9e1e846d08d9d1b3e106c213803908ce1184217858f137a26fc47c88f7139e26b451d8c750f1e3b7c263875f0c4233423c7c9f913b61d4433c864f03a6368433687210d9a1b6436f86351dc23a943c7875922e2222439a84a309f931d62bf857d0c1a170c0c88c3493e307d473e84b713e23b6420d8039085d27c67638eb9065a3b4c0fa8e7d1b3e10840278673088a182c2bd85c313e23b7c2738e6500620654894813093e31d443af87531dca3b844f4c89711bd25ce2b185651db2246e210804f0ce611121b8c90d1d7220143278cbb1d5e07d473e81d913c6279447288e9126e246c4b989f1141a1edc3d985630aca18bc76c8421009e19cc2238205096e0c241b886fb1dbd21b61458ea486e33b1c2738e65032a0f04763819500623ae4117867903a60d540958009041d04be74d81f51cfa3ae46678225048e3b7432788050cf204bc2b185651db210840278673088a117c35289e911de259463a412f9d36333c1238edd0cf2243475c88050c9e089465d8eaf0f42074c0fa8e7d03b2367c4368ed90842013c339820506123b1c09786a10d4a117c22284430c1615ec2e1918f06e225844b188e511d224dc48d849f000200248d2518f8ea23a6c76e86791d72201432781d31f6a2384425918f0f6d04be402864f03a6278c4f289e911ca23a44778937123628344b2849f0f6e0dc40008009076a04ba436cccf048e3b7433c890d1d722014327822519763abc0e981f51cfa00e443687510d42278c4f289e911ca23a44778937123628344b2849f0f6e0dc4004884b025e0ed4763830907a921b60fa8e7d0072333c1238edd0cf2243475c8805044a074c43691a298eb31d475c51a38836193c4c489e3141610bc35087b7096e1bc442591aa999f07d473e890d1d72462c76c841b0cb600e42b28ccf1dba201433c822f23461edc42591a9126e23944c489e3085e1a8425b87510de246ae3918edea3533ae41178679234f074c10651a5a25204b28d1c22f0cf2074c8c7ca0b10db239449b820c8e4b07d473e8e65032a19b476c85650cb61e8448681d91b3e212c4278ee50f0221b43928ea5096e026c8ca4ccf83ea39f4486918b1db2159432d8cbb1d5e1e840ec8d9f0cce08040ff8011008e0c247328ec7032a333c8c78bbf10da468c752884b01361c9425b9194977f399473e8195177e3b628d1c90d23163b640fa8e7d0aca199c65d8eaf03b207fc1848201008e39947638195199e463c008865b0f42074c6cf886d1d4a026c8ca84b70e42)) (q (ReplayFast.packedGroup 6 0x39f418583caa3f70194746865902c6470c7698eb903a2079c4958a23126e250c8fb8ea50da647c41968e9b052647d473a51f7a3ce3ae28f8c40d06dd47be75c8807100a3b94771830d10d60f328e1ceb900ca3a3417c82fb1cfa4714771433ba3863ae40328e8d03a23b1c179833b1d4a09c41378edf23de39928e2c1df23ed23a633787da86773ae40328e8d1d8e0bcc19d8e9b044e47ec3c7d1fd0f1d0cee75c80651d1a3b1c17981d1238a08d476e8293052239d4769809d080e0df4128894712862854511892f12e223a419d83bb1cca00ec01b884b05023b6473e8edf0cca21444298ee51dc6206c3cc83130fb5471675c80651d1a0bcc8dc892b1446250c14882952389476636a91f4a373019474681d12371470e8e18e9b23e23a9414891d8a38747c47528eb900ca3a3411391fb052e39d404e805923fa0b7417c82fb05e639f47718ec70f32470a8fec05903a247f410786230c56079c8ef91f4a3fb074449b893914462894495894503ce18948fa51fb80ca3a3411381d11da60cb48ec8ec705e64744511892b2373079c8dc81e50cb23b8c2238edea3b3019474681d104fe09f476f91d91cc9018e03185ac92ef27fc4bb51f99706071459d51f7822a0c4c8c651f5813a095219dceb900ca3a340e881ed03ca194c1138edd06763a6a8f9c5c70d7e209a8f8ceb900ca3a340e8826d04e209bc7638edf1cca0bcc8f7c659006607b48f6c92b144624dc8f351eb867a16b28f4c1d1044e08328f3c0651d1a0a241458e9b1da6089c67851d1926e250c8e851e580ca3a340e8912504a23b8404e91e3853639d28f0c62b042510be20d84c9085d0fb60cd83eca3bf465c4954991939a26428eec90d1255476e0328e8d03a20a648b98252a3b31b4c04d88e9232e09528ebc11523ab01140a051d380b2084a8e8c37d04a6094431580070425473e36986faa3531d4c8d451cd88aa00928e5c09b018d472620d85650859471e00d82daa38b3b8476991258daa44928e1c11503be019474681d122460b641938379071a082c75291c1927204bc12851bb80ca3a34013803b006e3b6473e8575022a0522223c66900ca3a34013803b006e00cc76c8e7d1cca10842ba8446a373074432e830103cd46a636786f491db250c49b825304a218ac003820e91d3026c0328e8d1da60744474825504a21b4c1be8edf04fe3b1a474c94711da254c8d48e9b128a23a449c892b00ca3a340198ed300ca3a340e891b92242188c106832d1d7146e60328e8d236b089c75c51b38b8216b28d4c9891256019474680331da6076c8d48edd0d0646cc757833b05ba46d489091b91db2470476f91bb1db208943cc877f0cc2106c36186c5103a117c24b842d0846158c89987e0a383106c0328e8d125600cc890822513de262436989e1099223dc3a8842b1dc6117c8dfc6630d8946e616e80651d1a46e47718eb905f239f408a91bd809a15d40a451b980ca46e474651bb9dc646e617d8eb8a36f1dbc36251b585ba0194746864b0cb2197432f8edf1dc63b643cc842122661f842ba8eb905f239f219dc68303b6019474681d11b3e368c0f681e50c96196432e865f044a3b7c7718ed90f32108432487030d861b1440b8479067601a411151b392560194746803303a20e148d681ed0c4e46c615e91af86523ae28d6c0651d1a46ae1708eb8a35324ac0328e8d0066194c89091a5846a3ae28d1c06b044546560269154a31f1e6489148239046165c41549e7942a279a8c4c6d90e3d46060c581890049241e5128906a2ff183c43d517d90a61bea8bdc94711ca45c28b9c6d51dc1238e471800c9f6b239c0064da18cda1c7a6ceca1512e933c60e9832d041a082c33d80591dc20a8c73a4cd1942a27ca667c421088f139c2234cc18836196c2b2842e997707640258315040932d627184d90be5253e511894e910317b4278487990f217744404c7583260ee25dfc421088d284603585ac941b19f43624a0b8cfa1b0a4c7c98f13fe28424f0c6d303aa026c26489e093ef250c511898893c345dc12a497380360522490c1d922fd23d647a89f6921b288c49b48f983b2013c339820291ef195420d8035099210bc3d886fa91e719f440d86c291cb23b449d47b58c6a23d44f046878846019c286868708b91c9636982528443192401282210c9200943fe8161068d0ef600f826105b10dce0ec86710f32081400982d683f71e643ed41f590d6206c3ed406583b2243475c81f51cfa019416e82e322f60bd417e81fb1d5e3a947638ee3044a08ec123879903aa19c474d8edd040a19e40098047231a0b5c7328379064e08344f88309927204be512894480cb04bc660812f06e608ec0fd830900c90dce0ea8256861308ec0fd825706fa0e1418441fb921a462c76c81d903fe07ec0fe406583ea39f4486812f0476462c76c88f91dc6159432d8eb903b20dcc00880970402199c33680651dba3b7c14488051d4a1b4c12c8943128e23944768a0b12a61edc509885306133abc1848ec686e707d473e890d025e08ec8c58ed911f23b8c2b2865b1d7207641de80470402199c3368edd1dbe201403283731d8e0c24757879114261ed44a78a2314150dce73e85650cb63ae420388530f6e2834474896322520dca032c66d1dbe18dc47c8ee3025e08ec75c81d9064e0ca41118eaf00ca0a241848e751d4a) (q (ReplayFast.packedGroup 6 0x1c948ef81e686770cf4769824d1d5e019474681d1088e19a41e68edd06763b1c13f8873093e3a941c284e91d360a4c73a809d04b2251c50a892f234a019474681d103d60b741ea44e9867a3b4c1268eaf0cd20f3476e844706763b1c13f8873093e3a941c280651d1a074419a822b041a24dc49c8a23144a24ac4a281eb13e209641768e65012e39f402280ce893f0cf4769824d1d5e019474681d1051a0a2414786df1cea3a6c770871f00b20cd411587510f02127c772893b110a28544fe872c879b111c1e68ec70677093475780651d1a0b9c19e8ed306f607440f6892b144624dc4a1825306763a9474d828d066a474c73a43cd8efe19a4223833d1da6093475780651d1a074413f88730e3e1b7c7528385079a39944f88947142a24bc8d581ec879b09fc3bf866910e61c7c36d86df0c8e18fc391833d049a367c6d184e709d2449c1e68e9b240e090440b881d0d8a125c2d4806b0686088a1e6c33d1da609347578ea5070a019474681d1066a033c0228e7d05da284c4aa89ff127a25241c8c213000e096219ec391067a093475780651d1a46ac1458ea500ca1e3c746427584ea21cc1e643ed80ca3a340e881e503ce009c01d80370066196432e8ed91cfa399476f8ee309ce45521e9c32d0cf647a2126c24d07da0a2c75291c307a601947468291052e3a6c8fe8e7487db0f4c1268eb900ca3a341bc839307163a9476382f3237224ac511894323b50f4e12683919d7201947468227067b0a4474d40d98cd221ea06ac0d50022036219dc28923ca3a9212bcd9d125d0936769833b1d72077c0328e8d1b3e368c12b833d072209341858ec7080e32fc6398359065a0d6c11a8b631d36332c76e85cb0d06088c14a806b00d23b842d688190fde3b944428ccc849b0194746833b1da6095c19e83d31dc619741c882dd049a0de475c81d11cfa0c9401b838d03da3a944958a2312860fb46398c6f06ae0f7c1aa8c7918722d4c0a9882b8b9605da1f6ceb900ca3a340e882271d360a4c73a809d04a10f4e1c88eb903be0194746830d06263b1c2038cbf18e60d64196835b046a2d8c74d8ccb1dba172c0bb868302aa088a1c8ceb903be019474683d3196632c41a98c6c867b095c1268ed306763ae40328e8d1b460b0c19e8cb318da101c1b38369044e3b1c5af8cb91d360e441c781570fe60a4c0d48295187e228c1f18cbc867b093412b8ed306763ae40328e8d1b460bec1798ee31d8e0e442068c73044e08d41b18e9b1dba332c19e881b113a3b946668885052a3b8212bc24d06f23b4c19d8eb900ca3a340e88d9f1b46089412b8ea507da3a6c19688ed144624ac41582c312c20be417d82f31cfa3b8c76391bb07220e3c0f4865f0cb23b6476f804d196a45524b0c0651d1a07440f381e50cba46ec771482b9d72103465f43ed844a095c752824d06f23ae40ef80651d1a07441208edd0ca6085414a8ee10daa094c4a38a15125e079c16e83d385f20bec73e918f1dc5095e1268eb900ca3a341c68ec705e647b48dc424d9da6095c1e9882b1d8e470c11291b9125e28544ba8eb9080e01941f6824d06760a24752837d16c20ee40de8ade905701947468ed307a60fb476e8653049a089412b91c3105624ac511894312c23b7c0328e8d03a20a241498ea51cea1b4c8fa4961a386095c1e9822500ca3a3476983ed1dba194c415892d144a258c19d8eb912c20c2c6758ee52252480a4b0cc711dca103c659482b80ca3a340e88c7b03d6009c01b8e7d022a05021f6c2251d72090474d832d07da3b1c8e1833b105624dc511892b18f60f2a415c0651d1a0744106820b0cf601648f18ee087db3ae419691c300ca3a340e891b91256288c49b91d119e23a921e9c2571da60cec75c80651d1a07444b0822710563a6c75282931cea02741e98ec7080e0df45b0825106b22514512897907d90f4e75c80651d1a089c74d82351dba1a0c662833b23fe3b7c903877f0cc21b142e383d3061a2094675c86f07a133160ef879b067a471c11143d383be31c41e98873104a1e6c19e82d498e321bc1e6496184ae3b4c19d89611d4a31c476391c306762d4c6628c6c98e30df46384cc5861644a263dc0651d1a0744186830b1dc639f432e803703d525868e1833b1d72019474681d118da479c49b8a23125646e40f292091d8d20ae75c80651d1a089c8bc425790563b1c75c8ed3080e470c19d8cc506fa3a9412b8225237224ac511893723ed095e75c833b080e01947468c73198a089c1be82571d3520ae7698eb900ca3a348fd8edf12c23a6c4158225046a3b743bf86610d061b140ef8171229e0454185815705a520ae75c833b12c23a6c9008ee5081e058c8e1920312ca27fc498833b2402470c67585cb1056090463d830d061620948f7c5ab02ed20ae0328e8d03a23b744158653088e07aa675d1c30676019474681d1240e3b7432991ef03d633ac904c037061639f2903c77f0cc2481634182410d85480e75c840f06ee1ffc40388031dba3b8c330830d0f3221cc3ed520190de0f341858170a3e3172c3f7882692c3058c8e18eb900ca3a34113832d23e207444b08965144627fc49b8931041a082c311800103d547ee8e180651d1a074432c91ff23f625944ff893103cd47fe0328e8d23860cec75c81d1044e3a6c1498e7505123a94369809d04aa251c50a892f2306) (ReplayFast.packedGroup 6 0x187424f51ffa076131478a51298ab6183489451fb8e161bfc6ce51f78c1e21f28afc54722bd44c60a9861d07ee44c28f6c55b225128a64068341868228a28f4d1b71019479e30e815f030e06a28f2c60d10fd478e25585f2a3c317bc27951db8e7e23828e9c47f0b590d065158a18867f0cfc2d58340a3a324944ec8a30a38f20c43d491c3875a216274dce9b101147060ab91bb8b8a05d28dcc5570f4e15aa4aac61d12a90f361fa83cc987f171466545d78bbe175c61f51b78d5228628dac3610f5a20328d8c7e70c6146be2e48174a35b0cdc4aec38712ba46ae5158968a34b155c214856692b728dc4ad51a38e8a45e28c7cb61142d26f62258a37137a163a8bcc7f50ff219222bdc5c50af526164c38984935f28244d751738faa183443d51558f522032897c7e906a244ba8a9c2b502f5452e30e83fb226144a609e857a9dc716f4770c69710213b7e2db853b0c413b6634186c49d5f449c0124ea5907221ea74dc58908e53a363f988249cfb1acc3248e758dfe20ec43b4e658cce07fa277c5570b6218842b48519084e13ba6d1c60d0af5367e2f8887a92bf28744af4d9d8fe21fb4324478f8f1e28d2507ca15141d33c6420883f0c91035e00f80d699d7157c41f879e999b186c42183fb1145332e2ad860b0af533162ad857a997f10c42bb4cbd8ab615da4ebc9d913ad32e608a82d2996b186c201873f114102560ae84550b59024e049800f012924be359892e996719f433091b699631c9c3b54c7b856a421263cc7450e9219223e6c7bd0f9a1922638c8d30fde186c3dc87c5106e31c263bc83107522162639c2b520f531c644d8c6f8e6e1cec3244c6d8b9605d261fc15f03452eae2e5892295a72eac63b81c515a530e64eb89d913052d8e2e386b910512d8651b8a3496bf183c387887c96a718543f583e111112d2e3f583e10c612b7e5158a2893f728b44b0856a93e326d442c8a1d145926ce23a8995936625f6515899492f30ad41c349638b96250a4b0ca1d136925561f9815f226118c630a882f115a18c44448951945225165158a389287054c0ba493b8cfa226a49bd14b145124be3f7861b0d56192442087371135248e0ab817491db156c3e591530c91239e3dc87c50c9121b65158922903b275c4ec8a208f1f28dc4be468d82ae1fec1a14631915a13a64178858893f054c89844478b862092205c185034507a601d81e887df182c218857887db01f449b8a2311f50f56346868b0b590f3642183918ff6227219ec1db0d1a468a19dc24d235a3aba13ac94f1255083633785750fc5078e33086c2812f198c3614005867a3b4c1268eaf00ca3a340e880971dc60bbc32e879103c60e14752828d05120a3c73a8e9b1dc2016419a867b042624dc49c8a23144a24ac4a882bf000a46d40f541e3849a3abc04b8ee30f22019474682ef067a3b4c0e881e31d4a083474d8293079a39d404e8259128e28544a991b0841b078c752824d1d5e025c771879100ca3a34177833d1da6074419a82bd12aa27fc49e8949041a39d414d8ee10daa19ec1c8420d813a01648f0825883c7093475780971dc61e440328e8d05de0cf476981d1051a0a241478e751d363b8419a80590cf60af45a58212812f0cf4769824d1d5e019474681d1012e0cec32586230cb2194c76f8edd0efe078c146828904e21b7c73a8e9b0e3e0cd402c884b10e6219c1098ec71dca24dc1bd82e70816288c4b883ba83c7025c19d833d1da6093475780651d1a3a941c282751cea0a4c74d820d066a251c50a81e2841b0cf4769824d1d5e0e140328e8d012e074412941e38c4e188c0e8893b12a608340f182bc84eb0cf4769824d1d5e3a941c282751dc2019474680970676194c76e86591dbe074406d809d054e09649038947128a206c50a8a251d723b9449d8979110a0f5213ac0970676188c19e8ed3049a3abc0328e8d03a20a3c14a829b1d4a3a6c73a8385066a016404e82130612096204bc33d1da6093475780651d1a074431583cd1d360cd404b8ee1051e0a6c7528e75070a016404e91c10425025e1268eaf067a3b4c1e68e9b066a18ac31886cd00ca3a340e886d50d9e3a9476f81dd051a09c42238e7500b2084c49c8a2511ce0fb41bc837b04d23b1c04b800d021a39f418c827487db019474681d1079a3a6c315824d1d5e0cf476983350daa3a941468e7500b2084c49c8a2512a21b3c76f82710c5e0af416e82e710da3b1a1e6c289052a45cc752433b867a3b4c1268eaf067646bc19e8ed3049a3abc0328e8d03a20f34770828f052a0a6c7528e9b1cea0e1402c809d04b2251c50a893b236a082a1e6c62d067a3b4c1268eaf00ca3a340e8867b1d360a241498ea51cea0e1404e8259128e28544a991ab05790cee19d8edf07da0f3477043ed867a3b4c1268eaf00ca3a340e8828f052a0a6c7528e9b1cea0fbc19a8059128e239410943cd86763b7c19e8ed3049a3abc0328e8d079a2894496894507de3a941448e9b07da3ae2207c1d1057600140f643ed849a3abc0328e8d05c2089c1f643ef83a20e1439243d5867a3b4c1268eaf0652479c2078ea5070a0fba1e6c33b1dbe0cf476989fb079a3b9444287550e590f3649c833d1da6019474683cd1dba198c3c2881b1d720f4c9028e9a879b24e419d8edf1d720cf4769824d1d5e019474681d105c2479c11a8ea5070a)))) (q (q (ReplayFast.packedGroup 6 0x26da4adc95b225d4a062fb87ad25014a562019202a52748b435489d10c4126562ff8429132a48b2948c46d12fa132a947c15900494a363f3928b905e185a944c5ef0a2d4a1e3788768a50b1a4441347e38cde110a3eec7e30c761f7227ec4a309f94a0e3299120a50318848a6856aa4ff056408d525181b613f28fac837113d3b864638ee0a35323c44e1424d9066185a032c24d00ca0c7a8ccc7fb1139460e3328442a2d3182441883af10b1456610a83469f6b3ed440447678de21d9a8a4c04f0ce60812896c83711393ed62c4846c9cfb20dc44d4a37a4ba226a515c4a309f508f6187823d06892896161833e9447085419f4a1d8fe6209a50dc03f008615e250ac16100c301842d64a13887632f2504c15b004913be30884ee94031aac73e48ed8f7623b24ffc2e9233127ee2e5925093f318748ac492f91a624ba4f6c34b2259277e18189fa83d3197c0f440958c3a02524edc64d235127660e991f4885f195c217436d86d20db21dec0210779075e0eb8a12939b08c48b4472583aa1c924c3c1d1230522262e291488417074c10542bf83ae0afa15ec1d705790b060eb82c08577075c15d420f83a6083a109c1d3042509560ea825484a30754128425383aa094a12cc1d504b110ae20d842a885b106c21641e783a2079a0f6c1d103d913f630984fc8ad7155c2b545678aae159a2b6c5570ad9188630886208c2f1854444419d8c2e0672445c6151115221e30a8886911b185444645018c26140227dc61309f513fe30984fe83d707440f541e583a20792087c987021d25be4c3896e937f27644df492593b224924cdc9d91335003650a800c923b285448e48ff942a23fa4e5ca251f69262e512898a925b289449649a59412269248aca09122923ae50e88ea9393287450d49179456245a4d0ca2b1341255e5158956933b28dc4ce4967946e259a4bdc97b1401271e4bd89ec932725ec4c94913939a244a480c9cd120125964ff8964923f27fc48f4635944618d2471ca2311c5271651189f88c6b276c31a49c393be18d22eac9c90ba927064e385d4937f272c2ea499d9386175248bc9c50ba9163e4e0858e91d726fc2c744a9933a12a2087c917021d0036475800ca4fb19e4108c1d304213b7e3088ede83eb198c0fa4cbf8b82182c65f527b82a6068a2bbc60d0aed24ee30d893aa46b172c91a51438a8e450a205c61d081532e60ef8cb8998300e466051d983aa47628b5c67122d546360ef918c92430c44490437386220dca8a0c61b228108160ec820484070764101443f884210fa222c42108891e7e2af879e8237158408d41ff83b207fa100c1d9040107f60ec81fc8447076c111457f8ab615fa2bcc55b0af115f62ad857c896b109425a444188421102221c4210885144630c851088bb108c22e426983ba09a2289c6190a25143e30c850e8a2b186428a45178c32145a451c61b1145226e30d889a913f186c44f42d983be0b6216dc1df05b50b5e0ef82d685a7077c16942d583be0b52891c1df224549e60ab913c834f18740d341a18c3a06820d1c61d0345227630d889c9143186c45051e787e6479a901c837240533ae3fa8ceaa26f187489b527782a205ca905c8251046482c3f68e7ca4eb171c35c8826a4e7057c1fe81a98c3a06a2938c4530b5949be214846ea4db128c265526b895613c2934c5c711aa499e35c8820a4cb061c1fb81a58c3a06928c7d18f1019498e01e808aa4c3198c3ec925f8c821b0a2bbc55b0fa215da49dc7f9127549763e887bf18dd496e37f9178a45316ac0ba4cd18c3211442d649fb85fa0c147fb49b9890216b24dac3f302be0d0a4d3c7b113f52636668898c9347054c8a74997a452265a2b4c5b30aae18243788429134e15a44dc89b513b2287451889a310b6064c26849a78c1206440c7885b09a228c44ec89a693f7155c30483b713f5496690c8a30a4af112c266846f12fb25f44d052558cce1b12929c15702ed27ee42c812913f549463f7882510521ef44974995932a11b2927d1b7101d49361ad87e91019492e3f388a7105e18241db87a914522162924ca191011491e09e91c0a48b148c9155161a2c21062921c53b0ed539960ec8e64a4831e3c20c523f907620e4324523d8bbe17c443f523b943a265a91cc70b247147ee3e491fa924f261c49352398dfe19228a1c7412285484641b84032421481690281c703862b8a91bc811142e28d651b8615146a22224a9ca1512a525a6419861507ce1fac4444945928a25a291ac7f31051454e41983e722a548ce1ad92318fd22042894c5c522510e4630e8401072148be30e8403113d450e30e80f1228548b62ab8568a40b4814664522b889611ca914ca1d1409368e2e18da2a44f20a434085aca44b233c911c7ef10494886214846ca3f723548fd521f8f4215ea478c00d139a23c2894c7d5225115ee2ad860d0af548760c584af0be50f3630d83cca43716a40b9521993b226e24d4ca371351485e41e83c50f9221ea908c61b2421368e2ad8da2a42b155c2da81290f5a180c2b54cbf8ab632fa1f7c55b07dd484e34e85bd00ee112c2938472a423234439f889e940f2824503520f8b3216ac412520d8c1e1c3c43b520b8fe21aac41052098c1e21da902c1c515c115de21b8576a407186c46787ef1139127e1fd861b093d47ee43c91fb1049368e3e38da2a403) (ReplayFast.packedGroup 6 0x1b4c12a541f8336037aa06c05728190f961f28d20a83b027412a541b919a22dc4618d88a833015c1085417919622fc6c454158cee1a8aa09c05928195046369892b232e094aa07c16b00f1503633d820ea817353c0d88c02a8131c2432454078e22237aa02c46315f9500e4588d808d5720a441286ab0f9940ce3e79032990732441d78c82a803047c00653ff841e1a8c9fec9c712814fee0b38b30a7f300cc0f253f7a3be09529fac5cb10514fce17a82f9201d4fc601a842b232603029f7c02d22414fb632c93eb230e1bda9c5c6770ca64e2c9f5c03322414fa624384669f3b4fa47ce82ff1fc94fa617482e71f214f9e3f388af110d4f963cc82d6a74f00f49d353e38db21c729f0c5550a1d4f0e02e816d27854f7e2e1860d0f8e32f2946c8a725194ade30792b6a7bb12343328043088940ce2e5813d199640cc2be53138b664c4a9edc6610cd220829ecc5b70a4618829ebc113015600929eac5b727a717ec31053d18b7a1a5c98053cf8a521ca49e788870b06162431092d509f54f3e51e8a3f135e275c27d85810c414f362db853b029540ce3f981571faf209c0bb8e9d8086199424684429d1f3a747fe8fd7045a3a3a74ed033044e08cc74e50339d7608a481953cb940e27529e4c60d0c1e2efa9e3c66b0cde21e29e2c60f0e2a21f29e1c03f01214f0619293bf822a0b6a9dec76f03c5005e336801704014d06336820083ff19c40ff40cfa66a1b0a00ac015019d45b630687d122da32f257bc1c515ed34969a0881097a32f445f682b517c5345612281fc99eb33d469282b51a294eee2058024a773007c0a453b7a24e4e540674fa1a76e3e847f982fd1f1d3e8617d82f91f414ede83b8f9d060a3f929dac7ad249d4ece0228148802f005400b9178a763227c45087f919e109363f3824ca75f17e431053ad8bf214d431053ab8bf214bc31053a981da039c01253a7814603429d2c04b009e15e251bc87d146e21ea2e9c5d309f54e8e3cc93a18cd21f6a9ceccbd273a33129cfc2d50f3a1e6c44e539d809a05029cdc5dd0bbe0e729ccd23f261d4e5e39f88a1113e165c3fc85dd0af233143378cf0896712cc01243ef8b820fba9cac045009215e251bc83724b628da2c7c9af0b1d05769c081a7034a05748ab5393a2f222829c8c83110b14e3e67891a3913a468c44f538d8c760b529c5c6a3138e24d29c4c83302954e1e2f684eaa70b061c0d253838c8a1f7a9c0c18302b2068a9bfd31d085549fe0c1927e92bb06041d6883112b94df6307937b8e3621f29bcd21502520eac15a8306a6ef24044f55375a2a625144b45373917a43d29b8c5090aa14dbe01e80d0a6db147425184fea6d72c744578b22a6d3096c1cc528f83120b5a897c15d251d15a6298856892bb0ad41f2895d225d4d9e9b38fc4937b184c4de52ab8c26112c955524f8b6a493c2b55367832243aa9b2c71110f14d8e41886f110b544be0a6912ea6c31914390535f856a0f941d6907aa62717fc2149312a25f0f94897535d917a17ec99e535b937e28c29acc841114525662b5830792b20c1a9abd18512114cf63d4933ca6ab19043ef535380964d463388204891f123c23e85aca69f1a0433f85aca69b17dc2b551b7a36e15aa99ac66326694d2e15a8af48297052c31053498bee47a29a3c42924594d1692c84e8a31f20bc8c78616a68720349a0c81d0c414cfe12d839c92b348644ac533d9452471a99dc08902ae453a51ac73f1141052e51a89ce828b052c0098144a6731e9c40644cb8b66132a99bc0ad004927764ee84a8a66b198443c53338a12154a998c82f134d368636f8da08e831d04997c5450a25498e02f9262a65b010c5df532b8e7e4502994c4ab09e54c9e678889aa64b1f9c40651c39062470a4e1c9c3132210aa991c74d11454c8635f8828a63f07b498ec99312694c6e3358442901f26644075319804a4c5e0c280e703414c5622e85aca627159c4d284d0a623198c89a8a338c821f6a4b7c38712de28ca987c7970fb54c3605180cea6170d4440653099086228a983c4510a1d4c160ab8178a60702040aa8172a603272491d8fb4a5ff02040aa882aa4b71c2c92d52fd894626728f7c59723dd4bee0248440a5f319bc22252f7889628aa97ac5cb25e71aec41452f18bee16c4297842925254bbe222866b09e1482e46a920aa5db06a4975c0e501d60092974c69d24653a6e960887e999301dc34e8e9a977b234c3f7882895c32b845de8cc8a5cf1bac3b64bbd838a2ef2972c8cf106e4b8e3f7889aa5c30b3c3cf521b8b2a486a96fc7eb25154b7635b8648a5b712ac28b52d98ce62efa8b1c31d22c60c9296bc5ab02f14b564d789d4a5a7054c0bc52d18fda0b52967c7490e8a239a966c4270f4232f2965c40103454b262f6887e936710a42ff89b3245947a68f4856aa58f012422152c58b56068a961c15f0ff610041a152c18bda13ca95fc04301194af63fd840111454aee1fd92b99086227295bd23f0be54ad62c6880ca5671afc41152b187fa4562957c7f7058e1e7a956c5d3110d0996132839ca557163c3658472a553192439cc4b10e72143a953ca39254b2b7c8b452a3830e06a2950c6410fb14a7e41987e71162185a918c35d24614a7691f887aa537010c2205299880606a2504c4ad0be505860b08a08a52f45342b344cb885248b426589a5934a)) (q (ReplayFast.packedGroup 6 0x49c2a8bc55f2a2b1fdc2d643f58ff60fd498449b78b7a26daa89c15701124542a88c60518ed543e3e987c10c9111b62de85ff0852159c402846caa1b10a4859522192761b027dac531244126de2b389b70d521b2c50c8fb4a7071a6440546e790864e0c1ce85218dce12d2266c5210999542e91d846ca56b272495a50d3a1a6132479f45598d2e1562995c3f92655473621191cca59b241c47e4813939248ec40992cd08d954263fd83ff114528d63fd83ff1469541e3f483571019541633086c087db273402b83ecaa071e9c42c51db913a476c45154b78ff652daa80c7d10e2e21fa4d7c9af136d2d965b28ae0a9ff011ca724a338c6e28ca8e1d0a505fe400a7cecf9d1fee41ac1768fa492df25bc8e1464387aa088a31ec63d0c861b0aa7bc63729ed53f69a786c0a3d316d48f454fb868e0cfc3fb82d8a5b3013c96c443fa78e10fa067c93b019d4f060258202a6c3124436446df83de0c922e6d3c1063d134608a82d8859b18ec9b042698dbe09a2110c1df059a0882267c4cf0b9a1342517d493145d53e6a7c866b0be6211c38e5183890a460a8dcc5b5237153e633586dd0e3953de31f871ca237214c88d53a1a9d64e82a7ac05b011553ce31c86450fb15186338827928c153c613d872282b70cfc1a3815b05b1029e13780a6a9df19bc0248bbea9db1fec45054d38f32534aa75c63b0c8a1c726b0c5b50b7a3582a74c51d275d029e05380d2a9cf25844e054e58ce2080aa71c6690fb1538622c8516a9bf20dc43e51b38c3211448d954dd86c62032a6dc5b90bf21eb494b54d987d20932a6bc82f02954c2e3f4930aa9ab08fc02f808ea52f14bc21492970c41534e33887daa9a3144c28b84510aa9533e3349359a7c64d6438e53838c36210c8b2839c9a0718e49c14b138a5e2c4a629c3e92711313650d817287bf0f7c1ed8d02989331246268c52a99b0ecc3d48858a9971fa43f38d0e99cb532c3d487a719c9532e67687ad1a895326211855d0b59291652281cf14d149de2e2813524ed531e0f1866128a950a6a139428a98b0a5414888a2a98742cc86184c91e7553061458289068d046e164811aa97f16442cf81728237054408d54bd8b22167c0ba52298b2e48a2867c1df03b60d12863c59d0abe0b641a24faf9f5e431c2b290ce989b0f6c62654bb80b652e601e808ea96f0fe495c91db261152d6833908d06fe438aa59d4b3036e073c62354b395da06ec56254b18a7214d428f8b18a95f28e48d583869017202c2c18812a95b285c5b0949ca9570ffc3fd815722b152a6192831d0f320b6aa53c155010605caa52c7fb0fea0b5aa51c3dd07b22f9aa50c15f07fa069a9a3c5ff268d31361ec83dd1899527e0e4944b839a2ae29b1c60526c53b862db8ee0a50316e494049b38b6626ca4cac5b3132927ee46989faa1031b7c84041ab835e06aaa11c1db28954fce1f0942291e7198c479523182b206822dfc2fd27e515662df9230821f156408744a9883e12a2a4ec8b32939523630d948ca8e317dca38546f8cde51baa36c82f28d9498e11f9262a77b19f49de4d1580823452965c15f259507a60e881e8885f00d4217535386364d4a2bbc5c10aed527641983dd292d526e1658ceaa9331ca42e9888aa92f1f9c30b44b38a2a144c22c84b2a92b3b7c29d89d52927281c3b651b38ab646ca514c7e7145213a2a48c325063a1e643ec548f830e0682a46c55d0846172ca45c7ef0b594f3e41993cea1370ea49b14f2da1423cb4264909aa1831f2443c5025a04a430417b83011ffd430685090ef05f6402a812d0c1204a0bcc87749f18b6218043d388bd13e215aaa44ca3915be13a2a43c16d0b5952163f39388a9073e847d582e11f3152061228200a8ff17c443e4927924e065aa3bc7fb28ed51f638883c910f1518e1239462a8f7170c2bc54798b96157421187f328ef055c2d650a382be0d1a840c2710e4141d63e485cb2449400683a908120020b9c851508185c20b7c80650759fe241d41799080a8eb234c9715473a7c61c7436d889aa8e316c431052878a724a1aa37c575088951b64568b52a5730fe495c52dd8d5e4b72370c67d0dc21922667c00f0032034a5e2c0490cd6333a572cae5178a071466b546b9afe362ca34c8ab1b19519e3748648939b074c4e6427584ea0b02a32c05f01154d060239340a8c7199ca30c04704012d460df81c716a12d960d981bb16c9094e36a8252a89b00cca26545f8d762372a2ec66704920104100544184865102a2dc9c513c55166499890100f1515e4808932a8ab18fc39045938b46186c2c988db11ba1e14413545383622abaa28cd8f117236022f2c5e50bc64cfaa23d44718b9513e5fd8bff1162300aa26d42503d906d65fd81b5167506ae0d581b11705512e321821f004951263418222a80f21eca03887ea88f07045a743e587ca3192a22cc4b1a1e510e1f48cfa93c3195c4f054418d0650fe02f8222a87b0aec13a81eca8771b3c37b543989f244e2a1bc03f011d50d607a805500f150c640d87d8a3bb4774a09542ba85650c2696c5b71a5950c6a189433a8662fec0dc8aaea86706c40d68b04a8631874a17cb97285b31740e28ac8a8571874a13942b1597071c0e18acaa857509c30e94299742073c5515427836e06bc0dd8ab898930f8c1f083dd189150969ab80bea8470fac1f38c4ea843) (q (ReplayFast.packedGroup 6 0xdc0f55457805e515c03e55fb8ca607aaae8c32b2ba157e611381eaabef083c0038254abeb17c40d45327915a566239ec73d22f24c9aaf9c6650d8d47362e491cd004a020c24b4ad995b2328c0e28bb6abe303c4a5055efabd657b654f81c3170557ae0e281c7153957a63bf86c8abcf579c0e181c519cd579e57581c715d93e8e7d182f905da41e27d1cfad05c23e8aaf2c10d02554d2e57d934b15d9578e768846921b157861899122abbf171c2aa55dd8cc6205c3ed4d8d8962145a6accd591b1a22dc4668d869b1b35fc45c8d8cabb757646aa88b11a91576645988c91196360a6accd591a95249e49389baabaf0b4c65c811702e5575626493ecaba717dc2fc85fd1821515ea2b81e89a4b16e469255d1921a253ca0c862d057d573e45e88a71176360aae6d3d70345572e2dc86971dbe207440455c98b2e4f5e0bc817500b600fc9eb55c7808257163338202ab8715842ad8148989b171409d8c4cab831e6416a55bf906e23441c853c186364f02adec055005203d403e51ed8ca227342159083931624e2373c3fb030e210c30d86e6a0ef17148f6500fa01e3fcc84182f320ed403eade900f05c24292adec2df05ce400a27fc9a916c213faaddc5cb104951ee3f0947b0fb53e460188195017d0bc67c882f120054c561ea9314ab730f2486052fd8c2617e497e55b78fd622e40a552ad8c1a20dc43b4fc99f92431417c90288a03156c2af87e089ff140427f8589255956d60a981a6ab6700a432684c92b6311a421555af813a0942ad6cfa51f560c047c846318b0618c29aec5b926b956ae3bb889aab2303bca704a7994f2433e0ab87f3219d529e678952ea41b31c49064d698d6a1ab46784d578a921ae4387878a96c723545b14d359ad222ac4628d34989356444628d5694271f2c2e18a1287bf0f7c624549f837e527a84dc8c321354d362d8934c8acf16c42b352e18fee4b826b0c5b91ac14d1e2d9934691e71724a5347738ee623ca918c183246113be2fb84eea76f156c9db4cc98b7a3322500c8d514014f3645a93cca69316d49a453018b7a4c0292bc51b24ad4f3e45a93cea137181484d55a9895a1ba2ad3c3112b4b1e643f050fb9612233459250f9a1f222e44668b28a1f32c3445a8b06a1ef43ec87c875321ed3646389854909e11d2e3a585169ad334cc45c8d689aaf355c45c8d90ab470fe498455a18e7e51d2acfc6710fc156763f88828ab3701dc34d8ee8859f109421084f284430b3c1105599905e216aacbc5610abe0b5aacacd57118235426accd59116a3542ac9d5931ab623046aa5593916a22ac6a955919ab222ac6ab5571a28e0a6cabb5469aae22304a3455719b1622d46c854e189565382ab2d5712aca34c2ab8c53b2ae1332e2e18cca847b1fcc18f8823104a199c2cc85c7068a08f476c43498ff60ffc1a4952e9daf03d476b536d81b64db2ac7c4af016556361b493829a572bf42958d2aab0b561457e85411a61497641b88d111361cf439d861b0ab6171492e85ad003a1172ac5c4f309ea12ac2a955898a7a148c58055878102494aac2c53d0a762c1a274c5fb09d153763f394dcab072c2c8948b02ab0312ac289557f8e3621fa985c7ad26154b2627a84f10aea4b22abec93710b5159e2fb8566a2ab0d848aa454589561514278532f89564cba8f1c61923c555ee21e85788e8312ac3a052db8e4e112496d5579a1c6214c88a49e593162792239c07708e555de2558543260d55d61fc91a2aacb14ecab2557387fe53141a355718a5234aaab7c1b114c53abe2cf81551d5d55b622b85aca36f16e42fb87ad236e5472132d18104ca0092ab5c699246555a60a8813302e5559e3948bf696bf20dc4688b5e91d723ac4e955658a4634faab1c66b177d4c0e2e293030af210f40125561805a19640f5555f80960522aaec93b2a0a44d443b555b927644d2a37c04d28dd0dae1ab836b166d2f6e5ee842917b54b5e2cb92d6928325ec4a0555982ae1012921c69724850f6e1ed83e317e148de3f39236aaaf1c1443f411b8266046aaaac35706c22f22028c5c9027601421a4c1df03b60d22aa9c29b2a110f7e1f183deaaa3049c8d4554f8d321daaaa6c1df03ba0e62aa5c7bf2a5d47963ea91e4a41b234441b920caa931b2c4ea524b86c6492aaa3c0450285551634b869d1919550e5f481c116f1019e0d88bf280c7019c03155418f0a23823c0c7810e4554fe02d8024a67316d499c52e98b7a4ba2a9ec5b50f4e4932a9dc02d03d5046e0c4811aa5df4bbc2765539810a04e40b84c778f4e31da8ced19d0ded547e1fc951eaa6f1fec1ff91daaa3f0f0ca8f457f8fae10ec2bf55358ca607b2a99c5a902f1189e160862703d92cc659981ef166154c632f81ec9437449c25a49af885226bc97b4439a72a0342028c43914364e549d28050a5ef146c97b552f98f25422a96c2150ff60ffc1a351b98c0246e2a95c1bb185906ce0dd81b2aa531f741e790f4aa4f12b413386e8aa4b1f742f685dd261e10ec33484eaa68716e49a1552387622fba282c5050b5923a62bc88e919894ad62c292b49dc71a1c2d648138d2e16f44e488130b123b8a0d9c1b3168954863788c28aa3f096c9cd551d86c64e0aa21c3eb2885546634c8697190926be4d795189a0b34141ad8c84aa372bac1a88aeeaa3316d42ff85668dcf1b9c2f952718ffa) (ReplayFast.packedGroup 6 0x1eb43f483512691334e0269182998f1fecab94cc3827a59da65bc0892279310e9ad9362978f03c49324bc382be1fcc9584b69a74a4d42508ca112629296e0e28ab6860f1eb41834945a76a296c57088b9240a2f1a446c7eb1066454c4a2888c96cf47141a24a778f32578218bc15502f107fe18b81fe859b20e48bf82cc94eb19043fe82d9068529c630685c30f8e482a52ec7ad06a24de2183d215075604a41834a5b95c229c49da88a51196233452d8cd90fde480c52e8c430802598c53a95bb039a2d9a53ac8cd198e330c4658cd90f92570465b82b506960e941e5906a94bb06ec9da4a5ba76a29d49da8a7114ee071c52e8a5b18e129de45287ef276a56ec0e6969e94eb232c5e14a7194e22b8466e8cd314ea29dcb238a71276a2b8466e88a50fde4fd45b4550ba0e61d7c83849ad935a2004a854cdb805e56c266ac5c3105131063f785c71ad220a25b2d5ad1d2d29ce15a834d20dd29c666d8b65109622945388a7318821cfc66a935d8fde4d749fa4b6596ca336e4628ae096cb212c5b28c4199a62b825b2ccdb16ca310266dc8a50e7e100c65a8cdb113d335666a8ae0a4af10a492b4b69839a2da2b4fd20516654ed69028bc099b717c496246c78c821b1a66bc1290c064ed2639c3d918e5334e6698cd7119a336a669c8c319a52f0e0e38bc2946f183441b8a3699ab231445f8cd499bb335c4658cdc8edf19843b7871eabff0b94aff569d8db21dc4390569b89be460ab4cc761100a11ac11c86a6a7fb19e4117805927f95a5e0a496958b8a32f2b49c78911c15a460ab91aead1f00f49865419921a27ac48194190d4a0d7403f55d1821a57429ffc22b0cf201649ff41d78652075a76cc2411db15a3630d88dead170a6473e56898cf24ff2a40c041290121be021931a8f0321bc3c053778d4a4ddc03f568795521ea455f408d88be023298cd5390049153e0a995392cb605e40ba854f010204cc98c531d8cbe10b498e81e8ad0b06fc5e75683a59617c495e5681a25e16b28dfc7f30b9648d48df8824acff1fec1a344ff89fe51c28c7c7a70fce463ab3ec839255d59ee307871b2c3959e63f792baacef1f3c66544cd8c0e02ec2664d138c1a17ca57bcaf71a2547468e8819697c31fc43f69132810b02140bb4af795ee2f82b3ad34f0d894b3e96792e48dc71eec3e58c78896b1b8c25a4cd18b8e3342a3dc15118d93a6e307871b1d354f0633893c107324e6c188879911f251eab39c671278159c62d6848102f159be0ef81db067d59b645788b1194156c632895b0acd7061c42183fb0739001e005800706560afcb34c62d0421599e080940eabef19ec36a95f6accb24348cb91710c5627622d0c5a10b2a16a42cd934f0496120436253fd841e4ff4350566387f6480ab30c60b086213aab2fc40301e2228c2f685f10a2e16a40d451e98f5a47a28d8c6010f4e46c2a2fc44728be209ab2ec7f30b9648d441286632b49596e044914eacb305440998c6cab2b4bac14f93809aa7565445e88c71aa5595e15a834f05aa41aab2ac551197e154a849c2e12125594e369809b018e59462308254ac9f157c16c564d8d924cf61258170a56b017ca1b49999332484a8d6c1530341256e41887a907660d8415a87e9235a1744a66933d144e16144ad51ad8fd20e1c8d692b512d5464e8c980c6a8ef186ca3b564b82aa018250dca1b0be554ee32e953a9d5f054475752598cfe4d3c23c84450b861b22895d2592256436c3a990dca4b3437c873876121d946e63d3916924b246e2b24d0a72022089c81f56478eee4d72b22c15105b5268e04489a2ac8706140d0511ba2364472ad6c233045a3f4298fd037044e401a8e1c03b263e10aa067c837019d277ead689df238559061808fe485d70bac807563fac7e0b9417d8fe6ac7f3fdc177906aac7b091c73253218b964c82a1ec02b0c9e11a42b2842d13ca1a92207c40f128e0964001800b2879103e8c28953081d345613b8d14a91f19649f5528782a6523a501c7290a5a20bc9438a03145726a45b08a2b110f1624443563b916a1f9cae54b0382ae0d0a55bcab7160558e65d59279007e0522b1bc7e1104d58d64a89362ac6724dc9d754af856a52bc4b4525ba4b61dc473e563190620ebc0bf8386a3f7172c8fd562f81e206a2b13c1872c4d56e638888d52b7158b61c8962b8be24b2ab14ca090c91589e1fb9144ab9b5734ada535d925e20fca3a4b1b8fd24d7255bcb1b038e2ada4b7c831056a0eb44b7562587fe480a27fc4ff139d588e1d9962186961062b0fc1550106453a3c7c78f12d1587641e83c710f923c6478894aac371c3432456198cc2208ab0bc0cb019a0092b0ac15f03454bf628e93af25fa273a4e1c41b1385584e1d38ae0a2f745ec4ec56118fde228213ac6250c5e09d40f654678aba157c2f385e928cd263e32d898eabb735a445155d9ab2635246a788a91a9950763328444a3931b4ca0e498f8aca47244c787b68c4f251c8c289530c4d334e4628cd29ab33564aec95db118e22bc6a7560f813658363698258ac171a0cb04c33d044601a42d65187a30e07b2af9c48d2be547768ee81eaa85b50b4a19d427286550b6b048acb959650b2b04d429172d581e00c8011011d58165548bcf03722e4ab01c61f160958063ab943a86471e543cd8322891300f424455ff8f220afaafec65d060a))))) (q (q (q (ReplayFast.packedGroup 6 0x59a46c993dd090e4a6c6fa92f909ba19e46fd8df7100a1a843a982991bf159a601982272ccf015cb33541d808601346c98dbf00ae0404a2c5189a9de36b401982271be64624021804d1b2636fc02b810328b146266f98dad126a271c49989010bce156c2ec941d1bea19e48c4845f25df4bbc22051898d461a943a887650ec21d6c4028dfd1bee37e46fd886b0cd209fc8c4541d8ab64f74a0e8d9308be015cb6154ef926a271c4998901044e156c02494ef1be659a46fa93dd283a364c22f802d00ae05ac03f54ef8092156cb4d84df1bea53bc22086791bf6117c40286a4acd3156c5e28df7009219e43b086a30d42117c40292f91bf557e611381e7044e156cb3442bf844e081c2ad859d0b3e0d1c31682bf127224b4afc96698cbe19646f88df7178a4fe46d655f9857e24f44b28939125a16742cf8207068e18b46f7832d044e156c2b095f9004e00dc6df840d06de188e0b18142857f16742cf8207068e18b46f7832d044e156c15f894f125659a493e82111bea188cafc803b005a37c49ee8d92acd3089c2ad800100ae57e4afd8d930cbe1dbe6fa93dd1be118b616e82e12b2e37a215fcdef065a089c8d396691bda37bc19682270c5a1dbc6f482bf00130024105476f8cf237d46f783d31bf20cb42ce859f040e0d1c113855f0ac2077c16d82d706160c341e283c31b7e37ec3b795fd1bee24cc4c8820b0ab6016402b8dbd1b264f74a9f8df11b5a132466056699bde0cb42ce859f040e0d1c11385eb0bd2157c2b083a305e60e7416d8de906f60aec15e80092cd154fe01e855d0ac2028ca9f5459845200b417c816928b257e2b6bc15711115b5633d94132da7250439755d1aba223eab68c4f9282624fc48980e0a1270bec84956cd8f12155271dc4c91c7558fe3348500a34b131471f4d5f8a7a15046af4d5b8ffe356c79788b1114e3532807c5bf07160bb27dcc5b3234935766ae85390a6a2c426aecb0f0a823572797cf2f1ab53cd685d90e305ee4462797c8b9116622b46c249df9e623cbc79a45bf93be5b342df8f9305f63ee2175c2eb2c7e403ab20c15706893cbe2608f2e85d70bacb2056cf8cc61f7ab66c9df0b7e0bcc17b8f98ad97189412c56c989924dfa184c20b06121c92b63c6d5281a0c2412a56c580525b0e081807cad83237c46e881b10fd5afe08a8142abbb527c5c18b05037a2feaa4fd49f2bde2d140e78a98ab97118c9bf558d823a4bc2abac60b19794dc63be9370940722a4501498f8072263aa31c8432ae9496e468925a92b722fc4ad51ed805e47b2a1ac8c72b9546de46391b6a6ff00ec9bf531d805250d231ec6090c7922361f3888ca41b00ec98e51cf948a483258dc3511635431e32c91ce9aaf23546ab42f18bf20bc26d0c561218d09ce1398da08edf1b643b7478184fe1e024c3c2ff130d4d063ca95dc8a4309e4a314285850a4d02058c0b10a41284e3058a12a607182c98152c98c1a4b228aac8bf22a9431e2cf90c6a99b22fca6644cb8bfe132aa21c8c92b194c2e2da930a89d322ac27443e387c6510a9fac7f10d064fd2b5ec21d068d4b8642292e0ad7705a403f56b98da6026c4c489911326465c4fa890f04b21bec1d780c6a6ff197c9bf81e8ad6f172c47056b593de27cc8cb91852842400e00181ec871f0c341c78119231920068028ffd1002400a7e7cffd04623f3ab59d6b3039606f461656b39642070455f557b8c1655eab58c61d0be6167c0d154478cb24fba5a8c5c9165f021c0b941b582ce0dba0d9cb2f035606cc0da4b2f96a22e5c59781cd17412d465a89446a4bf18ec92f565f8e9a597a944c74d02a6100c078965f0352169c94456af89924362b56c5cb25a55aae2d889a6ad5307bc8b156a785364e1295dd2bb0b56452ab52c3b5169530e661c93acad3f171c24d52b98fde233c95c522b8d3648aa993c7ef257118f61da9326892f1fbc46992ba884717242108423092a125c044863cacff057cb3f9683054a069ab36c83307ce052a655d66d195531deb4f8c76ad470ea430085b5106222fcb50c7a710b15a7e1a09338a8ef070c55b49ed8b9251da4abc95713d94a5e3ea8140988720c430984a3188549261ee91b09f431524389966090b3216456f924885e316c494b42ed85da3e8417282ef05e15906807967d2c8258fab3ed00f05ee58fa522ca45149e2a140e28a64acef0ebc9b156638be221da522ca4514d2591e0e18a52abc30d4c20c55c7839e2ada522c1c7148956c60a9948cab4f1fbc4698cb4aae70ad41ec906ca9071f3c2bec5c50af90bb67d0948305c60bb4801547f8492571a922c5e90bc616b2399c5b724891cc62ef947e8c571cc43158732a82f07145864d5b9ab631246c34cab9956231c6534d5ba82e356aaaec60d1979356e6ad88bd1a9d4f9e4bd894c862b1fcc3fd88de83fb012c18a81fc873719c4ad340238f3257048c6815b00460e6a9dac26b29014e3626f80d08e6b1b5439a5379827a0fba4eec44b089a2772953c8a7251a1e9c953518f827a46ea7d2c8a7231d1ed60e9867b0f6939ee9c6820282cb05947d2816b1cf505960b381651d654d6e30791e294e732e45394a2b8e5228aa27fc5290e5213fa9a8c697246d4d2641b955c8ba7112c29287290ba64f9a98ac0f10e814bce3e0967ca5631fcc979517f8bde13aa66ed671104d15f609e857c99b3) (ReplayFast.packedGroup 6 0x2404108807f069e0cac677830f1bd106d60038dcf009637ec6c9859b0b3a16448c582011be237ac3338df5104e126c40282390369059e6f580531b2636fc01580071b9e156c2cf859102d205dc0b382250476091c6f08df500ae19e43278805287a37c448d845f26ed059e0298d9302d2001c6e781d90bd2179c2ad859b0b3a462c6f8856516b608b411c8de11bea199c1498683052a53141bb8df90a2e2e345c587291711014e029805b000e373c0208245011652f40038dcf0082014c02d8245011e0764a9f8dad1bd617a42ec96731bf6074c13b827b1bda21fc6fb82f710a6104c0c995c30caa0f0455f830f12ea04146f48a0f1be61e4424881670f65074e0038dcf048a014cb398dfb03b254fc6d68deb0bce16742ec8591290251748c581fd0cda37d44138df109e637b46fb88050992064c60b4053800e373c12285e90bb2014cb398dfb03a652040fe866d0abb37b443f8ae51bed074e0038dcf048a014cb398dfb1bd601040ec85eb0bd2179c2ae855b0ac2176413c827704f602cc6f6887f1bee009417b885300be18a46f08df71b5a37ac0038dcf0bce16742cf85d91be213cc2648cf3061e0d146f4832b1a21014e6de8deb000e373c020824503b217ac2f3855d0ab615842ce859f1b7e18b413c827704f636b40598ded1bee02640188195004a014c02f8de103a61dbca728311068a37a4195810d175a297c006822f121237d406393dd099237c23b7cdf71bda17a42ad85d91bf621fc4298bb9184e08bc2b2876e8c5b36fc6f580071b9e0104122855b0b3a1644a40945d231619c46fa8df11bf6209c2b28805193e08bc6f094bd28c918a696c891b090e13c2311c0432ac5110604c8f908743117c04943778efe1ddca334007800e37aa1b7cd5b1e5e31246a5420788d247b20f0c0fb00f9059e4028df480131244a5c4007801237b40038de1052237bc20385eb0bd20e742cf8293035236f42cd85e7052a145c6fc859d298a157c2b0816705b608540cd8c3b18b2319411a88850e5237d46fe878518bd059e6f784070b3a167c6f4834306f60ca467d4009800e37842f585e90b3a167c00481e104fa059c18580451bd24c34a6282911bde0d0c1d081a906520f7ca22416783c2001c6f08dbf297a059c9318d930bd6167c14982911b7a06846f780fb03362a6a0f0c2071b2608cc6d68033001207840038de1052636f402a809906de05ac98e436f83a223ec47e892d03d654ec3148dfb11c60c3418c8de9021a36fa103c009000e37840ed85eb0bd2179c2ae855b0ac216742cf85d90b22017c10382351bea0a4c9ee9441016637c46638291004a37bc0d48343007e0c341618dbf1bf615941b792070efe19844128ed90f021244276436f9be236b42f3855b0bb237dc27984c91a4635bc1f48c66840f001c6f0823f00be076c2f585e70aba1584103803f004a0afe14980b2840f36b46df94bd031e4fea0dac469192d00261038dbf02ce081ca5e80071bc206d46c982071b7e07842af855b0ac216742cf8b6d047e2d5411a8df527ba51046f882910aca0d0c6fd800905b106d61038dbf03c2001c6f0859f0b2201bc119816902ee2d540da82411bf616742c88df5104e20145b841b583c2081c6df8169046600dc0038de1036a37dcab0893312020a4c6de805501f601e2103c55b028a167c2c88561029200fc0bc41e18abe0b7417982f905f60b846f68dbf1bf637a426880091bea08d41038dad0abe13442b091bd179237c40f08d92840f0114ae141e1836a37dc0048df508d25b220dac8732c7d00262af866303ea14046fe83c71289001e10382bf000e0b7417982e10c5a36846f6838b1bd1001e113855b2bf224cc48080070cbe196432e86531be237dc6fd8df5178a4f746d68d930066015c080807d00f2117c0b4946f1b7d001eafc8933120224c44bb8965057e089c0f0855f0ac2167c2c884411be200ec0038dad00120c9c1958de903be0b6c16b8379071637b40da953f1b26015c0bc841302d601fc1bb84690ffe37d42ad85610776212caa39162836b089cafc84411be200ec6de91dd1bf20a6415f4009abf224ac48682bf044e0a648d3867b1bf1001eafc84411be200ec499919b1262259448f892b129e243415f822703c2188c00480071bd231d4193855b082606d41b78dbf02c600fcb5f4c7583c2089c15f95f9125624344a78933233611046f8803b0c4624c448f8009000e37a44bb855f0ac20b6c1bc841318e906d620981b49793156c2b0803f06260522003c19307460cac103859d0b3e0acc1a285e90bd60e7c5e48dbf007e001c2ad8561018e2eb45ee8143011210a45ec4bc98746158408e819529522f22004cded001237ec8c48de925de36fc0b3818f2bc94bbe01f83192b8500266f692ef1b7e4be46f4832b001257fa97cc55f0ac20e2c18582d8a5df059c0c78565026146262af856107160c3416c4623abf211046f8803b1266240411396671b25110649a89c71266240411381e10ab61584a778dad006650748c484411b26015c080945900f2188c6df44418abe156c9ee8df50cf211046f9929b08be1a8c35287650ec21ffc4028dfd1bee37ec43394e2a537179c2ad85d925dd11066f685e90ab61764243844125f213746fd8df7050e21fc572c85315c94626499890129de36b4a0e8935138e0afc113855b2312)) (q (ReplayFast.packedGroup 6 0x170c2224b338b8616b2598c667048e1b12567c667048e1b0a562cf5502023b9252cc87d0c1e034252bc22928ad2796522938f0e9d1f5e3eb8cc48c532304314495da73a0512476c83f108231e49c948e98b7e134417548919d9e3b444268eca870b4344842838520b51e4680282e31fe918a629a963326c50d3e0e28ac4834725740d141af8f223a5a0d1c1a3035e17c41a78acf16e50d3e0d18629035e17c41a7488f8de235221a7c1b303824b2c68441a391d22cc4421883f064e0b5447687ef106e0f3c31489e5075e06bc42085f1105a1774599888f11220d3c15a83af26be22940e096ab14b2295c5a78b810346170c2d48159273a206c3e5906b0c920d34347821716b12cce421883f064e0b5431489e511d20ebc41b83cf16620ad447687ef035e42140d98b330382230465a8b8496670ebc1a7c34f17052cc631481af166123b631481af12ba23b4598cb6b0382339a476c8ed12ba20dc42183cf0c52279447483af035e17c459882b5069e41ac1a88b86824704a40918b80966306cc9658b73038234224aecb33285924be0d88c6091f70ad468448e98c52210c0d78d1b038206c40d788430be2313c5988b78910b55f431046298c5227940d788430be22fa45e68b3b110a2ffc474889111f62f5c4ae8b5491f706bc47488ed112218a43468b3a91db210c41f85f105aa4b2ca1648e9835e2f344f2888517fe1ea44218be9075a18a459d8837079e20fc2ee88ed09a223a45fd87dd26e523b60d7862916762f344218be9106e279444288ed056a2f5c1ff868c91db2f345ff8be9075a0f3c84288bd17f522160d7862916762994531883f0b9623ec4428b6f17fa24bc5de48858fde20fc41b88430c360b54b2e88ed11092dbe47d81af179a27944218be9075a18a459d8837079e2dc444c868d16dd2dc647d81af0c522cec5e689e510862fa41d68a6514c620dc1e7888516df2f5c15a908516db23045fd48fb835e18a459d8bcd13ca210c5f48837079e17c44488b6d108620fc47d82d496db1a345eb935f16ab49ec5cb462996aa279442181af17d20eb441b83cf02c620fc2f881b32596595c5eb434f869e18a25add2590d892d560d78bcc824b04945fc4acfa59606ca49bc93710ad2a861b281250f5a3eaa4f2c9e5106e06bc60049e5959e100c56789e515412b3e5678b55106e06b45904b55906e31aa567c1b1159d2cd6332866319792b3e41b81c5159d2a8659a8837171e071455048ed8be217742e18447105219f44764b35906e5aca572c013011d06be0d78ae5166717c459841af835e52ca572c1af15ca2cd40e38b6e95cb06bc0e6968491c703d474b41bfa84e2e820d7c1af285206bc42185f1037e2fac0e68b31167106fe421883f0be24b2c16a81af11c60ecc41b83cf037e07342018c7324f62cda0dfc843107e17c496582d5035e238c41b83cf0c5a2f7a0d7c1af15ca06fa0d7c843038e06bc5728c50837f06fc2f88843038e2dec598c40324f51e463c8903895cb238c1d9883710860f3c41f85f1285a4b2c16a81bf038e100c639927b16e923a62e288e894bf18240bf91d122d128be47c8cbc93cb17c493d490b8096571247dc843107e172c0ab868d09a205d2471c8e311f620dc0e381af18d523ee47188fb106e210c0e38d2691f7238c0e38843107e17c496582d5106e1e041e788fb056a345a47dc5f1259620dc68b83d9080641ea471c843106e1e041e7883f17de238c16a8be5069618a2471d62b106e54ac5d34885907e21042f4861b02ae172c91a8c4126ba4b749a791be90e7073c55f4791846e3f423c0c3a52a451dbe1da83a917951a962b0964e8c9f1bc4517909a8c5b0d2c1d48629856a41aa313c3f725d907f60fe8e3b1c99157632c91870ded11062af855b2861104e8ce80c886e70dcc72743779b8e394c2b28e3e86e7394c4028e1884eb179c2ad85d925b2246c24284f08423214c72b41ffa3be50820fec4c32349074e32e81ec836b2474af2416784ea189c12c405393ca1a8a015c55b0b36164424d849d09be4b62003c0071b9e157c2b080531b2600ac13c82771b5a37b40b3823b03de37846f581b505b236846f482df0656040457341b580a6364c0038dcf02ce08ec6f08057048e37d401581ef044a09e46d6802904f637dc13b85eb0bd2157c2ad8561073e040416b832724fa24e449f898b120256cc03e8df108be246a0b3c0071b9e00ac13d8df704ee37b413c8dad00a6364c2f485d902ce37ec43f8853036a040456d41b5800e373c015827b1bd6014c6c981d9045a08e46f08df50d06199c0bbc29528cd059e6f580531b26001c6e7802b04f236b401482771bda167c2c896731b7e05dc17a819502d22cd45988311045a37a46f095e50526247c6de890b01ea1102015c0531b26001c6e7859f0b22059c9a98dbf005607fca308ded1b5a06546f5817702d22cca015c0531b26001c6e7816726a636fc01582250476091c6f08deb1bea015c33c81b51be211a4b5d88fb121a0844193832b06e637a20dac057000e373c9a98dbf0056156c48d914908be0b7418896bb2ba237a20b3c053000e373c2f4855b0b3616742ec85911bf6059c0da82250476091c6f08deb1bea209c327880503a64b6448d8673093a32ec26e855c83a737d433c8d9300ae001c6e7859b0b2237c424d802f08d21a944f189eb121a) (q (ReplayFast.packedGroup 6 0xed606d851287633384a4f83b503860ec231ec3e107ba33fa1d8d1310c7a23540a985cb0c3a0ec43f983fd1b422d8c1a18347231a1a9450880f1226d0ec60e38c9726962bd457683b1069641ac15583ca8c7b172c3e48153038e5964636813914a629449ae920a876b31cc9bb863d038e070c5908b2315f60f741da8aec8da3054c30e931720f24d4c012463da6f64ddca4f8ce1038e4c6430e931b038622b44178d270c2a054c3a886030aae2bec0bf83dd18da047457a89692d4a28e43d7886d23562b7c48b8197071218f436880a1284212fc8bb531ba63604e45d5538f8bb2179c279537b838e31cc98e5377a262527a9b9d0db200e08ac81b4a0191aa17c441c81a1140216642d5882096071fcc5815365823a31b2670c1c319c2071c58e4ce18386338298dc1530fe6433ca3c936499c331cc67088b7119a2c8a670d49f18e64c6c9b981c70ac650b457d8aed16464dd457a8183ac72060c31843b1874e0ec46705373a6364dcc1d381c715f54dcea4f931b0b9631cc0e39659164650b457d8a5314a2054c96983dd18da04e474b92eb07fa068457a81850f1e00940408ad6a6cb0ff41a18347058a4d7e10d93baa6bb177c97581a0a6a7458cb255345ac860092942d2850ed94cfe0789580a63b070c591531ba5f2527a98cc1c3038e2c82986c18707ee4cfa97cd13128591e3e3c795e0a5df1994362463187fa58521dac8ad076a180c3d8863126614bb69a2856a9b07506ca2888c5115a360a950c3c726c949f60e18b1e89fb112c28d89a909f92e3e2008b8ea4d320dc933c157198d48d61e4937ca45f1a6c23a51ed8e325022639cc730386071c58f4085827202128efc24121471fec20090a2a3bb100c6f0d381148a37828e8c4032cbe03c42d581a6a34b1fec2008fc8999b46946664fc991423f2445151bf9cfa1c1c8bc51a78bb61ba244fc8a1113e16acafa51a587f616ac9515189807a581c0684c79948a31e267bccf125c531ce0e38bc5231250b494a840319ee127c1e791a50386579c9c08afb15ea0b4c63951a58346054c663519da0d640bc19a9098a3132f14a1681532b62070c6368a510272461e2018e969a4f0e9c1da8d26a2c717ac0d051498e36482284bc599034d33de1d883b519ed41ee29a8768a0f34c5c07680249af7350c0e38d7a84cb51dc7dc4189878e210c1fc9145031209927e4c83711c13ee64bf8d409f5b0fec9c244b189621ba27d1c7f7068525ce01f8973011d32d665a8a389beb1a646fa4f9ba7b651ca7c8c5db0bda21ea79ac4a116dd260e07881a691af1d4446b48858bf620c41d6888492ff296c772485b8b7223342fd8831075210644bf898113062b7c4e489d710b620443b086209e5f0a940d44ee5ab8e2fe2767c25f2b513a5e9c092eb034d351e2ee85ed09d9337e6a38cdf1162350a746c1bb173d35f64fd8d6d834651d2205c15308164c62380c7012c3534461e38d109a8f22e466f4ced8fde228a671c3c304b659aa66fcd47119635f2608cd6d14b630425e9cf3521c642ec17982f5203e59cc7e04a7d8e7e48ba53dc157298129b61158e9494c329b45308a7d076a29ea536cbd314da0e9c5454bd387520ebc5314781824a337a3b7c3b30f0104963b78bd3074e338a091c123024a2cea66fccdf19da0ebc5e64e3b9da2404411b90ea9bfb239c43c4dfb845640fa6fcc36f0f2137de26289de9a43324c4558c8a9a3b348468d88b11a3937d63f48d249be737cc83c8ff505f6425a363c63b0d8d37ce627900505de4312385c70b0e1e4f7c6ce804d24d24c6a6f8c5950b2e1a3a3cfc83d073d0c8e15a9078859720f416587c106461e7a6f7c5ff1f7137b630688390f7e21ea689c55b1a2537ae0b795c3290d37a600d800f0291249e0948603124e48526f0d2eb02b9288e0ab8a23042a53ec1a38115245120966ce8824899f14c421484ce979716e43104ae9979633840e28ae89ba31c3c06a41ff813607fca4747919f461e447cd4dcf80224ee26dfc2e51ba136f601f81409b5b3f246d682fb05fa3e6a6d6cfad060a40126d0c5cb1d19364e31b92a09adf1fa4a1a4d5b8e921fe4ad14cab91522e4256cccab15b1348e2f885df26f5345e4179489292d344641e8cfb8c1e55fa679c5ef031246f42794cef8096134431d8202997b1fbc0d1889c997718dc31f9392913317b444c8516993f0b2c3cf4c3d8e36183cac54b9192d20ebcb1a4ac3993e30f45c88ac292df0f5c4b74cb5a35658c264fc199193e06c40d68ad6993f2ed45528b91837207145c84c9785aa57043cd95ba98eb1e9c17847678a6a1d9a638cc7117c931ae468947c98cf0f84adb4c6182a605ca62cc65706ba263437d4c51869655ca627c2e105ca40a2624c1452d7e0c7a5bbcbad06d22f8a5abc35516ae0d9c1a98b769883071c0e78aa697df1c542794be58b8e1fbc46992669793057c1fe92ec978b57bc0e095dc96bb0c44a724b598ea650ea1aec657006a10aa1aac35516b22d5c5ae435586aa31fc1ae8c8e86ab0d545ab8c80971f228c3bd889c971b19b413d948109ba09ec48d918b048e12725c5c653046e44825c4d19716f52cfe5fa8c13039a2cfa5c0c057045201f25bdc6d504a92de631b945487db08c41f64b759a7235c40e38c1496e7026c11496c680cf019c62a4b718f721e7a5b7c60f09e10fb601483ec96ab) (ReplayFast.packedGroup 6 0x46c455b53b9851a3e029c9cd371a8210a469752c582023b422a7cbc10556153a5f8d56718052f5696294a317e20f845ea49118daa24440978254a58b2fa460183e717ad31ee2ef85dd080631ea6b5d5e321d531ee962889c8a9f30a46b58beb27262fec2a78bb523a203c461794a107ba1e3c5ef454f9852304c55c853921c61554aee85c914ce2fac53493932676153c0448bdf179e575c63d53b78a622c529cecd370a722c126b5c55121c652c46b548fb91f6346a1f4c295207d0f6e1ed8be907d2300a9cbd2e50532480a9c9d4331741223e4478d4ca6f72ffc3d38bf89f371fbcaef8f9a9ad72c542a88d6b0a5a438a9bbc6052b314c76120903ea4370a54b2451e9985a5484609488f911e34da65ac7e7105e5a8227dc4a30e52147c27d488792d20f9c65a44fb8c2a245c4d58a39110e13ea8d9c7fd2d79456680582e120fd3a5e08a93b28f5f59cc0b84183a866060a21cc55b0871060e0c181c7049b06f45824183849a1ebcaf681c715c2317474b8d0903062a145408c6f1b453a5e0e38d4f19ce4dd4b138d1a944737b416a9084849b57b43d781c715c2339c62e8d4f1a961f9cb138d1b26ea342474b8d41242a47a44d8836316c2322c12683d714453a5e0e38ce71a9e589c68d93751a122a145408afa8fef151c3fb91b298ef4dd457747af8f5e31da6b6c7a70d3a216268bc831134d31de0e38ce7150231745c18a851a9e346c9ba8d0907fa31dc57d93812c7131de0e38ce71a9e346c9ba8d09150a2a046a688db1a961ea4a948afb87fa054c2eb8c4d146d1ebe0e38c5d22622e0a2c1c5830f5e289a529c0db021128963048d1692b70d448f448118fa2552a2d7c7e906ae20421d8c7a10f4e41dc13243a7834654da0e3d42d038e0ec44ad8bc5074e294c2d783691d2e591c162c15307fa45642cb80852cde0b1463b45af874e0ff4529966f058a054cb238ae30b5e35b48ac45af94a60ec445983a7144a0ff4b37815315c6070c4918a3716a22bec56b85af162220cc1ee869d246d294e1d88a5306c2579a63bcae318ed3a5e0e18ad6944b0ff494382931449294e1d383b10fce22cc1fe81530762070caf394a12702175c5298a5123d24bac6268ab68c7b047490d43a7a26218f41d3931c8c7b0ec431e835703862bd231ed1310c7a0ec445981c31d2e2bea98ec1c315f53b3e1b08e97a4825272162c133058a49fa6b6c597010a31deac393ba95c704e451b4627830e189a4adc1c7178a44c498e931b178a291420183b112b6070c5718afb15ea0e9c1ab83d918ee2c841e4909898ef0ec41ab87e914a2054c63b8ab71d2e49ec2ef8c4c95db3b3ca87495b948a100c0a983b10386294457d8af515da256c52e8ab70c1a35b24a0c20f12821cb200ac02100294d7e06a860b276d256e576895b15e92e3e3fd8b8e9b03183c27949af919222fc6c049ad935e26b497b495b95f6256c5904c5185a631429aec35722c2541a9a9c70109d50ed625083b4a3d3180c09491e8a69712ac47692b6a4cf01249c64c778c0231da573c83324cd29ee573951a8967291425943c5908e549a165c3c505951dbe3f98a7a824b1dbc0924b598c9a2d6298dc4012cfd2fbe3078beea6331d6ca1c4fa58b6a3e9298bcd832bb133be1878cee971700b45c5435d89920d7264fc845193d2dc63f68b708883198c22052cb8622534a945c5c525151cee024969a8e6f4b9439b873b13bb2914473441f883e2772954c5c92ce1496631b925898ef22fc63b4eaf8b4a3aba947c7ef2bb5499e1f394aea4b7194c9ff42cd859a21e28e6c1dd2b29256e1ec895a8873449c21c51a387de0c6465f47f78b4e1fdc9544ae786ae0d8457350ab82a6463a44fc4030c5904de201873f272e04dc44f4e75859249fa500d2e1140135b66268e9696cf28445b343b1838e070c1d84a3782ae0ff474b4a158e1e1524469966087630ec458f48ed8c321ff4ab645078a0e16b2469c4af07de10c42a4813523991c2e522925a827f234451b4137827e04dc975462d91da468a1d8c62d0762527ca1681c3156e1f2c0e381c32262234c5288aed14a62bec3859375142a2bd2637cd7329411c2e0e181c714a6294446988a5115a4c643e38da30c1a39d46b9870a91a7569c59146b391a61fbc35987cf0f7631bc6b6462d8762070ca4f8ab70c5a50b283dc1a324cd18b630e862d219e51e450acbab027604d4905462d8c5a1f2c0e381c315ea2c7457688b726ea44c457d462d8c3a156c2e581c7038618b43f990cf28f22eac93c813b026a28545918025030a4b2a316c1530f96071c0e18b2315ea2bb4636849f192e32e457d9319079e18b2836c1a32b413fe68558ff905de41b23e5c5cb0f9e04f4661948302e248a483d46b38b861f2c3598820a2ef1f3c8bb528b827655ea93ec399251e0e725b4c60b2b5247b45b4520f87fe5424b378c78a2ef483c8bb4a0198f2568a385c70b140221da905c1530fe60ff49af8346a2ef1f3c09e9483198620ac74e8822964f23344628b26a26f33ac63c4fd78b861f3c09e8fd7290541ee74e88269faf330c7eb4d77a2b658a26b9c13502764baa504c7f11b3a456c5044d278fe6170ca2f4cff99fe23344628d7699ff35c44618d7299c31bc483d4c978b861f1c9124c73997e1b123d7cb6125151aae2ef85f1280d0ec60e3927d076250b2289cd9d0d55)))) (q (q (ReplayFast.packedGroup 6 0x572c86c424380b6023a069c49101a5074602f82430011036601480992b7a4b3406040a7814e0744a1c80d921c60fb422f9011014e07441248f4700664ee42a7943b1212461420990d91d3a43ac329945527d5104e32f84c316250fb605381d104923d1c2a7886f28be4364602853b08c6516460a40d9a0220fb4553901107da074405387830aaa121c86c847f282a43ac2a882491e8e4ee406c937128ad036639190f30826145c6c685db0bda03643904413851a495482d43ed83a2029c3c18555090e4364a0a90eb04923d1c9dc827120b6420492a90f283a3029c768841304f609247a3841d21c6040c0e8845f161e43648c58247047643ac1f6903e883b029c3c184130cda09ecb4e85510e421b74a68841d08be53c45bc846f21d609247a38ed10c6a0fb4a224635814e09246fd446f9096091c598963d159e08048c5845f05ba1ffc3e4804b21b243d44c78fba88273b44053854f202211bc87186351e8e4ee420990eb0d3e117c5c090d90cbe270a209ced108de438c31a8f4702064ee420990108d3f1dfc23446358492029a237ced1202200b405382491e8e10745c090d90cbe27aa20ec0a70f061552209c02d284a2e2a124c28101a9074623390d90986119460240a7814e43c47a381d121c61314a1e41d1814e3d1c8788249282a43ac0e89011048a01049f490d909922acc209845f27ed104e047805b28ad07462a78249282a43ac0538f4721e2074422f92c5090e4fdc86c41d1a82a43ac28c85550ea21df487994550cee1b3c0e8864d00de523c9c593ed2baa24ac49a85b721b223d44e393af00861f8c4ed86a113a643d491d87a308de107431a4249814e3d1c76890f10826117c1248f8101ea2acc26490d9090a43ac4e280292b7a23f4483941a84933b4412490eb0d3e271611c90a68d3f104c22f90f1049243ac326937121e64b1c4f189c50cee1d4c367869f0aa213dc397469f9da2029c7a3869f02022a9a34fc54f055e2ec40e78aa48827029c7a390f108261552124ced1014e3d1c878854f0f0e51cc242943083c33e04a0d8909230a501ca4740d38eea0922053d0f10a9e0354137827920b640440f093a7007a507406891890152029c87180d30d3e43ac11583e922711a7e871854f1d3a120486c85110982303c2958ab281a72a9429b8bb2814f034c05341e181aa09e4808826f20b63b4434f802d21c64dfca23892b1266465c48093ff1f0201548ec90f30efa155422f81e0a7ff035413c9011288e24ac8cb890d04de416c9b890f32bee511289cc65321c63e04879875b09f21b5489c89fd13ce515433b96d50d4640fc22f823f2c0d01ee47f807aa7974f2c9d640d3a82a515487540a7807a029c82d86590da6505487580d308be121c86c908103d243cc49a89c7258d034ea0a90eb007a029c82d85550efa43cc33b80d32976023c7c0805f22f640fa069c03d014e416c11f82af207e034c8bd93fea82b1e1c248855488d311a46afc5371abd4dfe80894071da14b1e3a994148d3f4044768937f21b2501c02486591da200b4a238933126a240447a89c70d3e4b1c332866f21d643d4b4c90a6a58f3b44963845f00fa015402b94508d3f14dc2a080a70d3e1bda9bfd0111da21194260940726fd50ee05f8537018d2e068088f471da200a422f8b810206438c4f584850ca643aa5c0cf472772404401480bf121223fca1d8f8105262e0481f543ba0223d1ca0395bca87319b413d9480a7ef0d744c889f50cae2c4c5ac809921e64dc47c05255a8aa1b549fb81e8a327465c12a5081a6e20a547c0903f1c7708ac58bd665125607a2589c035232610aa587c27b27723b44213845f21c612644e1877f048e58f432d94f1298e1f2487a4a8d820203224f5d3b913d643ac5c59439126527ae3c193b90cc2420482d89eb017e24248c2940727dd27ae07a85511f021424149943a9387040c26193f08e570a4c7c046f388c610aa124c67d0492495234fc6d320b511a658b85351625104e3a88ed10826438c3c3877d21e611a427b854c88d31b3c87586771da2153c23490d908ce404471d94471256271439744698d9e19dc3268029099211a4ad98a8d131226444e189c513ea27ac39586f30d461a7c3f385fb04721e8c9a14413820613142098b0ea8eb08b48534413898a040c3a8802908d6119487590d90eee119c87990110d9e196420953b9813602649dc905aa8e715548718103098a2c5e58b853b161d517e26284c321e221bc86c54598efe43aa2a7c54f1781515e07b8f80a87b0414559454f8556153a962c4c50992438c24390d89bf74b147a3454f9852304c55c8bc10a72438c2aa943d176a153c243849121b243ac6fd827b2022515611a90a69bf730a45da86991856304c87891e909921d4c43c87c91e8e43cca7f82951bf640422a7cbb5182630a429c90e31da2153c140827b1e8e404407a822928a33e04a22c293207d153e7688bb51826153c87891e92c3a1834a2294511e8e09e4a039010a8a343c405a84c9050e4b6486c544584d609bc71d8f47090a5abaa1ec2a9178150ee8798b73207d50264a39185281150e68cd8101017d50c686c84c902022acaa0ed0f120b61b4c112824b048a08fc8758287207e4e9c33c917b1f01506e04c80f5017d5026a2394078466429a9ffc0a31f0135ae12282471ad54fee1a094cca7b7) (ReplayFast.packedGroup 6 0x13c27940c5818a000c064466d919626ba328c3ff29d911be69a8d2e82d3153c0b4846e8a9f3edc78284c91f6111be7308ecb09923b12221c08f0126172cb25442b9aa6352220ecb1d164a22c45944413a8d6573ca018d8e87db066c65188c519590fa67188e250aca3702139d1972bed09a61008b2b11962c82100c8bf118a2c7a0f0cb0b161222f4582419b917e232c652412f8a6e352206cc19b1591030622f8442814f19ecb69940c80fb48fc52c407b83d2435a029c053025e1dc436c807b287209ec3368ed10e3e0784875807d04620fa203ec053025e1dc403d827b0cda1b6438f81e121d650e476880a7096e03647a393b900520a5481f805704021374871810308d60304966807c8403029c25b8053025e01ec13d94391da21dc433686d90e3e078487580d91e8e4ee486c95e30ca204049f841e18cfa11ba06cd4391da212dc2738521050a4364875823b1ad619440178cdb207e429c4c489911326015c33c941880f7014c90d9011025e014c05384b700f63b440f0905b01b23d1c01984891212461489081e90ca64364875824b091a32ca06cc295207e404414080d91f02080487586790826420c8b84201849623ba06cc2812d1d01ee808812f014e12dc016807b207e080487181e120b609a47a38489121223fc06c90a684d3015c01684b709ce436432f84650856264c481810700f90806808812f014e12dc26e84e121b23d1c32f81e120b612249ab93ee83c30a3c029412f80a604bc875820100a643c409781e121d5081e369917a84030a5420e41e1852a40fc33c828f20b61b4c8bd829b1f0104be02980a70eee19f403d903f025e07841008b3128ea081a100c1e12436014a0f0c0a700a601ec81f812f1e8e19f43bb90f103c24044598828f20b60804103ced101a6123427a4201814e12dc02b8029040224248e5420188be464447f835d2d8a436424290e283c3029c029807b207e04bc7a390f1096e523c499919b09120a3c82d412fa1e2148490d852120220a3c82d867d0eee0a6c7c096651256511c0f48ed121b2092c24692ee81b3015c083940e80f70a54029c0a7096e43cc0f083ed28723b4403d90eb01b240fc11880531e8e4ee40148207281a436449c84dd120e438c08180c080a719dc76884b709c2139c87190d92bc61d6c328805319b5036603d90eb03c20fb4a1c8ed104f6029c25b823b050a462c7a390d92bc64ee432893f101ea1caa03dc1e107da50e4768866d04f643cc05384b70a42091c7a3820123164ee4014804b21b23eec06c905b0daa01ec81f8057025e24e4a3a940c825f075420d812f1316272c12c8cc1021a0de487a8921210901ee1f681e104f619b4123820100963eeca1c8ed10a423d1c01493b90efe029c25b82931db23e0422f805501ee429c060816900f6242206cc3ed03c209ec3368247040200442908f471cca1dfca1c8ed1014e12dc146828904e609a47c0903f0c1e485c07b95e908be429c11680d88827194c25b84e109ce438c86c803b0de5038602a80fd01c10fb680881e1014e12dc20990eb0ca61c8482d854f207e08ac1f68f470d3f12249ab93ea87db12dc27084e707da438a2a7c1e10d3e3b442a7823f28aa2b4a34fc0a7096e2e2c499919b1322122466d869e8e43404420990eb0ca6078487980a7051a3e04144903f0456504c49c892d03d24fac34fd0d909ce3d1a209d0110a9e0784053841320b61a7cb2481e10cc21dfc87980a7096e0a4c76c8f8108be47644a3894b2322466c2448f4709ce436401d865f08551a7e82d90f315a6092c1208ed1207e2dcca068f471272139c49681e921b1104e808854f08260a24125964915a5104e808854f051a3e048798ed1005a104c7a3941b1212239434f8229051240fa34fcad328264c72209c1e1051a3e0402a80a709c2139c20990e321b240fc07e846514ad153e0f090f3014e12dc14082711e8e416c9dc86d52ca2122220ec6dd207d078687990f1014e12dc0f090eb16b227bc8cb841d0a9e3b4434f903f0e42416c8ec8b7b1f02026c7a382792d1d1c86122826b15a61b7611790a68d3f0a2482d91d90e55153e20e90f3014e12dc5ac89f5233627cc8c889ef121a336c86c854f139a40fa2a7c0a7096e08ec144918b20b609e47a3809b0052031a20ed0f3014e12dc5ac89ef232e2434808841d20b647647c08293207e08acafb44898066472a20ec0a7096e2d644f9918520222e2c76889ef121a0a2481f822b291e504c7a38f8104de5a3a0f0d0f121e6029c25b81e10a42199c1238f47083a3b44a3f93b520b6026c5bd894b2336031c01880351f764364b3993dd091a182c83b8092883b14847a380a7096e00a42a78247051209ac81f947515a5078687890f3014e12dc80881e11da210747a380330912153eb29905a8913404405390f321e20784768841d1e8e00cc25b8289051a3e0404c80c712124614b24948e883b092c80886590d9e12dc244905b083a40fc33d854f1f0259248bd454f8cb2016ca5d800908be123487190d92c0200ec4c6842a883b0a4c0e88f8121c647648ba960083c3404432c841d1e8e153c0f0903e8a9f00b405384b704524fbc499919b15190786808802d0526078220ec65921e6153c82d841d0c6b0a4c7c0940923b1153e32c8413083b40fc11493ef12562434a06441384de0904a038ad287db)) (q (ReplayFast.packedGroup 6 0x4cd491f8dfd234e21f203ec07d13c61bf602981c705522b8237ccb471611189637c86250df9304e218916e96d707144c64b47838a352a594c1c115392bce54b898c95e320dc9be4acf931a2a4454bc1cf038a2ff2071c4f72866038a545c45f0aa905a60b48bfc93c701f44edc2a912892716b32892b288d26be4d78f3f01ea3de24d7c10301fa3be24c6cabb11fb071c583406180ba0182456c04129c9083e000820e8dbb0714583423d9a9a034e0e28b0a8193177c8bf407d80fa0324653805280fb01f4064903f0dba22b447e94751da2429c11790eb01a63d1c87890e3098a51fc029818f020a3eecb39830f210a08f41958af715e62bd429d84f5091a2bc2456c0c911591b7606486dd115b40fca3a8ed12c9222b481f46dd80fa03247a3903f21e251d476888fd0dba199c9b087230d924ed487190f3091a416c3ab89e121b123f60649648915b22b436ec6dd21d522b6155945c8487276c77c80fb1cc1034ea0a804101a612442a9808f04865382450c22d21412206567941513c5170e2a7887c88ff145c2a942cf96523c52097c5c30b8e246a091c5dd110103260918ca301921cac98b847f00fa0ac444c85dd059e04bca1648998fde4b8c3b2c2991139153e2ee92c082d307146a4412f83b2227c20181f91979048e65180c9262e1cac3f781230aaa15443a684511142226444d41239946032423f807d262e1cac3f781d902461d94456866718f20a6441f889c824726bc48188ef0176071c0978f3e819311fc651807d10f219c4b3989c50f921f1c06488f90406010409188fc82cb06840d9412382e226340e381650a9e05a40918b6a931b263454588cd02d22d1247ecb7502e205a447e81c7168d05960b28b7e95172fd44668c12939b35e469c88b91ae1271623f8ca300fa35645dd883710fa176c306860f25b227142a8874d29a20a5c8fa49c58eca27145ba4907920e230c4668c2c88ff328c23f93170e3e01f44e6828b051e2a2a23fc87900fa27340ee8ca30562323412f828b051a31841478a45152e47d46ac87c70f8a37f46ce847e952f183c9be85ed16de13cc24380431942023a23fc47f115a2a5c64981c71a7111fe2aa941508fe1a3a649c8ad182a2a5e4e28a97278e4cb20e1cb151826070c69b4a97952e47fc6498229201613147874c939d9613147304b8182a606a254acb09161a22c4582407d80fa09bc65282b0952335240e38c2880fb329403e8053056209e4b248ca69517584454a842a80fb32944a28279191a00f403e9317132229668ee942c93232a2c4c8415b880650b203ecca5128a09e463089e317764e5c43c8ca51ab21f143e487b90e62251413c8c8d18c2205c52c807d053228348a2849102b62e0457b82d5233a0d341a98ce880fb291403e4a59803a2a440048b8080fb21e440b87c5007a324c52c807d0bd2178c3568442992721e43e280a92c0e1ab46fe923f0dd132365678c61931e1c7c9cb89219242071c6468c8b118e323a38fcc610e3d263e4c781c7191a322c45a8c9297773564067872b8e5610aa209cbbb0825329e0e38c8b038a2b52652c2ab194648140294ca385562512650c55329c21552630cc61118623346524c61991623046484a95952a2eca61dd317186f0a541489610981f4fd441485c701252eee5dd94691b0e22a46c24bbb915e231c45d8d8897672ecc872875521cd2a56456936115292ece3ac875f21d92e065ac8763201640ec5bcc22721412d6698f909c952f2d64763472b917e1cac6a58a9391863612395c8c90e552a2e54588c3119a2a4a545ca8111822a2a548ca91150e22e454b4b6d85f643825b2c53f1ab9226614b8898959f2b3c5b2902e959f2b3c11495ad1fed2b3e74482271d652a5654a8755201640ec1148eca952b40f480682291d991d963b290dd0ebe436a3b2c7630eca43924c8ca951522231454348ad915a437c3aa90dc915b1d743b190ec840b19cc0278203055e08121f6c8ad2c220fb2237c99108dd278e4f18acf213e089c8044b59a00e08a481b4a8d9d8e398407c8e7088d72a34766446588ca43542358ec488cb118c2328ec89667272c59480f916573dec1158f6696533c3c1158f4094af436c80382371d8d22b652b8d21118a22b465342e3961e3f9c1718f92961f0b8417c8f9e8047077c0114acf959e278a569c0fb01fe0012567c22f04563fda4edc0f7020239c24e2c9c521ba276c7a14a0b81ea3a220d7ca0b035d194632882911976088a505ca0b045608c474449919a6a26444568d66951b3a8c8ec8e7094af329465788b91921282e8048ec9045240e24f5c55b1665278e81c8fd1046a40ba4edc4c321ad2736143894493973c5407c8f6a938b434c26284c11e7923c602c88f113b1270e04c8b12935f33fc69c49938cf21a824c8cd351ac9263e5d88bb511722eea4c6c14517ea2f34091854e931717246304941a89e250446588b9186d250661588b3185d24865db8bb111962ed2483cb6d1801240e6198bfd118a30a2342c67d0d0a20a247ecd3902d22e12477cb1d164e2c1a45fc8cd1aa51e8e6a98d4b0e5722ec6a647238cce282a0b4c1691e591c8630e968084d3322c0dc8c3a83c309a40f0471f991a32844628ca8885710ac3368d7f118a362a1f6c3ed19160fb464888bd191d1bce33d8940819323e4307887910fa53fc9604047808e) (q (ReplayFast.packedGroup 6 0x19440678ca3262d033e00b829503b6005411f8a4500be194406780d799463562067c07d002a005c11f8a4501ae037400b8015047e291406b807d05621c1c0674015802e0a54522829103b601f40718281002a0ab40f1821706de19449d8870d199d085e03e80e3002a0ab4142878301ae005c148829503c60fb452b8c37042e139c24c846508dd085e03e824901c5078e071807d0502374400ac07d01c60a0400b8295148a0a4426a82b11ab24c5c10b801481c7328c00b829505221354121842a81bb1bfc067c1db083a033c6ce8c0e81af01f43bf80dd00fa198400b868303c629141588c3b0e0e035a06ec241002d035e0ed86830d8a171c16740cf91ce208a00bc0d7002e1dc403e401781ba035c03e89db002e2644395871f01c6033c158828104f61d2444c829b1666291441f937323da3e6a067c0171322037403e80d70db2198433e874d0532279200bc9db00fa005c14082b0802f037441b89db01ae01f400b82b118c21d34067939705361c6c2a880d516664dca00bc6d904f6005c3b2470b8e16299a39ac1c715a911ae0e389071205038e47780e3164e11aa071c0e316091cbe17c909c8e5b35440e38c308de724bc5ff4635a5a650b230fc1c71192233461540d581aa187c46390fa8c3f2c144648b1e8967045c16942cf91ce20920cdd49f0c3e47e206ec9db01ae0a6c0cd872d00fa263c158842b050209ec06e419b83361cb403e80d70db219f4659874f2ae211444c7807d01ae1984b4e872d085609ec36c871d0cfa1d3c14d8881148a2d6428886350bb614e42a08a8f0965066e03e80d70e5a2b649de819b05361cbc37980dd81ba03dc167472f850a037407f82a726e51cb603e877101ad1c2e0e38a808de750e412140d781ae01f41388944885710ac87c8b05116e2c8a353c01305a519b624680430d8a4a6c9e192588c6b2734315c5371521187e0e595dc8b431aec35c808e89ef071c45b88cd185d035e06b807d04f62512208ca95059b071c4a0419b8822066a00ac2cd00291356b088bb281af276c06b442ba1f22c72166c7b9059903565838b2511962c7200ac0150e0a035220ec6692c31104620e88b5118e2cb2153c4e10491066e9b58b1e82d31c5c8df40d781ae0a5c651816903364c5c3369611085622fc549419b82d2328c06b829723ea071c03e82b10e36066c153855101e250a2153c4112191066e03e871b148a066c1538a91116e14e46ba44b391ce4a72153c8cd054d05a665180d7052e05a498b96110f4610aa0b4c29723ea318403e82b10e3605a45ac855108ff03c4a164169948a05a423f8541273911fe6a482a78a6e273206ecb2b1ed5035e06b8c6101ba3dac7b382271ee5037606e80d7148a01f41588281054e0b3c07b819b83361c5c59388ef08d7230c59042a780fa035c158828101ba2914330819b054e11fc31a80f908d61d747a2447f8cc2168423f446b81f2272c7a28f1d0cf613e436a91d927ce1cba153c07d148a0ac4330819b0502090a0cdc19b1186233445b8b2114a246fc591419b91de2c7452a91bf21f1037606b80dd148a01f41588281059e03dc0b4c2b102d22c1c582871701c7230458540dd81ae01f425982b10502037407b8f4481bb01f406b84b305620a04330819b0eba03742d0847f0c69037603e82810c56037411480f51e1d037603e82810c5619ec02c89af03360a9c751846b013a24444a6897b09aa038c2a88d3d0e36037498b840318b9135646088b50e6a13dc06e85510e364c5c2018c6283370a04330861f0b42066c23fd4150922135423f419b8a2a066c31ac0f71e7d187e4d7862b0c3e282c787462b91c63c5230fcd490cf608a4751846b0daa25344bd872d0e5e220c27b95930e361542259c07d0cc2035c5228168819f4e5c067419b8eba18d20b4c2b1160e292c58288c121f246fc58540d780fa1d443bf878301ae3dac7bf8f671ef23dec33d8653045605a40e3861f176a22e4465852b0c56516c3504169991605a456a40d780fa1e0c3bf875101ae12cc30f86a7207a439c80690df00b2194c92d96890a7a14cc0cd870f19311a9e3a886a7206e401c82b90db00b21b54329968911661bca353c75109f21a9c64e874122be32642998c948d4f13e445c88cb0a7a18ac4fe89e711ca1a9ca0990388c3f291c56b88c511722b6c3858adc89671d446458ad502d240dc803905721b6016432996891162437c36a86f282d314dc2958c87265e322206bc07d0f061dfc9b984b309f205a40e380d71666187c55c40d780fa1dfc3c1937301fe06bc01e9373096613e4155861f14a2035c58c44b3a07a439c115900c82d301f43bf878326e605a4599960282d301f43bf878326e606bc155803d01fe292c58080d789661d0406b407d82d20a2403e463589f234fa0b4c63502d2278c82d90f100fa324c3a886d30ea61d5c87590e30d060a4c2908b311f023d1c22f8485013a436412a89f706b918d64f1905b21e240440b48053038e01f457082870c6a324e14a90f28c6b1d4c3ab90eb21c6074431a8ed0991b0714584416993c6014c0e38ae1055605a254bc1b118bd2a3654b8b0682d305a458349e380fa0a244f149af935e2a325a3cde925fd278e03e8295128a0aac4f18b46977708d485049e393c625125d9d1f50e552d1e5d98ace93c701f452282410d06076c1558bbb1876) (ReplayFast.packedGroup 6 0x71c1ee81cf054e491c55e874f839e4f6a153c3a3105e0f740e681c706f217ec5a487e70b724f3431482a68de7256c273841307461e8c37994330e9e2e5a3d1d2470bf626b43a78a6314ca4decb1d8bf3099b17242668a368e9f16e49238157115617ec13291b90f4e32d4953811d2c761a641eb8923245217241a38215190919460788ab489cf03ac32880eb0685104e20984e7038e073c55683c3154d1bfe0e78aaa88bb071c075845c89cf104c273868d839e2632273c41301d6360c32888dd01d6139c0e781c715560e8c41883dd0bf606ec3f58b4b0f1e1a349e687a115864acc37f468d87ba0e8c2fd81cf1062071c0e687eb0f1e4f343468153154a596c2ff468d838e2a62273c68d07ba17ec0dd8831038e0e8c5ca8ba50fd616e48d893cd0c52139c746468d87ba0e8c0e3868d17c61e8c0e690ab166d1a361ee81cf038e1fac55e835710b50a9e0e383a316922cf459f91a3054d19460e3845d839e2b02209c41308ba2b841e18be888bb11743434601838a2b32254c4a9175206e456044a9836207145684413a85a03ac98b88dd08262a341d1834310620de42fd84a917aa2f5c96f87eb147228fc9e68adf13ae2fcc9b18bf523462fe4a388541155d12a619c817f106217ec1d187eb12d20f9c0e08b9114724f348d58389095216c452d91770ca112a62fd8adf2b321b4c354886d279a18440a58529101e45dc0a98a5b18da180408e80a10952065c916919106b9104ea168ae108260f0c4cf4687838a2be222ec3c315c1104e4a8894501d6104c3968d55170a2ff41f38153254e1d3a209c94501d6104c1d1834307ce25a451c8a3f15be275c9b1845d0bf61884a3885b91a8642ac5c3445d81d6104c1d185412b0a2c2457f91a3047d0d0ea0b8c02861b182c1d840eb8d0e071c1a180eb037f2fac1e18bc081d71a1c0e3834301d606fc5338a6913f62d140e48ab8837f0c341a181bf0d0d0c3622e80eb06861a1c0e38b4515220c345ef83d90d1a2ed41a98a6715721fbcb2f8403139a306c29690a88d1b071c53381530b9602148ee445d82c62792075c3430d0e071c0758c2a868750b44f1868713ca054cad881c7039e31b409c8a43230d0c36ad881530b961fbc30d840121461a341a1830d1056209c02f965f08b92796a4f868693c71a1c0e380eb039e2af2343c6872859276eab78a6e917b16c4696445d843a22f422e8a11248a17ac79792bc93970714525468793961fbc4c785cb02a6186c2018c6d24f6069c18c85eb0be2209c2d688a325521a1a4e6d289080656c43f785cb02a6154c4e6882706320c34415927f11e6021c9dd49cd8fde186c247928f0d6a157c63c49cb81d626be6a589ad991a2ffa45ec3ff2cde1ad46b488bd241d263e4ad95dc928b072c0e08aae917b1ef4957480f838a2a72205c53d17e50d063f48831117a17ec2dc8ab70f4e27c41a0950310b204741ad8a3102e22b544eb9219011251c4a028566834b25146a640eba85a203c0e3898f185a1ffc40781c7131e26b40d280eb148a100c9c08a67293e47740a9927b081604e45a885f1176a302c8c791db0d3a30843f296a2935b2f046718bea931f203c0e38873101e232c0e384030ffe0e8c0e79381034a2914075949f02a6480493d8a430e3e17c4205918f2a6e476c27e8ab70fca0d02407c4030ffe263c5408d4d2bba054c9448d3d160a49ec8ee85f1027254e45a8918f2a6e476c6458d2f1ac2350468487e506b61a7490987a7101d263e3ff840312b6054c52281a524f617c48ed8597131d267e5f48991838a1c7a4c7c98f038a298c9eb498f94964f5a4adc19b16522aba0d2c403034a069c2f885ab23b506fe0e381be92a32f5c19cc1c515dd08263f4835b04120ce24a2c1c7185918062ab8601122d15fe09e857e925f2554a1644e789ce2e6a488c605188515fe305857e920f1fa44ad49038c6e4d52477c1c91681239e21485b3089626b227ecb7706a60d5c5db44cd82ae04e459742b1885216cc05d82b1099a03ec27e899e883b22a420e48e39db639a42648eec91931fccb2048bf98c6071c5d343418f4e180499c834127210f8e1ef83e2914f229c512488197e22ff2412d28d25be342a1c4c83307111e8e0e38be723622f723b8c69717b11d96577956b15a91d3e8c782648e9302048ab474198b6071c5cf471f95f2071c556470d9592071c55146ff98aa071c5cc45ff95fa071c558436d82c60db41ac8d0a88cb1a4423243e581ee39ba1f1c3e307ca343a1f1c3e30bfd1bf62de93508ca32dfc8d18b7c8bff4fcc62544e7a3462e6226ac1c72aa90d0e185834288df1ca45a044658f42287220ec6f126ed0fb651c8adf26ed0b3e502876c856317fc92b42ad905e1f9c9fd9154854f071c5a1924916710a1630092ec84930db41aa423f96162adc417928d12a2085e300950283c703e473740e38c021e9c2da8a28819f033c78081031f15037656a8b0916162c3455b8afd0fce20bc2d986011ad9033e07e80f51ea501f603e8f1f01fa3bda03ec0f502063dba00bc0cf0562005406e90f300fa005c146905b1da20a0413d8f4720222dcca2240dd8536005a029c53515fd005e00a8ed100fa014c7c08017019e071c1588ad504f64dfa00bc015002e01f2067c0150df9005e07e80f521c60a9c7a34015802e0a4c00b829503b6005411f8a4500be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e840e285fd038e17fc6b78aee88172a341a181c114ce44a4132880b0bfa16e40e395850c42274c4e489cf01c6069436f83252c26246c0e285ff15de100c9448faf08162c02546c3430ffe038c2fe85b9038e561431089d5140e46943938859150b071457e4a67901617f41a185b9038e561431089d115be038c3ff88e12c5a1b742fe81c715c21b7c3d091691a6635bc6864a65a1fe0df4833480b8bfa0d0c2dc81c72b0a18844ea8a0713a648ec4e480e3034a1ffc0e086c914ca299c894883704ca2dac5348a850f42202440587e91a0a2bbc6648c7e950b29bc2aa8fbd21b644442b2819522064bec7a84a6f8c1e4b9c43f4a6999624692533c6c911c24d9a071c5fd068616e40e395850c42273c5b089a90382054c0e28b07161a038c2ff4a65aa3255146984343838e0d0c64647f58ff21fd48998837034a48d467d889315d9297e0e38c8c86870d0c0e08153291a172c0e381c51496100c10a430bac3e0c2a52bc153291a172c20090cf04290d0e1a18a55145511e62ad87c727be11e44134a55838229468678a478c3a51e42e583fd042928ae0e381c52bce28a663b8b0c83530de41d58780812b1874a6483c9277606a42f58094937320644dc4a25961a25a457746bb807e1874a1b844300b6458a1a1c1c102a631b4b2c87cb038e1aec1a18a252c3e0714185c5cb02a605e4636803f2cb2293c525830a944b17f40e39585117a18844e78b6112d20ce21a1c1c706851aee2e5815302f200fc30e94790d752856a38914d2699282e2af87ed1416110a508d6592d5a00fc1e44a0b8b961ef43f68cdc9413071c1e780150f020edc4fec3ab1a3d27de29d86971a4927960e38c8293c7177c6cf41c1838257aa163c2c71f45239e39388588a3f147c515451b8a36239a45bc5b31f6921664639242884b109442c478f948a1e3a3b3c8b70ecd17360d285cc939b0694a5444ff834a47ea032c1a500c9082645a84fe829f053c104436d86ce0db24e2c229138926f61798b0e935b06940c146df834a1b7a4cfc6592d69260e0d291e492b706948b941f5834a07d2190c1a506410c960d28324863f069418f431d834a0c721e5c1a507950f3e0d283ce92a320e45b84945834a3452469c63f16d1230e2ce8a0890e7177c679485b834a5aa242cd28b11a51e3e9458a14826f291409b476787ba1e3a35dd0cf2415193e01f8dea8ba7230c327452b8fe2489a06ec0dd292113f65c692d889df132462c44e991821d9a273c3af14bd13060e384fc88bb48f4b1743c9948a4baa18cc8c119c100564528014834b037418c81a507922f020d2c1c70349102e3f485b10aae3b8419789bc87a354e48ee43b1916a319219fc5db0bda21da18cc1a5039e071c06e83c9154d0c2e975823e834b03741e48ae081c74a7c2e983d713062c0206ec0dd034a037407181bf838e21ca071c0dd01a6300206ec0dd037e0de407182ab07a108fe0a99659268908560a995cc829734240e38bde81d72ea40e38c6481bb50b406e91310295037607581c701ba073c556414ba93e03ae4ad9131133e037607580dd08b903ae075834301bb50b4273814b02a603741ee83a3039e463c0e393db1579052e1bc84e707a2172c0a980dd038e22ac41885fb01c60e8c0e787cb18da4b4c08e831906160ec455b8aab0b6225a46338a390a321aa456f922d2b32109c26086eb156609f427a40dda85a037445584e7106203ac1d1821517fe2abc11f8bff0b721f9c455883106f217ec1d18bd717aa25a40a58a390a7a14dc56f8bf317ea13a48d1937a847f16e42fd924717f2085c4f88a31023a275c49186210b92102a10ac4e701ba22ac41883790bf6298c5328aaf0b96054c07180eb0f9659649698c6d17f204e418c830b0b620ec45eb8bd50fd6052c29e852b0a6e2fcc5fb8bf520f2451a06ed42d09ce2b8407183a3038a13bc06e8aef161242ac1a040dd81c6139c57084ef038a054c455883101d60e8c9238ab7161208fc4f883d7023a0cfc0ba82150b920372277c1c502a605fc45588310bf618441d185cb0f9631b40bc811d06320c2c1d88ab715de155c4b48a39147e09f413f886d0d522b7c48b89d7032e566425084bf09de2bfa1d8c5cb02a61fcc50e9275068a1aec95a423f847e2c2219fc33f068e0c2c91440e381c6069407580e307621d266a781c7185d0ec607183b10de750cc209cc5d038e2e821d8c0e307622a421e1c2930f450ec607181bf0de6104c071815307460ec40e383dd185646c48c78c20876322a40a9882f17f6352c3f383b11a120f9c8c783c2876318245428a8107460b1457d83fd0bae322c6a083b10d3216d442c46f381c606fc1bc83d1082603ac46e91770b9622a40a980e307461bccb2c8c6d25a604e418c882327ba216c0e383dd14ce29a45ef92eb0f1e06843a48bb490b722a45408a8517f634249758b91034234dc13e827f101f177c8f043c397f635049538d4a837f06fc0e38ae10786346a3d1d66f2b920d1a209d5dd01c7038c209874f90e63002209c1c701a5038e579841301c6139c379c0eb17560c6446e8da089cf256c0e381cf054f073454c40e389ce22ac20983a3054e1bcc3d181c70376073c923880f0e9e10340718ab6901f2fb44aa8ba48f47104c153892f133d1bce37981c7039a06cc4aa8b388de706cc4aa9542854f139c20983a30de6) (ReplayFast.packedGroup 6 0x1c4495687a12b824d0c79584c52129053e0e3861d0382014407180ed0ffe014c069811f15fe2bac527855b0b7217240a99271029e2c2c2bb95bf0fee2c3458094e913a631bc4e495130af62b543d094dc829f071c0698aeb00a6156c07685b901c607042fe91c71462275c99d94e915aa2c04925845113da2c3208fc5c90f1e15243058431197e109427695251f424d7a069c05301c6070409e85c9058d014e0e389cb01da047c211811f01da01440a780532b7e07140bf85fd0c22071c55b8aeb161a2bfc2ab83ab025248544938833250226c425d899c80a7034c029414f81da038c028854914b6053cadf870f038a155c0bf85fd0c22071c5758b0d075648544938833136202d479a899c829f296c2dc81c5038e2c2c68b8aea823f0714178828501da038c02881c1038e2adc1a08aff01da071c07180510382054cb2d8ad52422071c577835b0fd2155c5248a4d0b7205fc2fe8611161a289441983e7147228ec48b9389246e1aa44e4895f094a129c25c86950d2649340a7922d0f4a047caa8434195de06942dc81530e1e2d7c5128a3b1392596c56a924d0f4248f4185c1a1052e49ea178c1c101c6071c0e28a4f09990a160e280ed0382038c2e481c7156e2c2c8dc811d12460d02076c1c501d906a63f98b6281db01440e081c714962c240768ab714aa2bbc17883432b061f3c09e8b0d06420acc44340ed838e2c2407685b11496293c0718051038206a45758a2b1a2e31c458541a986162c22076c5b100a2038c35c81c10b92054c0e387f3177a209c5b18b0d0f422c2c1d793650509038e0e389cb038a0fbc07680e300a20de40e081530bfa071c5278aeb15de29ec1e1937516361fa42e28b0d1616068c468813f22da0f2c38892ad0f4249749a185a722f2146439c81a887df07140e383ef0382293c57d43ef81da038c02881c5078716e40bf81c715d617fc55b83ab124e536c68b8129016a2bfc58592810c1e1c3c2a281a881db038c02880ed038a0bc60e38aeb16122bbc9ba906d161903b60e281c70c3a070407682f100a20de45848a710fe617142ad81530c3a2eac93c8215026a04ec35d84010da22d9c69342f181c601441788a2b038a071c45e8aeb161217fc55b8d1702522c2c97891cf15fd0bc60e281c7117a038c02881c102a62bac5848ab71a2e1fcc58588d5175649e497a86ba81c7071c4e581c101c6171409e82c792860702071c05101c60f0c16381c5034a071c2ff8ab715fe0fbc21482f111a21e8421f8c6b2c2643621f7c1c70bfe2adc57f8c7516150b1e1e180e3038e22f416394cb038a17f40e385ff161a2bbc57f852f2cd90b1e0e281c1038e01441e18a4501c622f40d2817f02a617fc55b8b0d15fe0bc42ab88330f421e9c97e83fd23662c2c58082c7247211721e1c0e3038a07040a981c7161217fc55b8aff2b1a31b21a1ca4f13f62c22071c1a500a2038c1a183c316be07141a0c1c1038e0d021e1c051262a071c1a185fd117a06a431089cf16c207145124343838229145718051148a07040b8815307fa28dc31891b30bae0b1c01e80430bde1c0427941a9ab1234aa071c0510382054c0718a5f291a27ea071c0e314be29140e0815318da04e42e592d32cb2071c45e805106f218742fe821507ae0f2411f81a10102177c2f786bb14161f943f893bf03524d4c28c9389282d06a648d946f063d038e07181c081db51e454440e382a629141fe94a1078618c2069c1a3171d014e1bc81c7079e06a43ff8ce50fba236c87a4051838e1b740e2834301c60fbc06985fd0b72071c0e087ff00a618844e880ed15be471c4e78b6114962894585860d00a24772069c3ef01a60d0c211c265038a071c575890715dd0fbe07181c1267617f41a185b9038e07043ff80e308460994029862113a627244e88adf01da471c1f781c5149e292c63743ef8382071c0e28ad51616487ca8e40ed838e034c0e28aea80a7150402983ef251604d40764423838a038c06983430382071c5758129236e4cec56a440b879e238400b40e381a60d0c2dc87ff06f207042fe81c72b0a18844e980e314ce1a5c21182650b8a1d9465c840b0c1a204c0e28a7a88170de41e781a911c2102c8428017262251fcaf38c4f214d1d960e0842304ca054c8dd4423868617f42dc81c72b0a18844e886a901a64854af340e3a636038a205c379079e06a447090ea8673239c8d240d3838e1b740e0840b02a6596c0e08423026604e41a187ff081616e42fe81c7038a03b40698621103a1d92069c1c1084604cc09c811d06861ffc069912904ca102c0d285b90bfa071c5278a4b15aa1a64076862113a227543548a07269a29a43d088df13c62f22076ca4b0a52014c19c8b0101da451a211c1c102a646bc20543398a321504294805308462c0401280e7228d034e20581c102a6596c1a181c1038e0ce408e813d01a6099219cc40b068616e42fe81c7101629bc13283ef00a618844e989c913ca55ac19c49e586f2071c64889e50c52321a029c54100a529be0e081c70ac607141a0cb0b15de0ebc1a0480b83825a44205c1c70dba0d0c0e0840b027a099408e81a5038e56142fe85b90c422744354934d0f42202c53392f113aa281c34b80e3106e071c0e28a6f15fd299e0e38a849017102c08e8343038204f413281c701a746e4069440b838e1b741a18a8d0816)) (q (ReplayFast.packedGroup 6 0x33d2597d0a1100a4392596caab056a2ab252aca551fb63f841728fdc96572b5c0288aa484e724341394a45845a5032372c6e50c910d1e0b083468e73291439c4b29948a585a142ca4505092c9e52293a8964b2914a5342f1948a0bc2163ca45058d1fd652287f4899b2914266423f948a08fa3d1ca450f45085652282148e4329143904b21948a33da289ca450a252046522881095f7291457d42c5948a0b1258fca451aed227e522889e91a729144694b1d948a4d2a51bca45146d1ace52286b2963729146b948c3948a230a0b4ca4502d106265228188963329146fe4b15948a3672588ca451791189e52286268c5b2914316413f948a04fa587ca451af91b8e52286e296132914a874afd948a44ba57cca4523992bd65228eae95e72914a3144ff948a13fa577ca4527ad1cf6522873c95db2914a974349948a0d22575ca4526050886522822082c329140b046e1948a1b82572ca4525b92b8e52292b695c329148c04add948a4e620aeca4502b92b6e52292ce95b3291491f47cd948a1f3256aca4522f12b465228cf0959b29148ad49f9948a27e2564ca4522b91c165228704958f29148994649948a1922012ca45004905ae0b590a09587396c1138e5c8a8f29142a34aa782a246f20a0c141028a0134aae4a9d869a0d8c685425b84b624da547c2dd0b7e0bac08a8a8f02812a5654a8b6d200d2a5617982f720392a4e62b81c717352a3e0a9942c911f47a40e3888e951b117c3624a89aaca34bc69e85251a91263ea4f898e950f19a4ad24a6994d23882542ca8517620d345eb4a8586be0d2c5d6474183761d0253dd1410fde2382538ca6f1baa386c1778dfe94df29bc6df8dda94df0b8417d8e0a94d738846ef82e11c1d29a66ef82fb1cb1299e0ab81b294bf172c4134a5d94ba3ce41778f2494bb0b8417d8f2894b7111cadd814494ab295482982e12099295617d82ef2095293e69781c71815293613c918a8da34e041c5927e8bfb1b44526822d0bf9293676182292009292e7f5901d05ca3fea388c711126d28be51789db8e16276c524c05114c5276e51789db0e150ab62fd85b905591e2e1ee878a945f1c2c0e388bc9457348c49b4a258f060a1a3c5c8b3074a3b3a171c78b05c5282e80d901d10ce407a504cd11126d27ee2ee938693ef29140ee933693db4714268879d10fd279600a90d093c7339c0e38bce86334f2c18c49cb8b6e4eaa4dec7c91a21105e20b8014850f0a1c49b49b18b7252124d6c7e723691ae62d885f70d7124de90289369327235438790c092e71e844299284928717eca6b493795c231045e049258fd23b8247ec47b091616b2479c22f1325239e6738363191519d662f81b11a9110ee30687d1166a10ec33a48db8c1a540245ec1cf1485207654381c714d5202e1fe942c8fef339c1d58d1a8fcb47043fe864102ae44a410e834523660fc4268418380a2060a3e1c1a3198d1e965098c728a6716ec9e944698a6611a458893b716391e3eae08ea505a91e2e7ce89bd05ea0b7c7c747659d560b9c74347398bd2178c9a7923e8e6f2acc0288b14835317140d447019556014457a4583957a014458f45339abe2d946b185331ae1107620e85830c511b4681a8e9f04663f6235dd031216a08c475c46b98de224dc9d646af85d632e42df46a78d5e567234ace571c8a15946e6431781020c5a349c325022a0c7a310c53d27a917f61138e908baf26e4b3a4577874626b20d4c1a9145d151e42191810739151663c88a2897716f491b44b9918e27da253c6a71cf5117600a90ea887342241bf905c88570054842442590a23baa211d25f2d9d108600a818288230edc0c143ef8a52150455a43cb8c0a215a1e1c7c329350d0e3d092a48683006c57242f1ab762f8443c42c7ab76208c99a8d9c850b183caab41e1827205c40e0c041007e0c920d4d673115a05c20a7d375158d047e34c835b217d03b618988f281c701dc91540d580ee48ba069d379023d014e24a85a724e901460e28051038244c438f4051838e272c0e280e300a20de40698a092422038c028837901a628240298c9701a9034e0298051114a0704894917701a5038e0e0805300a2038c452837901da053c50487110352071420841a98c1a054c6d187c727be21dc21085f11ae606820a7c8a5225245dc1b740ed80a207142154053838a01441bc8053141222940e080ed029e56fc0d481c716122adc5758a5d15dd06a62e587372445053e028841100a2038c1bc8053141203b438888a502fe17f430881c7029e1ae40d48ab7161a2bac5778557106622348a9872712da355c3c589bf15fe151c2518b00829f0144071837900a628240768711114a05fc0e085fd0c22071c45e8ab7161a2bac2ff855710660eac094814f15de454c4b5896d12c224944df922d268e065c250842715fe02d46c0414f8b964ac45d5897324f103b602880d500a203b40298379252a2822076c42b00a1038e1bc83cb2c260052029c1c500a2014c07180ed24221ffc20840ed918e23f2071c0530ffe0144069c1c503c1014e0e28051034a0054b098053038e034cadc8b0881a707040e3842b20ea2c22029c3af038e2c2a028c1c71396071430e81c100a2038c07687ff00a6034c08f85c906f217f40e38a4f15d62bfc0a78aef14f62c6c3f49375056a2c2c586860d034604fc46884390796) (q (ReplayFast.packedGroup 6 0x27d601d95308d67077435949e783be1e6432448d38c8e234a461c61916391e8e0ab87a28b47168c4614811906e2042477c1c711dd0db6a838aaa86ab539c916424984922d5c1b68354921f08ac74c436d86da2e1a208c2dd082122460368024884b224448784251de1243e42788531dd90dae0e3836a91ff28a455742d191d21abc16882ea91ef046416c48f38e3613d2317c05117610af68cb894f05760af4005862f04b121360e3834b17c51b968d6942c8dbb337c6a046b38cfa1b92336c6b317c9175e3f98a5e8a070d841a884b59a1201445eb40c5960a014455740c38a0612d2040cd4b00a22ffa014d67d005209f452e4029810259f413f8fef180e29540628fed00523fc43a98acf2cfa09fc7f787531fe6026c32a85d714961e246f9884d018644ea2ebc09b0caa1314b0080c3971227ba014c0811fe603147f688052cfa09fc6038a551fde195401487510ef637cc42680c3227500a60408ff3018a3fb4402967d04fe3fbc32a80290bae0a6c7b240c393e6279c47980c28baf4ff4061c2951f9900a604080c51fda301c52a809b2cfa09fc7f78761149600a425b84c926e23fa47b29421128e23fc2aa845f090e3a1411c95bc805359f4040827f180e29540628fed1fde1d84525802901361b4c7f986550dba030a014cfef005200d47428fe9052a121c7e68553045e19e428482071ec9030e04d80c2818b59f413f8c0714aa02047f78ff305da29bc59580c50ea219b42eb8ff1121e27d22ebc75101361b4c32a875516f63fd44a3894d11ca464447a86fb11ee212c7f496930cca121440f8ed91f9a2914742824b2786175a4fac09b13ea3fa401a80c381860a6c07b8f6493eb19942428a0d0496154c742850900523d9407a80c28cdb03143a880812cfa09fc7f78b2b180e295404d80b505da292c082890f018600a401a8e851fd2092c332866c921f0204b3e827f1fde2cac6038a5501361b4c7f986550dbb2414487919711ea583460486fa818b0204b3e827f1fde3fcc32a8c0714aa1b4c59586f713ea466c04d8bf116f63fc43bb8a91018a1b743bb8bfc818b2a440e381cf01892cae17684b709922caa5f8cff30caa0bb44a3894d232223d437b88f717e1301e136967c97e312dc595c4c51fd2334c5254081acfa0bec1708bf1010209b4826408194ba59f413f909305c20bec1768a2f181e3ac46118c07007e50b4918898f02da06840c2802500be020481682271655308e17082fb180e03dc7b84c0785c20bec60381fe981f09fc849823303fd30261bc884b079d301e113829320592fc613e967c97a32f4417d82e11c192f466ee82e51ba5297652e8bd085df38741778dd697db2fb413f82ea97db41cc7f282eb04fa09b47928a5500661314863809b13ea466c5f3c10501852b6e56d840497c34c9c98b4bdd8fde1b8cad146d18da24f925ecc15f0965024622f809097a33c341728f10976b073c5da41478036003c2b987dd0b96051a5e4c1a3072114c62988d2e97831a94538472d8f36134230fc61f1522232c39645058c3214125dec27312550bf65de8f95203a0bf47fd4bbd977a3efc17d8fa6977b0be418290b8976f43f480982ef210d2c1e5838b050a722a42583c5370a6a2c1a5d9cad52b452a4e02881b115252eb6a13945296032c0469e852d16092c062a0852916012e7e54481c7173d2e4e39f88dc968344c44c74b0f8f365a2a51ac8a5146a20dc5a04a35914a28d43954a018ff60fd43718a0094f704d401249e395b6489239fca7b26110d3e0d289e3069e06640d881a52c090fb639f8b0e869f0d3c02881a51552069402881cf17990d3e0d28c47069e2e4a1dfc8ab07da25a21ddc3bf038e0eea5d4cd1b038e2faa5d3cc0111822ff21d7c3af185a2fec1d48bea875f071c68d83af1a991e7e3cf839d07e64f925cfcb9f183614946054b9f8a7614a46034b9b985e1ca460d445b88b62e6a3fbc1c700a21fdc2104ae38c7e12b45714b9b962a27aa5ccc1c700a235325c8c0151c692e3e3f687f115b22b1c43f4b8d8b96297c50e92d096870ff46f046758cea2cf44decb4317f924de4de893691b7236c49b4b859b2224da5bfd369126d2ca6594893685e30bc449b47f58fea24da578caf1126d1aae35589368dbf1b7c49b4b7da54224da5bbd30d126d05a60b489368313062449b4b7399c624da5b8d149126d2db69be893696d730f449b485b90b624da5b4ce9b126d2d9eb3d893696cb587449b4b63ac4e24da5afd51f126d17962f28936877b0ef449b4b59a28a24da563cac7126d1c2638489368e0f1c1c49b427b84f624da0f8c1f1126d07de0fb893684ff09fc49b427784ee24da141c283126d0f1e1e3893684f309e449b427d84fa24da140c281126d0336066893684d709ac49b427184e224da137c26f126d097e12f893684c7098c49b426d84da24da12ec25d126d032e065893683df07bc49b47038e0624da157c2af126d0aae15589368e271c4c49b47198e3224da38bc717126d07ce0f9893683f307e449b42a9855224da130c261126d2d2e67d89368e371c6c49b4b49802a429a5a0c3ff233118065a08b430c0231a25a1c05115212d065fe8b3d838e2cf455d408582a602140ba831702660f2459fd64300492cf60e381cf18512ce658a8826966b09946118c250d2e3022599cbeb056a2f7a598cbd100a2) (ReplayFast.packedGroup 6 0x2a62029c05b004900e60dd81c7012a263c386803915560f84a368a41130a014cb1188b280a7014c8558ab680a7071c555946d147e275c51c86a907c217ec0298abd06ae3e92029c09528e214642d88153038e290c2e58c6d2cb24b4c08e81390ad648b43d0842700a6068411f85ef2c3e03bc55893d91569014e28c81c714860254593805b156a0fbc9ec8acf0bfe16840294039838e290c4aa8aad07520f7405b9247156e46c401c40b7838e290c45982ad0073291c55e4031817602dc0288aaf016e02ec02882a7016e00e40288030807300e4557414f962a297a01cc0b7007206ec898870c8073059401c834f0746025444181b5029e1c044b483e714822614b1088fe836b059401c80b7069e0e8c04a818103622b9c555414f812a053c5514165816e264455640398e3e059405b8039284e1c340e380b7039a294454c418f87fa08520bbd4ad1155059605d80b700a20d3c062878b157902ee3868bad016f025444185771571025653781c711722ae201cc0c5155e00c60d8870c80570dc41dd40078056001c027855b25b219cc0ec85eb0ac2166c2c884fd149a00c41358275090e00e414a829328ce563ca1140398bd600e414d958f112100e62cd859d017500ae015884b000e156c96c86730abe166c2ce859109fa091c122849d0a9209dc0f787e123e62384395801704223952015c5610ab600ac0d28007009e052496c82830bce176413f809509e100ae00380310056001c243859f016e0c6c01c40b7800e15848de8007012b121c2cf80388063156c96c85e70b3617642c884fd006100ae01580b70bb2156c00392d90bce121c018c27909e100ae04a859d0b22209c05b85e90bb221fc2ad800725b2179c2cd802b093a00c45c296930e56005c6d38e511cae08e440282f7195a07bc67c40958ab6001c2cd859109fa025205bc59b0ab6164427e8006812b001c2908274807345444c740319c32386c2ad800725b2179c2ce85d90b2209d45c288271c2e459c4708e1e800f05940fc81ef00620c3c18d81a5100e117c0ec85eb0bd216742cf85d904f209ac13d8007073e21fc01c80b7068a02547168e191c1236e46f3837f065633f463e81fd045a12446d240b78d0605da04ac59d0b3e0d1404a8e251c2238146d98de30cae026c264832b1626071c68340958b3a167c1a28095016e214c0da82511b5e063c6d541b59c0e37940c7c37f0656340205bce4304a236ea04acdb104a2384a01cc16500620c6c2f485d9034a09ec43f85eb061e09ac1cf800704f207bc403845f016e025401c40b78b36164424d80310bd609ac13c804b03b2179c2b0805f057e009204ac59d0b22209c04a80b704a236ec6d78db11b6e0ddc1bf88051a5102de2ce859f068a16444138e431c26381c6f28e3d10a60cac4028d18812b16742c888271c4a38c47088e2b1b66378c2648805045e326a01cc165006238641878e091bce0cac2ce859f068a0c6c2cd85910936209c1b98e4f048a292c640403195ba50e458e845f02ca069404a867103de063c18894610bd217ac0d2824f073e0b7422f80311b5e36c46d48db506fe00e40c882bc806317ac0d285e9049e0e7c16e809b016e370c71f8e131c0e065401886d306fe09645f48baf128e0d9c0da40b78bd606942f4824f073e0b7401a8251016e371c70c8e0906fe0af65f48baf06ce0d4caf282bd1231094601a865709925ae41ae418f9b8238947168279276a195c6d980070992026c0c78b12812b09e404a40bb8d1e519a04acadd287205940d288070bd2156c2ec887f012a071c57180b704a2351469d85650bd217640d2887f038e02ec58542518ab60f7c42983e9182102de6dc8e2d032a371a04ac165100e06942f485d910fe117c2ad80951822309c5fc83df1b7238b471f8e53075200d432d842d131209ac55b9197000e02dc12843df86ee132472188531c490dde6d988531b7502560b2845f06ee2cac2b285e90bb205940d2887f100e0fa41bb845f1656214c60c81f903de01040ec85e70b3a16440fe84c9092209ac04a877d0f121ba444d851306de1a5204ace3d18022ee40d285eb0bd2157c2b0859d0b3e164461987530d32390461a829918f228741ce809507be38da595c1a507d2390c6dd803506ba195c26496b9163b09ac00345659b5215946da4b0581660092571cdc91b76065471843f38bd617a42af8561073a0e7c1f982d682cb156c2b0955f02ca2b762ec85eb0bd2179c2cf94bf03665ac414b81a082cb17ac2cf8041048a52f4a7a8164900f179c2ec880704f613ca403c1d90ac22ca4b0f898e900714d42a08ab2900320044019029100e4082401c8051006408a554cfe51ba600a229ec01521e914be2978c050a7a2aca297c5370a5e2ac2237c46f169929be062942c94ab0b7417591d70b7d0fbe52a83ef0a5a306a52ecf330ea63cda077c45901de144252ac3ef1571292e70c822f1bcd2916850822f207522462cf859b0ac22242514c8b3179926b645989ac9363014467349adabce2f324d2c51d24d9250e9a389a5099d23a64678af09167071c55481cf179d0b4634982d08c7318e457148b1945e2ce235cc8c10d7122be45889b08633230418c48ab916626b2426c8ab12851abe16e88e88a4b0b7435740d58a7e0352071c52501c51bf645786fc8e2b0d84426443b8e2a10ea506ca2f15b9)))) (q (q (ReplayFast.packedGroup 6 0x28bc0948bf517f6231c5fe942d018a2f2429b82d505fa18ec322879b091e1cf42a64129869e1eb413f8141054e0b3441b88770bea0f1c4258dad02523e64172868717510b9613f834f0f5a04a47e386591f560d8c6e58aa10b6a0e8c0bf8927291e24d447a82e50ea2231c5c1817104962482172c6250dea20d41aa42cd854e05041a78dad1ab20dbc5be82cd1a3a0dbc4a082cd1ab20d3c17682b3034a0abc4c7942d0af6020402886dd11ce0c1a153c27f02820d3c0d28663054e0b9443a8b6505de1e64ae087df2382263a177c141069e0a9c06b879085cb07ec6fc42a78cc605041a781a5054e0f1c0fd82e50f210a9e0a081a5069e0a9cae0879105ca219449d82ab0cc61b0c89a824b285a262c4c742e58cc605040d2930f268256ac39542a7828206945e4942c84eb453c0b886c709a107d614181c7054d05665d48c2f1856302c41984ba828309d40a0879903e905060ac954104ea05040d2815906ce0f1c65c82d50966190431791af131d0506430815906ce0b9413b827507c211e417781412cb6263a23cc15906ce11e4320862f8f0a1b0223cc3e104ea0694268933d131d0f86438827502b209dc1f08115131e11e41a0817088f309dc13a815910e20f8408a898f022e46ba1f0c1a505b2190436382ef0282263c0ba914f007e57ccb4b42ef8b92263a172d2e10f0a483c46f42d382264eca13ac98f02b21e1416983c7069e09dc43582ed05de0d9ca1681530552069436186c904ea196a169c1592a8109d62e485c1028905663c281588283045c0d2859d0966055c0a041598552207c40d8277069e069413a83cf10e2233c31784790b4a04440ac895d02ae168416983e107c60b9401482e1202d11e6a168277103609d4347862f06ce207c40c83cf034a187423c865b25521b12347c34f034a2f0232dc34f034a19049a784d114e111e60a08145002615849ef847916b518be452836704ee206c40f881904ea0f3c4678acf069e06941d182ed0d4a1674317861d03064d3c3628cd1091e0fbc17e462f84ee206c13a859d18da06ca2cec34f05da06942ce45a182a655620acc15902a6257213ac275078e237213ac8192b46225c13a459f8e1a509c537459d89662f6453345778e2a2ffc1a88bd689ef00d432b84c9233d0bbe5e882ee897f071c37c44a19af63092234c8df24d22382177c2ef1c010f8620283e31ff10d9e1f08663131e19941b3954110e25a54333863b08d204741e3942d114a0d3c25084f7097d11a61a781a505da0f1c16a43e1931e0d9c0d2878520f6237a1b3c577131e1e1433286630cce18ec0d286b50b3a0f3c467836702ae0f845814367879e09f4452834f034a0e8c16a8b6b2d9a11a45db836707c516763c28577078e237439f8275853609d22bbc80b0b421e1433286630cc2199c31d8637114a06941a783a30b3e37a431783cf04fa09b4438942d0aee1adc35a88cf0446060ca1b958b150a0a5cb6684690b3915de3c2840311bd13de2bb85650f5a13da317c3f7285916864c787850cca198c2e2955d11ba0fe41e7459f869e069480782d505d90c2602b83088b3b0cec82890311ff63dd44e290b68b370fbc0e38b0085cb0bec1728aa88aef3b9461040af804a02bc8b2456b95f248c22b2cc2b039e160a27bc4f717be146e0e7870089ef0d3c9858cd91432255c5d444bf869e2f5c0408bfb19b22fe2250c34f038e0994040890709690bc64638a96849b13dc17888b5049a300a1d8c93f1226507a178cbfb049b0ec43a893170a3609343e4943308260bc413f886316ee1fda19fc5cb0d4d0bc64c783b10a3650cc209870b148e50cc1d884130a36071c3a89317049a1f246a782f10fee20f45bb42f18296054c0e387c919ce1f1c6a081290c06155c3dc87a10c2a1d441e38d1b05aa05fc4199153056a22344b5896d0e4e1d643aa872912c226fc8478e091a7a15b4250827d102e33442138b6b097d09361d8870b038e353ca1984130ea24c5c28d88a50aca09346d0856b0296339c1788879078e346c44687270e5234f419f84bf81e25342178c70b04fe0bc21aac557099212fc1aa424d838e0ec41268b828acb15943a89317038e0ec46a794330826146c2bb8b83037a03122bbc8a516e220e42f681c716ce346c13f834f034a1c2c2e58da102a6052c16a888d056a1d643aa908f0e7209f43328bee876350cc0e38051076115ae0d282f08acb1d4498b88a50e3621e22afcb6d0e36153a267c4cf12fa22da28dc7511ab1144e28d8755252113f65de9446868b44fc4f642e3868a0b8a1f9cb9d0a5a2e8a1f4c5b52ad500e60e7803887c3134463643df82ca0c744d643ad8f2e28343f287de86ef0fcc352437390ba21221b8c73515490d9e0c18bd48617054c1854185830a03940d0426783ba099c5d9423184623f2a06ec0dd0fb90d761ae902b04523a9a1aec23704563a4a1a2c345208208a476a4345846e243a171c2e320290c3e146828685c73f4c1188e8a80732afc01c8ac0857f060ca1642bd863e26b2156c2ad06be0d841a58c80855b2a74647835118fd0a9e0188b0c850700c45604275a70a50b2134c031164508461088ad68473073405b4211842208be0e38bb4842309a40fec62f191506d611782391d0105961718f9c81df2ab41d48aae81770eb41db8be8816f2a6405b8a9b03622a7a05bca9f00a2) (ReplayFast.packedGroup 6 0x46341c58dbd24f650b2029c03d0146014a0b7c16f128a00a41a781a507c229ac3c8942d03fe19bca37857508f6263c089864f0f2a1f7a0ffc98f226225141a7802907c21e444c78113007e069451783a3079e07fc4258323146e15da191c27f04da00a48619055064642ca1f0d42d02de0694247816f071e18c20b7c27f128a00a41a781a502de0f1c1f08dad1be650b43188cb882df2514014834f1b5a37cc4c7816f145e50b41e7838b0429072e0d283a30336072ca1644d185460a840d344bb855a2ffa061c4d7018512e6089898e867714fc03b833a817702ec4fe8c008967190431d8ad91695102687f840921c5128635389dc893f1dc457b438d8c7619043624113a85a0e3408981a514a2123eae08a770da111e678981011d21110e8e9844282270aac2e58635071a0aa4014834f034a22b423c8865285a044c3c888990499044e1c687c7034a00fc0a48113061511e697c83ce88d312b4023424d849a2b3a1f3c3e707c50fae6018bd707d62e5a1f3cbd5038e014425a8d4f07ce2ea21f0c5df2cc50e3601485cb05523684add88230fda48a40d2912312160d3c6f99223049a0e1e1558ace86df2e9c46288cd18650d963df87d10c910d2e30c8506866f277c2618df7216100a6014942c8647026c36984f6836b3a3c11a81b4860b3d8c07a8f0684cb23ec1a741cb82a6452c0c1414191263b8a014c029079e0fdc15596a7172500a60a0834f034a0e8c452886b078e50b4191802904ca2354467818318062b3c5fd8be90396175c25a8bd512d21fac57382b5147617444af8337018a16142a0938883970e8c0d2818317f609d40e580c484cb263c191942d010200a41e38141069e06941d188a5069612d4182818300a2241c4688ba91522099415a8cb9055207f434c9070860b0aa4a168323069612d41a783c717d20ad40408029033209dc4358141034a2ec41aa88d10c021a647fe90bd20e20c1465c8fa886970d2c1aac2ab11bd0d2e468846880530c8ca16834f00520204281836506c609d40fe82af24d2237a014c323285a09dc1e3886b02820d3c0d283a3114a233c0c18be9131e18742eb8b8d096a0ad40144323a85a21ac0a0834f131e0d541a5836f119e175c28d832286df0d3c1aa8361038e0d9e2b2942c86ab263c0e3942d078e21ac1a781a506aa233c4688b3d05524a242cd8367175208441b78c2108d20994b2a8a7302950dbe154836704220d544688b3d038e233c615869910d605041a787ad21790d9e1aa88d1131e50b420188cf02a621841a782bf2aa6069a1aac98f03ea073c191c1c7078e21ac0a0834f074622945d48c2f07ba0c8c61585d702960d2c92089688647071c6178ba90f160d3a132c86b0af60d3c1328bf918420afc3a0430980a22fe2183c5350a610bf6a169201131d0bbe0e78be885cb0e944bc42bf8e2a071c0cc860111be073c2c18aab0fd20afc17285ff1dc212e450b85d10b9e127c4b38aad165a0e941c342e5914a066430088e111be073c0e38aab057e160c2dc81530b920b9424f91af155a04741d28cd9156e55743d0935c85cb16e438a81c702a62aac15f849f235e2ab408e83a519b22adc218841918721cda15fc3d9093e1c7a153c2a903f909d659d8051170507fe0e3818300a202049618ba90296140c1914129854e07fc1e3812904fe05041a781a51be629a465c81150e5a134431d86410f3a21dc30681450292055c01f8274854f0afc4d781ff078e0afc09481a5054e050406b884b069e071ca13861f174a2f245988cb90aee2fb43c3906e857f09fc0a082a703fe069406b81a310ee17d495683c7025204741a783a30d2250b45e48503057e071c17288cb0f5a16d45998958857f0d3c0d28bc90a06068c25a87e914fa0d3c1568cd704c90ab65fe88c717f50a9e0ff88650282035c49d82a90556025a13ac6a5255209d415786c083ff04a40a0834f034a0f3c153836f055a37cc08a82bf1d2e052401f804d04fe05041a78df3071a0e2c1bc81a5074650b40c19385052617f41778577064e07fc7f182fb20d107fe0ff8e91204e0c247ec41ff85f6447c0ff8f6085df431480290551e76530c32e869e857f0f3c0a082a706de0d3c1568df307160e341bc812904fe06941d18563057e448c320942d03064e142bb90052186415413e82931e76583c4a381ff232208942fe842f2be642ca15fc92f079d0ab6153836f079e04a40d28663041a14043ee8a33268207ec3ed8573057e0bbc15642cd827629ea156c141069e29ac2b182ad055e1b1a156c12902820d3c0d2845f0d7a0ab4b0482cd0bfa1204327898e857f0504153836f034a198c0fd81290fba158c9a08a33041a0f3c988809708be0894166834f034a0e8c15f82ef936a50b215fc2bf0aed0b36802920d21650a9e1e7812902820694517834f03460a9c166872b1be6198c57942cd879e050499542a7834a04541c594a5113904a60a0834f054e36b4094872b059a4cac1e74129859a05041a782a71b5a0bb413f81a5145e20dc1e3893b241204a40e394270c3e0bbc5d28c2b182e2f2416a863b0c8a1e6c39e8e7d183e1dd428e82fc85df187ca1381c7028206944658ba117920b543cd87771cf90b960e384a111963082094c2a704fe050416692ad1f7226bc15383c70d1e167413f8141059a20dc904893b0c360d3c6d682ed034a)) (q (ReplayFast.packedGroup 6 0x56203dd42d00f348c414b938080ab4a5c0a140098cf24614472820f25050006014800121da002413e8029081a4282004c00914dd00ee0199282801300a4004803b1ef90026014800901ee3d0a01dc001053643b2004c029001240ec00090ed00aa3b2c03c90dd01fe00ea03cc02904f2402c00090ed051e416414d8f7d00f201ecb03926721ae2de458b407b8052124424390e51c76435a03cc02920160894b3291fd214224ac81282f903d23edc86b848728dd0156014800121da03ec01dc29b1ef900de22f8552801300a4000829521d9000601480371d960aa40148001001209e47a1810106e100de0008009048a00b66538bb1045e2a92000c029005a3df4004826b20b247644a5919b04f23d0c04c80f7006e000402c80bf2076071c14880c501b2433201bc029005a3df400482791e8603dc135905923b2252c48980992866037a016c029005a3b2c149827e805b002413c829300523d0c004802d044a09ac82c809b21ba010402d808f16f6252c8cd8a4521ca123486b803509862f9a016c29300520024112805b0082023c2488282801300a4805803b005a015401b8ecb00b60c3c014822500122eec8724037805208a401b40558052402c03c8ecb005a00ec149828d20760a1ca068939125a015203cc0290076016c016807921ca092c004830e80f300a480586530076428404981e7125600a4149828d207609cc82c402d805200ec80590a1005a089c01bc293207500b6014803b005a3b2c850809300b6402c03d8fb7006e01e403f80a72bfa07ac877865f21ae12349ee8043257e15bc4fb80e182a205d2053c02900760a7481d900b12562434070407f805201e4805807b1f6e00dc01d802d1d964284049805b21ba1c9c872912b0ca619dcafd89ad126224d4192891f138e1a8c22f846321ae010c3378445257e27dc2b18163021604b203cc029201601ec7db8037005a3b2c053892b00f101ee014803b005a3b2c02d900b007e01fc872816b1256092c047848d00f505ae014803b2142402c48680a7053a40ec070c3d3053e4332053c029232e243401d9059052657dc81d407f805200ec0168ecb2142024c86e900b0d22194c33b875b014e24d44e386a10d462cbc03f90ee814f00a40f3900a812700a402d900b22b20be45178fb7007e04544fb8053050d01fe014845f08c651bc86b40798052428480581e92506079486b90e5204a0be424682fa805b00a486e803b051a00a4805803b052640ec114802d20b205aca06893f12021b5402b807f00f2149c29f80a680ab00a45c581e921ca1cec86b403b805201547be900b01263b2c01e826f20b247644a3918511ca0af486e80e120760744a6a90e5090e428432990d7046a00ec89040e18052038215ec2ab0052024c765805504de41647be91d9129a25ec98c90e50496251c4729185007a402c7168e2f159e1d7487882bd0d065104a6a926302ae124c24689b921ae025c81289f4857b00a47be903b01c32de4a094093805201547be900b005209bc82c809d23b2251c4a5918512262e2c872809303d2435c39d90dd09f20382049c02905dd01560148f7d20163d0c14382bd01263b2c014805501ea02641458289219a0bb481d409380520d3c3c3828720161244125828901260d049b0838d2076058c3ff80590cf6096c145876f219a0b6c83f8335042624f44b290a122b2089c1ba434f8052402c8728bbb00520a1c1448029201643947a180332076504c49c892d25050c8e22f946e85f751bc7db42bd80523df47a190dd01f2026414482bd20750056014801485df08cc85042bd96f20af2176c2290762503215ec0592da10a0e52290e484ff228481d427d8532433213bc66313cd09b60e38674824b0c4c54340bb8f02049405d4265849a28bc452883725c61ee43e28c78836306c41b78051038e317c46088be846f2f8439541a5a7020b6a094c6e5131d044e01482eb0579041e20b802984ee00a206bc5c5272a2bd2018c743096100a615580d7006200a41a781a5049a041c176898f285a044c5e4872b078e100c9cf41078062093406b827f046e04a439583c7146a041c132942c846f00a40d287ef14b506d60da823684cb00a40d28bc900620d3c30f84b501020d44156805104ca542c54840d784da035c4c784b9005206942cb85c50fba056c896426d81ae263c517942d04d3100c10a40d78972035c01842379d1e08dc5368e86846f08dc7e741f59d7a3adc2648e5e839714e43154107805206949cf8b0f05a9028e97b92d5139500c6014834f0746028c018827f131e07d4a168a6f02260f3c38f85832c5a071c3808ab907b216e49ae87a10f5a4ab455b4031814600c40d283a304d20a0c0c184a8814709dc051827d005211e4136827f131e50b40e583cf1096041c07b810502022b147548eed1cee026c36982ef232627ba177c0a304fe00a4776865904da3aa436990c70dea12dc471875126e215542428eef0ea63ba2083c15304fe028c014847904da39a47918f5f01f6041c36986591e063d541779447126a23d486386f5096e1d448a7855485df39a411482931e3507fe5d4899105dd072ea16898f022609f4014834f039625542bb8f3b014600a40808ec283eb00a40fa92bb0b3d05be97c898e814709f44a2816f00523cec1a781a51e260bec17c82e11ec23c2c7958115071e) (q (ReplayFast.packedGroup 6 0x30bc087814b029a0f4409c821116a231b46058c2b02d32664974414d98a228a2087c10f131d01fe0be8bfb020e01fc0a5810f85261e8a03fcbfb07ba20cc441837916a628e48d582e5116654e409c821116a231b41a9807e817b054c5fd8beb07ba20cc4418a91021e05341fe814b0ece2d4c1d783a5147622cc4e49129017a30841f48c2a829b069c14d80f117364402087ca911066220c5fd870b11be23742e580bd14520e943b3818f029502f62e58153030a2fec38587c92cb244f410a81e107fa00941e4814b010646b45a98c0b0b3e28f429f869b0dd6524a00ac2650e56356445285bf002902e60ec81dd00a500560838015135e09340d88a2f0172171c4f14015855a0054463826c802b0ab454080bd0362093400a88a5285a4aec5d483ab19ce1f4c44f40bda85a06c41268837114a31ec1d840b9820e099405c84bb00a20bc41328107135d02e608381b1049a2294540814d0172153430686af02d21d1c56340b99522041c1328d4b1a5e1a5c69b83070362093441b88a5087e4e4c05c86eb073a1554aad91028173064c08393931a8222940d8843f029a34dc13284bb0c0e2a446a58d2f0d2e0c1c540824d002a0f342c58589089e11340c88195031a02f405c84cb094a043c0b4910c821f352c69785bd245a26ec5488697150629fc5408015114a1d0c3a3810f0f4244d4584924f220e339c16f871713ce422a087c39d2a0a2b1c884878d19d61eac8d482b3021d06466978d370322250a0c9c1071a8222940d8814d152234dc1838d2f049a20dc39387551136169c0c993130f42173c9f04193820e099425d819300290f364ca8195099d05360838d3704ca12ec3038a911a9634bc34b85bd060e34f4251844b029a35049c98512829b041c6978d3d0896184c2a5826509762a446a586970b7a34dc1838a810362093441b8015114a156c4ad860d19ce1abc9a483ab1c8e2ea40b483cd09ae1c9c6848c5d25ee1fa40a6858e84cb22940d8824d08d609941ce8717145e227c0d9446b836209343f788a504ca56ea1b7ca9317e906c623581b0846f42b485b84c913bd06c611b8015075e06c41b74237914a08da1b7c36f17f512ce41188290fe21f320a7cae5029d00a601484b28b8700a42e1440980521022360c02914490dde01483768a7b00a429e46bd80522d2222ec02908b91ade0148992835f00a40d743df80520f7a1a2c0290689157e014855e8d5f00a4a6f46ab805223a2212c02908490b4601482d08d4f00a452a46a3805228aa350c02923ed1a760148b908d2b00a43fb468f80522e3a343c02916d119de0148b4a8ceb00a44f645478052151a32dc029151d10ae014842a8c6300a44f2462f80522a52315c02911b51896014878e8c3f00a43574525805214922fac029144517960148b7e850b00a414242c780520b1a210c0290841005e01480168b9f00a47c842438052090a2dfc02915e1167e014923c8b3b00a43554585805249f22b9c029233915360148dec8a8b00a458c453780522f4a298c02918910bae01482ea870b00a41c2451b80525b0209fc029027d141e01493c08a0700a4b3544f9805244aa26bc0290dcd130e01492c8897300a4abc44b1805255320b2c02902c910fe014843e895300a4a5a449180524002247c0290bc911e601493c688b700a49e2443b80524e6a20bc02926691056014841487ef00a47cb43e180522b221e9c0291c4d0f3e0148f40878f00a471543b1805221ea1d1c02921950e7e014887e873b00a443c4399805221f21c7c0291ef10a1e0148286871700a47014375805241f21b8c0291c510d3e01490c8868300a4835433580523ab218ec0291f650c3e0148e1085fb00a471142fb805238ca17cc02907390bbe01490da85db00a476442db805243a2165c029213d0af601490a4853f00a481b429d80523cfa141c029200d09fe0148ec684fb00a484e427380520e7a12bc029073108be0149056841f00a475941eb805242620f3c02921c5079601490ea83a300a4853416b80522b6438291f682b3020434b81439a5e01445f9412d838e014469e40d98052061c1fb839c80f731e406c4055805220dc5a587c10fa61fd42a24053805201ec02a871b050e263ca1681532702069c517805302e103fe01485be814f07fc38f407b805201ec5158297025101ee03d8055014e50b407f840100f2273207fd42d0556015446f8963131d029ea168029145e015438d8287019a032c57e80a718da263a053c2ab00f6015446f8029106e10040498b4b2b82059203dc2fd00521c6c5b3860f050e0154504807b28560b2c49b87d3063a28bc1648b29014e263a076c2570775029e1ca8a2f02aa52f40ba817101da2c7c02f82991be21e14b26407b80f62824053942c817f00a405f8ffb05ea401a05fc02905fe1cba053c029107a061c3cf405580521c6c143807b00aa02fc0148a2f165203340a487c7014e2d2a05fc2ab017d036656a8fc8817f00a402a8a2f0e360a1c066807b23aa50b401491dd0616237c3984055855600a4a16807b0e360a1c06680bf00aa03648ee40df80a228545fc40d98e16014445e8a6280ab00a43e488df145603341858054817f00a4a16807b0e360a1c0668b4b141248f441c8a2f16221732053c83b0bc605248ea85c50876055422d8ad8812728a445989b080ff08446158c0b0d3a) (ReplayFast.packedGroup 6 0x4fe09b80ef018a233c83a8239027d005606281c71556054c1bc898d002a2ae4083835703d622cc8d783a5165a0afc65c842a83d744a4b2d8ab7005a17dc6fa400780fe17240a98837038e0fbc4019577228e183c2688053000e2bbc8f14137a93e0312077c0c5293e01fc1bc813702a632dc1bc80c5038e2afc0778a4300fe00b42018201038e2aac1ec835303d508060a984cd0f8504fe03f85c70fde034c4c68015018a071c30d949f002e1a749908153010e110c66883ef03cd04de06281c7157e03bc0698a4300fe527c205808723b9034e06281c71572290c03f861b030e1c7c1318ab7027e19b455f81070402527c2dc80d3156604dc3bd830f2a2228b4b4182f0861f054c08380c5038e17042ad861b0f425a1c83b857d027a177c0b9927b112a23f209bc0c5038e290c336861b01a62acc083813f157e0c3c09b9686861f16e406281c72a2228b4b1682f193920db2131d211030e1c7c06281c7157201fc55f80ef293e20c406281c71486054c1f6810713e204745a891dc84c32c1c69b8aff0a8234e2110c26304c20882172d0b5044e410a11bc337046d0ab625c9118854f04d430582cd16524682136c5750fc109962e38b5483ff156c003891a83fb292438541d1980601446a741cd86de34da0dfc5b1252506c624c8066834b0da4a4f89a3005906362ed85ed073105664ee83b082830224033412d96a2019a083c4bf06ce2ffa040c4ab260e019a03fc2ab00fe07fc1bc8081020e0ea40df83ae820f01fc04081410ffe2384b16807f010205043ff824d11c2005413687ff038e127c22e824b0d91038eaa4873281030634096869100ce07fc03f8015137a4744083931b0102038c25a8379131e0564ae091f0831b26f4033812d0d2207fc00a807f23a2041c040931b01c612d420183790aa60ab40ac827d065a0a7c0d287ef107e1ef44518827054a425a0acd1d10aa609f48e8855303620ab2096c06703fe01fc00a89bd23a2041c98d808101c61fbc25a84030c360aa4016812d02b206341ac827505ca154c0d8c32906e90636165830f03a215cc40f960a825b07fc98d84b500ce01fc00a89bd23a2041c04080e3055204b401687bd071a0b2c8f8835904e905660ff837908060692096c02d06f2024c15a834d05960d041c682d481c706c41bc83af0b6e4f4c4e9923b054e474409680e30189020698d84b523a204b4083840300fe06c44de81ff06f2019c470808102b216f43f4818d075e02ec53085fb286a18b43d0863b03f217320c6c8e1002a093417d86310d7a01bc19792aa80ff0634467807f0102073425a80670b7a48444de8697002a4744096844b055200b49198a1f0d96084406241cd831a233c03f808100ce48444de801502be469439391d1020e0734a9681fc839b474409680c52a9e265c909407f80fe07340a0818d119e484400a806704ca14ecae3947113a627544e48a0706721a5c2de85af038e1bfa132d2110d1907360338141242200540ff82f1069601fc1b581cd07b20e420e6c067242200540a0826505e20d2c03f836b0a7618342ad818d119e20dc30d81cd074621643b687270dd64694451839f1306165c2d587d109aa53f416543a38a76281420688130b8a527a0e6c067242200540a0826505e20d2c03f836b031a233c1d186c90c1a477c0e6436b8c1a0f5c20083cd039b07341b5912909a9073629d81c7083207344c08b370b8a204a1e6c35722c224921c8c35703d501fe0e3807e869707fc1d288b3060f44a4a4f42f1a4222cf2132c1412422019c34b8b3c831b484400a883703fe0de40338391031a325c306895b060e024c3128265038e05041d2845d05e217d2132c015096a26f404082b50d2e42420c6c84b04ca20dc1c89211002a019c3ff818d038e0d2c34b849f166a0d5c1e6843f2a1a30521e6c81d106e116c44f434b838e1ffc18380670b7a00542df843f22162f6c2d78a2113ae0d2c0e18c152ba63b7a1a5c429139630820c6d2110ffe0c1c00a883700ce26f434b818d06131c6c350418d80ce10fc0c6910b272610a41844307906e105c91042fd90960996132929501010bc615a849e84db0d5c0e8413f945e04fa11cc3a5116507fe0c380a6825b04b45fb419980ee00b20c3c18707f649ec4c7414184da050452b949e8283527c132826d04720bc41d481ff02a6172c3f781990c36019c24b83fb2cf23eb49848601028214fc17e84072666385217ed3331c710bc60e383b314522dcc077423984da1fbc0e382f1155608e417e871e847309b40e38ab900ce290c11c83ed157614ec1ec82ac8473071c11c8ab885e309b43f782f105fb0fec2818fad05464c22178c26d038e073c5ef870b00ce2ea40e483d9168a0fb4548853f05590b960a985cb0fde0bf41a785530a0a0d2c67685f117010ab63f784032cbe154c1a7426d838e1592132c1c704ca30ac0e39295185909960e381cf0b064a5455f40678bfe019c0e78a4e82870ea40f34067949e050c033424d91c2005a108c69b0a7e11ca0d8cb99180106565fb852d17f9064e84882e91f8906460ab815105ad06365fa80510385043e1558014820f2a245cf81c7181a30742918a90817b0e941af81ea80ff0aa4108807f080630bc5fd81071682263c55c82ab017901fe4c7815316822fac5fd810715721c2c93d93811bc2069c078807f1836))))) (q (q (q (ReplayFast.packedGroup 6 0xa1a089c0bf1f4d008e12d8022803f263c00f91290c46167c185942c803f263c74e8a2f003e1c1c38b87110c4621bc2ad857b0b8a0224243816d005a08b4083810f0396044c40081a5a17608d48894113ad1a069446f401f931e167c00f936f050e0a2c1468b812859007e021801f047a05243068345022508f64c780070b3e03fc51488b3035a0c2c622423985ca4062116c7c71161084e42f812284171b0c6ad88de841346b413a420189be2efa0fbc1f71faa08b47fd41f7846608a481841eb8d3600b20e5c00704c2072c0e381c310062dd20f0c051285906764948b611116185c393858d0b0e06741da899c83af075c0e3823c83af1d3c61641d582a6596489e8c6d007e2c9a0e9c403250e140c151873e83770c541a341a595aa23f20c3c10f1b5903aea0580ea82ef1724033413f880633b209bcb95038e312a093c5b90b6a3082061d69f00cd02a605480c2821709fc085838e8243237400b410b81fa03d414e40ef8936019a073cd3d038e306a06dc275169d034e2a48066818b20dc1cf40bd99da237205bc59902c2582a02cc15300af48c459f404b97ee14a45fd402f8602074a006c26b04f23c8402b8eff013a09ec7ab80bd11f23d3c32b841b0da607541e78007027e3c6405b805913b2251c4729191018a399c077802f0026012c0068f0902420c0c174842d1eb63c9c03b93e5064e082a062c279027e3c6405b80bd079e22b4073405784f209ec7ab826b1e4204fc78c80db00ae399c06980c480af042c13c80bd11f20a6c7ac826b1e4209ec7ab86d3027e3c647a7841b0cae036c4a687b50f1a19ec4a388e5016e03bc02b801304260b6415b8f26821709e405e88f905363d641358f2104f63d5c369813f1e323d3c20d865701b625343da878d0cf623d44a388e5052e095c08586fb01a6399c07780570026084c19382d682170f3c4258853037502f613c80bd027e3c6205ec2dd016f09e408581f7026e399c1358f2103aa09ec7ab83cf01b6251c4a480b7017a034c4728a0f12ee0de41be837f1dfe3d2c793809d00b20a646778b5d1eb23c247ad8f330cf6504c429865504260d6c1a987b30f6e0f0431981272801042e13c827b1eae0f3c1358f2101b625240bb89770776214c0858f5a82ef09ac13c8f2104f63d5c06d894711ca0f3c1bc837d06fe3d2c79384a7064e0a5c14c8eff1eb2016433d8212821709e4456810b1ccd04fe13c83cf04d63c8413d8f5705223d2c1be8177129225dc0c38f27034a04fc1dd81f71096214c57481bb8a0e3d6a0d2c3cf034a039e0738f5a834b0f3cb398f0905ea3cca0c3cf571e420f3c7a5837d0566061c12b8ae905be3cca0c3c3cf06fe0b740bb89471292254c4bb83bb10a63d6c18d8f3303ae3c220bbc25323923d641528efe827f09e41e7826b1e4209ec7ab8b5d1eb6214c1488f4b06fa0eec4b8919704a60a547ac413784f2042e799822d005903be13c88f91e9e00bc20d82030c7609ac79081d504f63d5c36983cf01de0de41be837f1e963c9c14b829105b23bfc78c810b013a23c2077c3cf29ca3d6c4298f210e4a25244bb83bb01cf0bdc79940d3929225dc4a688f504f20f3c1358f2104f63d5c06980bd115a039c7ad86f107760a6c17b8a5c817b25244bb894712a60f3c16e83bb10a63d6c188831b1e4e3ccc784810d0179039e02083cf115a080c7ad864b10a644ea069c3cf06fa034a06dc6d3079e1c944ec837d1dfe034e14b8f4a818b1b4c1e78041129a23d405b88ad04063d6c325917c816f251c4a983cf05ba02dc4298f5b06220c6c7938f331e1204341bf80bd86560aea05bc2dd129225dc4a688f50da60f3c37d83bb0caa0dfc7ad83111e4d025613d84f480ff11440334039902254da00ad65b00cd001e0038a6f038e2ae401c816f000e29bc0e38ac115721c7c1ee807f156617e40dd870d002a041c457880301a614ba00ac71f002a0254155898c812b29bc45980bd016e071c55c81bb012a1c3203fca6f038e2ae403f81bb0e1901fe537871f002a01fc08382ab131a22cc05e8095016d02f653781c7289502560038a6f074a071c560883307ba025455c8153017a2aac3f5876715ce00b42e88cb7279a019a05ecbc307fa02f4016407f800e29bc00a88b3038e2b0438f883307ba025455c8a430b7205dca4e8361156e28ec4c7942d13924c943d08c3f197e019c37e898d0e1e167c58d91ac802b001c53781c715821c7c41983dd157250b400a8ab70bee01fc062806701b6041c3f388af279a148c4c693151569036e0628067000e29bc0e38ab9002a2adc2d885f7285a2b0441983dd012a290c3e486b7131a14ec76f93cd18ce273c2c48aab13522d84a4c815f25e619441fe9273236617c414240c594de036ca4f8015156e0314a1640db800e29bc0e38ab9002a2adc2d8942d1582025408387e7293a06944c78a3b139220343d0859d061501fe0038a6f038e2ae438f8015156e17dca168ac107ba2acc4c7807f018a041c457880301a714744c69143156903160038a6f038e2b0455c8a430f9213fcb2c81e12c3e263411f802501b6039c1048ab480ff001c53781c715662ae42d885f7158220cc1ee809500ce14bc97888af18ce04740838bab155500561838a6e800f50b400381870e3d001e077813724d204fc09b80ef01a6263406281c71572290c03f80070029) (ReplayFast.packedGroup 6 0x75c09995e7076e036c3d88a2f023a0c9c0878b410306029c65c91dd000e139c15a803f020104ce5e2817d02ee071c09c813308422b2c0fe83c925a6020c02c419782a6189a09bc1372bce04b40eb80db020e1e9c5e2817d02ee043c0e39433159607f40288b41010a029c01691b922d204745168923139254f40a5413781b6041c2da812d03ae043c0e38d172662269c48380a7286620b45a081372a6e31920bfc5610bce17ac12e802482fb001c0be80db0b6604b40eb8bc5021e071c0e281ad1502104c5a080f1014e0ebc69e8d171062149caf3817f020e1e9c10b8a27146228b45b0899b1392332401683d1058a353c1f3882482ff054c5088c6c82fb036c2d9812d03ae2f143018557034a043c0e3817f03c22a0453f818902a62d040d394a10412029c1d783d7080634240be8831046a353c30a888712d24a9c15c8a391476041c43691ab0d522b7c48b923b0b9631b41c4959922d2021408e800701421b5c32a802d245a065c20f821113c106260f0842882ff0784379812d03ae036c0878b41014e20c42b48386825b2f1406d81a5021e071c09681e11a9e062469b817f0842104c0a98b41014e06aca5082091a1225a451c86a9268e37bc08e87a118da16720d5c1e10842104c0bf81c7031234dc06d80f1000e0ac469e417f83c210a45e281c703c2062469b812d1a9e036c30185571682029c0bf883302a6043c155830b159e17bc27d8d3d01e201fc28b8299034d06260f08007035a104c5a080a7178a04b411a82ab06161c6c351859f0f92237a096c1e10356041ca1982ab159e2f1406d81c71502062420995e702a6100c8e88de1000e015469e81391a6e0ac409641ab978a4a5497292b9119e480cb128745145e2b6c13a4189978a036c0879215120e1eb4354814b143252aca8e802c82f7054c94c413b8bb617b41cf40db834a071c09d81ab01b504ee0e381e115023504155830d05f6339c0d1817b24d2325c3158d0902761efc63c818907f2099c2c24189820e0d4405382d507560ad41a0413b8c56183430d85c50ab615ec062839f2aba04ec060870701122b541a481890a490d260aa83dc82f70c3417d81a3038e339c54081d702f60d24509838b074e0f0c0e984288787071c67381a303ae284c1c58ccb150232e489b8ced080610a21d3cccb026a284c0ab94ab07fe28042eb8a750f490e2e30481c71502043c3d08bdd0f761b8c0538aed19da05fc4b78d0886930c3417d81c719ce075c1db810711c20e9c68483510d7905ee0e38ce703ae0edc447800102f6041c47093a10f5214f20bdc1c719ce075c1db888f000253ac69b81a3159e1fbc0bd815707fe0d24a67866123e105ee0d1817b014e0fe412d858482f7071c6848ce7076e068c087837902fe0ad4418967705aa289c1c58967122205ec69e83d726450bee18681c7225204f41e180a7075e10ac69b888f000253ac17d87ef20661f3c7eb964506410bee0878acf03ae05fc0e388e105f6244469e91d10de510ae894830d038e2a042bf8cc311c2227c37943c3a25204f418685c5038e2a041fc83c30e7e31e45af87d6861b0c34214c413084306b4003430d838e353c5678a8116822bec053869507ce342489487cb03ae0ebc0838cab114e0c340e641bd96c6029a0d2c1bd000d044e0d28112883b0aec033441b89ba030220cc3bb12ea25c48c291972a6a000cb0640e182660382048c061012100f601e81570115105e12b80a687830c3c1e0440d821e1d4434d8211006e4b6c3b5439389560e4a205c2bb0b59100602f808e87f71c6c1ce43ef86724f7a12ec25d01650fb62e5925287d31c4c56743df8cde0d6a1eec2bf0b590f3e224926f00fd0f360bb92d287830aec1ab43b580fe14521d8c0f124e50eb616383390af10e4e03f851084430e4c11043a38eca083a0a7ca2f029d0e461d6930e837f17dc0df4009845600220b5c0b902d50e3630785c286e71e5c1b9436f8bf226921b6c6470c710dae258854686d31c6c261420180920802018c84100610d9e009856a86c31c6c5b7408f88be023a1adc45f08890d6622f86c880cf12740334357892a019a1a6c54300cd0d2e2428066868f121c03343398862019a19bc43500cd0cd623d8066865f11dc033432d8d62019a194c43700cd0c762198066861f1ab403343078902019a17bc49300cd0bd635a806685e311f403342e9891a019a172c48300cd0b5e24580668107020c0334087810e019a163c5c100cd0afe22a80668577114c03342b78b8e019a152ca2f0c910a8e4278972853b191446942858172230a13fc8a9083909d651782c684e7115c3a54263928e46144fa426184b609ca11fcffb05be3faa058c5ed0bde02c417c423d8ea2238211ac05101260eac210422d90961bea0e5c6bf00cd03ae0e880ea826f071c25a81368203040419a40c58c1e1c6c06241a99e9a3b5c7c241a5834a398c07c8e72834b03f40818efa82273e0c7a480f51da50226044898e81af186c3fc85ac817f5a346894089a5b244a4027867327920aa40d4401f8086263c00f867325b2119c9e49129011206a2057c0bf02263e54179831c803f263c74e8043003e1e848ca866f0fc64f245df8089090e122c01680d7015e1bac3888867021e072c0d28a0a81af368c894883d075a217431283de815f28bc04181750ab6169406b8151015e)) (q (ReplayFast.packedGroup 6 0x4e009827902c9004e00688f311f20592006c00d055609ac02880bf055200b451480270f42003428c8a2f096e2b3c0038013020e0d8c34c80f3114a21749c18a1f0d962454503954f0eda1c9c02e811105160a3412f803711be228c3fc8ad5012e192c3378a5d1eee270c857411184de003202ecacf0a320d3403b805d0b7a02d4529840c81e70c2441c8027001a1c6c0b085750231004e0288007159e02fc154802d1452009c00680130e361aac3e389510f8a04d45b38309031a05ac2f485e3032201440a285cb1bd2373c51493f5022e1a1429588c90922054c08885a102da2f543aa80f3276606a20c8c28d04e504d6355871b1036045c01c834d04de017201cc25b014e00e414784908073014456788810ea60d7c01c40bf80a202fa08cc26f0a9d045e00081171fde0b7c7ff411780020bcc1739072817f28a40098164811b49dc575405d8c1e1c6c01b83232651011e0bb85c506b5010647c82ea80730e94165402780a228a400982eb04d6003638d8a2f00a6003401480c50cee0e7441d802703e6001c155804711bd009e307871b00a6003409d8026801b0034029860f0e3600e4a7f88f909e6157c3c4804080731c6c3078053001a00e433881f106b609e415784f3008312ac01b40398412014c38d8039018a19dc1ce955d107619cc47c82af048e22c446f40398e36183c0d28038801b014c38d800701a6003419c804104f20e32020c3ef11be5a340cd82c70672557442e80530c1e0eb4b39855b0e3628bc0a0813500820d9414e84ad112613cc1a48b2880830aec19680ee8037031446f839c801b0234069800700a61c6c517801b001a00a406286770276237c41d804103e6011e0a7819a8083183c38d8053004f011c10188f904f22fba006c05101a62b3c08780530a32212c25b87a1008200e4013804f03e200b42118a29020e547434c8a1f001a281caa7876d0d9e594c277905e8083001c00d80530c1e1c6c517804113ba11a405f40419036014c15d8039009e01040774039817e014a00dc0530c1e1c6c184839d031a20e4338804702d61f7ca72833f0335004e307871b145e006c01c805d16ce0c2433a918d1076004c1d6811700a645aca7282b70941045e00d805d16ce463408b83091076183c31280390f321c6c517811902c21fcc2a2818b857649120b0c71b031a1f7c23c826f17dd046601c808c80bb00e402e808d82ee263a02ec05d00a609bc00d805d00a6023408b825b2319023638d860f011a13cc25685e10bce0174029801b10ba00e40698a2f02320aec4ee88df04b6331cae041198f3216b418a825b05a9035e517811702c24f92046c05d00a6006c01c879906720cdc337832f068e1f7c40a808d2b2e0884352408d8f32014c1de8a2f0e42096c307871b0cea57041f681b280bb046413c808d003619c401c80d30f32183c38d8a2f0bc2134c25684af0c920aec517826b00ba237c8b580d7034a15e40b08a7680bb1e6440a881b0b5a03bc0c8804100ba091404541198036183c38d8047017f0aa4a72408d8c1e1c6c2f381ff09e500e600d860f0e3628bc01c85ef0d4604648c693e503160e5c1ca8053008e53945708219037600e43c486a280730144046801b0c1e1c6c51780390bd220f441d883706e619d4ae0918d022e28a4155810f159e00dc476828513ba09dc33881070d2e11747e282ff204500e600d83090072134c0d58789017d06ae00d866f06b6004c027918d04b6014a05fc7c7017d00e60e38309011a006c3cc860f145e06ac2ad87c70fa215e4b4691c500722c7a0d5c01b03d606ac8e241eb838e006c307871b03d61f1410885e72b2e1a9427980cd04420ddca164211838e4d6c01b40238d120a8401141eb80a228a456783090036041c681890322d61a5c13b81eb1b8a0f1c17f8dd8838f1e241844039945e237c6ad80392b81023600d808d0f32071c3ef82098b8a263a0fec7790a1200da0e3c01b038e21742c8867100a607ac08c8397231907ae9ad8789006d071e046860f0e362d9c31281c708f219c41c681e184de014a0e3c3090722263a046c5cb131d006e028860f0e3628bc0148a09018a0d141ce82d9002628a400d808d038e1e2446f82650d0e09e430f408d856e034c46f401b945e00a450482d9022e1c6c33b85e305aa1a941ce80c50036001c06988df062a16b417885d70335006e307871b068a28bc0148a0905b2004c00d82d5000e0234929819a811b248c04641c780a228a4009801b1412071c33382d0838f014451481c703e600b4003808f00ee07441768ee7060639fa0e8c69b070d071e0288a29038a0aac15481eb159d07161fb82db1f860bfc81041ad87f217920d5cb5904c20fc453b41a5a74a4e541434133810e04ca0cbc643067a020c033418fa32a05c20c4c26f04f2014a0c1c24907c61014854417d87f20daa09bc0a716c6075a036c07902a606146f0802507920a4404182bf00d904ce0418024825b096c05340db81e20e4a049c955014d01465e28137038e014453c817d02ee06240c784b480a3062404980db026e2f140288a2f02fa071c0a981d11056021c09680a71cea065a096c05101b604b40eb810f110e25a41598a3906860c82049cbc502fa06242018a2f02ee0852028cbc502fa05dc09681d7021e28bc0c48051012609a420841018396297a06dc189025a) (q (ReplayFast.packedGroup 6 0x2a640d8b21262e3b0a029d3f913ea089475b8a8d069501163bf8e870502397c04d824f0cd200c4017871d1d7e12dc09a846116f500ee56793e30eb23afa018c84b00623aec022827104f61c4433488670e0e0a047508e87159e3b0c72f875900663afc02989e70d123a540da803b12560a6cb328e6e80a73a1c1078eab07460dfc0769534808b212c1078ebd008a09e413586711cbe3a8404d86d3034a3adc044804f001a0c4418d8eab13fe39e2022cebd00623aec6cd820f1b2e3a1c0d88ea1050e014c0dd885d10d2449c0f087510ea61d8475f8eb9015217cc022837906fe07a475587c90f7223da022c84b041e106417f80d1008a39e20f4c20f06fa27a475a41e180623aec326884b041e2b3c89d878913e606a48c29195130e39e20d8cebd03763a1c1378e5f006600c410781b10ea21e243bd8eb903523afc26286cf0aba0b7417f800d232a39e20d8c0311d762b3c3a9828f1d7d00c6331810f1d861e1440d886710d23af40f08e870cb207ac75c81e91d6e06c44958935232e23d4018826f051e07d475f86cf045900c60f58eb9021e3b0c3c28ebd03c2237c1078ea100a61544018802f1d7e06ac89282971d6907ae0878ec30f0a3af40f08acf000e14e42a087571d7e0a3c02981c283d30d2c154835883c32b3c107852104d6091c3918e5f1d420d6475f82510eae3adc1a58eb883633af4743820f130e39e40878ec30f0a07a44fa822505ba0e8c105867483533ae475d8eb708c606c2017c20f1d0e3a8433e81e103d609dc76081a9053639bc14c8eb506fa56bc4a3918513ea00bc75b80330e76397a0f8c20f126624d48cd88f5026a397c1408ebd10a6431a0f5cea1041e3aac1bf80a70532095a0f1c4b703ea2a2c1a541e19d0e083c18083a304ee3b020e3c37f1d5506a675c80071d82083c0e38e87060206a20e3c5211cbe0a6c0f141a98eee2b3c29c8ec103523af410788531d0e0a3c750899f218d06a63bb8acf041e0a3c750828104f6397c743809b00661974180802f035224cc29c919b026906ee0878ec2835739bc75091d91d7d049ea19942e80a3014409341a980a251320a6c051029906560288194834b014427b419180a20faa0c5c0510aed05b6028846e82d701441f9416180a21a7a0a7c0511101051e028937a828b01448e5413580a21222098c05107b504ae02895e482470144098411980a204aa08bc0510771031e02880c6822301445fb40f380a2308206bc051168902fe0288bfa817b01445eb40af80a22cea04bc37d00f9024605e88e080bb077c0ee84b1014e0e1402e837d06f6413a02ec1df03ba12c405384390709004e15480128047008c79840299042043c08387a9055a44743b0911e8027014401c84f511f228a402e80ff00ba004c01487f1005a003401c84f511f20a1c3208637145e14043f0856f0c1610f419c84f10bc212bc14481b500c20244a3d802480bb00e427a86410c6e0034136803909ea0134014863704ca004c31f88b0802701440148a29007213d447c8637061e004c026832304ca0d6cae1860b09e2178432d934e8027014434080290fe228a401c84f511f2190431b800d002613c42f084af01fe1f8421e89eb01ae0592009c6410c6e00343058012805300341558acf11c200a201cc051145218dc0668203000e0aac320800d0072017446c8a331ab6187a02ec051000e033401c802d145218dc10182ab159e00343f8805d061e1a0440d80ff06761a9c2c9864e80bb01443f88007019a0aac016800d03ae28a431b8203159e190402e82b707820ce4b1b405d8d3614fc03b8e4b221e0bbc80c8e49000a214c17f808f22223ef40a3806080730144155802d001a28a431b8acf0c8200a43f8803900ba1f8441082b7021e010202ec7f119a9010634d853f222500e6187853f021e14da014c051005a075c5148a33020e22ec3d483632189004e3f080fe801b0aac009800d0e360aa40c488f306c204ec01480510e3600340c48013020e2b3c51482a9005a23cc47c805304b6029c144828f0c1e49ac34c800709f20e940ca82388053108c1ac8338804f3e2c7c387531f11008e75c80f51ee9004e4c78051159e004c01180270f8a368c514800d0d56183c38d8a2f168e172c01485ed095a063428d89dd00720104057804b8a7e001a020c1f106b609e4479403982821072014cda30c1e1c6c1b084eb019a2ca41ad8151028220aa013c051145228bc0148a090cee20ec0038ae503362e340a781f305d5008e0c48023001a1c6c517836911e60d846e781451bd201342f385e1095a04ec2e5802513ba205419181510815004e0288a29001a1aac307871b145e00b40098023004e0da4479821324d6373c6f488f9009a146c0128053022a00e408b402780a2004c514800d0c1e1c6c0138677068a01044fd402780a2004c06695c3004600b451486ab0c1e1c6c3e3885d103653fc74b82d3022e014c8f180388047003438d8a2f06120e7441d812313f61f1c3e289dd019a4ecc191814504ca2c540a8818a80270144514800d021e1c6c5178da300260c241ce883b024627ec3e294ff13ba032c0668265162a1e4406b835b0315004e0288a29001a1aac567860f0e3628bc009802711e60d84109926b11f212b409d851b00a627743e28023015e13e402583a50259009e006871b03c253fc47c89fb0ced) (ReplayFast.packedGroup 6 0x465415e83b3024d02860a081cb25ae063c52f4089801a0222025c009048a23e2004c00925b2263c025800680a7073ca17404b809642ac093404ba156073c379403185562382017c10f009642ea004c007033609e4004805300620d1c01784af04f613c204cc4710b0211d2029c1ef0012013c050808e801307bc3d7809900a60aac00480a703b202a42d5815502a6054459480ab002e0fec0eb83af075202cea1781b9000d02ae33981d90156031410988df0696297a055c8e111ba297c1878ad0815319cc027804702f1026604c80cb005d02660298339006219cc0278047001207fc2138099014300640174099821e029c0f7942b03b255a401284af0be602ac003817104860474b39827b073e13c40eb83af0a320ea40df8fb880a70aac567810f0ce6013c00480a703de0d6c89496d7198623841268359005a075c083811f075202f201dd53300cd00c6155860f0ce6013c305835b09c6139426d85df0bba00240178007006209acac7829705360242018cacf03ae043c05380310a8214b407380e9072500c6156831104d612a2017c673009e011c070802e8013263c08d827904d600242ed85df08760a5c059802e8013263c08d8009285607fc90e802f8ce6013c02381d9004a05540bc8133231e0d6a005cb1515aa2362004c00705562b3c0048339108a20f442181ef0ce6043c46e803100160b5c09781210fb200ba018c83d1086237456780310ce60764566800905760ce442285ed03de1b84187850f24c2043c0eb827b055a00ae2a0852d01cd002e41e884311ba043c56781d9159a211c0f7800b005600b4083869903ca00be13d802e8063002419c867303b22b3441e8843108e07bc26e82e50696034c1a38acf021e048446e800b005600be01681d7020e1a6488d402b8be217740ec85a31051002e0ec84b31b250026155800903de19cc027835b03b22b3441e8843001619fc1ac87cf11ba111a005c1ef107a210c98b802d159e1a6c46e81ef005a3ba403b800680130aac0f78673009e0d6c01681d9159a20f4421942b03fe2b3c98b869b0742023c66185c506b2041c46c8061023e42fc3fe84c10179000e155820f00063b0474383010cba2b3c0048ebd10a6002c75f86cf0ea61d5c75d8eb900563a841378e5f006607b449a88f503c61bea015cacf00123af40058ebf0eae3ae43a98ebb00063b0410788531d0e0c040038d951b32093c14380b50e763adc4fa892b126207c48cb8977098e12f48ec83bb02120e0c1c089150ba9002e00582991d69002e0018ec1041e002475e8e870602000c760820f10a60a3c14d8ea11cde0df401591c880130a0472f800907ca001a004c2711d423a1c0018ec1041e0c0432e82811cbe00cc0f6892b232e026c14d82550daa3afa001c0031d42002475e803104de397c005803b03ad002e0018ea104d63a1c0058933233609bc72f8033005d00ee10788511d8613143788eb9006b1e24567402f818e02641468e6e8017000c750826b1d0e09bc72f803300123af432c820f130e07b473c83a304b64712001c0091d7a00c4107824f0da600d474382870cb200ec3378003128e25348c288f5130e39e42ba9195040212dc75c86f72c021d8c3b08ebf1d863aec40d94f3005d000e0048ebd006a3a1c32c820f00063aac1d1805306fe253cb06892b2005000e001800b1261000e05080091d7a00d47438659041e261c0f68e79000647141bc960c8017001c0058379238a027e0b8819a801702840048ebd2c1a000c005809e814300ec33780351d0e00c410782dd05fe56942ba8e78813f25dc48f803b049e002401a8287041e001c08b81c9023239e408a83130aea4eca029c03b084e002475e80351d0e196410787a1000e36546cc8eab07460dfcb0680030016027c05081ed058224c43c9891f12ee0eec08b81c9039e215409589c11cf225842ba856d01e500ee0048ebd041e00c40eb88511d8600ec40d95408077083c0048ebd006200d475b81d710a23b0c0d487891d763a1c56787531d7e0a5414d8e95036a2c5c7374035801209e401d8eb703ea00d201dc03b00123af410782791cbe19c43698031009e46540608e7913fe3aac18892cb16ba08140e5822504762b3c75d8e950ec219e43a982071d723afc9b88e6e8077002475e8031000e12dc01a8eb7009e00ec1888b5d07360814112824704760ce45678ebb1d2a14fc33c87530ebe081c75c8ebf1d8607f4737403b896e00d475b804f00123af410782791cbe19c40ec86d3049e00c4755837f13fe029c73c831b0aea567c439864107c100d60048ebd041e09e472f809b0062195c01a96b9028a10bc4828563232e0e6c0e3960c801309ec00482711d41002674386690062083c1408e5f0066026c0048eab07460dfc0b3810d1cf200ec0228135096e1c748ca86cd1d6e098c12c4045921224148c291972d9607b201dc77f0f061c4c8ca81a880133a1c1408e5f0cd200c4003800913ce011401d8783020a3ae201dce871d76194c1408e5f049e1c7425b813502c224140da91970d1203b2004c1df0cd200c431f87090e061b640048e9500a63aec01d80a91d8503b614981aa81531c0c36d86d905220242029c669006202a490340098db23afc3818acf0c7e077c1408e5f013619a4018800716f6251c4a591850012466c75d81350a723ae402982dd2746)))) (q (q (ReplayFast.packedGroup 6 0x123c12b928702fa2b8404482f90bd20094a1f803d23d5009614882ab043a237420a81908047007c140828905220aac56782a90022008c05380390cca1a0c546801105562b3c1488289003e0a0401180a700720a4c0ed800f05520094361802715a233b201cc4f921ee0df483190610ea64192013c011003e003c15482ab03b60a4414482810046029c013803911ba06249e48ad9177e1f1c1cf4039821e299400b4027821e2b3c36188df14ca13e2012c1db043e1a2c10e808d0b320adc0bb89f91f92060a011c011000a007c14082890522076c00782ab0552095c0118025063a062406583c503ae2ecc98b802728460b2401c402785220a2412b801f0502076c1558011159a279c04882ac804b0a4c008801f000a008c1da8289052210ec247828103b6003c0588025177e156c163808d159a1ba402740258526004400f828105562b3c003866515a6009a011c2a90332001a00fc2890526003c154801100120a1c335801f018256042008022803f002414482870cd60a4414981db001e0aac15480070022007c0128bbf0ab615c40268069014e0124a32801905990126024811280d30224038404d85120a4414981db0552001c02f821f00d6086c034811300ce012490380a7091e2b34951960919da064440c8414804b0024143866b03b6004419c871b09b21c2401281130092029c12b8125022a013410f86490f36327c0a4404d95c22c12012c1db28ca0b5c10a942c803f0a4c00883b500120a24143866b03b6003c1548007003e1c24011805f05ae0cd40bf942b28ca017c0ed8025044619240ab9514804b017c0ed83d502a2006401240238e120a24148829303b60aac0038113000a042c02480cf014e2ecc0a784070045007e1498011076a002414482870cd6003c1548bbf058e007c026802c803f003c0048289050e19ac1498011076a0a440ed82ab159e0aa4003801f00be1c74a7b94eb0db6088c59281d7262e01d403880a7075202440f340718cd62efc2ad848f08762b84a7c404d8ac60a24148829303b60aac567800702260014085804900e2033c182807d00e6029c129843b128e331448e80a50f8e048c5ee81d70766053a007c011000e02641548009001d012600280970215003e0248289050e010c14982910226013400782ab159e00b404f8005021601cc03b80cf00fa0ed41be80a7014a02a4a2483ed07ea05b2054c2b7083a088c1f691e70365029690381070d323e1c07a8f5081330aac1548009000e2b3c04f802d0022010c04c409f8a7e14e42a08337038502660fb8004803f1c6c00f408d8d06107201dc1af05c60a3c1be803a81132b845ac4075839a044450180ea809f012406880a514350046a168011000e0d1c17292d3033500ee1ae8e8304623f7a01ac299005356d40cd402193b6073c385401b81fe00a2009cf8d01ee3d72008c2ab0042041c0278009159e1a5c00980110182460c33780888023004c01d8021020e2b3c34b803503ba16f4008804f0a3200242138007013e02a406a8099005a01bc03a801b01ae02341ef40a9817e041c08786cb143e16bc0a58b430de5027e01d8107159e1a5c0878519003616f421387a1005e4c040eb89d327a5004e0108107159e1a5c027810f0a32002421380431516137421e801b0f42004c98089d3013e0034054947112fd02a6054802d000e54e40cd40a9817e16f4a218a1f0d960354003409f820e2b3c34b810f2602274c2de81d7049a4f4c42a89b701e5006e00d9693030e00a2044c1c5005100d600880090112012401a4029864a26b2010c0110012008404480490d8200a2044c03b271a0a1a014c021001201240148286806b0a1c360802989ba2a2a010c25b00420d9ca1640218042010c027809f000d00860278009005226b40448021006a1a6c050c2a9005902260878187231a1e42008c011000d008601489ad004219948c1881b19960d6a014c0290649008616e81c5231a0592008c2ab002200ec0048a8b09be0a1c05680198042004400c819b00b250b2027c04d0076002402384df050e012e0ee828b051a0574a16404785562a2a01dc66b083500be33783df01821f5400640298f9e0f7a009c69727a20b3a004c98f00520024009804b227a2a9c0b84029801223e4157800911f2004c04482470151004e0098519021e0284004808903ae26b421381070f5200a456788e1005e14f41d980bf0b724f4c4e889d30d524f442b383391f7100be0148009011200bc3ee402980120812009c00911f20284339804f00520d6c0ec827b002630fc1538047062d00a600488f9048e002447c8141007609ec00989ad0ce6013c023808900ce169c15781d7159e2384014403b802619cc0278047001223e401d8141039604042d380668077002447c80a104f6004c339804f008e07641ad8c3f062e0a9a009c27b002500be2ba80a106722b3c0878009135a022408392cb1466238460986970096064c00b4013814200244d68673009e011c0448013041a1f7419c804b24a6062c1028acf11c200ba009c009014223e4027867303b200ec1ad83230c161eec97f801328f62ca201dc00911f219cc02780470282072c01d4013802613c425682a48153208c8f888dc8143002447c8673009e03040a0804725a6002447c8673009e011c0608141260a02240eb89ad0142041c0c587a902e2) (ReplayFast.packedGroup 6 0xea400383870016004c25b85410a5a14fc00b805500561d34011400b849601bc00681d7021e0e1c00086910026001c016800b001e009429f81e72176407c1d48227009a4124a168295267d009600383870016003c0878013096e0ba4a1680db0056407c29b91050cbe470a005c00d021e0e1c003800f001614fc06b802f103626b451781c114b20152005c387001e0114006803700260ba4183800b006600f427a86610e1200d4517801b004a521a019c2e900160e1c0078001001a032c0198a2f0266030434989ac8017003c1c380450026016c13780cd0502022c4fd800b2aea00e2005c045001a00dc3318773088256a4005405b801e0e1c022800d006e004c01e84f50cc21c24005808b007e006cabd806a808b003417b8097074100de30d80548053075c087814710b6047406e400f802614840254001870e003c0098007000214fc024859b0001007600985ef01920a04276400f8002001c29f852d0a82004c0074001806e00a400e810f04f200bc4d6805d00020a040098035008a42dc80d82a9005a08cc113800528824112022c00d03ae004c42990b9203a0aa40168233044e0014a209046806f00740008029001a043c13c802f135a09bc14081d70026445480f9067055a0c4c7e09411130d0076014800d021e09e401789ad04de0a040eb8013082e0c7c01a9115203e419c85d908d0dda1bbc207832b05224122000c029001a043c13c802f135a004c0f38001063e206c05388d6800300a40ef810f04f200bc4d6801d16520a04000801306e20a0c13e826f045e079ca158035006e207c40c806100c601941c78233138a00b4120829e806f00340878013047a079a01ac00d0067206c11e402f801a004c16e802f03ce09f4141862f05c2198c40d81fb06e900be16e800d002600cc85d8ffb06020b9c85c802f20dd00ce16e800d00260bcc317901f047e00be331881b03f500a6a16800d021e004c025802904e200bc03e8054805f004c25b8f55203e419c0f390bb026a026c01982f3008900a600984f5001204b4143400d80260034307871b0312012c27888f3050e04ec33787c100521acc0014029870e003438d80130c1e0624278813b0f9223cc0038107005214fc017869700863b7403b80a080531c6c009860f031213c409d80b9001a12b458482bb11e60cdc3e4818d095e179c00380290ff250b40cd81770e41004e1c380690552004c066800701be023c02d80372b2200d4a1640df8026263c06680b7000d01a60098189021e09e44c782a909c20334065800700d202de010806d285901a60eb802d070e00dc30c806900be0152034c0771b4e566c21280d70cc6205c2e585fd00d2076c05b40dd81be02fa005c751001501a63a88068804b1d4401240378ea200da06cc7510aa102463a88090814f06b405340d78ea20d6206ac0a70ea2074a069c751024103461bc814c819f1d4412640c79682029a062c0d9014d03061bc82d081770de41d740b5978e029a058c751029d005e3a88016815b0de41f340ab86f204c2054cccd014d02963a88fc8813f0de405d409d8ea2533a04cd4b7014d025e3a896b6812b1d4418a408d86f21732044d5a3014d01f628180a680f71d449ac40798ea253aa03ad14b014d01ce1bc91c480bb0b0c05340558ea22372014c75111bd007616480a68033186ca4540138556015414d80110052007402a80130e32153c14b8019012100a615480110abe075c567805500261c64087802d00ba199c33880290d32208c083405d851a0a1a02ac01100261c6440781288053446c0f240138022004c05c871b001a1a1c2af880f271e50ac3e487c106da0aac46f815b00f5006600680b9052e0152009c10f000e0aac009829705360064a16819b00e249ec2f880908033004c14b82ab021e001c46e805d003200dca16819b02de039403c8de102a601ca00cc47f00270aa401682ab159e043c003802911ba00641a684ab04e61a6c546801280330aac0148007006e50b415592652462066c010801902a601b4039c177026605cc0908139017500a6003942d080600a2038c89f0806017200ec8dd11be00343e4868680170074005806080d7206c06e4069a69e2a3202fd1d12859013e0b780a6809b043c08880bf01c64f52025c0090129012614d8392807b17642f384ec807314c400d4025962a19fc36140238386003e04080e68007000c14b800f000e50b40108de08007000ca16401fa03e4124115911280070aac56780070022009400382a9001e000c1558023003e0044004802785562b3c016819b004201b434d82388047187433282e927ba2a341d0855b02a64962001c01f000e004400480030046001401380fb1eda3da47c58f891ede08a427e4027801e012a011c2ab159e001c00880248007007c1558acf0552001c00880090502008c29f852d0a820ed464e8003004e040c77982291de9009e7358e6d044e39ba001c0f901fa2b0c0014023803e09c414080070022002400280cf00fa008c0fb96c7013a026c77e40258a7e14b42a083b501cd008e7b680f51e2d007e1558acf000e00441498291003e14fc1da80252b6a008a012c29300220aac5678007003e14fc1da8acf0a5a23bc0ca4023832a06dc0b5401f85120a4414981db001e0aac56782a90022007c140802324c6017c200817705d20cd487b8039014e)) (q (ReplayFast.packedGroup 6 0xdbc21389d5140e043c00482b7002201941ab4011801a000c07589db0d220c3c17a804515a21c9c09f400f82a6172c00c80651c99002e0068005017e005c2fc810f024e02f400881070b721fa45e589d3139200cc016898f001e1e8440480350d22002a007c00d024e263c0a980bd021e02fc0078011020e16e400b85f91796274c4e48033005a000c0758837073e18347dc930b135a1b7c08e92f100290046001929501d5003e093800301d60bf4093800301d6100c006810f017e005c2fc8bcb0dd6275450389db000603ac383871715aa20dc4518727001d001e00180eb23a2049a002c00d021e049c05e800301d6276c2ca85a90b4e112403a801b00fe0044003850b0a1a066c0098005106e068c0eb81d50011001600680bf0bf2043c00f89d5140e274c91d89c913a22b7c3548017000603ac44d802103ae00140184021801a005c00180eb0c36233c68981071f721fa42368020802717c40cf88a28023003405f85f9021e049c00d807f003e274c91d89c913a21aa42db800301d611642d48457002e02f44ed81a70342015c2ef85f1004a02bc01c810700221d0c44b815900250096006807f0b5231347dc83cf268e01bc31e401b801a16a400180eb00ea008c22480bf002e044400d84a324a1008e00680bf002e17e4087800301d626ac4d48adf139e51c45e580371f72041c2dd8c97015e075c3e5809f0045006e2d4800301d6100c0d34013801a1c9c02d81d6802300344ea8a0713a22b7c2d3859501524b940eb8005800a0154011400b82ee05040094003817e02cc006804f017e006c088801100fe186400b85f9021e002c4ed8003015e220c0a98025017a02b43f588af2712041c2d88fb90c1a1f1c9ef89eb06521a3a012c003015e054c02780bf00360444008807f02ee186400589db2a2e0ec42ef85eb0be223b42d68ac700760e62008c00d009e02fc00d81110bf2043c00f89cf16c225a405e8027001a013c08780bf0bf2007c4e78b6112d202f44e9923b13a21aa42db801b0222005c0058003015e20cc441861501560604629819d29b21624008810727be172c0128fb8804f57c4a17400b9106002c00681d7021e002400681d7003a000c057804f110602fc00b8027017a02b43f583bf109a027c2d887cb1f71009e00681d7000602bc02788331756368403987a1160601841eb8fb900ba491c04f4025801a37bc232804a803700342fc84a30051004e033801101dd000e00181630365000e006810f017e005c2dd93af139e2d840018013009a0442009c10f2be202d44b484b4801b00040064009801202fc000c001000d0026a198013018e181400b81071796274456f85b9003a20c4442802710ae1e844d68147131e15f409e80090035004e0298006800b4e4441883a9001a00741e54001839e066c01280470e16001403280010092021c041942d01e20162002c0470b960094154802d000a004c385942d0c3a054c10a83fd02960d4c70a90b503a2065c35d903104563fec004943904f208da012c047000a004c348942d0336031c02081d702a6172c34880050e1644f40ba806f004a047401f93df01e626cc036404980020194008807f0185011e023819b285a0d543a48107000a004c08780c7293a1e2c51c8a3b135a2b7c4e4802703ae44a4028805f08120ff415480490295017e385810f00ca0004af8817702960214024c0330059011e023805f00c9011e0cd942d008e06f40314047800a004ca1684030092052c02380bb07b20d3a024c0050026043c3fd83ff00921d34032819b24d2075c01881430131011ea168837020e1c2c08791d10806039c0cd815324d2052c9c091dd030a069c15480d102720a6c01688a302d204cc8f740018002011a032c38700020362031c0d5070d018635c838680bb09fc1c3405b86320e1a02ac2a3070d013628f8386809722dc1c34049814a0e1a022c4e9070d010e1c38001013901062e98386807b18a41c3403b812a0e1a01cc559070d00de9d68386806b50d41c34033aad60e1a017c387000201ea015c00100f20e1a014d3cf070d009e84d8386804b000474e4023a6c60e1a010cee1070d007e76f8386803b1bc41c340178a6a0e1a009c539070d003e3b48386801b00040e6400b80aa0e1a002c0010385000e419882f026d0006a168387000200340098007000a002c004800305520a3c14a8299005a01548e8807d005600ec02180268017001c0cd800d0026002c6a384f507d2001402a840301220a6c007817a800b002c00b800b001a004c003810f03ae00141c38003267e13d46a3871904e20314038802b222e079c1d480b0800b043c0008013000e0e1c1548295005a010400f80050055005e009804a8017002c1c3400f8bbe0072005c013000e0334154802d285a00340878001033600848ee80b700aa0102002c01300920202000c005000200b2002c013000e0e1c00780bf0a82002c002898f285a01dc1e64001931e001c1c3800f017e1504a168153001a075c2fd80010016043c3488017013e222401481cb1056525408e885301b9005e4c78013000e0e1c00780bf0a8250b40a98611001600340eb810f06e209f41e98017019e034c8ef8241012e072c00c80bd053e16dc310844906660cc4475400f8002002c4c7800d03ae0ea4009800f070e043c0f380970c69003e00681d70002) (q (ReplayFast.packedGroup 2 0x186c08780bf002e0014003800b03ae00243f7800f002251c42998fb9015e054c4f5400f801a002c0938005000e003c015800301d6043c0eb80090fde044405f85b701461c9c0448403007a027c021802f03f20232007c00d000603ac08781d70012007405f8017001e263a008c00d003a044405f89d11342) (ReplayFast.packedGroup 1 0x800d017e001400180eb07fe50cca1780932d06057c8e881a700461c9c9b68110800b0034093800301d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35234 : (runProg 6 (evenMask 217) (s35234,get4 s35234 0) p35234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h72 h78 h87 h88 h92 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3063,(R Z7450 u92 92),(R u1 Z3 1)⟩,⟨Z932,Z3825,Z932,Z932⟩,⟨Z1617,(R (R Z5155 u78 78) u96 96),Z1617,Z1617⟩,⟨(R u45 Z2335 45),(R Z6496 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z175,Z3210,Z7702,Z175⟩,⟨(R u88 Z1137 88),(R (R Z4570 u96 96) u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1873,Z5360,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6779,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3357,Z7816,(R u16 Z364 16)⟩,⟨Z1325,(R (R Z4861 u72 72) u96 96),Z1325,Z1325⟩,⟨Z2021,Z5661,Z2021,Z2021⟩,⟨Z2763,Z6898,Z2763,Z2763⟩⟩,⟨⟨(R u45 Z634 45),Z3616,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1474,(R Z5015 u96 96),Z1474,Z1474⟩,⟨(R u43 Z2212 43),(R Z5864 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2881 88),Z7144,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3099,Z7481,(R u65 Z29 65)⟩,⟨Z982,Z3863,Z982,Z982⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5178 u78 78) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2456,(R Z6568 u92 92),Z2456,Z2456⟩⟩,⟨⟨(R u1 Z213 1),Z3262,(R Z7737 u92 92),(R u1 Z213 1)⟩,⟨(R u87 Z1189 87),(R Z4749 u72 72),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1890,(R Z5408 u112 112),Z1890,Z1890⟩,⟨Z2650,(R Z6808 u92 92),Z2650,Z2650⟩⟩,⟨⟨Z469,Z3418,Z469,Z469⟩,⟨(R Z1356 u92 92),(R (R Z4896 u72 72) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2053,(R Z5716 u96 96),Z2053,Z2053⟩,⟨Z2783,Z6966,Z2783,Z2783⟩⟩,⟨⟨(R Z772 u80 80),Z3672,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1518,(R (R Z5068 u78 78) u112 112),Z1518,Z1518⟩,⟨(R u107 Z2235 107),Z6007,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z7246,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3145 109),Z7541,(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),Z3886,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1779,(R (R Z5217 u22 22) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6642,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3278,(R Z7764 u92 92),Z269⟩,⟨Z1279,(R (R Z4767 u72 72) u78 78),Z1279,Z1279⟩,⟨Z1955,(R Z5446 u22 22),Z1955,Z1955⟩,⟨Z2675,(R Z6846 u92 92),Z2675,Z2675⟩⟩,⟨⟨(R Z506 u78 78),Z3506,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1408 u92 92),(R Z4914 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2069,(R (R Z5774 u96 96) u112 112),Z2069,Z2069⟩,⟨(R u87 Z2823 87),Z7004,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u16 Z790 16),Z3721,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1545 u22 22),(R (R (R Z5097 u22 22) u78 78) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u107 Z2270 107),Z6198,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2979,Z7282,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3188,Z7618,(R u65 Z118 65)⟩,⟨Z1076,(R Z4146 u78 78),Z1076,Z1076⟩,⟨Z1840,(R Z5274 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z6722,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z3316 u96 96) u112 112),Z7785,(R Z323 u23 23)⟩,⟨Z1309,(R (R (R Z4803 u22 22) u72 72) u96 96),Z1309,Z1309⟩,⟨Z1985,(R Z5603 u112 112),Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6871,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3581,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1426,(R Z4955 u22 22),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5802 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z7036,Z2852,Z2852⟩⟩,⟨⟨Z883,Z3774,Z883,Z883⟩,⟨Z1579,(R Z5134 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z7421,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3073,Z7456,(R u1 Z9 1)⟩,⟨Z944,Z3830,Z944,Z944⟩,⟨(R u16 Z1628 16),(R Z5159 u78 78),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2339 45),Z6518,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z187,Z3234,Z7711,Z187⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4580 u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1877,(R Z5375 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6784,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3375,Z7825,(R Z376 u24 24)⟩,⟨Z1338,(R (R Z4865 u72 72) u96 96),Z1338,Z1338⟩,⟨Z2032,(R (R Z5667 u96 96) u112 112),Z2032,Z2032⟩,⟨Z2770,Z6912,Z2770,Z2770⟩⟩,⟨⟨(R u109 Z663 109),Z3632,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1490,Z5036,Z1490,Z1490⟩,⟨(R u43 Z2222 43),(R Z5868 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u88 Z2886 88),Z7159,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3103 u92 92),Z7488,(R u1 Z36 1)⟩,⟨Z992,Z3874,Z992,Z992⟩,⟨Z1742,(R (R Z5183 u78 78) u112 112),Z1742,Z1742⟩,⟨(R u49 Z2493 49),Z6578,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3266,(R Z7742 u92 92),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z4755 u72 72) u78 78),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1913,Z5413,Z1913,Z1913⟩,⟨Z2654,Z6817,Z2654,Z2654⟩⟩,⟨⟨Z478,Z3460,Z478,Z478⟩,⟨Z1361,(R Z4900 u72 72),Z1361,Z1361⟩,⟨Z2057,Z5750,Z2057,Z2057⟩,⟨Z2795,Z6990,Z2795,Z2795⟩⟩,⟨⟨Z776,Z3680,Z776,Z776⟩,⟨Z1523,(R Z5072 u78 78),Z1523,Z1523⟩,⟨(R u107 Z2239 107),Z6034,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,(R Z7252 u92 92),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3153,Z7556,(R u65 Z68 65)⟩,⟨Z1031,(R (R Z4009 u72 72) u96 96),Z1031,Z1031⟩,⟨Z1784,Z5247,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6654,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3282,Z7770,(R Z273 u22 22)⟩,⟨Z1286,(R (R Z4774 u72 72) u96 96),Z1286,Z1286⟩,⟨Z1962,(R (R (R Z5468 u22 22) u96 96) u112 112),Z1962,Z1962⟩,⟨Z2679,Z6851,Z2679,Z2679⟩⟩,⟨⟨(R Z510 u78 78),Z3522,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R Z4918 u78 78),Z1412,Z1412⟩,⟨Z2087,(R (R Z5779 u96 96) u112 112),Z2087,Z2087⟩,⟨(R u87 Z2831 87),Z7010,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u16 Z794 16),Z3738,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1563,(R Z5115 u78 78),Z1563,Z1563⟩,⟨(R u107 Z2277 107),Z6226,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2985,Z7292,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3196,Z7632,(R u65 Z128 65)⟩,⟨Z1093,(R (R Z4172 u78 78) u112 112),Z1093,Z1093⟩,⟨Z1853,(R Z5303 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6730,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3320,Z7789,(R u87 Z342 87)⟩,⟨Z1313,(R Z4827 u72 72),Z1313,Z1313⟩,⟨Z1989,(R Z5613 u96 96),Z1989,Z1989⟩,⟨Z2731,Z6877,Z2731,Z2731⟩⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,⟨Z1431,(R Z4964 u22 22),Z1431,Z1431⟩,⟨Z2177,Z5816,Z2177,Z2177⟩,⟨(R Z2864 u24 24),Z7076,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R Z906 u22 22),Z3797,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1588,(R (R Z5138 u78 78) u96 96),Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6406,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3009 43),Z7437,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3077,Z7460,(R u65 Z20 65)⟩,⟨Z960,Z3847,Z960,Z960⟩,⟨(R u16 Z1635 16),(R Z5166 u78 78),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6534 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z191,Z3241,Z7726,Z191⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4694 u112 112),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1882,(R Z5380 u96 96),Z1882,Z1882⟩,⟨Z2628,Z6792,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3384,Z7835,(R u65 Z434 65)⟩,⟨Z1342,(R (R Z4871 u72 72) u112 112),Z1342,Z1342⟩,⟨Z2044,Z5685,Z2044,Z2044⟩,⟨Z2775,Z6944,Z2775,Z2775⟩⟩,⟨⟨(R u16 Z683 16),Z3639,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1499,(R Z5057 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2226 107),Z5872,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R Z7192 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3115 45),(R Z7525 u92 92),(R u1 Z40 1)⟩,⟨Z999,Z3878,Z999,Z999⟩,⟨Z1768,(R Z5187 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2500 49),Z6594,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3270,(R Z7750 u92 92),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R Z4759 u72 72) u78 78),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u109 Z1930 109),(R Z5431 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,Z6837,Z2664,Z2664⟩⟩,⟨⟨Z485,Z3493,Z485,Z485⟩,⟨Z1368,(R Z4905 u78 78),Z1368,Z1368⟩,⟨Z2061,(R Z5757 u96 96),Z2061,Z2061⟩,⟨(R Z2811 u23 23),(R Z6995 u92 92),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u16 Z781 16),Z3707,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1531,(R (R Z5078 u78 78) u96 96),Z1531,Z1531⟩,⟨(R u43 Z2243 43),(R Z6062 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2965,Z7258,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z87,Z3173,(R Z7591 u92 92),Z87⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4030 u72 72) u112 112),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u107 Z1815 107),(R Z5263 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6686,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3292,Z7775,(R (R Z295 u72 72) u78 78)⟩,⟨Z1296,(R Z4783 u72 72),Z1296,Z1296⟩,⟨Z1969,(R (R Z5494 u22 22) u112 112),Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6855,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3555,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1417,(R Z4932 u112 112),Z1417,Z1417⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5783 u96 96),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2840,Z7022,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3759,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5124 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2301 45),Z6306,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,Z7402,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z153,Z3200,(R Z7692 u92 92),Z153⟩,⟨(R u88 Z1125 88),(R (R Z4350 u22 22) u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,(R Z5316 u22 22),Z1860,Z1860⟩,⟨(R u113 Z2557 113),Z6739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3325,Z7793,(R u87 Z346 87)⟩,⟨Z1317,(R Z4840 u72 72),Z1317,Z1317⟩,⟨Z1993,Z5628,Z1993,Z1993⟩,⟨Z2748,Z6883,Z2748,Z2748⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3598,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1435,Z4988,Z1435,Z1435⟩,⟨Z2196,(R Z5828 u112 112),Z2196,Z2196⟩,⟨(R u88 Z2870 88),Z7126,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z921,Z3811,Z921,Z921⟩,⟨(R u87 Z1609 87),(R Z5147 u78 78),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2327 109),Z6422,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),Z7441,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3083,Z7474,(R u65 Z24 65)⟩,⟨Z970,Z3859,Z970,Z970⟩,⟨(R Z1647 u24 24),(R Z5170 u78 78),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6554 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3252,(R Z7733 u92 92),(R u1 Z195 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z4733 u72 72) u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1886,(R Z5392 u112 112),Z1886,Z1886⟩,⟨Z2646,Z6798,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z449 65),Z3412,Z7842,(R u65 Z449 65)⟩,⟨Z1352,(R (R Z4884 u72 72) u112 112),Z1352,Z1352⟩,⟨Z2049,Z5705,Z2049,Z2049⟩,⟨Z2779,Z6954,Z2779,Z2779⟩⟩,⟨⟨Z724,Z3656,Z724,Z724⟩,⟨Z1513,(R Z5064 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2230 107),(R Z5991 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z7200,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3137 109),Z7534,(R u1 Z44 1)⟩,⟨Z1009,Z3882,Z1009,Z1009⟩,⟨Z1772,(R Z5193 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z6606,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3274,(R Z7757 u92 92),Z256⟩,⟨Z1267,(R (R (R Z4763 u72 72) u78 78) u112 112),Z1267,Z1267⟩,⟨Z1944,(R Z5440 u22 22),Z1944,Z1944⟩,⟨Z2671,(R Z6842 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z499,Z3500,Z499,Z499⟩,⟨Z1385,(R Z4910 u78 78),Z1385,Z1385⟩,⟨Z2065,(R Z5764 u96 96),Z2065,Z2065⟩,⟨Z2816,(R Z6999 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z786 16),Z3713,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1540 u22 22),(R Z5086 u78 78),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u43 Z2248 43),Z6086,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2973,Z7263,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3181,Z7601,(R u1 Z100 1)⟩,⟨(R Z1068 u23 23),(R Z4084 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1828 107),(R Z5270 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z6712,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z3312 u96 96),Z7781,(R (R Z299 u72 72) u78 78)⟩,⟨Z1305,(R Z4796 u72 72),Z1305,Z1305⟩,⟨Z1975,(R Z5503 u22 22),Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3569,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1421,(R Z4942 u96 96),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5787 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2845,Z7028,Z2845,Z2845⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3763,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,(R Z5129 u78 78),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z6330,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z7410,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z162,Z3206,(R Z7696 u92 92),Z162⟩,⟨(R u88 Z1133 88),(R Z4474 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1866,(R Z5324 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R Z6754 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,Z3341,Z7804,Z357⟩,⟨Z1321,(R (R Z4849 u72 72) u96 96),Z1321,Z1321⟩,⟨Z2006,Z5650,Z2006,Z2006⟩,⟨(R Z2758 u22 22),Z6892,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3608,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1466,(R Z5002 u96 96),Z1466,Z1466⟩,⟨Z2203,Z5834,Z2203,Z2203⟩,⟨Z2874,Z7139,Z2874,Z2874⟩⟩,⟨⟨Z927,Z3818,Z927,Z927⟩,⟨(R u87 Z1613 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3042 107),(R Z7445 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3065,(R Z7451 u92 92),(R u1 Z4 1)⟩,⟨Z933,Z3826,Z933,Z933⟩,⟨(R u87 Z1618 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2336 45),Z6497,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z176,Z3211,Z7703,Z176⟩,⟨Z1138,(R (R Z4571 u96 96) u112 112),Z1138,Z1138⟩,⟨Z1874,(R Z5363 u96 96),Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z6780,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z3359,Z7818,Z366⟩,⟨Z1326,(R (R Z4862 u72 72) u96 96),Z1326,Z1326⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨Z2764,Z6900,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z657 109),Z3618,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1475,(R (R Z5016 u96 96) u112 112),Z1475,Z1475⟩,⟨(R u43 Z2213 43),(R Z5865 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2882 88),Z7146,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3100 u92 92),Z7482,(R u65 Z32 65)⟩,⟨Z986,Z3866,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z6570,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3263,(R Z7738 u92 92),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R (R Z4751 u72 72) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z1892 45),(R Z5409 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z6809,Z2651,Z2651⟩⟩,⟨⟨Z471,Z3452,Z471,Z471⟩,⟨Z1358,(R (R Z4897 u72 72) u112 112),Z1358,Z1358⟩,⟨Z2054,Z5726,Z2054,Z2054⟩,⟨Z2784,Z6970,Z2784,Z2784⟩⟩,⟨⟨(R Z773 u80 80),Z3674,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1519,(R Z5069 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2236 107),Z6008,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2947,Z7247,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3147 109),Z7552,(R u65 Z65 65)⟩,⟨Z1025,(R (R Z3978 u72 72) u78 78),Z1025,Z1025⟩,⟨Z1780,(R Z5218 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6646,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3279,(R Z7765 u92 92),(R Z270 u22 22)⟩,⟨Z1281,(R Z4768 u72 72),Z1281,Z1281⟩,⟨Z1956,(R Z5450 u22 22),Z1956,Z1956⟩,⟨Z2676,(R Z6847 u92 92),Z2676,Z2676⟩⟩,⟨⟨(R Z507 u78 78),Z3517,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1409 u92 92),(R Z4915 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2076,(R Z5776 u96 96),Z2076,Z2076⟩,⟨Z2827,Z7005,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z791 16),Z3733,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1550,(R (R Z5099 u22 22) u78 78),Z1550,Z1550⟩,⟨(R u107 Z2271 107),Z6206,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2982,Z7285,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3189,Z7619,(R u65 Z125 65)⟩,⟨Z1077,(R (R Z4150 u78 78) u96 96),Z1077,Z1077⟩,⟨Z1849,(R Z5275 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6723,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3317,Z7786,(R Z326 u23 23)⟩,⟨Z1310,(R (R (R Z4808 u22 22) u72 72) u112 112),Z1310,Z1310⟩,⟨Z1986,Z5606,Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6872,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,Z3582,Z565,Z565⟩,⟨Z1428,(R (R Z4956 u22 22) u96 96),Z1428,Z1428⟩,⟨Z2155,(R Z5807 u112 112),Z2155,Z2155⟩,⟨Z2854,Z7047,Z2854,Z2854⟩⟩,⟨⟨Z898,Z3793,Z898,Z898⟩,⟨Z1582,(R Z5135 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,Z7422,Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3074,Z7457,(R u1 Z12 1)⟩,⟨(R Z957 u23 23),Z3842,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1629,(R (R Z5160 u78 78) u112 112),Z1629,Z1629⟩,⟨(R u109 Z2360 109),Z6526,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3235,Z7713,(R Z188 u72 72)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4582 u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1878,(R (R Z5377 u96 96) u112 112),Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z6785,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3376,Z7826,Z406⟩,⟨Z1339,(R (R Z4866 u72 72) u96 96),Z1339,Z1339⟩,⟨Z2035,(R Z5669 u96 96),Z2035,Z2035⟩,⟨Z2771,Z6916,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z664 109),Z3633,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1493,Z5043,Z1493,Z1493⟩,⟨(R u43 Z2223 43),Z5869,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2887,Z7160,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3104 u92 92),Z7496,(R u1 Z37 1)⟩,⟨Z993,Z3875,Z993,Z993⟩,⟨Z1754,(R (R Z5184 u78 78) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6582,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3267,(R Z7746 u92 92),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z4756 u72 72) u78 78),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u109 Z1918 109),Z5414,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2659,(R Z6829 u92 92),Z2659,Z2659⟩⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,⟨Z1362,(R Z4901 u72 72),Z1362,Z1362⟩,⟨Z2058,(R Z5754 u96 96),Z2058,Z2058⟩,⟨Z2808,Z6991,Z2808,Z2808⟩⟩,⟨⟨(R u16 Z778 16),Z3682,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1525,(R (R Z5073 u22 22) u78 78),Z1525,Z1525⟩,⟨(R u107 Z2240 107),Z6046,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2960,(R Z7255 u92 92),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,(R Z7578 u92 92),(R u65 Z69 65)⟩,⟨(R u88 Z1034 88),(R (R Z4010 u72 72) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u43 Z1789 43),(R Z5248 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z6656,Z2522,Z2522⟩⟩,⟨⟨Z283,Z3283,Z7771,Z283⟩,⟨Z1287,(R (R Z4779 u72 72) u112 112),Z1287,Z1287⟩,⟨Z1964,(R (R Z5470 u22 22) u96 96),Z1964,Z1964⟩,⟨Z2680,Z6852,Z2680,Z2680⟩⟩,⟨⟨(R Z511 u78 78),Z3524,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,(R Z4919 u78 78),Z1414,Z1414⟩,⟨(R Z2096 u112 112),(R (R Z5780 u96 96) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u87 Z2832 87),Z7011,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u16 Z795 16),Z3739,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5116 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u107 Z2278 107),Z6227,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2986,Z7398,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3197,(R Z7688 u92 92),(R u65 Z130 65)⟩,⟨(R u88 Z1122 88),(R Z4174 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1856,(R Z5305 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6733,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3321,Z7790,(R u87 Z343 87)⟩,⟨Z1314,(R (R Z4828 u72 72) u96 96),Z1314,Z1314⟩,⟨Z1990,(R Z5614 u96 96),Z1990,Z1990⟩,⟨Z2734,Z6879,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z582 16),Z3593,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1432,(R Z4981 u96 96),Z1432,Z1432⟩,⟨Z2178,(R Z5818 u112 112),Z2178,Z2178⟩,⟨(R Z2865 u24 24),Z7086,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z907,Z3799,Z907,Z907⟩,⟨Z1591,(R (R Z5143 u78 78) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2324 109),(R Z6410 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3018 43),Z7438,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3078,Z7462,(R u65 Z21 65)⟩,⟨(R Z962 u23 23),Z3848,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u16 Z1637 16),(R (R Z5167 u78 78) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6542 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3242,Z7728,(R Z192 u72 72)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4702 u112 112),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1883,(R Z5381 u96 96),Z1883,Z1883⟩,⟨Z2637,Z6793,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z437 65),Z3388,Z7836,(R u65 Z437 65)⟩,⟨Z1343,(R Z4872 u72 72),Z1343,Z1343⟩,⟨Z2046,(R Z5698 u112 112),Z2046,Z2046⟩,⟨Z2776,Z6945,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z685 16),Z3641,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1503,(R Z5060 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2227 107),Z5978,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2911 49),Z7193,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3121 45),(R Z7526 u92 92),(R u1 Z41 1)⟩,⟨Z1003,Z3879,Z1003,Z1003⟩,⟨Z1769,(R Z5188 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2502 49),Z6597,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z244,Z3271,(R Z7753 u92 92),Z244⟩,⟨Z1254,(R (R Z4760 u72 72) u78 78),Z1254,Z1254⟩,⟨(R u109 Z1931 109),(R (R Z5433 u22 22) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,(R Z6839 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z488,Z3495,Z488,Z488⟩,⟨Z1369,(R (R Z4906 u22 22) u78 78),Z1369,Z1369⟩,⟨Z2062,(R Z5759 u96 96),Z2062,Z2062⟩,⟨(R Z2812 u23 23),(R Z6996 u92 92),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u16 Z783 16),Z3708,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1532,(R Z5080 u78 78),Z1532,Z1532⟩,⟨(R u43 Z2244 43),Z6066,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2968,Z7259,Z2968,Z2968⟩⟩⟩,⟨⟨⟨Z88,Z3176,(R Z7595 u92 92),Z88⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4032 u72 72) u112 112),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u107 Z1818 107),Z5267,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3295,Z7776,(R Z296 u72 72)⟩,⟨Z1301,(R (R Z4784 u22 22) u72 72),Z1301,Z1301⟩,⟨Z1970,(R (R Z5499 u22 22) u112 112),Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z6857,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3557,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1418,(R Z4937 u22 22),Z1418,Z1418⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5784 u96 96),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2841,Z7024,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3760,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1570 u78 78),(R Z5125 u78 78),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2309 45),Z6308,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2990,Z7403,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z158,Z3202,(R Z7693 u92 92),Z158⟩,⟨Z1128,(R (R Z4352 u22 22) u112 112),Z1128,Z1128⟩,⟨Z1862,(R (R Z5317 u22 22) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6740,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3326,Z7795,(R Z348 u72 72)⟩,⟨Z1318,(R Z4841 u72 72),Z1318,Z1318⟩,⟨Z1994,Z5630,Z1994,Z1994⟩,⟨Z2755,Z6886,Z2755,Z2755⟩⟩,⟨⟨(R Z613 u80 80),Z3599,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1436,(R Z4992 u96 96),Z1436,Z1436⟩,⟨Z2197,(R Z5830 u112 112),Z2197,Z2197⟩,⟨Z2871,(R Z7128 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z922,Z3813,Z922,Z922⟩,⟨Z1610,(R (R Z5148 u78 78) u96 96),Z1610,Z1610⟩,⟨(R u109 Z2328 109),Z6426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3035 107),Z7442,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3089,Z7475,(R u65 Z25 65)⟩,⟨(R u87 Z979 87),Z3860,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5173 u78 78) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6562 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3258,(R Z7734 u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4734 u72 72),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1887,Z5394,Z1887,Z1887⟩,⟨Z2647,Z6800,Z2647,Z2647⟩⟩,⟨⟨Z455,Z3413,Z7845,Z455⟩,⟨Z1353,(R (R Z4889 u72 72) u112 112),Z1353,Z1353⟩,⟨Z2050,(R (R Z5712 u96 96) u112 112),Z2050,Z2050⟩,⟨Z2780,Z6958,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z732 16),Z3658,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1514,(R Z5065 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2232 107),(R Z5992 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),Z7201,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3139 109),Z7535,(R u1 Z45 1)⟩,⟨(R u88 Z1016 88),Z3883,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1774,(R Z5198 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6630,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3275,(R Z7758 u92 92),Z262⟩,⟨Z1275,(R (R Z4764 u72 72) u78 78),Z1275,Z1275⟩,⟨Z1947,(R Z5441 u22 22),Z1947,Z1947⟩,⟨Z2672,(R Z6843 u92 92),Z2672,Z2672⟩⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨Z1400,(R (R Z4911 u78 78) u96 96),Z1400,Z1400⟩,⟨Z2066,(R Z5766 u96 96),Z2066,Z2066⟩,⟨Z2818,(R Z7000 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z787 16),Z3715,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1541 u22 22),(R Z5087 u78 78),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u43 Z2249 43),Z6094,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2975,Z7264,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3182,Z7604,(R u65 Z115 65)⟩,⟨(R u87 Z1070 87),(R (R Z4130 u22 22) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1830 107),(R Z5271 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),Z6716,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,(R (R Z3313 u96 96) u112 112),Z7782,Z300⟩,⟨Z1306,(R Z4797 u72 72),Z1306,Z1306⟩,⟨Z1980,(R Z5504 u22 22),Z1980,Z1980⟩,⟨(R u113 Z2712 113),Z6868,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1422,Z4946,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5788 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,Z7029,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3765,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,(R Z5130 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z6342,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,Z7412,Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z163,Z3207,Z7697,Z163⟩,⟨(R u88 Z1134 88),(R Z4514 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1867,(R Z5342 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3351,Z7805,(R u16 Z358 16)⟩,⟨Z1322,(R (R Z4854 u72 72) u112 112),Z1322,Z1322⟩,⟨Z2017,(R Z5653 u96 96),Z2017,Z2017⟩,⟨(R Z2759 u22 22),Z6893,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3613,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1467,(R Z5007 u112 112),Z1467,Z1467⟩,⟨Z2204,(R Z5854 u112 112),Z2204,Z2204⟩,⟨(R u88 Z2875 88),Z7140,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z929,Z3820,Z929,Z929⟩,⟨Z1614,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1614,Z1614⟩,⟨(R u45 Z2332 45),Z6442,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3044 107),(R Z7447 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3067,(R Z7452 u92 92),(R u1 Z5 1)⟩,⟨Z934,Z3828,Z934,Z934⟩,⟨(R Z1621 u96 96),(R Z5157 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2337 45),Z6498,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z181,Z3220,Z7704,Z181⟩,⟨Z1140,(R (R Z4572 u96 96) u112 112),Z1140,Z1140⟩,⟨Z1875,(R Z5373 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2612 113),Z6782,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3372,Z7822,(R u16 Z368 16)⟩,⟨Z1327,(R (R (R Z4863 u72 72) u96 96) u112 112),Z1327,Z1327⟩,⟨Z2028,(R Z5663 u96 96),Z2028,Z2028⟩,⟨Z2768,Z6908,Z2768,Z2768⟩⟩,⟨⟨(R u109 Z659 109),Z3619,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z5017 u96 96),Z1477,Z1477⟩,⟨(R u43 Z2214 43),(R Z5866 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2884 88),Z7151,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3101 u92 92),Z7484,(R u65 Z34 65)⟩,⟨Z989,Z3868,Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z6574,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3264,(R Z7739 u92 92),(R u65 Z225 65)⟩,⟨(R u87 Z1193 87),(R (R Z4752 u72 72) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z1898 45),(R Z5410 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,Z6812,Z2652,Z2652⟩⟩,⟨⟨Z475,Z3456,Z475,Z475⟩,⟨(R Z1359 u92 92),(R Z4898 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2055,(R Z5744 u112 112),Z2055,Z2055⟩,⟨Z2786,(R Z6982 u92 92),Z2786,Z2786⟩⟩,⟨⟨(R Z774 u80 80),Z3675,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1520,(R Z5070 u78 78),Z1520,Z1520⟩,⟨(R u107 Z2237 107),Z6014,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2949,(R Z7248 u92 92),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3150 109),Z7553,(R u65 Z66 65)⟩,⟨(R u88 Z1027 88),(R (R Z3980 u72 72) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1781,(R Z5237 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z6650,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3280,(R Z7768 u92 92),(R Z271 u22 22)⟩,⟨Z1283,(R Z4771 u72 72),Z1283,Z1283⟩,⟨Z1959,(R (R Z5454 u22 22) u96 96),Z1959,Z1959⟩,⟨Z2677,Z6849,Z2677,Z2677⟩⟩,⟨⟨(R Z508 u78 78),Z3519,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z4916 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2078,(R Z5777 u96 96),Z2078,Z2078⟩,⟨(R u87 Z2828 87),Z7006,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u16 Z792 16),Z3735,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1552,(R (R Z5100 u22 22) u78 78),Z1552,Z1552⟩,⟨(R u107 Z2272 107),Z6214,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2983,Z7286,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3191,Z7620,(R u65 Z126 65)⟩,⟨(R u87 Z1082 87),(R (R Z4152 u78 78) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1850,(R Z5276 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6725,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3318,Z7787,(R u87 Z340 87)⟩,⟨Z1311,(R (R Z4811 u22 22) u72 72),Z1311,Z1311⟩,⟨Z1987,(R Z5611 u96 96),Z1987,Z1987⟩,⟨(R u113 Z2720 113),Z6873,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3585,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1429,(R (R Z4961 u22 22) u112 112),Z1429,Z1429⟩,⟨Z2175,(R Z5809 u112 112),Z2175,Z2175⟩,⟨Z2857,Z7071,Z2857,Z2857⟩⟩,⟨⟨(R Z904 u22 22),Z3794,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1584,(R Z5136 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6374,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R Z7434 u92 92),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3075,Z7458,(R u1 Z18 1)⟩,⟨(R Z958 u23 23),Z3843,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u16 Z1631 16),(R Z5161 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 Z2361 109),Z6528,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3237,Z7722,(R Z189 u72 72)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4589,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1879,(R Z5378 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6787,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3378,Z7827,(R u1 Z414 1)⟩,⟨Z1340,(R (R Z4867 u72 72) u96 96),Z1340,Z1340⟩,⟨Z2041,(R Z5670 u96 96),Z2041,Z2041⟩,⟨Z2772,Z6935,Z2772,Z2772⟩⟩,⟨⟨Z679,Z3635,Z679,Z679⟩,⟨Z1497,Z5046,Z1497,Z1497⟩,⟨(R u43 Z2224 43),Z5870,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,Z7166,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3105,Z7520,(R u1 Z38 1)⟩,⟨Z997,Z3876,Z997,Z997⟩,⟨Z1755,(R (R Z5185 u78 78) u112 112),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6586,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3268,(R Z7748 u92 92),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z4757 u72 72) u78 78),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u109 Z1924 109),Z5415,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,Z6830,Z2662,Z2662⟩⟩,⟨⟨Z483,Z3489,Z483,Z483⟩,⟨Z1365,(R Z4902 u72 72),Z1365,Z1365⟩,⟨Z2059,(R Z5755 u96 96),Z2059,Z2059⟩,⟨(R Z2809 u23 23),(R Z6992 u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u16 Z779 16),Z3683,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1526,(R Z5076 u78 78),Z1526,Z1526⟩,⟨(R u107 Z2241 107),Z6050,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2962,(R Z7256 u92 92),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3169,Z7586,(R u65 Z70 65)⟩,⟨(R Z1039 u92 92),(R (R Z4011 u72 72) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z1792 43),Z5257,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z292,Z3284,Z7772,Z292⟩,⟨Z1292,(R Z4780 u72 72),Z1292,Z1292⟩,⟨Z1965,(R (R Z5472 u22 22) u96 96),Z1965,Z1965⟩,⟨Z2681,Z6853,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),Z3525,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1415,(R Z4920 u78 78),Z1415,Z1415⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z5781 u96 96) u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u87 Z2833 87),Z7015,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 Z796 16),Z3756,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1567 u96 96),(R (R Z5117 u78 78) u96 96),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u45 Z2299 45),Z6230,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,Z7400,Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z139,Z3198,(R Z7689 u92 92),Z139⟩,⟨(R u88 Z1123 88),(R Z4182 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1858,(R Z5314 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6734,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z344,Z3322,Z7791,Z344⟩,⟨Z1315,(R (R Z4833 u72 72) u112 112),Z1315,Z1315⟩,⟨Z1991,(R Z5615 u96 96),Z1991,Z1991⟩,⟨Z2736,Z6880,Z2736,Z2736⟩⟩,⟨⟨Z593,Z3595,Z593,Z593⟩,⟨Z1433,Z4985,Z1433,Z1433⟩,⟨Z2180,(R Z5823 u112 112),Z2180,Z2180⟩,⟨(R Z2866 u24 24),Z7089,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z908 u22 22),Z3800,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1593 u23 23),(R Z5145 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),Z7439,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3079,Z7463,(R u65 Z22 65)⟩,⟨(R u87 Z967 87),Z3854,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1638,(R Z5168 u78 78),Z1638,Z1638⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6546 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3244,Z7729,(R Z193 u72 72)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4714,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1884,(R Z5385 u112 112),Z1884,Z1884⟩,⟨Z2643,(R Z6796 u92 92),Z2643,Z2643⟩⟩,⟨⟨(R u65 Z440 65),Z3395,Z7839,(R u65 Z440 65)⟩,⟨Z1350,(R (R Z4878 u72 72) u112 112),Z1350,Z1350⟩,⟨Z2047,(R Z5699 u112 112),Z2047,Z2047⟩,⟨Z2777,Z6950,Z2777,Z2777⟩⟩,⟨⟨Z688,Z3653,Z688,Z688⟩,⟨Z1504,(R Z5061 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2228 107),(R Z5989 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),Z7196,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3125 45),(R Z7530 u92 92),(R u1 Z42 1)⟩,⟨Z1004,Z3880,Z1004,Z1004⟩,⟨Z1770,(R Z5190 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6598,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3272,(R Z7754 u92 92),Z247⟩,⟨Z1255,(R (R Z4761 u72 72) u78 78),Z1255,Z1255⟩,⟨Z1939,(R Z5435 u22 22),Z1939,Z1939⟩,⟨Z2668,(R Z6840 u92 92),Z2668,Z2668⟩⟩,⟨⟨Z489,Z3496,Z489,Z489⟩,⟨Z1371,(R Z4908 u78 78),Z1371,Z1371⟩,⟨Z2063,(R Z5760 u96 96),Z2063,Z2063⟩,⟨(R Z2813 u23 23),(R Z6997 u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u16 Z784 16),Z3710,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1535,(R (R Z5083 u78 78) u112 112),Z1535,Z1535⟩,⟨(R u43 Z2245 43),Z6074,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2970,Z7260,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3178,(R Z7596 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4034 u72 72),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u107 Z1819 107),(R Z5268 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z6698,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3301,Z7777,(R (R Z297 u72 72) u78 78)⟩,⟨Z1302,(R (R Z4789 u72 72) u96 96),Z1302,Z1302⟩,⟨Z1972,(R (R Z5500 u22 22) u112 112),Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z6858,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3559,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,Z4939,Z1419,Z1419⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5785 u96 96),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2842,Z7026,Z2842,Z2842⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3761,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5127 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2312 45),(R Z6310 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z7405,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z159,Z3203,(R Z7694 u92 92),Z159⟩,⟨Z1130,(R Z4362 u22 22),Z1130,Z1130⟩,⟨Z1863,(R Z5319 u22 22),Z1863,Z1863⟩,⟨Z2574,Z6742,Z2574,Z2574⟩⟩,⟨⟨Z354,Z3328,Z7796,Z354⟩,⟨Z1319,(R (R Z4844 u72 72) u112 112),Z1319,Z1319⟩,⟨Z1995,(R Z5644 u112 112),Z1995,Z1995⟩,⟨(R Z2756 u22 22),Z6887,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3601,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1437,(R Z4997 u112 112),Z1437,Z1437⟩,⟨Z2201,(R Z5831 u112 112),Z2201,Z2201⟩,⟨Z2872,(R Z7131 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z924,Z3816,Z924,Z924⟩,⟨Z1611,(R (R Z5149 u78 78) u96 96),Z1611,Z1611⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨(R u107 Z3037 107),Z7443,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3092,Z7477,(R u65 Z26 65)⟩,⟨(R u87 Z980 87),Z3861,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5174 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6564 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3260,(R Z7735 u92 92),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R (R Z4741 u72 72) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,(R Z5398 u112 112),Z1888,Z1888⟩,⟨Z2648,Z6801,Z2648,Z2648⟩⟩,⟨⟨Z459,Z3415,Z7848,Z459⟩,⟨(R Z1354 u92 92),(R (R Z4894 u72 72) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2051,(R Z5714 u96 96),Z2051,Z2051⟩,⟨Z2781,Z6962,Z2781,Z2781⟩⟩,⟨⟨Z750,Z3665,Z750,Z750⟩,⟨Z1516,(R Z5066 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2233 107),Z6005,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z7238 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3141 109),Z7536,(R u65 Z62 65)⟩,⟨Z1019,Z3884,Z1019,Z1019⟩,⟨Z1775,(R Z5203 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6634,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3276,(R Z7761 u92 92),Z265⟩,⟨Z1276,(R (R Z4765 u72 72) u78 78),Z1276,Z1276⟩,⟨Z1949,(R Z5442 u22 22),Z1949,Z1949⟩,⟨Z2673,(R Z6844 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z501,Z3503,Z501,Z501⟩,⟨Z1401,(R Z4912 u78 78),Z1401,Z1401⟩,⟨Z2067,(R (R Z5769 u96 96) u112 112),Z2067,Z2067⟩,⟨Z2821,Z7002,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z788 16),Z3716,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1542,(R (R (R Z5092 u22 22) u78 78) u96 96),Z1542,Z1542⟩,⟨(R u43 Z2250 43),Z6118,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2976,Z7278,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3185,Z7611,(R u65 Z116 65)⟩,⟨(R u87 Z1071 87),(R (R Z4132 u22 22) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,(R (R Z5272 u96 96) u112 112),Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6717,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,(R (R Z3314 u96 96) u112 112),Z7783,Z309⟩,⟨Z1307,(R Z4798 u72 72),Z1307,Z1307⟩,⟨Z1981,(R Z5506 u22 22),Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3574,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1423,Z4949,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5791 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2848,Z7030,Z2848,Z2848⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3769,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,(R Z5132 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z6344,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,(R Z7413 u92 92),Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z164,Z3208,Z7699,Z164⟩,⟨(R u88 Z1135 88),Z4546,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1869,Z5352,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3352,Z7806,Z360⟩,⟨Z1323,(R (R Z4859 u72 72) u96 96),Z1323,Z1323⟩,⟨Z2018,Z5655,Z2018,Z2018⟩,⟨(R Z2760 u22 22),Z6895,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z618,Z3614,Z618,Z618⟩,⟨Z1468,(R Z5012 u96 96),Z1468,Z1468⟩,⟨Z2205,Z5861,Z2205,Z2205⟩,⟨(R u88 Z2876 88),Z7141,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z930,Z3821,Z930,Z930⟩,⟨(R u87 Z1615 87),(R (R Z5153 u78 78) u96 96),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2333 45),Z6446,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3045 107),(R Z7448 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3070,Z7455,(R u1 Z8 1)⟩,⟨Z936,Z3829,Z936,Z936⟩,⟨Z1626,(R Z5158 u78 78),Z1626,Z1626⟩,⟨(R u45 Z2338 45),Z6506,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3232,Z7706,Z182⟩,⟨Z1146,(R Z4574 u96 96),Z1146,Z1146⟩,⟨Z1876,(R Z5374 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R Z6783 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3373,Z7823,(R u16 Z371 16)⟩,⟨Z1330,(R (R Z4864 u72 72) u96 96),Z1330,Z1330⟩,⟨Z2029,(R Z5664 u96 96),Z2029,Z2029⟩,⟨Z2769,Z6911,Z2769,Z2769⟩⟩,⟨⟨(R u109 Z660 109),Z3620,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1489,(R Z5018 u96 96),Z1489,Z1489⟩,⟨(R u43 Z2217 43),(R Z5867 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u88 Z2885 88),Z7158,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨Z35,(R Z3102 u92 92),Z7485,Z35⟩,⟨Z991,Z3873,Z991,Z991⟩,⟨Z1731,(R Z5181 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2492 49),Z6577,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3265,(R Z7740 u92 92),(R u65 Z226 65)⟩,⟨(R u87 Z1200 87),(R (R (R Z4753 u22 22) u72 72) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z1899 45),(R Z5411 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2653,Z6813,Z2653,Z2653⟩⟩,⟨⟨Z477,Z3458,Z477,Z477⟩,⟨Z1360,(R Z4899 u72 72),Z1360,Z1360⟩,⟨Z2056,(R Z5745 u112 112),Z2056,Z2056⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩,⟨⟨(R Z775 u80 80),Z3677,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1522,(R Z5071 u78 78),Z1522,Z1522⟩,⟨(R u107 Z2238 107),Z6026,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R Z7251 u92 92),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3151 109),Z7555,(R u65 Z67 65)⟩,⟨(R u88 Z1028 88),(R Z3986 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1782,(R Z5242 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6653,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3281,Z7769,(R Z272 u22 22)⟩,⟨Z1284,(R Z4772 u72 72),Z1284,Z1284⟩,⟨Z1960,(R Z5460 u22 22),Z1960,Z1960⟩,⟨Z2678,Z6850,Z2678,Z2678⟩⟩,⟨⟨Z509,Z3521,Z509,Z509⟩,⟨(R Z1411 u92 92),(R Z4917 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2081,(R Z5778 u96 96),Z2081,Z2081⟩,⟨Z2830,Z7008,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z793 16),Z3737,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1554,(R (R Z5101 u22 22) u78 78),Z1554,Z1554⟩,⟨(R u107 Z2276 107),Z6218,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,Z7288,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3195,Z7622,(R u65 Z127 65)⟩,⟨(R u87 Z1083 87),(R (R Z4170 u78 78) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1851,Z5286,Z1851,Z1851⟩,⟨(R u113 Z2552 113),Z6726,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3319,Z7788,Z341⟩,⟨Z1312,(R Z4826 u72 72),Z1312,Z1312⟩,⟨Z1988,(R (R Z5612 u96 96) u112 112),Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z6876,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3589,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1430,(R Z4962 u22 22),Z1430,Z1430⟩,⟨Z2176,(R Z5810 u112 112),Z2176,Z2176⟩,⟨Z2861,Z7073,Z2861,Z2861⟩⟩,⟨⟨(R Z905 u22 22),Z3795,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1585,(R Z5137 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3005 43),Z7435,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3076,Z7459,(R u65 Z19 65)⟩,⟨(R Z959 u23 23),Z3845,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1632,(R Z5165 u78 78),Z1632,Z1632⟩,⟨(R u109 Z2363 109),Z6532,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3239,Z7723,(R Z190 u72 72)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4630 u112 112),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1880,(R Z5379 u96 96),Z1880,Z1880⟩,⟨Z2626,Z6788,Z2626,Z2626⟩⟩,⟨⟨Z429,Z3380,Z7833,Z429⟩,⟨Z1341,(R Z4868 u72 72),Z1341,Z1341⟩,⟨Z2043,(R Z5671 u96 96),Z2043,Z2043⟩,⟨Z2774,Z6937,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z682 16),Z3637,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1498,(R Z5049 u112 112),Z1498,Z1498⟩,⟨(R u43 Z2225 43),Z5871,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2898 49),Z7191,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z3108 45),(R Z7522 u92 92),(R u1 Z39 1)⟩,⟨Z998,Z3877,Z998,Z998⟩,⟨Z1756,(R (R Z5186 u78 78) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6588,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3269,(R Z7749 u92 92),(R u65 Z237 65)⟩,⟨(R u88 Z1240 88),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z1925 109),Z5417,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨Z484,Z3491,Z484,Z484⟩,⟨Z1366,(R Z4904 u78 78),Z1366,Z1366⟩,⟨Z2060,(R (R Z5756 u96 96) u112 112),Z2060,Z2060⟩,⟨(R Z2810 u23 23),(R Z6994 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u16 Z780 16),Z3684,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1529,(R Z5077 u78 78),Z1529,Z1529⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨Z2963,Z7257,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3171,Z7587,(R u65 Z71 65)⟩,⟨Z1042,(R (R Z4012 u72 72) u96 96),Z1042,Z1042⟩,⟨(R u43 Z1793 43),(R Z5258 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2524 49),Z6674,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3291,Z7774,(R (R Z294 u72 72) u78 78)⟩,⟨Z1293,(R Z4782 u72 72),Z1293,Z1293⟩,⟨Z1966,(R Z5485 u22 22),Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6854,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3553,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1416,(R Z4927 u96 96),Z1416,Z1416⟩,⟨(R Z2098 u72 72),(R (R Z5782 u96 96) u112 112),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2834,Z7017,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z797 16),Z3758,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5122 u78 78) u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2300 45),Z6298,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2988,(R Z7401 u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z141,Z3199,(R Z7691 u92 92),Z141⟩,⟨(R u88 Z1124 88),(R Z4214 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1859,(R Z5315 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6738 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3324,Z7792,(R u87 Z345 87)⟩,⟨Z1316,(R (R Z4839 u72 72) u96 96),Z1316,Z1316⟩,⟨Z1992,Z5622,Z1992,Z1992⟩,⟨Z2745,Z6882,Z2745,Z2745⟩⟩,⟨⟨Z606,Z3596,Z606,Z606⟩,⟨Z1434,(R Z4986 u112 112),Z1434,Z1434⟩,⟨Z2195,Z5827,Z2195,Z2195⟩,⟨Z2867,Z7101,Z2867,Z2867⟩⟩,⟨⟨Z920,Z3810,Z920,Z920⟩,⟨(R Z1594 u23 23),(R Z5146 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2326 109),Z6418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3031 107),Z7440,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3080,Z7466,(R u65 Z23 65)⟩,⟨(R u87 Z969 87),Z3858,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u16 Z1641 16),(R Z5169 u78 78),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z194,Z3246,Z7732,Z194⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4718,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1885,Z5387,Z1885,Z1885⟩,⟨Z2645,Z6797,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z446 65),Z3410,Z7841,(R u65 Z446 65)⟩,⟨Z1351,(R Z4879 u72 72),Z1351,Z1351⟩,⟨Z2048,(R Z5700 u112 112),Z2048,Z2048⟩,⟨Z2778,Z6953,Z2778,Z2778⟩⟩,⟨⟨Z696,Z3654,Z696,Z696⟩,⟨Z1509,(R (R Z5063 u78 78) u96 96),Z1509,Z1509⟩,⟨(R u107 Z2229 107),(R Z5990 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),Z7197,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3134 109),Z7533,(R u1 Z43 1)⟩,⟨Z1005,Z3881,Z1005,Z1005⟩,⟨Z1771,(R Z5191 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6602,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z251,Z3273,(R Z7755 u92 92),Z251⟩,⟨Z1258,(R (R Z4762 u72 72) u78 78),Z1258,Z1258⟩,⟨Z1943,(R Z5439 u22 22),Z1943,Z1943⟩,⟨Z2669,(R Z6841 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1383,(R Z4909 u78 78),Z1383,Z1383⟩,⟨Z2064,(R (R Z5763 u96 96) u112 112),Z2064,Z2064⟩,⟨Z2815,(R Z6998 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z785 16),Z3712,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1538,(R Z5085 u78 78),Z1538,Z1538⟩,⟨(R u43 Z2247 43),Z6082,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2972,Z7261,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3179,Z7599,(R u1 Z91 1)⟩,⟨(R Z1067 u22 22),(R Z4082 u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1827 107),(R Z5269 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6710,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3311 u112 112),Z7778,(R Z298 u78 78)⟩,⟨Z1304,(R (R Z4794 u72 72) u112 112),Z1304,Z1304⟩,⟨Z1973,(R (R Z5501 u22 22) u112 112),Z1973,Z1973⟩,⟨(R u49 Z2700 49),Z6862,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3564,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1420,Z4940,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5786 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,Z7027,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3762,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,(R (R Z5128 u78 78) u96 96),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z6312 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,Z7406,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z160,Z3205,(R Z7695 u92 92),Z160⟩,⟨(R u88 Z1132 88),(R Z4364 u22 22),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1864,(R (R Z5322 u22 22) u112 112),Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6747,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3333,Z7803,(R u16 Z355 16)⟩,⟨Z1320,(R Z4845 u72 72),Z1320,Z1320⟩,⟨Z1996,(R Z5645 u112 112),Z1996,Z1996⟩,⟨(R Z2757 u22 22),Z6888,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z615 u92 92),Z3602,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1439,Z4999,Z1439,Z1439⟩,⟨Z2202,Z5833,Z2202,Z2202⟩,⟨(R u88 Z2873 88),(R Z7132 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z926,Z3817,Z926,Z926⟩,⟨(R u87 Z1612 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),(R Z7444 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3095,Z7478,(R u65 Z28 65)⟩,⟨(R u87 Z981 87),Z3862,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5175 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u16 Z2455 16),(R Z6566 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u1 Z211 1),Z3261,(R Z7736 u92 92),(R u1 Z211 1)⟩,⟨(R u87 Z1188 87),(R (R Z4746 u72 72) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1889,Z5405,Z1889,Z1889⟩,⟨Z2649,Z6805,Z2649,Z2649⟩⟩,⟨⟨Z466,Z3417,Z7851,Z466⟩,⟨(R Z1355 u92 92),(R (R Z4895 u72 72) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2052,(R Z5715 u96 96),Z2052,Z2052⟩,⟨Z2782,Z6965,Z2782,Z2782⟩⟩,⟨⟨Z764,Z3671,Z764,Z764⟩,⟨Z1517,(R Z5067 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2234 107),Z6006,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,Z7239,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3143 109),Z7538,(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),Z3885,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1778,(R Z5209 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3277,(R Z7762 u92 92),(R Z268 u22 22)⟩,⟨Z1278,(R (R Z4766 u72 72) u78 78),Z1278,Z1278⟩,⟨Z1953,(R (R Z5444 u22 22) u96 96),Z1953,Z1953⟩,⟨Z2674,(R Z6845 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z505,Z3505,Z505,Z505⟩,⟨(R Z1407 u92 92),(R Z4913 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2068,(R Z5770 u96 96),Z2068,Z2068⟩,⟨(R u87 Z2822 87),Z7003,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u16 Z789 16),Z3719,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1544 u22 22),(R (R Z5094 u22 22) u78 78),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u43 Z2252 43),Z6182,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2978,Z7281,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3186,Z7613,(R u65 Z117 65)⟩,⟨(R u87 Z1072 87),(R Z4143 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,(R Z5273 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6721 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z3315 u96 96) u112 112),Z7784,(R Z321 u23 23)⟩,⟨Z1308,(R (R Z4802 u22 22) u72 72),Z1308,Z1308⟩,⟨Z1982,(R Z5598 u96 96),Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3575,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1424,(R Z4953 u22 22),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2851,Z7033,Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,(R (R Z5133 u78 78) u112 112),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6348,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2996,Z7418,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z165,Z3209,Z7701,Z165⟩,⟨(R u88 Z1136 88),(R (R Z4569 u96 96) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1870,(R Z5353 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6759,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3353,Z7807,(R u16 Z362 16)⟩,⟨Z1324,(R (R Z4860 u72 72) u96 96),Z1324,Z1324⟩,⟨Z2020,(R Z5658 u112 112),Z2020,Z2020⟩,⟨Z2762,Z6896,Z2762,Z2762⟩⟩,⟨⟨(R u45 Z628 45),Z3615,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1471,(R Z5013 u96 96),Z1471,Z1471⟩,⟨Z2206,(R Z5863 u112 112),Z2206,Z2206⟩,⟨(R u88 Z2879 88),Z7142,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z931,Z3823,Z931,Z931⟩,⟨(R u87 Z1616 87),(R (R Z5154 u78 78) u96 96),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),(R Z6494 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,(R Z7449 u92 92),Z3052,Z3052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35234 ok35234)
