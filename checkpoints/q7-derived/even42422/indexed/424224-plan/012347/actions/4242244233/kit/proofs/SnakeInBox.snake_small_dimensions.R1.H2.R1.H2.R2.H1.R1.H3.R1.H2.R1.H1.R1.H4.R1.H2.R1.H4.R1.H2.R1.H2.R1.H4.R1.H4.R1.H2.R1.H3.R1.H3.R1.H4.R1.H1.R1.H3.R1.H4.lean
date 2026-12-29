import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32028 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198921) (lf 7330466055086116) (lf 3589)) (node (lf 8034429470852228) (lf 7188076613873680) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 50163359) (lf 8458014432464926) (lf 50163359) (lf 50163359)) (node (lf 62245573) (lf 14525360274492) (lf 62245573) (lf 62245573))) (node (node (lf 4758337233296296964) (lf 211265) (lf 8316591358901290) (lf 4758337233296296964)) (node (lf 31859235493) (lf 8949631693648912) (lf 31859235493) (lf 31859235493)) (node (lf 14320680929416) (lf 8880228779724844) (lf 14320680929416) (lf 14320680929416)) (node (lf 34019330733) (lf 8314800089090056) (lf 34019330733) (lf 34019330733))) (node (node (lf 6581131785) (lf 219505) (lf 8601229849581628) (lf 6581131785)) (node (lf 8527149196461202) (lf 7261744967225368) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 54893257) (lf 8882979437862970) (lf 54893257) (lf 54893257)) (node (lf 9023792654438608) (lf 15962810099724) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 78361) (lf 27691621404) (lf 78361) (lf 78361)) (node (lf 16524273195) (lf 14592978742300) (lf 16524273195) (lf 16524273195)) (node (lf 104091) (lf 14523739169812) (lf 104091) (lf 104091)) (node (lf 65918651) (lf 6626088460504078) (lf 65918651) (lf 65918651)))) (node (node (node (lf 99975) (lf 205077) (lf 8175853064191012) (lf 99975)) (node (lf 14103629321) (lf 16512031143952) (lf 14103629321) (lf 14103629321)) (node (lf 101059) (lf 8954169058195486) (lf 101059) (lf 101059)) (node (lf 8671741968485542) (lf 15971289976900) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11279883) (lf 211277) (lf 8597929704060976) (lf 11279883)) (node (lf 62743183) (lf 8953342545420304) (lf 62743183) (lf 62743183)) (node (lf 14651005453) (lf 7190417907938356) (lf 14651005453) (lf 14651005453)) (node (lf 63299279) (lf 8174474916549640) (lf 63299279) (lf 63299279))) (node (node (lf 14317311564936) (lf 210303) (lf 9023582441102416) (lf 14317311564936)) (node (lf 47539877) (lf 8953343619162136) (lf 47539877) (lf 47539877)) (node (lf 108179) (lf 8953351672225876) (lf 108179) (lf 108179)) (node (lf 16807930421) (lf 12117457523724) (lf 16807930421) (lf 16807930421))) (node (node (lf 49100435) (lf 13425303909406) (lf 49100435) (lf 49100435)) (node (lf 8809175004828826) (lf 17481623703580) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 48719) (lf 14526159292452) (lf 48719) (lf 48719)) (node (lf 34021431997) (lf 7331425174977550) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 18098693) (lf 208167) (lf 6626778876502054) (lf 18098693)) (node (lf 61699755) (lf 12801165250576) (lf 61699755) (lf 61699755)) (node (lf 8036632260609156) (lf 14043757704232) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29153899) (lf 17623916806252) (lf 29153899) (lf 29153899))) (node (node (lf 4830534739116168196) (lf 214359) (lf 8600953361059888) (lf 4830534739116168196)) (node (lf 90673) (lf 6344065068055576) (lf 90673) (lf 90673)) (node (lf 14919441935) (lf 8954172010985524) (lf 14919441935) (lf 14919441935)) (node (lf 15195230801) (lf 8175711867140104) (lf 15195230801) (lf 15195230801))) (node (node (lf 11422413333) (lf 13424763366416) (lf 11422413333) (lf 11422413333)) (node (lf 8470160935) (lf 24441802780) (lf 8470160935) (lf 8470160935)) (node (lf 45639) (lf 15971274248200) (lf 45639) (lf 45639)) (node (lf 33353271) (lf 12943168136204) (lf 33353271) (lf 33353271))) (node (node (lf 25543126158) (lf 16518894641206) (lf 25543126158) (lf 25543126158)) (node (lf 32799277) (lf 11840967954462) (lf 32799277) (lf 32799277)) (node (lf 54851) (lf 16795915839526) (lf 54851) (lf 54851)) (node (lf 9024756340350142) (lf 8174888844025876) (lf 9024756340350142) (lf 9024756340350142)))) (node (node (node (lf 52236935) (lf 207155) (lf 8389845784776742) (lf 52236935)) (node (lf 8200149517) (lf 7260369503938576) (lf 8200149517) (lf 8200149517)) (node (lf 5912387943877872708) (lf 7190004517333036) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16805841485) (lf 6694807132445704) (lf 16805841485) (lf 16805841485))) (node (node (lf 41754251) (lf 209257) (lf 9020281221839932) (lf 41754251)) (node (lf 91699) (lf 7259820821862424) (lf 91699) (lf 91699)) (node (lf 10892384785) (lf 8458429970553910) (lf 10892384785) (lf 10892384785)) (node (lf 34557255401) (lf 9023160460562440) (lf 34557255401) (lf 34557255401))) (node (node (lf 14592727393412) (lf 16518886776856) (lf 14592727393412) (lf 14592727393412)) (node (lf 25683650215) (lf 16515789248540) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 32804497420) (lf 23374361) (lf 23374361)) (node (lf 131829) (lf 16245742149644) (lf 131829) (lf 131829))) (node (node (lf 84517) (lf 17482447125582) (lf 84517) (lf 84517)) (node (lf 16545335) (lf 8948671500015646) (lf 16545335) (lf 16545335)) (node (lf 117349) (lf 14527773057072) (lf 117349) (lf 117349)) (node (lf 131837) (lf 6626091413294116) (lf 131837) (lf 131837))))) (node (node (node (node (lf 5639) (lf 198925) (lf 9019315927932964) (lf 5639)) (node (lf 10351220159693830) (lf 8876926486720528) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17480431529118) (lf 8458289310373918) (lf 17480431529118) (lf 17480431529118)) (node (lf 60132005) (lf 15971287879740) (lf 60132005) (lf 60132005))) (node (node (lf 27015844487) (lf 220481) (lf 9023439901874218) (lf 27015844487)) (node (lf 16243075668650) (lf 7262018771392528) (lf 16243075668650) (lf 16243075668650)) (node (lf 104011) (lf 8880503657633836) (lf 104011) (lf 104011)) (node (lf 8460567284127916) (lf 6203875186985992) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 10884489741) (lf 209269) (lf 9023992073611324) (lf 10884489741)) (node (lf 8201201189) (lf 7473126079240216) (lf 8201201189) (lf 8201201189)) (node (lf 54893201) (lf 8954174695340104) (lf 54893201) (lf 54893201)) (node (lf 9023792653377712) (lf 12116652214284) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 40185493) (lf 32241632796) (lf 40185493) (lf 40185493)) (node (lf 25685227179) (lf 13768878748700) (lf 25685227179) (lf 25685227179)) (node (lf 24422989) (lf 14527765717012) (lf 24422989) (lf 24422989)) (node (lf 17346914877) (lf 6274931931766798) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 83603) (lf 211229) (lf 8177090014781476) (lf 83603)) (node (lf 14105727497) (lf 6062589015505936) (lf 14105727497) (lf 14105727497)) (node (lf 11428729413) (lf 14041878648872) (lf 11428729413) (lf 11428729413)) (node (lf 6489131342348980264) (lf 17620557430852) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 44906123) (lf 218445) (lf 8176266991667248) (lf 44906123)) (node (lf 50157199) (lf 11840162641944) (lf 50157199) (lf 50157199)) (node (lf 5984586550283113484) (lf 7262023603230772) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8953355324476622) (lf 7330462296989704) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 39660179) (lf 217471) (lf 9023585662327912) (lf 39660179)) (node (lf 32930883237) (lf 12390725860380) (lf 32930883237) (lf 32930883237)) (node (lf 15725791765) (lf 28355598344) (lf 15725791765) (lf 15725791765)) (node (lf 66448115) (lf 15965762901004) (lf 66448115) (lf 66448115))) (node (node (lf 7612941) (lf 16518888349726) (lf 7612941) (lf 7612941)) (node (lf 16021045) (lf 17344721098780) (lf 16021045) (lf 16021045)) (node (lf 67221712) (lf 16383598451748) (lf 67221712) (lf 67221712)) (node (lf 9024618900863164) (lf 8388193296097294) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 51712645) (lf 204075) (lf 8175028698899494) (lf 51712645)) (node (lf 8200149547) (lf 6345026066995216) (lf 8200149547) (lf 8200149547)) (node (lf 27041351) (lf 14595394670632) (lf 27041351) (lf 27041351)) (node (lf 65919723) (lf 9776422983688) (lf 65919723) (lf 65919723))) (node (node (lf 4830535840239196676) (lf 215387) (lf 9023440707180592) (lf 4830535840239196676)) (node (lf 12868113) (lf 7188490004479000) (lf 12868113) (lf 12868113)) (node (lf 6020121941324106766) (lf 8879268049220662) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17343763025) (lf 9020136803563528) (lf 17343763025) (lf 17343763025))) (node (node (lf 4974933052512019460) (lf 17343518406672) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 10915272581735462) (lf 27669319708) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 61011) (lf 17620541702152) (lf 61011) (lf 61011)) (node (lf 126647) (lf 14318905096204) (lf 126647) (lf 126647))) (node (node (lf 15889) (lf 14044994508858) (lf 15889) (lf 15889)) (node (lf 5696916990821685276) (lf 14177439076382) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 124645) (lf 14525087119402) (lf 124645) (lf 124645)) (node (lf 17557085609150) (lf 8597238751192084) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 43855495) (lf 213303) (lf 8174891796815914) (lf 43855495)) (node (lf 14645746213) (lf 8949219376785424) (lf 14645746213) (lf 14645746213)) (node (lf 5912387943877871624) (lf 6556823253969964) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6561611424266754092) (lf 6624850704607240) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 7258857692533894) (lf 207213) (lf 8387374836385852) (lf 7258857692533894)) (node (lf 15450533427) (lf 8456639237613592) (lf 15450533427) (lf 15450533427)) (node (lf 15187876425) (lf 8881054755629110) (lf 15187876425) (lf 15187876425)) (node (lf 34557255345) (lf 9023985094289416) (lf 34557255345) (lf 34557255345))) (node (node (lf 14433815) (lf 23128201244) (lf 14433815) (lf 14433815)) (node (lf 93877) (lf 12805997094940) (lf 93877) (lf 93877)) (node (lf 47643) (lf 14522663851022) (lf 47643) (lf 47643)) (node (lf 128635) (lf 16386402865164) (lf 128635) (lf 128635))) (node (node (lf 5263726381306497570) (lf 17487002139760) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33324599) (lf 6556821374921758) (lf 33324599) (lf 33324599)) (node (lf 27576869) (lf 16795918460976) (lf 27576869) (lf 27576869)) (node (lf 199555) (lf 8314941286140964) (lf 199555) (lf 199555))))) (node (node (node (node (lf 4650039322884967428) (lf 206093) (lf 6697971986495524) (lf 4650039322884967428)) (node (lf 60649127) (lf 11839088900112) (lf 60649127) (lf 60649127)) (node (lf 32305) (lf 8458426749328414) (lf 32305) (lf 32305)) (node (lf 27577895) (lf 16383604743228) (lf 27577895) (lf 27577895))) (node (node (lf 10464723799172) (lf 202053) (lf 8315767530480688) (lf 10464723799172)) (node (lf 50160299) (lf 7473262444452880) (lf 50160299) (lf 50160299)) (node (lf 53843595) (lf 8458840945240108) (lf 53843595) (lf 53843595)) (node (lf 122479) (lf 7329775102217224) (lf 122479) (lf 122479))) (node (node (lf 23794622089) (lf 201607) (lf 9023443391535172) (lf 23794622089)) (node (lf 15717393957) (lf 7473263518194712) (lf 15717393957) (lf 15717393957)) (node (lf 32401363601) (lf 8882981853782092) (lf 32401363601) (lf 32401363601)) (node (lf 64875251) (lf 14315683858444) (lf 64875251) (lf 64875251))) (node (node (lf 79387) (lf 33865660444) (lf 79387) (lf 79387)) (node (lf 25416263323) (lf 16517668303900) (lf 25416263323) (lf 25416263323)) (node (lf 24418845) (lf 16795911120916) (lf 24418845) (lf 24418845)) (node (lf 6849983639570143292) (lf 7330463102296078) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 3412485) (lf 204069) (lf 8319476771639332) (lf 3412485)) (node (lf 10492233063875594) (lf 7047751441333264) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5840189336935760900) (lf 14042952394792) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 32407670473) (lf 17620560576592) (lf 32407670473) (lf 32407670473))) (node (node (lf 6047406603) (lf 218447) (lf 9020691928090672) (lf 6047406603)) (node (lf 62750375) (lf 13764315330584) (lf 62750375) (lf 62750375)) (node (lf 31864494789) (lf 8950873476077620) (lf 31864494789) (lf 31864494789)) (node (lf 15195757137) (lf 9019312169836552) (lf 15195757137) (lf 15195757137))) (node (node (lf 47003283) (lf 13420736819216) (lf 47003283) (lf 47003283)) (node (lf 64322229) (lf 14039999593500) (lf 64322229) (lf 64322229)) (node (lf 6128983214008076308) (lf 14522125405192) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 66448085) (lf 12942899699724) (lf 66448085) (lf 66448085))) (node (node (lf 12489861645) (lf 26217568296) (lf 12489861645) (lf 12489861645)) (node (lf 8202775069) (lf 17344989535260) (lf 8202775069) (lf 8202775069)) (node (lf 131280) (lf 14523743888422) (lf 131280) (lf 131280)) (node (lf 130687) (lf 6274108103346196) (lf 130687) (lf 130687)))) (node (node (node (lf 69127) (lf 201009) (lf 8175715893671974) (lf 69127)) (node (lf 6051088909) (lf 7189451003418640) (lf 6051088909) (lf 6051088909)) (node (lf 52792967) (lf 14596199980072) (lf 52792967) (lf 52792967)) (node (lf 65918635) (lf 13074970449928) (lf 65918635) (lf 65918635))) (node (node (lf 9505142734590982) (lf 197987) (lf 8316454993688626) (lf 9505142734590982)) (node (lf 29647401) (lf 8877339877325848) (lf 29647401) (lf 29647401)) (node (lf 16383207118022) (lf 8880230121902134) (lf 16383207118022) (lf 16383207118022)) (node (lf 6633282059200667696) (lf 9020686559381512) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 28635900563) (lf 20418672664) (lf 28635900563) (lf 28635900563)) (node (lf 48064167) (lf 34124353564) (lf 48064167) (lf 48064167)) (node (lf 108231) (lf 28364526604) (lf 108231) (lf 108231)) (node (lf 66973367) (lf 16792815695884) (lf 66973367) (lf 66973367))) (node (node (lf 18979) (lf 17343529416762) (lf 18979) (lf 18979)) (node (lf 34006723245) (lf 17475986542622) (lf 34006723245) (lf 34006723245)) (node (lf 124647) (lf 15971283161130) (lf 124647) (lf 124647)) (node (lf 33881713) (lf 8316450967156756) (lf 33881713) (lf 33881713)))) (node (node (node (lf 5507387909) (lf 212283) (lf 6697972791801898) (lf 5507387909)) (node (lf 25413638827) (lf 7260506942893072) (lf 25413638827) (lf 25413638827)) (node (lf 31327621831) (lf 8878991829134380) (lf 31327621831) (lf 31327621831)) (node (lf 34019333805) (lf 5851894024521736) (lf 34019333805) (lf 34019333805))) (node (node (lf 6581132813) (lf 203119) (lf 8317830725410876) (lf 6581132813)) (node (lf 5516420955041973266) (lf 8878989144779800) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6056784125626454032) (lf 8954172279420982) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 32408720049) (lf 12938336279564) (lf 32408720049) (lf 32408720049))) (node (node (lf 40185479) (lf 24470383644) (lf 40185479) (lf 40185479)) (node (lf 95803) (lf 14592710305820) (lf 95803) (lf 95803)) (node (lf 113363) (lf 14526153525262) (lf 113363) (lf 113363)) (node (lf 66976507) (lf 17624968783884) (lf 66976507) (lf 66976507))) (node (node (lf 24338844293) (lf 10464695169040) (lf 24338844293) (lf 24338844293)) (node (lf 17062196767) (lf 7471615056047134) (lf 17062196767) (lf 17062196767)) (node (lf 30722629) (lf 14526162962482) (lf 30722629) (lf 30722629)) (node (lf 203659) (lf 6626366291203108) (lf 203659) (lf 203659))))) (node (node (node (node (lf 83589) (lf 203023) (lf 8316453114640420) (lf 83589)) (node (lf 5513169417) (lf 13763241588752) (lf 5513169417) (lf 5513169417)) (node (lf 66109) (lf 8881051534403614) (lf 66109) (lf 66109)) (node (lf 61197991) (lf 14526166108222) (lf 61197991) (lf 61197991))) (node (node (lf 13764334260868) (lf 211273) (lf 7331292299425840) (lf 13764334260868)) (node (lf 46485135) (lf 8458837187143696) (lf 46485135) (lf 46485135)) (node (lf 105037) (lf 8954170937243692) (lf 105037) (lf 105037)) (node (lf 12886153900119142) (lf 8596412506852360) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 23660403848) (lf 215421) (lf 9023170124238928) (lf 23660403848)) (node (lf 15719492117) (lf 8458838260885528) (lf 15719492117) (lf 15719492117)) (node (lf 43603) (lf 8882982122217550) (lf 43603) (lf 43603)) (node (lf 8813030826419378) (lf 16789594458124) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15480331) (lf 34142485532) (lf 15480331) (lf 15480331)) (node (lf 33737762475) (lf 14183076237340) (lf 33737762475) (lf 33737762475)) (node (lf 129757) (lf 14523474927652) (lf 129757) (lf 129757)) (node (lf 34560404205) (lf 7331287736023054) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 5511685) (lf 200999) (lf 9023439096567844) (lf 5511685)) (node (lf 45438603) (lf 8877338803584016) (lf 45438603) (lf 45438603)) (node (lf 28642216581) (lf 14043220831272) (lf 28642216581) (lf 28642216581)) (node (lf 61197001) (lf 17623379935336) (lf 61197001) (lf 61197001))) (node (node (lf 10342375949) (lf 212309) (lf 8599304093605936) (lf 10342375949)) (node (lf 16378902432910) (lf 16513104885784) (lf 16378902432910) (lf 16378902432910)) (node (lf 16245767640260) (lf 8881054487193652) (lf 16245767640260) (lf 16245767640260)) (node (lf 15195755057) (lf 9019449608791048) (lf 15195755057) (lf 15195755057))) (node (node (lf 11422411283) (lf 13421542128656) (lf 11422411283) (lf 11422411283)) (node (lf 32932981397) (lf 17338547059740) (lf 32932981397) (lf 32932981397)) (node (lf 15146928408724) (lf 14525078206472) (lf 15146928408724) (lf 15146928408724)) (node (lf 34021427925) (lf 16241447165964) (lf 34021427925) (lf 34021427925))) (node (node (lf 25677344399) (lf 17343527843892) (lf 25677344399) (lf 25677344399)) (node (lf 16793237021) (lf 17483234322460) (lf 16793237021) (lf 16793237021)) (node (lf 51779) (lf 14527770435622) (lf 51779) (lf 51779)) (node (lf 6886012574026480702) (lf 9018489146722324) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 10231303) (lf 197939) (lf 9020140830095398) (lf 10231303)) (node (lf 14641550861) (lf 8948669620967440) (lf 14641550861) (lf 14641550861)) (node (lf 14114132549) (lf 17349552955432) (lf 14114132549) (lf 14114132549)) (node (lf 16805844557) (lf 16236078438408) (lf 16805844557) (lf 16805844557))) (node (node (lf 38084231) (lf 209251) (lf 6909218880781372) (lf 38084231)) (node (lf 46488209) (lf 17475181236248) (lf 46488209) (lf 46488209)) (node (lf 16383071587470) (lf 8458292531599414) (lf 16383071587470) (lf 16383071587470)) (node (lf 32409246441) (lf 8599298724896776) (lf 32409246441) (lf 32409246441))) (node (node (lf 12389946041476) (lf 13425302336536) (lf 12389946041476) (lf 12389946041476)) (node (lf 50163351) (lf 13766999693340) (lf 50163351) (lf 50163351)) (node (lf 102039) (lf 28369779724) (lf 102039) (lf 102039)) (node (lf 67497705) (lf 16243326221324) (lf 67497705) (lf 67497705))) (node (node (lf 84643) (lf 17482170301516) (lf 84643) (lf 84643)) (node (lf 33872508076) (lf 7189452882466846) (lf 33872508076) (lf 33872508076)) (node (lf 120483) (lf 17620550615082) (lf 120483) (lf 120483)) (node (lf 67501809) (lf 8390118246766612) (lf 67501809) (lf 67501809)))) (node (node (node (lf 9808654857) (lf 198973) (lf 8316453919946794) (lf 9808654857)) (node (lf 31859235499) (lf 8949356815739920) (lf 31859235499) (lf 31859235499)) (node (lf 28104297097) (lf 8949635451745324) (lf 28104297097) (lf 28104297097)) (node (lf 32408717997) (lf 6696318960945160) (lf 32408717997) (lf 32408717997))) (node (node (lf 10876100105) (lf 213361) (lf 8389848737566780) (lf 10876100105)) (node (lf 32662972051) (lf 7471889128649752) (lf 32662972051) (lf 32662972051)) (node (lf 54894281) (lf 8880642975636538) (lf 54894281) (lf 54894281)) (node (lf 34557252305) (lf 16374323223564) (lf 34557252305) (lf 34557252305))) (node (node (lf 41758343) (lf 26886311964) (lf 41758343) (lf 41758343)) (node (lf 8471209515) (lf 12806265531420) (lf 8471209515) (lf 8471209515)) (node (lf 108235) (lf 14521860114452) (lf 108235) (lf 108235)) (node (lf 66975475) (lf 6625951021549582) (lf 66975475) (lf 66975475))) (node (node (lf 12392634598532) (lf 6343651677450256) (lf 12392634598532) (lf 12392634598532)) (node (lf 34275686071) (lf 8457052359783454) (lf 34275686071) (lf 34275686071)) (node (lf 64344805) (lf 16383602121778) (lf 64344805) (lf 64344805)) (node (lf 207763) (lf 8385584908751908) (lf 207763) (lf 207763)))))) (node (node (node (node (node (lf 5637) (lf 201993) (lf 8174890991509540) (lf 5637)) (node (lf 85543) (lf 7258445358575632) (lf 85543) (lf 85543)) (node (lf 66944695) (lf 8880226900676638) (lf 66944695) (lf 66944695)) (node (lf 62245541) (lf 14526165583932) (lf 62245541) (lf 62245541))) (node (node (lf 4758337233298133510) (lf 213313) (lf 9020691122784298) (lf 4758337233298133510)) (node (lf 12942929384612) (lf 7191375148781584) (lf 12942929384612) (lf 12942929384612)) (node (lf 15969948371080) (lf 8950597524426796) (lf 15969948371080) (lf 15969948371080)) (node (lf 31869737645) (lf 8385168833792008) (lf 31869737645) (lf 31869737645))) (node (node (lf 10876099081) (lf 199029) (lf 9023442317793340) (lf 10876099081)) (node (lf 8527424074368146) (lf 7472851201331224) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 32401365705) (lf 8953348182564922) (lf 32401365705) (lf 32401365705)) (node (lf 9023792654438576) (lf 17612083832844) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 6564361) (lf 27700010012) (lf 6564361) (lf 6564361)) (node (lf 5660817894048293914) (lf 16517131430940) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 14525081352212) (lf 128667) (lf 128667)) (node (lf 8954181570909370) (lf 6626363338413070) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 75403) (lf 206101) (lf 8316590553594916) (lf 75403)) (node (lf 6587435529) (lf 17336668010512) (lf 6587435529) (lf 6587435529)) (node (lf 102083) (lf 12392604915752) (lf 102083) (lf 102083)) (node (lf 119401) (lf 16246167885892) (lf 119401) (lf 119401))) (node (node (lf 19682827) (lf 212301) (lf 9020142172272688) (lf 19682827)) (node (lf 50157223) (lf 8954167179147280) (lf 50157223) (lf 50157223)) (node (lf 14649952781) (lf 8457055312573492) (lf 14649952781) (lf 14649952781)) (node (lf 66969323) (lf 6274931126460424) (lf 66969323) (lf 66969323))) (node (node (lf 27963499144) (lf 211867) (lf 9023994757965904) (lf 27963499144)) (node (lf 47539861) (lf 8954168252889112) (lf 47539861) (lf 47539861)) (node (lf 109141) (lf 8954176305952852) (lf 109141) (lf 109141)) (node (lf 13097123365570612) (lf 12942094390284) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 49100427) (lf 14044987168798) (lf 49100427) (lf 49100427)) (node (lf 8809037429298330) (lf 14183613110300) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 65119) (lf 14527769911332) (lf 65119) (lf 65119)) (node (lf 34019326653) (lf 8175850111400974) (lf 34019326653) (lf 34019326653)))) (node (node (node (lf 18106885) (lf 197931) (lf 7330466323521574) (lf 18106885)) (node (lf 8245948021818506) (lf 16512031150096) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8036632797480068) (lf 17342305170472) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28628523) (lf 16799551514734) (lf 28628523) (lf 28628523))) (node (node (lf 4830535838627795972) (lf 218455) (lf 9023165829271600) (lf 4830535838627795972)) (node (lf 12868137) (lf 6414433812757528) (lf 12868137) (lf 12868137)) (node (lf 14918915599) (lf 7190418176373814) (lf 14918915599) (lf 14918915599)) (node (lf 15195230769) (lf 8316449356544008) (lf 15195230769) (lf 15195230769))) (node (node (lf 11422415381) (lf 13425300239376) (lf 11422415381) (lf 11422415381)) (node (lf 8470160919) (lf 24979722268) (lf 8470160919) (lf 8470160919)) (node (lf 61017) (lf 16246152157192) (lf 61017) (lf 61017)) (node (lf 126707) (lf 15966836646924) (lf 126707) (lf 126707))) (node (node (lf 13078081645710) (lf 17343528368182) (lf 13078081645710) (lf 13078081645710)) (node (lf 32799261) (lf 12390725865502) (lf 32799261) (lf 32799261)) (node (lf 6381115388755739682) (lf 17620549566502) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17626477227198) (lf 8315626333429780) (lf 17626477227198) (lf 17626477227198)))) (node (node (node (lf 39657095) (lf 208179) (lf 9023164487094310) (lf 39657095)) (node (lf 14645748269) (lf 7471475738044432) (lf 14645748269) (lf 14645748269)) (node (lf 5911824443228325896) (lf 8456641921968172) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16805829165) (lf 7328125834763272) (lf 16805829165) (lf 16805829165))) (node (node (lf 27824823947) (lf 199021) (lf 7331843665856572) (lf 27824823947)) (node (lf 7933291059) (lf 8456089481795608) (lf 7933291059) (lf 7933291059)) (node (lf 15187877449) (lf 8880642438765622) (lf 15187877449) (lf 15187877449)) (node (lf 32409244369) (lf 8390116636153864) (lf 32409244369) (lf 32409244369))) (node (node (lf 14592728181380) (lf 17343520503832) (lf 14592728181380) (lf 14592728181380)) (node (lf 24608853655) (lf 17340426115100) (lf 24608853655) (lf 24608853655)) (node (lf 23368217) (lf 14519711049742) (lf 23368217) (lf 23368217)) (node (lf 125673) (lf 16383181627404) (lf 125673) (lf 125673))) (node (node (lf 7125357093) (lf 16521179750484) (lf 7125357093) (lf 7125357093)) (node (lf 16545311) (lf 8456640042919966) (lf 16545311) (lf 16545311)) (node (lf 28627557) (lf 15971284734000) (lf 28627557) (lf 28627557)) (node (lf 67500785) (lf 6696460157996068) (lf 67500785) (lf 67500785))))) (node (node (node (node (lf 9735) (lf 199949) (lf 6626916047021092) (lf 9735)) (node (lf 5299825683971458054) (lf 8947295231422480) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16546353) (lf 8880501778585630) (lf 16546353) (lf 16546353)) (node (lf 8601235784829092) (lf 16243057796668) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27017941639) (lf 222127) (lf 9023989657692202) (lf 27017941639)) (node (lf 16243074880676) (lf 8458287431325712) (lf 16243074880676) (lf 16243074880676)) (node (lf 20748875) (lf 8950872402335788) (lf 20748875) (lf 20748875)) (node (lf 8882986311850156) (lf 6274243931687944) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 12853769) (lf 203659) (lf 8177093504442430) (lf 12853769)) (node (lf 8201201173) (lf 8458288505067544) (lf 8201201173) (lf 8201201173)) (node (lf 32401365649) (lf 8458845240207436) (lf 32401365649) (lf 32401365649)) (node (lf 9023792384942256) (lf 12941289080844) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 40185481) (lf 32255041564) (lf 40185481) (lf 40185481)) (node (lf 25685227163) (lf 14043757704220) (lf 25685227163) (lf 25685227163)) (node (lf 32815701) (lf 15971277393940) (lf 32815701) (lf 32815701)) (node (lf 17346910781) (lf 6626775655276558) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 99987) (lf 198949) (lf 8317827504185380) (lf 99987)) (node (lf 87595) (lf 6344063994313744) (lf 87595) (lf 87595)) (node (lf 11428727301) (lf 17340426115112) (lf 11428727301) (lf 11428727301)) (node (lf 12674084653010984) (lf 15971293122640) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 53302923) (lf 210255) (lf 8317004481071152) (lf 53302923)) (node (lf 62750379) (lf 12389920552984) (lf 62750379) (lf 62750379)) (node (lf 5984586550283110412) (lf 7473129837336628) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 123505) (lf 8174887233413128) (lf 123505) (lf 123505))) (node (node (lf 47000211) (lf 219519) (lf 8601373730987116) (lf 47000211)) (node (lf 32930883221) (lf 12528165338140) (lf 32930883221) (lf 32930883221)) (node (lf 6128983214411523140) (lf 14518904167432) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64349877) (lf 16240641856524) (lf 64349877) (lf 64349877))) (node (node (lf 16005653) (lf 17339227109406) (lf 16005653) (lf 16005653)) (node (lf 16021037) (lf 17482160576540) (lf 16021037) (lf 16021037)) (node (lf 112848) (lf 16795915315236) (lf 112848) (lf 112848)) (node (lf 9024618898766012) (lf 8319473818849294) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 43330181) (lf 207147) (lf 6697972254930982) (lf 43330181)) (node (lf 6588487181) (lf 6415394811697168) (lf 6588487181) (lf 6588487181)) (node (lf 20745735) (lf 14595931543592) (lf 20745735) (lf 20745735)) (node (lf 62248651) (lf 11288257239048) (lf 62248651) (lf 62248651))) (node (node (lf 73231) (lf 218459) (lf 9023578146135088) (lf 73231)) (node (lf 29647405) (lf 7258858749180952) (lf 29647405) (lf 29647405)) (node (lf 6020685853485732878) (lf 8949636793922614) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17343762993) (lf 7331424369671176) (lf 17343762993) (lf 17343762993))) (node (node (lf 4974933053048890372) (lf 17480957361168) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 10915272581735446) (lf 28476198940) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 60999) (lf 28358748172) (lf 60999) (lf 60999)) (node (lf 66973427) (lf 15968178829324) (lf 66973427) (lf 66973427))) (node (node (lf 14873) (lf 14594750326842) (lf 14873) (lf 14873)) (node (lf 25416264365) (lf 14589757509662) (lf 25416264365) (lf 25416264365)) (node (lf 117443) (lf 14525355555882) (lf 117443) (lf 117443)) (node (lf 131713) (lf 9019451219403796) (lf 131713) (lf 131713)))) (node (node (node (lf 52252295) (lf 214327) (lf 8315629286219818) (lf 52252295)) (node (lf 14641547789) (lf 6556819495873552) (lf 14641547789) (lf 14641547789)) (node (lf 28104298181) (lf 7190141956287532) (lf 28104298181) (lf 28104298181)) (node (lf 6561611630827837484) (lf 7328538151626760) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 74257) (lf 209261) (lf 8598481070491708) (lf 74257)) (node (lf 5514450355327091730) (lf 7190139271932952) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10891858449) (lf 8951423500331062) (lf 10891858449) (lf 10891858449)) (node (lf 32409232049) (lf 11289062546444) (lf 32409232049) (lf 32409232049))) (node (node (lf 14429703) (lf 26217568284) (lf 14429703) (lf 14429703)) (node (lf 93849) (lf 13768073439260) (lf 93849) (lf 93849)) (node (lf 42571) (lf 14523737596942) (lf 42571) (lf 42571)) (node (lf 33356411) (lf 16798721298444) (lf 33356411) (lf 33356411))) (node (node (lf 5263725831013024772) (lf 17487010528368) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33324575) (lf 7049402587835422) (lf 33324575) (lf 33324575)) (node (lf 30726757) (lf 12943174170674) (lf 30726757) (lf 30726757)) (node (lf 199939) (lf 8385310030842916) (lf 199939) (lf 199939))))) (node (node (node (node (lf 69253) (lf 208141) (lf 6909078220601380) (lf 69253)) (node (lf 60640903) (lf 12388846811152) (lf 60640903) (lf 60640903)) (node (lf 66111) (lf 8880639217540126) (lf 66111) (lf 66111)) (node (lf 29150759) (lf 16795921606716) (lf 29150759) (lf 29150759))) (node (node (lf 13763258682500) (lf 204101) (lf 8597242509288496) (lf 13763258682500)) (node (lf 46487183) (lf 8458424870280208) (lf 46487183) (lf 46487183)) (node (lf 54367883) (lf 8951422158153772) (lf 54367883) (lf 54367883)) (node (lf 17075330639) (lf 8174200038640648) (lf 17075330639) (lf 17075330639))) (node (node (lf 28089589385) (lf 211325) (lf 8319482677219408) (lf 28089589385)) (node (lf 15717393941) (lf 8458425944022040) (lf 15717393941) (lf 15717393941)) (node (lf 63283857) (lf 8954175232211020) (lf 63283857) (lf 63283857)) (node (lf 64349875) (lf 15964957591564) (lf 64349875) (lf 64349875))) (node (node (lf 15481371) (lf 33855407644) (lf 15481371) (lf 15481371)) (node (lf 33738290867) (lf 17342305170460) (lf 33738290867) (lf 33738290867)) (node (lf 32815645) (lf 17620544847892) (lf 32815645) (lf 32815645)) (node (lf 6849983639570135100) (lf 8315625528123406) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 5509637) (lf 207141) (lf 8389845516341284) (lf 5509637)) (node (lf 5372024290913567754) (lf 7188488930737168) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 28642218693) (lf 17341499861032) (lf 28642218693) (lf 28642218693)) (node (lf 61198025) (lf 16248990390376) (lf 61198025) (lf 61198025))) (node (node (lf 10342373899) (lf 201041) (lf 8177091625394224) (lf 10342373899)) (node (lf 62738063) (lf 14039194286104) (lf 62738063) (lf 62738063)) (node (lf 31867642573) (lf 8458429702118452) (lf 31867642573) (lf 31867642573)) (node (lf 15195757105) (lf 6626912288924680) (lf 15195757105) (lf 15195757105))) (node (node (lf 7400970914441363) (lf 21915252752) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 47532693) (lf 14177439071260) (lf 47532693) (lf 47532693)) (node (lf 29718055573) (lf 14522662278152) (lf 29718055573) (lf 29718055573)) (node (lf 66448053) (lf 13492657610764) (lf 66448053) (lf 66448053))) (node (node (lf 5119330265992800268) (lf 27431573544) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16793237045) (lf 17482429013020) (lf 16793237045) (lf 16793237045)) (node (lf 52837) (lf 14525086070822) (lf 52837) (lf 52837)) (node (lf 17347436095) (lf 6625951826855956) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 3936775) (lf 203057) (lf 8316453383075878) (lf 3936775)) (node (lf 14641550885) (lf 7259819748120592) (lf 14641550885) (lf 14641550885)) (node (lf 54365831) (lf 17482429013032) (lf 54365831) (lf 54365831)) (node (lf 61707947) (lf 13487288883208) (lf 61707947) (lf 61707947))) (node (node (lf 9505144613903882) (lf 200035) (lf 8597929972496434) (lf 9505144613903882)) (node (lf 15179469329) (lf 8947708622027800) (lf 15179469329) (lf 15179469329)) (node (lf 14321487285390) (lf 8950598866604086) (lf 14321487285390) (lf 14321487285390)) (node (lf 6633810031209914416) (lf 8177086256685064) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 28628560517) (lf 26212317208) (lf 28628560517) (lf 28628560517)) (node (lf 48064151) (lf 12392604915740) (lf 48064151) (lf 48064151)) (node (lf 126675) (lf 28366102540) (lf 126675) (lf 126675)) (node (lf 67497717) (lf 17617452562444) (lf 67497717) (lf 67497717))) (node (node (lf 20003) (lf 17480968371258) (lf 20003) (lf 20003)) (node (lf 25416001708) (lf 6415396690745374) (lf 25416001708) (lf 25416001708)) (node (lf 118467) (lf 16246161070122) (lf 118467) (lf 118467)) (node (lf 33880689) (lf 8597925945964564) (lf 33880689) (lf 33880689)))) (node (node (node (lf 5509489161) (lf 215355) (lf 6909079025907754) (lf 5509489161)) (node (lf 31856089771) (lf 7471613176998928) (lf 31856089771) (lf 31856089771)) (node (lf 28104298121) (lf 7190416834196524) (lf 28104298121) (lf 28104298121)) (node (lf 31871310509) (lf 5992631513925640) (lf 31871310509) (lf 31871310509))) (node (node (lf 10876100109) (lf 205711) (lf 8388199470112828) (lf 10876100109)) (node (lf 25146780339) (lf 8949357889481752) (lf 25146780339) (lf 25146780339)) (node (lf 11829656494837776) (lf 8950599403475002) (lf 11829656494837776) (lf 11829656494837776)) (node (lf 34557254353) (lf 13075775757324) (lf 34557254353) (lf 34557254353))) (node (node (lf 48050839) (lf 26220194844) (lf 48050839) (lf 48050839)) (node (lf 8471737907) (lf 16516862994460) (lf 8471737907) (lf 8471737907)) (node (lf 113355) (lf 15971275821070) (lf 113355) (lf 113355)) (node (lf 66451187) (lf 6202639041701902) (lf 66451187) (lf 66451187))) (node (node (lf 30783396517) (lf 5569595485728784) (lf 30783396517) (lf 30783396517)) (node (lf 17062194719) (lf 8456777481874462) (lf 17062194719) (lf 17062194719)) (node (lf 30722597) (lf 14527773581362) (lf 30722597) (lf 30722597)) (node (lf 204035) (lf 7330053738222628) (lf 204035) (lf 204035))))) (node (node (node (node (lf 99973) (lf 206095) (lf 8386821859342372) (lf 99973)) (node (lf 14103629349) (lf 14038120544272) (lf 14103629349) (lf 14103629349)) (node (lf 66097) (lf 8951420279105566) (lf 66097) (lf 66097)) (node (lf 62770887) (lf 15971288404030) (lf 62770887) (lf 62770887))) (node (node (lf 71179) (lf 213321) (lf 8175717235849264) (lf 71179)) (node (lf 62743207) (lf 8881049655355408) (lf 62743207) (lf 62743207)) (node (lf 10891859469) (lf 7190143030029364) (lf 10891859469) (lf 10891859469)) (node (lf 63299307) (lf 9018624975064072) (lf 63299307) (lf 63299307))) (node (node (lf 27955371144) (lf 217469) (lf 8390126299830352) (lf 27955371144)) (node (lf 15717386773) (lf 8881050729097240) (lf 15717386773) (lf 15717386773)) (node (lf 109267) (lf 8953350866919502) (lf 109267) (lf 109267)) (node (lf 125557) (lf 17614231324684) (lf 125557) (lf 125557))) (node (node (lf 41760403) (lf 13424498599966) (lf 41760403) (lf 41760403)) (node (lf 6697975103968410) (lf 14595394670620) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 58043085) (lf 14523743364132) (lf 58043085) (lf 58043085)) (node (lf 34560404157) (lf 8175712672446478) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 9705989) (lf 202023) (lf 9023988852385828) (lf 9705989)) (node (lf 61692587) (lf 8947707548285968) (lf 61692587) (lf 61692587)) (node (lf 8036632798268098) (lf 14180660309032) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 63296201) (lf 16386966215788) (lf 63296201) (lf 63296201))) (node (node (lf 10346570253) (lf 214357) (lf 9021516561817648) (lf 10346570253)) (node (lf 16380783056014) (lf 17337741752344) (lf 16380783056014) (lf 16380783056014)) (node (lf 16247379040970) (lf 8951423231895604) (lf 16247379040970) (lf 16247379040970)) (node (lf 17343766065) (lf 6697968228399112) (lf 17343766065) (lf 17343766065))) (node (node (lf 7121154581) (lf 21915258896) (lf 7121154581) (lf 7121154581)) (node (lf 32930876053) (lf 17475986537500) (lf 32930876053) (lf 32930876053)) (node (lf 16797136168084) (lf 14525346642952) (lf 16797136168084) (lf 16797136168084)) (node (lf 34021419701) (lf 16378886643724) (lf 34021419701) (lf 34021419701))) (node (node (lf 21381065870) (lf 14044993460278) (lf 21381065870) (lf 21381065870)) (node (lf 16017965) (lf 17349552955420) (lf 16017965) (lf 16017965)) (node (lf 54887) (lf 15971282112550) (lf 54887) (lf 54887)) (node (lf 6886012573489609790) (lf 6626364143719444) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 37556871) (lf 199987) (lf 8175853332626470) (lf 37556871)) (node (lf 8200149541) (lf 6415944567515152) (lf 8200149541) (lf 8200149541)) (node (lf 10890807817) (lf 17486992433192) (lf 10890807817) (lf 10890807817)) (node (lf 16806894157) (lf 17610473216008) (lf 16806894157) (lf 16806894157))) (node (node (lf 41755279) (lf 199017) (lf 7331431348993084) (lf 41755279)) (node (lf 63267501) (lf 6415395885439000) (lf 63267501) (lf 63267501)) (node (lf 107089) (lf 8880504999811126) (lf 107089) (lf 107089)) (node (lf 34557255405) (lf 9021511193108488) (lf 34557255405) (lf 34557255405))) (node (node (lf 14588969297028) (lf 14044985595928) (lf 14588969297028) (lf 14588969297028)) (node (lf 64847543) (lf 14041878648860) (lf 64847543) (lf 64847543)) (node (lf 126615) (lf 28371355660) (lf 126615) (lf 126615)) (node (lf 131831) (lf 15969252575244) (lf 131831) (lf 131831))) (node (node (lf 85667) (lf 17482178690124) (lf 85667) (lf 85667)) (node (lf 17342724139180) (lf 7259821627168798) (lf 17342724139180) (lf 17342724139180)) (node (lf 124611) (lf 14523746509872) (lf 124611) (lf 124611)) (node (lf 131839) (lf 9023986704902164) (lf 131839) (lf 131839)))) (node (node (node (lf 4757210232804084740) (lf 203069) (lf 8386822664648746) (lf 4757210232804084740)) (node (lf 25413638821) (lf 7471888054907920) (lf 25413638821) (lf 25413638821)) (node (lf 31325522569) (lf 7191378906877996) (lf 31325522569) (lf 31325522569)) (node (lf 34020383437) (lf 6907425195051016) (lf 34020383437) (lf 34020383437))) (node (node (lf 12853775) (lf 215409) (lf 8600954971672636) (lf 12853775)) (node (lf 32664020627) (lf 8457051554477080) (lf 32664020627) (lf 32664020627)) (node (lf 28105872017) (lf 8458842824288314) (lf 28105872017) (lf 28105872017)) (node (lf 34557252273) (lf 12939141589004) (lf 34557252273) (lf 34557252273))) (node (node (lf 48053911) (lf 26894700572) (lf 48053911) (lf 48053911)) (node (lf 8471209499) (lf 13768341875740) (lf 8471209499) (lf 8471209499)) (node (lf 128723) (lf 14522128550932) (lf 128723) (lf 128723)) (node (lf 66975467) (lf 7329638468569102) (lf 66975467) (lf 66975467))) (node (node (lf 15692245060258) (lf 6414020422152208) (lf 15692245060258) (lf 15692245060258)) (node (lf 50165407) (lf 8879264827995166) (lf 50165407) (lf 50165407)) (node (lf 61196997) (lf 16795918985266) (lf 61196997) (lf 61196997)) (node (lf 208131) (lf 9018903611069476) (lf 208131) (lf 208131)))))) (node (node (node (node (node (lf 9733) (lf 206089) (lf 8315628480913444) (lf 9733)) (node (lf 10347921624810502) (lf 7469551592681488) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 34275683999) (lf 8950595645378590) (lf 34275683999) (lf 34275683999)) (node (lf 64342725) (lf 14527776202812) (lf 64342725) (lf 64342725))) (node (node (lf 4758337233298133508) (lf 215361) (lf 8317828309491754) (lf 4758337233298133508)) (node (lf 8316454742348964) (lf 8880225021628432) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 15970888682632) (lf 7473128763594796) (lf 15970888682632) (lf 15970888682632)) (node (lf 8882986311862476) (lf 9018487536109576) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 12853773) (lf 205173) (lf 8601367288536124) (lf 12853773)) (node (lf 8527424342803602) (lf 8458013627158552) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105347729) (lf 8954172816291898) (lf 28105347729) (lf 28105347729)) (node (lf 8495820645179568) (lf 11429454825484) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 9857674860046344) (lf 28496930844) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5660817894048289818) (lf 17341768297500) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 17209452237978) (lf 14525349788692) (lf 17209452237978) (lf 17209452237978)) (node (lf 129661) (lf 7330050785432590) (lf 129661) (lf 129661)))) (node (node (node (lf 83595) (lf 208149) (lf 7331840444631076) (lf 83595)) (node (lf 14105727525) (lf 17474107488272) (lf 14105727525) (lf 14105727525)) (node (lf 104131) (lf 12530044393512) (lf 104131) (lf 104131)) (node (lf 15194165801) (lf 16383606840388) (lf 15194165801) (lf 15194165801))) (node (node (lf 44899979) (lf 215373) (lf 7331429738380336) (lf 44899979)) (node (lf 44912271) (lf 10878086297624) (lf 44912271) (lf 44912271)) (node (lf 5984586550283113540) (lf 8879267780785204) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 66969319) (lf 6626774849970184) (lf 66969319) (lf 66969319))) (node (node (lf 75283) (lf 213375) (lf 8390129521055848) (lf 75283)) (node (lf 64318131) (lf 21216902172) (lf 64318131) (lf 64318131)) (node (lf 15726848533) (lf 8954180064049264) (lf 15726848533) (lf 15726848533)) (node (lf 13096641922902068) (lf 13079533868044) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 12803069781130) (lf 14182426123294) (lf 12803069781130) (lf 12803069781130)) (node (lf 8809174868251802) (lf 14595931543580) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 48671) (lf 15971281588260) (lf 48671) (lf 48671)) (node (lf 9024618900871388) (lf 8176262428264462) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 39129733) (lf 199979) (lf 8174891259944998) (lf 39129733)) (node (lf 88621) (lf 17336668016656) (lf 88621) (lf 88621)) (node (lf 101959) (lf 17479744648232) (lf 101959) (lf 101959)) (node (lf 29152811) (lf 17624185241710) (lf 29152811) (lf 29152811))) (node (node (lf 4830535840239196682) (lf 210267) (lf 8390122004863024) (lf 4830535840239196682)) (node (lf 6588486161) (lf 6555171302161432) (lf 6588486161) (lf 6588486161)) (node (lf 14918913551) (lf 7260786921075766) (lf 14918913551) (lf 14918913551)) (node (lf 17343765041) (lf 8386818101245960) (lf 17343765041) (lf 17343765041))) (node (node (lf 4973805503337735172) (lf 14044983498768) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15988452915) (lf 26862440476) (lf 15988452915) (lf 15988452915)) (node (lf 45591) (lf 16383591111688) (lf 45591) (lf 45591)) (node (lf 130807) (lf 13081949796364) (lf 130807) (lf 130807))) (node (node (lf 15901) (lf 17480967322678) (lf 15901) (lf 15901)) (node (lf 16793233949) (lf 12528165343262) (lf 16793233949) (lf 16793233949)) (node (lf 118501) (lf 14523476500522) (lf 118501) (lf 118501)) (node (lf 17626477223102) (lf 9019313780449300) (lf 17626477223102) (lf 17626477223102)))) (node (node (node (lf 43851399) (lf 212277) (lf 9023989120821286) (lf 43851399)) (node (lf 14642600461) (lf 8456638163871760) (lf 14642600461) (lf 14642600461)) (node (lf 5912387393181747208) (lf 8878854390179884) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 6561611630829422636) (lf 8172550771186696) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 41754247) (lf 200045) (lf 8176268602279996) (lf 41754247)) (node (lf 15449483827) (lf 8878301950007320) (lf 15449483827) (lf 15449483827)) (node (lf 10892382737) (lf 8951011183467574) (lf 10892382737) (lf 10892382737)) (node (lf 32409244337) (lf 8601222870259720) (lf 32409244337) (lf 32409244337))) (node (node (lf 77335) (lf 21918923804) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 17477865592860) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 47691) (lf 14521858541582) (lf 47691) (lf 47691)) (node (lf 131817) (lf 17620136927244) (lf 131817) (lf 131817))) (node (node (lf 13567808037) (lf 17483252431956) (lf 13567808037) (lf 13567808037)) (node (lf 33324603) (lf 8878852511131678) (lf 33324603) (lf 33324603)) (node (lf 30724709) (lf 16246162642992) (lf 30724709) (lf 30724709)) (node (lf 131825) (lf 7329778860313636) (lf 131825) (lf 131825))))) (node (node (node (node (lf 9739) (lf 203021) (lf 8597240898675748) (lf 9739)) (node (lf 10351222038742022) (lf 10877012555792) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 32317) (lf 8950870523287582) (lf 32317) (lf 32317)) (node (lf 118375) (lf 16246165788732) (lf 118375) (lf 118375))) (node (node (lf 20573393541) (lf 198981) (lf 6626917657633840) (lf 20573393541)) (node (lf 16243075668644) (lf 8880499899537424) (lf 16243075668644) (lf 16243075668644)) (node (lf 54368971) (lf 8880641096588332) (lf 54368971) (lf 54368971)) (node (lf 8882779749193900) (lf 6626087655197704) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 21242377) (lf 215971) (lf 8317830993846334) (lf 21242377)) (node (lf 15719492147) (lf 8880500973279256) (lf 15719492147) (lf 15719492147)) (node (lf 63283913) (lf 8881057708419148) (lf 63283913) (lf 63283913)) (node (lf 124531) (lf 13078728558604) (lf 124531) (lf 124531))) (node (node (lf 40184457) (lf 32241649180) (lf 40184457) (lf 40184457)) (node (lf 33738816187) (lf 14181197181980) (lf 33738816187) (lf 33738816187)) (node (lf 24422941) (lf 16246155302932) (lf 24422941) (lf 24422941)) (node (lf 16807942717) (lf 6697144399978510) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 6836920372497540) (lf 199973) (lf 8388196248887332) (lf 6836920372497540)) (node (lf 10488934528992266) (lf 6414432739015696) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 5840188786643076100) (lf 17477865592872) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674084652486696) (lf 16246171031632) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 13904191757451) (lf 213327) (lf 8387373225773104) (lf 13904191757451)) (node (lf 62740111) (lf 12527360030744) (lf 62740111) (lf 62740111)) (node (lf 31864494795) (lf 8458292263163956) (lf 31864494795) (lf 31864494795)) (node (lf 15195757161) (lf 8315624722817032) (lf 15195757161) (lf 15195757161))) (node (node (lf 40709779) (lf 221567) (lf 9023586199198828) (lf 40709779)) (node (lf 49638053) (lf 12803044293660) (lf 49638053) (lf 49638053)) (node (lf 6128138514200037396) (lf 14519709476872) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021435093) (lf 16378081334284) (lf 34021435093) (lf 34021435093))) (node (node (lf 16005645) (lf 17343522076702) (lf 16005645) (lf 16005645)) (node (lf 16021021) (lf 14596199980060) (lf 16021021) (lf 16021021)) (node (lf 131292) (lf 17620549042212) (lf 131292) (lf 131292)) (node (lf 8918858818762940) (lf 8390117441460238) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 51718789) (lf 208171) (lf 6909078489036838) (lf 51718789)) (node (lf 14642600491) (lf 6556132301101072) (lf 14642600491) (lf 14642600491)) (node (lf 54366919) (lf 16520084232232) (lf 54366919) (lf 54366919)) (node (lf 62248619) (lf 12112894105608) (lf 62248619) (lf 62248619))) (node (node (lf 10611335695) (lf 207763) (lf 9023990462998576) (lf 10611335695)) (node (lf 15179471377) (lf 7469964983286808) (lf 15179471377) (lf 15179471377)) (node (lf 6020685853485730830) (lf 7191380249055286) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15194169905) (lf 8175849306094600) (lf 15194169905) (lf 15194169905))) (node (node (lf 4974933053049678340) (lf 20410284056) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 10915272581729302) (lf 32241635356) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 60951) (lf 28362950668) (lf 60951) (lf 60951)) (node (lf 64874167) (lf 16243057784844) (lf 64874167) (lf 64874167))) (node (node (lf 14865) (lf 16518895689786) (lf 14865) (lf 14865)) (node (lf 34006726325) (lf 16513910198302) (lf 34006726325) (lf 34006726325)) (node (lf 117411) (lf 14526160865322) (lf 117411) (lf 117411)) (node (lf 17347443313) (lf 6909076073117716) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 70153) (lf 219447) (lf 8597104265027626) (lf 70153)) (node (lf 14645746189) (lf 7049400708787216) (lf 14645746189) (lf 14645746189)) (node (lf 31325523653) (lf 7260510700989484) (lf 31325523653) (lf 31325523653)) (node (lf 34020383467) (lf 8313700577454088) (lf 34020383467) (lf 34020383467))) (node (node (lf 2285640201) (lf 197999) (lf 9020693538703420) (lf 2285640201)) (node (lf 5516420955310679586) (lf 7260508016634904) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15187876369) (lf 8882978900992054) (lf 15187876369) (lf 15187876369)) (node (lf 34557254377) (lf 11701380979724) (lf 34557254377) (lf 34557254377))) (node (node (lf 40185491) (lf 24201947164) (lf 40185491) (lf 40185491)) (node (lf 92825) (lf 14042952394780) (lf 92825) (lf 92825)) (node (lf 63051) (lf 14525079779342) (lf 63051) (lf 63051)) (node (lf 32831035) (lf 16386939738124) (lf 32831035) (lf 32831035))) (node (node (lf 5263726380768838660) (lf 17488612752508) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471211551) (lf 7190140077239326) (lf 8471211551) (lf 8471211551)) (node (lf 28625477) (lf 14525089216562) (lf 28625477) (lf 28625477)) (node (lf 201607) (lf 9018628733160484) (lf 201607) (lf 201607))))) (node (node (node (node (lf 71301) (lf 197903) (lf 7331290688813092) (lf 71301)) (node (lf 15829951136902) (lf 12526286288912) (lf 15829951136902) (lf 15829951136902)) (node (lf 31281) (lf 8951007962242078) (lf 31281) (lf 31281)) (node (lf 62771943) (lf 17617452574268) (lf 62771943) (lf 62771943))) (node (node (lf 13764332424324) (lf 206149) (lf 6697973597108272) (lf 13764332424324)) (node (lf 62743211) (lf 8880637338491920) (lf 62743211) (lf 62743211)) (node (lf 61707915) (lf 8882977558814764) (lf 61707915) (lf 61707915)) (node (lf 17074804303) (lf 8314937528044552) (lf 17074804303) (lf 17074804303))) (node (node (lf 28097979023) (lf 212349) (lf 8389851421921360) (lf 28097979023)) (node (lf 8201194005) (lf 8880638412233752) (lf 8201194005) (lf 8201194005)) (node (lf 8458639374389392) (lf 8881057976854606) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 64874163) (lf 16239836547084) (lf 64874163) (lf 64874163))) (node (node (lf 15482395) (lf 33874049052) (lf 15482395) (lf 15482395)) (node (lf 25684698795) (lf 17479744648220) (lf 25684698795) (lf 25684698795)) (node (lf 113365) (lf 14522132745252) (lf 113365) (lf 113365)) (node (lf 6849983639568037948) (lf 8597100506931214) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 9703941) (lf 208165) (lf 9023164218658852) (lf 9703941)) (node (lf 10492234942923786) (lf 7469963909544976) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 27567426181) (lf 17478939338792) (lf 27567426181) (lf 27567426181)) (node (lf 63296229) (lf 16386429344872) (lf 63296229) (lf 63296229))) (node (node (lf 10346568203) (lf 206161) (lf 8317829114798128) (lf 10346568203)) (node (lf 62750351) (lf 14176633763864) (lf 62750351) (lf 62750351)) (node (lf 31867640517) (lf 8880642170330164) (lf 31867640517) (lf 31867640517)) (node (lf 17343766121) (lf 7330599735944200) (lf 17343766121) (lf 17343766121))) (node (node (lf 76309) (lf 19344930832) (lf 76309) (lf 76309)) (node (lf 64318117) (lf 14589757504540) (lf 64318117) (lf 64318117)) (node (lf 32939281045) (lf 14523467587592) (lf 32939281045) (lf 32939281045)) (node (lf 64342709) (lf 14317294477324) (lf 64342709) (lf 64342709))) (node (node (lf 81439) (lf 34142485544) (lf 81439) (lf 81439)) (node (lf 8202770973) (lf 16521157978140) (lf 8202770973) (lf 8202770973)) (node (lf 54885) (lf 14525354507302) (lf 54885) (lf 54885)) (node (lf 6886012574028586078) (lf 8174064210298900) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 10228231) (lf 207153) (lf 8386822127777830) (lf 10228231)) (node (lf 8199099917) (lf 8456088408053776) (lf 8199099917) (lf 8199099917)) (node (lf 8106588688450694) (lf 16521157978152) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8812479994762410) (lf 14311925749768) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 21378702987) (lf 202083) (lf 9020142440708146) (lf 21378702987)) (node (lf 29647377) (lf 11840162648088) (lf 29647377) (lf 29647377)) (node (lf 16383207117966) (lf 7262023871666230) (lf 16383207117966) (lf 16383207117966)) (node (lf 6633810031208865840) (lf 8317823746088968) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 28635902613) (lf 13421544225816) (lf 28635902613) (lf 28635902613)) (node (lf 64843443) (lf 12530044393500) (lf 64843443) (lf 64843443)) (node (lf 108183) (lf 28366627852) (lf 108183) (lf 108183)) (node (lf 64875241) (lf 14319173532684) (lf 64875241) (lf 64875241))) (node (node (lf 22051) (lf 16520106008652) (lf 22051) (lf 22051)) (node (lf 17342724139180) (lf 6556134180149278) (lf 17342724139180) (lf 17342724139180)) (node (lf 124651) (lf 16383600024618) (lf 124651) (lf 124651)) (node (lf 67501821) (lf 9020138414176276) (lf 67501821) (lf 67501821)))) (node (node (node (lf 9804456457) (lf 219451) (lf 7331291494119466) (lf 9804456457)) (node (lf 25412589221) (lf 8456775602826256) (lf 25412589221) (lf 25412589221)) (node (lf 31325523593) (lf 8457054238831660) (lf 31325523593) (lf 31325523593)) (node (lf 34020383461) (lf 6203737748031496) (lf 34020383461) (lf 34020383461))) (node (node (lf 4464137) (lf 209263) (lf 9021518172430396) (lf 4464137)) (node (lf 25146254995) (lf 7190414149841944) (lf 25146254995) (lf 25146254995)) (node (lf 54894285) (lf 8950874281383994) (lf 54894285) (lf 54894285)) (node (lf 34557254321) (lf 14312731057164) (lf 34557254321) (lf 34557254321))) (node (node (lf 41758355) (lf 25007256604) (lf 41758355) (lf 41758355)) (node (lf 8471737899) (lf 17341499861020) (lf 8471737899) (lf 8471737899)) (node (lf 128733) (lf 16383592684558) (lf 128733) (lf 128733)) (node (lf 66451179) (lf 7328538956933134) (lf 66451179) (lf 66451179))) (node (node (lf 30781295237) (lf 10464698314768) (lf 30781295237) (lf 30781295237)) (node (lf 50165431) (lf 8878989950086174) (lf 50165431) (lf 50165431)) (node (lf 26511909) (lf 15971285258290) (lf 26511909) (lf 26511909)) (node (lf 205711) (lf 8174478674646052) (lf 205711) (lf 205711))))) (node (node (node (node (lf 75399) (lf 198933) (lf 8597928093448228) (lf 75399)) (node (lf 6587436553) (lf 14175560022032) (lf 6587436553) (lf 6587436553)) (node (lf 22007428708400) (lf 8882975679766558) (lf 22007428708400) (lf 22007428708400)) (node (lf 62770855) (lf 16795922131006) (lf 62770855) (lf 62770855))) (node (node (lf 3938827) (lf 214345) (lf 8316454725253168) (lf 3938827)) (node (lf 50160271) (lf 8951418400057360) (lf 50160271) (lf 50160271)) (node (lf 14651005509) (lf 7260511774731316) (lf 14651005509) (lf 14651005509)) (node (lf 63299303) (lf 6626362533106696) (lf 63299303) (lf 63299303))) (node (node (lf 14317311564936) (lf 219517) (lf 8601232533936208) (lf 14317311564936)) (node (lf 10840916898629652) (lf 8951419473799192) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 108227) (lf 8954175500646478) (lf 108227) (lf 108227)) (node (lf 16807945813) (lf 12941557517324) (lf 16807945813) (lf 16807945813))) (node (node (lf 41760395) (lf 12528863702046) (lf 41760395) (lf 41760395)) (node (lf 8809175004832938) (lf 16519547359260) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 66435797) (lf 14525085546532) (lf 66435797) (lf 66435797)) (node (lf 34560400093) (lf 8316450161850382) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 18094597) (lf 204071) (lf 6626366559638566) (lf 18094597)) (node (lf 25144153739) (lf 11839088906256) (lf 25144153739) (lf 25144153739)) (node (lf 7473132551373956) (lf 16517131430952) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16524007557320) (lf 16799283079276) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10346576397) (lf 217429) (lf 8319478382252080) (lf 10346576397)) (node (lf 16380783053966) (lf 17475181230104) (lf 16380783053966) (lf 16380783053966)) (node (lf 16247378252996) (lf 8882978632556596) (lf 16247378252996) (lf 16247378252996)) (node (lf 15195742769) (lf 6909074462504968) (lf 15195742769) (lf 15195742769))) (node (node (lf 11416121877) (lf 13424494929936) (lf 11416121877) (lf 11416121877)) (node (lf 8597930391455892) (lf 23097004060) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 16796195850388) (lf 14526151952392) (lf 16796195850388) (lf 16796195850388)) (node (lf 8883330578753716) (lf 16791205077004) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 25543128214) (lf 14182432414774) (lf 25543128214) (lf 25543128214)) (node (lf 16017949) (lf 17486992433180) (lf 16017949) (lf 16017949)) (node (lf 52803) (lf 16246160021542) (lf 52803) (lf 52803)) (node (lf 34560925375) (lf 6626776460582932) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 39654023) (lf 202035) (lf 8177090283216934) (lf 39654023)) (node (lf 6588484109) (lf 7049263269832720) (lf 6588484109) (lf 6588484109)) (node (lf 14112033289) (lf 17488603052072) (lf 14112033289) (lf 14112033289)) (node (lf 16806894125) (lf 6202225919532040) (lf 16806894125) (lf 16806894125))) (node (node (lf 27824824975) (lf 201065) (lf 8175856285416508) (lf 27824824975)) (node (lf 63267473) (lf 7048714587756568) (lf 63267473) (lf 63267473)) (node (lf 10892384841) (lf 8950873744513078) (lf 10892384841) (lf 10892384841)) (node (lf 32409246417) (lf 8389841758244872) (lf 32409246417) (lf 32409246417))) (node (node (lf 14592728181394) (lf 14182424550424) (lf 14592728181394) (lf 14592728181394)) (node (lf 48058007) (lf 14179318126620) (lf 48058007) (lf 48058007)) (node (lf 33072712854) (lf 31730751500) (lf 33072712854) (lf 33072712854)) (node (lf 126697) (lf 17618526308364) (lf 126697) (lf 126697))) (node (node (lf 87715) (lf 14596229081166) (lf 87715) (lf 87715)) (node (lf 33872505004) (lf 8456090287101982) (lf 33872505004) (lf 33872505004)) (node (lf 124579) (lf 14525088692272) (lf 124579) (lf 124579)) (node (lf 67501809) (lf 5992772710976548) (lf 67501809) (lf 67501809)))) (node (node (node (lf 4758336132710927364) (lf 205117) (lf 8597928898754602) (lf 4758336132710927364)) (node (lf 31856089765) (lf 8457050480735248) (lf 31856089765) (lf 31856089765)) (node (lf 31327621769) (lf 7261747651579948) (lf 31327621769) (lf 31327621769)) (node (lf 34020383405) (lf 7329637663262728) (lf 34020383405) (lf 34020383405))) (node (node (lf 10884489743) (lf 216433) (lf 9023167439884348) (lf 10884489743)) (node (lf 6556824359486610) (lf 8879264022688792) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 63283919) (lf 8881055292500026) (lf 63283919) (lf 63283919)) (node (lf 32407659185) (lf 13488899500044) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049799) (lf 27423184924) (lf 48049799) (lf 48049799)) (node (lf 16525325875) (lf 14043220831260) (lf 16525325875) (lf 16525325875)) (node (lf 108187) (lf 14522665423892) (lf 108187) (lf 108187)) (node (lf 66975419) (lf 8385169639098382) (lf 66975419) (lf 66975419))) (node (node (lf 15691169481860) (lf 6554757911556112) (lf 15691169481860) (lf 15691169481860)) (node (lf 66944699) (lf 8949633572697118) (lf 66944699) (lf 66944699)) (node (lf 61196965) (lf 17620552712242) (lf 61196965) (lf 61196965)) (node (lf 209815) (lf 6626778608066596) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 34309) (lf 208137) (lf 8597103459721252) (lf 34309)) (node (lf 10351222039006754) (lf 8454714018508816) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 66944671) (lf 7473126884546590) (lf 66944671) (lf 66944671)) (node (lf 64342693) (lf 15968178841148) (lf 64342693) (lf 64342693))) (node (node (lf 20573393543) (lf 217409) (lf 8319477576945706) (lf 20573393543)) (node (lf 16241464267940) (lf 8950593766330384) (lf 16241464267940) (lf 16241464267940)) (node (lf 15970888681608) (lf 8458291189422124) (lf 15970888681608) (lf 15970888681608)) (node (lf 8882986311862444) (lf 5992768952880136) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 21242381) (lf 207221) (lf 9023579756747836) (lf 21242381)) (node (lf 92725) (lf 8880226095370264) (lf 92725) (lf 92725)) (node (lf 63283917) (lf 8882981316911176) (lf 63283917) (lf 63283917)) (node (lf 9023792654426288) (lf 11704333781004) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 20574972553) (lf 28505319452) (lf 20574972553) (lf 20574972553)) (node (lf 25685227187) (lf 17479207775260) (lf 25685227187) (lf 25685227187)) (node (lf 113245) (lf 14526155098132) (lf 113245) (lf 113245)) (node (lf 17346914925) (lf 8174475721856014) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 99979) (lf 214297) (lf 9020690317477924) (lf 99979)) (node (lf 14103628297) (lf 10877015178256) (lf 14103628297) (lf 14103628297)) (node (lf 100933) (lf 12804923349032) (lf 100933) (lf 100933)) (node (lf 12674084653025320) (lf 16795923703876) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 53288587) (lf 216397) (lf 7331842055243824) (lf 53288587)) (node (lf 62740135) (lf 20411594776) (lf 62740135) (lf 62740135)) (node (lf 5984022775292528652) (lf 8949636525487156) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 66969295) (lf 6908249828777992) (lf 66969295) (lf 66969295))) (node (node (lf 13380115) (lf 215423) (lf 9023448223373416) (lf 13380115)) (node (lf 24340417173) (lf 11840967949340) (lf 24340417173) (lf 24340417173)) (node (lf 15727897109) (lf 28362980900) (lf 15727897109) (lf 15727897109)) (node (lf 6705727163172169780) (lf 14316489167884) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 8194897421) (lf 14594742986782) (lf 8194897421) (lf 8194897421)) (node (lf 96829) (lf 16520084232220) (lf 96829) (lf 96829)) (node (lf 67484369) (lf 16246159497252) (lf 67484369) (lf 67484369)) (node (lf 9024618900871356) (lf 8177087061991438) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 43324037) (lf 203051) (lf 8597103728156710) (lf 43324037)) (node (lf 6588487205) (lf 17474107494416) (lf 6588487205) (lf 6588487205)) (node (lf 20746823) (lf 14045636759592) (lf 20746823) (lf 20746823)) (node (lf 62773995) (lf 17624990548084) (lf 62773995) (lf 62773995))) (node (node (lf 4830535840238408708) (lf 212315) (lf 8601228238968880) (lf 4830535840238408708)) (node (lf 15179471401) (lf 7047752515075096) (lf 15179471401) (lf 15179471401)) (node (lf 6020685853485732934) (lf 8457055581008950) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195218481) (lf 8597924335351816) (lf 15195218481) (lf 15195218481))) (node (node (lf 4974931403244577796) (lf 16518884679696) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 10911423350197270) (lf 27400359964) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 42567) (lf 16795907975176) (lf 42567) (lf 42567)) (node (lf 126695) (lf 13494268229644) (lf 126695) (lf 126695))) (node (node (lf 15897) (lf 13770116599866) (lf 15897) (lf 15897)) (node (lf 16793229853) (lf 14039999598622) (lf 16793229853) (lf 16793229853)) (node (lf 120549) (lf 14523744937002) (lf 120549) (lf 120549)) (node (lf 17626476174526) (lf 6626913899537428) (lf 17626476174526) (lf 17626476174526)))) (node (node (node (lf 52240007) (lf 210231) (lf 6626779413372970) (lf 52240007)) (node (lf 8199096845) (lf 8878850632083472) (lf 8199096845) (lf 8199096845)) (node (lf 5912387943877872648) (lf 8949223134881836) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6561189211801688108) (lf 6202638236395528) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 54345359) (lf 203117) (lf 8317006091683900) (lf 54345359)) (node (lf 7933290003) (lf 8948670694709272) (lf 7933290003) (lf 7933290003)) (node (lf 15187877393) (lf 8458842287417398) (lf 15187877393) (lf 15187877393)) (node (lf 34557255377) (lf 9023435338471432) (lf 34557255377) (lf 34557255377))) (node (node (lf 14430743) (lf 26213891100) (lf 14430743) (lf 14430743)) (node (lf 48065177) (lf 12531118139420) (lf 48065177) (lf 48065177)) (node (lf 63069) (lf 14522126978062) (lf 63069) (lf 63069)) (node (lf 34424350952) (lf 16248963387404) (lf 34424350952) (lf 34424350952))) (node (node (lf 5262036981152760836) (lf 17349571573872) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16543263) (lf 8949221255833630) (lf 16543263) (lf 16543263)) (node (lf 27576901) (lf 16383601597488) (lf 27576901) (lf 27576901)) (node (lf 197891) (lf 8174203796737060) (lf 197891) (lf 197891))))) (node (node (node (node (lf 34323) (lf 204045) (lf 9019453366887460) (lf 34323)) (node (lf 48057991) (lf 19337852944) (lf 48057991) (lf 48057991)) (node (lf 33848893) (lf 7473264323501086) (lf 33848893) (lf 33848893)) (node (lf 29151847) (lf 16243057802812) (lf 29151847) (lf 29151847))) (node (node (lf 27017945737) (lf 200005) (lf 7330605104653360) (lf 27017945737)) (node (lf 46487207) (lf 8950868644239376) (lf 46487207) (lf 46487207)) (node (lf 61709003) (lf 8951009841290284) (lf 61709003) (lf 61709003)) (node (lf 8882986310277292) (lf 6696456399899656) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 10884489737) (lf 199555) (lf 8390124689217604) (lf 10884489737)) (node (lf 7126927893) (lf 8950869717981208) (lf 7126927893) (lf 7126927893)) (node (lf 54891153) (lf 8951426453121100) (lf 54891153) (lf 54891153)) (node (lf 30729779) (lf 13491046991884) (lf 30729779) (lf 30729779))) (node (node (lf 20574709896) (lf 32263430172) (lf 20574709896) (lf 20574709896)) (node (lf 25416263339) (lf 14593515615260) (lf 25416263339) (lf 25416263339)) (node (lf 32815693) (lf 16383594257428) (lf 32815693) (lf 32815693)) (node (lf 6849983639570143324) (lf 6908250634084366) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 68101) (lf 202021) (lf 9021514951204900) (lf 68101)) (node (lf 10492234943190562) (lf 6555170228419600) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 5840189336398889988) (lf 12805997094952) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 63296231) (lf 16795926849616) (lf 63296231) (lf 63296231))) (node (node (lf 10339228171) (lf 216399) (lf 8598479459878960) (lf 10339228171)) (node (lf 50155151) (lf 12802238986264) (lf 50155151) (lf 50155151)) (node (lf 31863445189) (lf 8880504731375668) (lf 31863445189) (lf 31863445189)) (node (lf 17343766125) (lf 8597099701624840) (lf 17343766125) (lf 17343766125))) (node (node (lf 47001235) (lf 11221713563664) (lf 9023998784497774) (lf 47001235)) (node (lf 49638037) (lf 13765120637980) (lf 49638037) (lf 49638037)) (node (lf 6128983214411523092) (lf 14521856968712) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66448101) (lf 17615036634124) (lf 66448101) (lf 66448101))) (node (node (lf 8194894349) (lf 17480961031198) (lf 8194894349) (lf 8194894349)) (node (lf 32799291) (lf 16520352668700) (lf 32799291) (lf 32799291)) (node (lf 67221712) (lf 14522670142502) (lf 67221712) (lf 67221712)) (node (lf 9024618093459644) (lf 5992633124538388) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 51726981) (lf 198961) (lf 7331290957248550) (lf 51726981)) (node (lf 8199099941) (lf 7048713514014736) (lf 8199099941) (lf 8199099941)) (node (lf 60658375) (lf 17482160576552) (lf 60658375) (lf 60658375)) (node (lf 62772907) (lf 12937530972168) (lf 62772907) (lf 62772907))) (node (node (lf 9501844199707654) (lf 220075) (lf 8175717504284722) (lf 9501844199707654)) (node (lf 12866065) (lf 8455127409114136) (lf 12866065) (lf 12866065)) (node (lf 32132402831) (lf 8458017653690422) (lf 32132402831) (lf 32132402831)) (node (lf 6633810031209926736) (lf 7331836686534664) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 28628560531) (lf 21917349912) (lf 28628560531) (lf 28628560531)) (node (lf 50163379) (lf 33855393820) (lf 50163379) (lf 50163379)) (node (lf 6165082517612825622) (lf 28363475980) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66973415) (lf 16380497262604) (lf 66973415) (lf 66973415))) (node (node (lf 12817) (lf 17342315427898) (lf 12817) (lf 12817)) (node (lf 34006726317) (lf 17338547064862) (lf 34006726317) (lf 34006726317)) (node (lf 120551) (lf 14527771484202) (lf 120551) (lf 120551)) (node (lf 33881725) (lf 8175713477752852) (lf 33881725) (lf 33881725)))) (node (node (node (lf 9808646663) (lf 210235) (lf 9019316733239338) (lf 9808646663)) (node (lf 23801976485) (lf 7190138198191120) (lf 23801976485) (lf 23801976485)) (node (lf 27030030985) (lf 8456779360922668) (lf 27030030985) (lf 27030030985)) (node (lf 32408721069) (lf 9017388024473608) (lf 32408721069) (lf 32408721069))) (node (node (lf 4464141) (lf 201071) (lf 8177093236006972) (lf 4464141)) (node (lf 5516420680164066322) (lf 8456776676568088) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15187874321) (lf 8953347645694006) (lf 15187874321) (lf 15187874321)) (node (lf 32408720081) (lf 12113699413004) (lf 32408720081) (lf 32408720081))) (node (node (lf 41759383) (lf 26219669532) (lf 41759383) (lf 41759383)) (node (lf 47802520) (lf 14180391872540) (lf 47802520) (lf 47802520)) (node (lf 6237280849675981850) (lf 14525348215822) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33355323) (lf 17623895037964) (lf 33355323) (lf 33355323))) (node (node (lf 5263726381305709572) (lf 17488621141116) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17062196791) (lf 7260508821941278) (lf 17062196791) (lf 17062196791)) (node (lf 28625445) (lf 14525357653042) (lf 28625445) (lf 28625445)) (node (lf 201987) (lf 6204153822991396) (lf 201987) (lf 201987))))) (node (node (node (node (lf 75397) (lf 200975) (lf 8175715625236516) (lf 75397)) (node (lf 6587436581) (lf 12801165244432) (lf 6587436581) (lf 6587436581)) (node (lf 33847857) (lf 8458839066191902) (lf 33847857) (lf 33847857)) (node (lf 64869095) (lf 17620555333692) (lf 64869095) (lf 64869095))) (node (node (lf 13764334260870) (lf 209221) (lf 6909079831214128) (lf 13764334260870)) (node (lf 50160295) (lf 8951006083193872) (lf 50160295) (lf 50160295)) (node (lf 8247326714725514) (lf 8953346303516716) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074802255) (lf 8385306272746504) (lf 17074802255) (lf 17074802255))) (node (node (lf 28097979017) (lf 213919) (lf 8600957656027216) (lf 28097979017)) (node (lf 15719492133) (lf 8951007156935704) (lf 15719492133) (lf 15719492133)) (node (lf 108115) (lf 8951426721556558) (lf 108115) (lf 108115)) (node (lf 65922739) (lf 16377276024844) (lf 65922739) (lf 65922739))) (node (node (lf 15480339) (lf 34134096924) (lf 15480339) (lf 15480339)) (node (lf 25145726619) (lf 14045636759580) (lf 25145726619) (lf 25145726619)) (node (lf 113357) (lf 14522669618212) (lf 113357) (lf 113357)) (node (lf 6849983638762731580) (lf 6909075267811342) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 18092549) (lf 197927) (lf 8390120394250276) (lf 18092549)) (node (lf 49109675) (lf 8455126335372304) (lf 49109675) (lf 49109675)) (node (lf 30791799493) (lf 12806265531432) (lf 30791799493) (lf 30791799493)) (node (lf 32407669449) (lf 16798746208360) (lf 32407669449) (lf 32407669449))) (node (node (lf 6047408653) (lf 211285) (lf 8388197859500080) (lf 6047408653)) (node (lf 16380783056038) (lf 14588952197144) (lf 16380783056038) (lf 16380783056038)) (node (lf 15146256012484) (lf 8458842018981940) (lf 15146256012484) (lf 15146256012484)) (node (lf 15195755089) (lf 8175024672367624) (lf 15195755089) (lf 15195755089))) (node (node (lf 11416119827) (lf 26210220048) (lf 11416119827) (lf 11416119827)) (node (lf 32932981413) (lf 16513910193180) (lf 32932981413) (lf 32932981413)) (node (lf 16797136168132) (lf 14523736024072) (lf 16797136168132) (lf 16797136168132)) (node (lf 64334517) (lf 15966568210444) (lf 64334517) (lf 64334517))) (node (node (lf 16530959) (lf 14182431890484) (lf 16530959) (lf 16530959)) (node (lf 16793237037) (lf 17345794844700) (lf 16793237037) (lf 16793237037)) (node (lf 58981) (lf 14526159816742) (lf 58981) (lf 58981)) (node (lf 6886012574028577854) (lf 8596276678510612) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 6036999) (lf 208177) (lf 8597928361883686) (lf 6036999)) (node (lf 14645746219) (lf 8878300876265488) (lf 14645746219) (lf 14645746219)) (node (lf 102985) (lf 17483234322472) (lf 102985) (lf 102985)) (node (lf 121453) (lf 15961199482888) (lf 121453) (lf 121453))) (node (node (lf 21378702983) (lf 207203) (lf 9023990731434034) (lf 21378702983)) (node (lf 10703752284622864) (lf 14039194292248) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 16383207115918) (lf 7473130105772086) (lf 16383207115918) (lf 16383207115918)) (node (lf 6633810030940430384) (lf 8388192490790920) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 28635900549) (lf 13424765463576) (lf 28635900549) (lf 28635900549)) (node (lf 50163367) (lf 12804923349020) (lf 50163367) (lf 50163367)) (node (lf 126663) (lf 28369254412) (lf 126663) (lf 126663)) (node (lf 126709) (lf 15968447265804) (lf 126709) (lf 126709))) (node (node (lf 26147) (lf 17344739735628) (lf 26147) (lf 26147)) (node (lf 33872508084) (lf 7048715393062942) (lf 33872508084) (lf 33872508084)) (node (lf 120515) (lf 16795916888106) (lf 120515) (lf 120515)) (node (lf 67501821) (lf 9020688169994260) (lf 67501821) (lf 67501821)))) (node (node (node (lf 9808650761) (lf 220475) (lf 8175716430542890) (lf 9808650761)) (node (lf 31855040165) (lf 8878988071037968) (lf 31855040165) (lf 31855040165)) (node (lf 31327621829) (lf 8879266707043372) (lf 31327621829) (lf 31327621829)) (node (lf 32408718029) (lf 6625950216243208) (lf 32408718029) (lf 32408718029))) (node (node (lf 6581132809) (lf 211313) (lf 8319479992864828) (lf 6581132809)) (node (lf 32664021683) (lf 7260782894543896) (lf 32664021683) (lf 32664021683)) (node (lf 28105874065) (lf 7473268081597498) (lf 28105874065) (lf 28105874065)) (node (lf 32408707761) (lf 15962004790284) (lf 32408707761) (lf 32408707761))) (node (node (lf 48049811) (lf 26221245468) (lf 48049811) (lf 48049811)) (node (lf 8202774059) (lf 17478939338780) (lf 8202774059) (lf 8202774059)) (node (lf 113307) (lf 16795909548046) (lf 113307) (lf 113307)) (node (lf 66451131) (lf 5851894829828110) (lf 66451131) (lf 66451131))) (node (node (lf 30783392389) (lf 6062176698642448) (lf 30783392389) (lf 30783392389)) (node (lf 25684700831) (lf 8949358694788126) (lf 25684700831) (lf 25684700831)) (node (lf 62247653) (lf 16246163167282) (lf 62247653) (lf 62247653)) (node (lf 206083) (lf 8315216164049956) (lf 206083) (lf 206083))))) (node (node (node (node (lf 83591) (lf 202005) (lf 9020140561659940) (lf 83591)) (node (lf 14105727527) (lf 14587878455312) (lf 14105727527) (lf 14105727527)) (node (lf 35395) (lf 8953344424468510) (lf 35395) (lf 35395)) (node (lf 60657319) (lf 14527778299972) (lf 60657319) (lf 60657319))) (node (node (lf 11278859) (lf 218441) (lf 8386823469955120) (lf 11278859)) (node (lf 62750385) (lf 8882973800718352) (lf 62750385) (lf 62750385)) (node (lf 10891856397) (lf 8456780434664500) (lf 10891856397) (lf 10891856397)) (node (lf 66970351) (lf 7330049980126216) (lf 66970351) (lf 66970351))) (node (node (lf 27963499150) (lf 221565) (lf 9023445002147920) (lf 27963499150)) (node (lf 49638067) (lf 8882974874460184) (lf 49638067) (lf 49638067)) (node (lf 124627) (lf 8882982927523924) (lf 124627) (lf 124627)) (node (lf 16807938645) (lf 15965226028044) (lf 16807938645) (lf 16807938645))) (node (node (lf 49102491) (lf 13424767036446) (lf 49102491) (lf 49102491)) (node (lf 8809175004832922) (lf 17344184225820) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 66435789) (lf 14525353983012) (lf 66435789) (lf 66435789)) (node (lf 34560400061) (lf 9020137608869902) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 9710085) (lf 207143) (lf 8174478943081510) (lf 9710085)) (node (lf 49108619) (lf 12388846817296) (lf 49108619) (lf 49108619)) (node (lf 8036082504795268) (lf 17479207775272) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120427) (lf 17623895038035) (lf 120427) (lf 120427))) (node (node (lf 4829408839209325572) (lf 218453) (lf 8389847126954032) (lf 4829408839209325572)) (node (lf 16380781481102) (lf 6062590089247768) (lf 16380781481102) (lf 16380781481102)) (node (lf 16247379040964) (lf 8953347377258548) (lf 16247379040964) (lf 16247379040964)) (node (lf 17343765097) (lf 7331286930716680) (lf 17343765097) (lf 17343765097))) (node (node (lf 11415071237) (lf 12528860032016) (lf 11415071237) (lf 11415071237)) (node (lf 93751) (lf 24172843036) (lf 93751) (lf 93751)) (node (lf 8600133718083732) (lf 14527762571272) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 126583) (lf 17615841943564) (lf 126583) (lf 126583))) (node (node (lf 25543128206) (lf 16517144830006) (lf 25543128206) (lf 25543128206)) (node (lf 32799285) (lf 17488603052060) (lf 32799285) (lf 32799285)) (node (lf 58987) (lf 16383598976038) (lf 58987) (lf 58987)) (node (lf 17626477227246) (lf 7330463907602452) (lf 17626477227246) (lf 17626477227246)))) (node (node (node (lf 43848327) (lf 205107) (lf 9021515219640358) (lf 43848327)) (node (lf 14642600485) (lf 7190000759236624) (lf 14642600485) (lf 14642600485)) (node (lf 14114132489) (lf 6556685815015468) (lf 14114132489) (lf 14114132489)) (node (lf 15195216429) (lf 6624438387743752) (lf 15195216429) (lf 15195216429))) (node (node (lf 54338191) (lf 207209) (lf 8316593774820412) (lf 54338191)) (node (lf 32258742416) (lf 7189452077160472) (lf 32258742416) (lf 32258742416)) (node (lf 15187877453) (lf 7473267544726582) (lf 15187877453) (lf 15187877453)) (node (lf 32409246385) (lf 8600947992350728) (lf 32409246385) (lf 32409246385))) (node (node (lf 7471476828873860) (lf 14594741413912) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 64843431) (lf 14591636559900) (lf 64843431) (lf 64843431)) (node (lf 23374409) (lf 31999187980) (lf 23374409) (lf 23374409)) (node (lf 67496681) (lf 15970863194124) (lf 67496681) (lf 67496681))) (node (node (lf 91811) (lf 17345008171086) (lf 91811) (lf 91811)) (node (lf 97855) (lf 8878302755313694) (lf 97855) (lf 97855)) (node (lf 8530729332999330) (lf 14526162438192) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 67500785) (lf 6203878945082404) (lf 67500785) (lf 67500785)))) (node (node (node (lf 4758337232222555140) (lf 209815) (lf 9020141366966314) (lf 4758337232222555140)) (node (lf 31859237549) (lf 8879262948946960) (lf 31859237549) (lf 31859237549)) (node (lf 15970888682692) (lf 8458016311513132) (lf 15970888682692) (lf 15970888682692)) (node (lf 32408705709) (lf 8174062599686152) (lf 32408705709) (lf 32408705709))) (node (node (lf 4463113) (lf 218023) (lf 8390123615475772) (lf 4463113)) (node (lf 8527424343074466) (lf 8949632767390744) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 54894225) (lf 8951424037201978) (lf 54894225) (lf 54894225)) (node (lf 34557239985) (lf 14313536366604) (lf 34557239985) (lf 34557239985))) (node (node (lf 6414433838244998) (lf 27431573532) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7932237339) (lf 14180660309020) (lf 7932237339) (lf 7932237339)) (node (lf 128715) (lf 14523470733332) (lf 128715) (lf 128715)) (node (lf 65922747) (lf 6203875992292366) (lf 65922747) (lf 65922747))) (node (node (lf 15692243223684) (lf 7047339124469776) (lf 15692243223684) (lf 15692243223684)) (node (lf 34275686047) (lf 7472852006637598) (lf 34275686047) (lf 34275686047)) (node (lf 64346853) (lf 13081955302460) (lf 64346853) (lf 64346853)) (node (lf 220075) (lf 6908253586874404) (lf 220075) (lf 220075)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2518bda8b052071409d7e1ed9d5220b8fe33b09db53f6c3b2183a30a3f686e2614848a8ca83fe00ba2ca76c8fe248184ee1409d6a74f86ee75f62cb18383b28ca83fe0259cd672a805e614848a8d49d9e20fa30a2f8863275f84ea1409d3e76aa34e04f8946118a3028b2632b72a98521228c068ca9d3e1ed9d522fe9da676a8d868d38bc2183a352767a30a8d8c13e251a2c333391c63f4cfd24218461614c60e1ed9d520ec83f63019daa8b098518d7cffa475634b487906d8c2c3aa74f860e0eca30a8ca8c0613b83f58c2c3ae75a83aa74f83b2122a30a0fc632b3f898528d29db13f6c60e1ed9d520ec8fda12283f68b3cc0676aa2c31329ca93f6c60e8d49d9e1ed9d520eca2c230183f60ff850213b802e00d805e0259d7e72a9d3e735813e18c861676c9d6a389860219f86a28ca9d22421908a3f48fda41ca2ce10fa35b3b19da58b0c60e8d49d9e20f83b276a8fe276c8bd68d398528d29d3e8b083fe017809672a9cd604f89468b2a3578c084658b0cfe276c98528d29d3e8d39daa2f5860e8d49d9e1ed9d522fe9da63619caa04f89468b084658d4c3b20278c120ff62bf2f5883e01e89462188e42334585376a860e1ed9d520eca2e60fd9d9e2fe9da672a89723618946643a2be6148566382634f3f89db276a87b67548c823219dae74fa34a8b99d9e72a897215689468af634b18383b213a9d7e186863275a9cd602582560ff8b9211b86053f8ddaa18387b60ec8c0e0fd83fe00b805e027809672a9d9e25c9cd63fc8fe23219d3e13a9d7e1859d6a11b92053fcddaa7548d863629da63af9db53f8ddaa2f6894620f860e1ed83b233391ce4748fe23fc912240888620a18282063813e74f84ea75f861675a8e261808ec63b086d638596158d1c41202c9cc58d0cfe241d51b32e18ffa46c633f21180ce2678c3730d88a98b4e2d274f633b321845d8cdcd0a8cccc928cbcc962c2632b1eda32a754509f41b921e427630b72a802a1ed9d520ec84c21329d7e76a871e8c2632b72a813e12584598b3c83e1038b663068c268b28bbe76b89463239da91ede2ce1ed632741ca3234889089175c24e175631f04f846a31f8c8a3219dae76a8dbe8c6cf423434feb3fa90bd8c5e3024046313210809e304887d8c3c8420278c12220630b32684858c1cff2411630348790858bdcc9a34462eb41c897f48890b5005c3ae00580a2177867e10a497325f8ae625c62cf0ec84fa13d84de76a9d7e72a9d3e8baa2ce7678c120ffa2ce7678c1213e9daa13d9d7e72a84de74fa2ea321848a1838666735a2f61909d698bfd1d28bed19a40862f701c835e210813e0ea86ee09384664218fd2404903a063829624c8a4622162cf72a84de74f813e13e9daa32183aa13d9d7e1228bda251807a8b3a2f675a86ee11990863f49012471818e334835e3c69cd619d9db18bdc07a20f864e1949cd676c835e294818e218a2f3406a2ef48591218b3dcaa01e84fa76a89462f6883e13d9d7e1379d3e8ba813e32183aa12283b20ff8b923039db23c68cd247191ce3f48fe2421912211988621b886ee2949d6a8b39cd58bac13e32183aa12283b200b805e02783e20259d9e735883e2f689460d7818e404901a3f48fe2421912211988621b886ee2949d6a76c920738986051edc3b28b99d9e481805e0259caa73587b60fd860e190866a1969d6a76c9d7e0eb824e3878a520d782968ba90391edc0967359caa017802e20f83b22e48bc22fe8c0630383ee7699daa76c8946294886244691223f48fe241b9086468901a473a2ee74f83aa321813e12c84660638cd21b8835e3c287b675f62ef14a85261479dae7319d223208c1e02c83a62e1841a387867e1809d69481e2e676783b20fc83fa1838666190866a1968bc23019cd675a9db275f9daa0938a520eb8e1e3c68e4e481a2eb3f490b217886ee1b99d3e1489d958b9c3b20278c120fe62e3473a2df485905d8b6cbde01f83dd8b5cca605584858b4c71e75f62cf0958605614dd2210f98518b2d012446818e0a188618b1cfe246a8b858b0ccce421921e47162bf72a8582731823a07894a1347cb2a2d54d173458b8e34762bb0ea80b210462b773e9d7e18a9cd57dae2b67da863280b62b718b86367e762b302a8c2210462af08d9cfa7319d3e72a9d9607784a20db94518aaca1e2d562a728d8ab973fc43e10b9cfd8a8cfca2d6629f2368ab96acdab22ae629b1d18f023bf8bbd8a5e2760e1a2930ce8059105cc22105628f2108a6a3028885316d22e45c4c573168b66315494f245894d458c92626c4fff3ff9161679c7f620399e567fc80e67f628b22689ad8a1c89a27c89a58a0cefa3e2627f28091672cb8b511d8c3261d88705279c8b621689e61ced11e48891651cdc73a2c1873589ecc8633262770ba83360e14d033388d022ef62730cf837989bc7c2171869589acd6e358a1ed899ddae76a8d6675462630ea86ea1175e1f095860173dc3a20f55ca773d807601a9ca573dde1e0189cf5) (ReplayFast.packedGroup 6 0x73181423d763db5e186a20ef8429898cc8a898638f754978601186a2153854a1519d968f69da67549dae35c9cc60ef87b673e863e17f85fa2ea8e26095848676c9cd613c8636382a38e72a40471a883be1ed9cfa011813617e864618f9cd675f807e12d8a6a415905e4879216421901a3d79d3e1529cc672aa3c70d7a3fd3d7c7b673e84b60e884626178c8a1ba8f5e76b578775487b673e83a25e1921e415a3e68b2a3738df83d58b2c7b68f19cf929ac3be1ed9cfa0e8874e12da37276c864a389a2ca76a8bde0f483d68ad805e0219e1e0959d9e29a86d60af62cb0ef8e268b2864a1ed9cfa0e89a7e2ffa3ce0f383d68ad8bea2f49e1e7679da61aa88420268a6a8a788818f3c7b673ea37f01d9ca98dcc3a22f9862e0f457877489d521ed9cfa0e8906e421a3ce5e1860e191863e1929cd675f9db212da37274fa3f21ba9d968df8f1276da4028e9ddae3098c8a8e9640315a8eca7319da6308a2b98dfc7b673e83a201f83ce41891e64828be68fb84622df8e458dcc7b673e83a27549d7e12d807e0f3905e485901a72aa3721ed9cfa7549d7e12d807e0d7a37e8ffc13a078817d8f3d08641b87b673e83a219fa3ce1028b76309801202c9dae731a3e6118855a74f63e71ed9cfa8f7c4ba72a57877489d520ef87b673e978617ea3e61ed9cfa1b883a28f7a3f3421906e117845a2dd801210463e31caa3718d3c6e21ed9cfa0e8a33a8f757874219d520ef87b673e83a2011802e015824a098825e0959cd601f97868f885fe2e48baa3868e2e38a8e2676c8be618d83da417906248591e64739042482a3ea8fc84868d39d7e13c9daa8ff8e4e3c287ad8ffc7b673e8be669f8a462949d9e22088868a789327698d86333634f1ed9cfa18d8be68ff9daa3c6a34e33463ff1ed9cfa18d807e69f9caa0d782962918a528fedd9e8fdcfda22163f31ed9cfa0e8908674f84628fbc13e72a63eb1ed9cfa122848e1219d3d8f8c7b673ea3e28f9c4b6123a2d18f8c6e21ed9cfa0e8845e8f757871ed9cfa421906e7489d520e88b76103841200480b273197861b8985e8f7dd3e1caa3d31c7a3da765585f0e8848e116578731f87b673e8256735825e098804675483be17f8e2676c86368f49daa617a3de74f8c8a76b856a76587da0de97858f7c5521219d9613ca3db2059d7d8f5cd5634263d33218c8274f855a76b63cf1ed9cfa0e8867e1a89d2210b840d1b1d0561ed9cfa01d83a21b183de8f1cbe62f4a35a76c62cb19286a609786011b1c6c674891c644690561ed9cfa01d9a7e183a2ca76a8c862f79cf610d9da68ef9db218886368af9d6a7359d9e2108bf60268eba3b29db63c38cd224c887e8a786a60c486dd8efdd221ed9cfa41580762f7a3be73d62cb1ed9cfa8b29db28f19cf68f2cbd28d663c71ed9cfa8efc4368d662cb1ed9cfa2f9862e73d9d7e10b84fe75446c741587b673e807669f83b68b29da630ca3be75a86c61838ec676c863673586a210a9e1e03480d68f0ce2a2ae4eab36c8c791b1cc320ed87b673e83a269f83de2f08bde2f98bea76a9db27678e262108bbe3378c7a3aaa29e1b180d210a63bf8b29da641587b673e80760e8a3be0f78be68ee63bf8b29da61ed9cfa188a3bb3b19db18b2d1c641587b673e80760e88bd273d83de1129d5248484fe76aa2ca356853676b63af8eb9d9d8b2cc8618383b61ed9cfa69f8cce332a2ca24c9d9e8eb9d6a1a886de3ab9db218d8f0e7359db678783123ad8ba22aea3b703584293abc6a20ed8e263ab860200e825e10aa3b330f8ab98ebc7b673e861e1889cd676ca3ab026a28d484c60e0ed87b673e9d7e8ad861218b9d6a76c86a23899e1d3fecffa48443430d1834201663a70ea906e42184120048461405d22240563a376a8f1a334639f423a3428ae639b3229dad3f3cfce00863970d0873d8e4cfd6008638f08e81e2532638b3899db18e1cc0634363830e9840e104868202c9d968dfc552731637b307a37735c8c4d8b3c83e2f88a522184fdb25a895e2c247b71ed9d520ec8fda122a2ce0fd9caa130865a75f62cf3f687b68b39d518dcc81676550b348790b18dbce4e0a5920f8c1920d8d3ce4e24ca34d8dacc82307a36733291a32e191c648791a13d7c5627654f4f3d38aea3d74fdb3f69d7e1ed882a7546363082817d8d3ca462948886767632b0338ab98c2c84222158c30358ab9614c83e2188e4e3fcd12647992093f6c65a3fc9db23f687b6754a3527678be26148bfa3019da676a8d8672a897225198c213a9d3e8b2cc860eaa361614cff276ca3527678be220f83b20fd83fe13a8502017809674f9caa76a9cd60ea813e32189462948462218908648791193fcc3b23038ff26149d7e19b84ea0fd62c3405922242858533fc920630384ee0ec985272a9daa3f6809e0f88096767897273589460d796d9481cc0e0ec92053fccc0e0ec8ff2481c66a0fd4ff31ed92063fc8511614c66a0ff4ff374f920676a8c861ed8ff20ea866e8d49caa767813e)) (q (ReplayFast.packedGroup 6 0x33d8b0a3e185be24681d6354818676b9012322a35544ad19a44a62b71ed9cfa12884ce8b452131b887b673e83a2063901a4049216487905e42183de4829d7e1c7845a74f45f704f813a74f852673144e312086e201184e212284fe139874274f9caa04f85f648457870d68791482c3be1ed9cfa183862e8e2860117dc7b673e80760119d7e425919a408835a05f853a0779cc5138c4e2120871e75f8c9a1ca826201183be1ed9cfa0e8851e14a85267489dae7318c2602c85f63448b922f08c022fb86027679da6183808610d83da1048f838d2905517ddd9637a881e76d44e31ed9cfa74f8eae138805e0099d3e12086e20118f821d0920a17d90564879086484c7b673e83a214fa39a11745f709883be1ed9cfa0e885f67698bee3448baa1808ec61839db22f983dd482c7b673e83a23788dbe7699dae17d8c8a411d05648790861174f83098848201183be1ed9cfa18f870e1809d962e48ba22ea8e2a10a8d1a3449d223cf8de236f9db63e09da676b8f6610d985917dc7b673e8bd20e89209138dd3e72a87b673e904675f849e12086e201183a201d813e1388d163788dbe7699dae2f49211138c7b673e80764119d7e127826212086e201183be69f8f0a17d97863448baa2eb8c961808b0a191864a2ce9cd676c84e20d596bd5e1c26212086e20ef87b673e83a22e48bc2180860e19183de735905e0d5921643d879117dc13e1ed9cfa01d9d7e12783a23788dbe33a8cda7699dae17d921332284664239216417920b0f783d6484a345411c26212086e201183be1ed9cfa0e8863e1c386027658b922ea8d123558de237a8dbe7699db676b8f663078c8a72a8d3212891ea11790fe426426312087b673e82625e19d7e1c79d3e3abc4a272a45f71ed9cfa69f8bea2f49d9e7698fda3788d11098c7b673e8256735807e12085f617a8262092805600b86e20e89a7e3ab9d7e8ad920a76a83568da9db22ff90463c28eee1e490f6485905e40f83de0a58bea291a3f9411c7b673e807e0e88e7a3b18a4676982962f490460f7919a419636b1ed9cfa01f83a22f983de41891e6410828a0c086dd89ec89e242520b09587b63aba2b675f9cd612086e273e83a28b6905e48590f64829db23c683561e4520b09587b63aba2b673e83a2735a2da41792164739d7e1ed9cfa2f784823b18ec27699db635f8f1689e881e74f872a7654eaf1ed9cfa0959cd601f848217a86e201183a269fa2ca1c79d3e30b863676c920a76aa33a423921641783d63b19da63aba34710d9d21482c4fe3f4cf421ee4c2f1ed9cfa0e888870f790564879086117845a32287a70509dae1509cc5138da7e2918a527678c028fd448301183be1ed9cfa0e88c2e8d18fd217f85fa2e48bb63868e2600b825676c9cd62f9807e18d83de417906248591e6473920a1209d7e1e987ae13884fe3c29d3e76a8e4e3218a462948cd22219d9d120c0461ed9cfa30b83be3f485fe3899db217e825673586368d184813f4e34630b80461ed9cfa0e8a36a1e984e213f9caa74f9daa321813e3f486c58dac69e8d3dd962069d7d372cd563728de237d9dae76a9db63098c823d98d318d1cc2e617c48a5e187a675f57871ed978673e4c2f1ed9cfa18f9d7e30b97871339ca93d7c0b21064c2f3d787b673e83a21929db22f9860e1919cd601f83de41891e6410905e485901a4739056487908618f9d7e0ef9a7e72a835e8d19d22617843676986d2182802e015824a09782962918a5276797862fd88828a78c2e2ef57872e39786221c9322216347011853614b851e76b9d968989d3d617c646735863e1ed9cfa0e8864a76c8be6183807e0f79056487906e011985e8d18c2614a9dad8d1c7b673e83a2149a345617dcaa421906e75f87b673e83a274f813e118a3f22dd86ea8ae9d9614e9cc55e1cc7e1ed9cfa2f9818e04f9d3e326a3a13d7c64a76c860e1919cd618f9d7e1208045391cd5a8da44833868baa2e487b673e83a22f9807e0f79062479920a41792164068e463c28f123c69db676a8dea3428d0e24c84e672a9d3e0d7813e06340470ef87b673e9a7e754804610b844a7489da61a88c3210a803a03580d21208f5d29ac83e294885d120dd521ed9cfa011842e74886a20ef844a7698c3210a80ca73180d2035804200e83a269f86e28f08602183864618f864a7359d7e76c807e2f98a6a12d9d3e0f784824158bbe4878bee421a34e76a4a6b0e8848e050845a423921641783dd011dd520ef97861a880461b8a38e74f8a6a10a87b673e8ba230e8c3276b9da62f4985d29ada7e03580d28f08a698e3dd525e18046151a3d1617c3be1ed9cfa0e8848e322845e423921641783d20f5860e01f9e1e7354a6b1b886a20ef87b673e803a0328602731863e75f8a6a415921e421a3e274f814261740475e186a20ef9a7e011a3da00e80d60348f5f8f08609011dd525e180461a883be1ed9cfa0e88b9e2e88c328fa85fe769a38e183863e2f49d3e0f49d7e2059056765921e1579086) (ReplayFast.packedGroup 6 0x39d961c59d221a08b762e08c7e1ed9cfa0e88c8a3209d3e76a83ba14984e68f39cc602c841a41c92223f5871a1b886e61219d7e04d80220939cd619c90211c6c7b673e83a21c59d222dd804675a800e76586823229d3e1499cc602c841a41c922242d8c8276a84e62df85da18386123f49d7d1c5c51e14da39a74f4417105871676b85361c69d211c5cc1e8d644171059daa1c8871676b47230039d960119d6a1ed9cfa0e8852a14d854274f9d2273187a61a080b2423a34210647171059daa0039d960119d6a1ed9cfa0e88722488908a1e99d3e149851e7319d2202c8682106907648591e21c547a70e886f2129a3391c8c41676a800e76591de1c5cec276d8f663578d31105c00e765804675a87b673e83a28f38bfe3b19da61c59d7e13f8f421059d3e1bc8722748853614c9dae731814211a908a48891de3f887273d98d6a34c47230039d960119d6a2ff8ec6769a3ce1c59d7e13f8f421059d3e1bc87b673e83a21a084361039072488908a8c79ca9105c00e765804675a87b673e83a2149851e14a8c9a7319d2276b8d0e02c868210d8d5637a841676d90763d992164788d311c5c00e765804675a87b673e83a218487161279d3e149851e7319d2202c868210d84163e083d91c5c04675a87b673e86120039d961b983a20f79056487906e421845e1e99d3e74885261a08f5e7314713106801211a400f1ed9cfa1c49d3e3ab800d1c4c7121ed9cfa1488546754842e748400f1c487b673e83a200392164238c2e754842e74885621578721003c7120119d6a1ed9cfa41791aa8b2871614b853e7489dae10d8c8a3099da68ee83a21888e1e00383dd1c5e2ca41787121ed9cfa754844a769804675a87b673e83a23b19db2188a37e0f747130119d6a1ed9cfa0e88712748852e15185621579d5274f9dae731848e1c7908e485905e3d1862276ca3ca1ed9cfa0e8a3711c4c04675a87b673e83a21c49d3e1c59daa2f78c8612990461889db21c985c61ea9216423846200180120f58f8210247ab0e8905e41d83d600084091c9c7b673e84a62f783a28cea3f2423921e485905641d83d600084121c6cc228d6471743d9d7e1c49d3e1ed9cfa0e887aa1b887161239d5214e853e7319dae0508c8a309a39e11a471743d9d7e1ea871a1c586e21c49d3e0119d6a1ed9cfa0e890468fc861e188921e7359db241587268dc50f71c49d3e0119d6a1ed9cfa184849e41147ab0119d6a1ed9cfa1ea9046183862276c8f421eb50471c49d3e1ed9cfa3d183d24159cc6487856a8e947ab1c49d3e0119d6a1ed9cfa0e8848a1239d5214e853e7319dae3228c268ae906e41c921e488905646987aa4119db22f98e1e0f6800f0038b85411cf421ec47ab0119d6a1ed9cfa18386221ea8f4276c47130119d6a1ed9cfa14885567549dae309a38241b921e47190568f79dae0119d6a1ed9cfa0e88f4618386221849db275f87124089daa8998bde3208cce0f58932021a3ad408c4f23d087a93d1c7b673e83a28df83cd372cf422ff8d191c9c7b673e9a7e1c941530548b0930bc53e8e687b673e83a214e84620509cc51e9c51e0539d3d1c9cbea2f79d9e76a809a3f6a28d1c8ddae731871f32285f50f4c0b20e8871e1048b662dd83d222185f51c7c3a241b90724879222415908a0f48b6a17d470f0318ab91b1d1e643e45f70508461138cb2a29d414f1ed9cfa12783a289887a61164047053869e011a34d120cb76106426320f8946218404705386a2748869e12086aa1a985e61b880468b2871e1c9872274f82621389daa72a87b673e83a27659d228ce909a43f91d6425919a408908a48891de4239216448905e421921e3219a7e01d813e1b18c2e0f5a3be10d9db276986368af8dca7359d9e16f8842026a29e2fd81d621f893206144e31ed9cfa0e89a7e13f9caa01d85f6116908e4259216466905e40883d610d9da63788bee16f81d606189321ee8d123d1a32d098c14e1a79d96120871e74f85e61ed9cfa12284a676a87ba3cf882676d414f12087b673e84e276a814e13484a68b4414f1389daa1ed9cfa0988cf676c8be612086e201183be0e89a7e72a807641190f675f863e1c7870e1c9860274f8bb638a8c8604f846630b908e426908618d921643f921e735912247586c68af9d9e1b7809a0c48aba89ca2ae033805a0b0814e2998b0943dc7b673e9caa01d84e276a826233d9db22f984821b883a24828f1a0f7905e48590f65e150471389daa1ed9cfa0988cf676c8be612086e20e887221cb9d7e74f920a32190460f748878c09055138c7b673e826233d9db22f984821b883a222184e21c8872e75f9d3e482849e8f383de415921e421a3ee1164cf70ef864a3898601221c26212086e201183be1ed9cfa0e88e2e1c987321809d7e74f860e191864a1279cd676c807e2f98885138c26212086e201183be1ed9cfa0e89a7e13889323f69d9e72a8bea02185f68ad92120d69d7e18f871e1c384fe18087ba74f8ba22ea8e2a3d18f3e))) (q (q (ReplayFast.packedGroup 6 0x3db4f732d18f713dacb463da499b2d08999263cb4226349972d089950f6c3a20f643cf0e883cd43bd11643b518b46791893fdd19e3fd513f467913d3f7d2163f7503f485903d401d216401518f488918d469d2228e4511f488911d416d222416519b48891c9453d1fe4534a9f4868a9d460d22e460514748b9145432d22e43251874919185437d24643750ff43f91e9465d0fe470512f43f912d45ad19a45a50374669035402d19a402504347990413f3d21e3f3519348791d940ad21e40a4b8746b8b85463d1a62e14adf4648add462d1962b751874628add460d18e2b74a9f4608a9d3fdd1862a740233fd80213f9cfe60084fdf3f780211a9c64a389825e1a9860146acb3646a5e1f0b783793ddcb463dd51230ef912175ac0828b3471f0ea871d100c3b210043ff0ec83fd21dc84221d4883210888138cca3e38c426729082650fdc3b20fd43fb0ec83f90fcc3b20fc442b0ed842929fca3629f4a7328d8a7124bc84a24b487b210887921fc84221f48ab21188a9121c3ba1215cfb1ed9cf9181c3be181460b0ef8609180c3be18045fb0ef85f917fc3be17f5d230ef9e1d1fbc7ee74851df3b89d693a5ce9647762d70eea2d58dac2da0c7635b0bd88020e1635722689f6242634f06d917f0cf87f60df480b2029ca945dc89a2ae51531109fc123ac8ea2ae514b2949bd11e2ce421e24a5b3f2a319255cabe28c8b2632d88524548a5a45f9176467921a48e914a3ca835a25551532c983560d48f2a2558eaf48e919e454478b28c8b261e28ead8cbdd2e48e4f47223894e2318f464514f272fe8c793abcf260a18ead8c7cf5e230631b2868b6106ac1aa06b80598b4cb2e2808b558b2c39657162bf571827a64852330ec92318adc71a20e62af3ba8ee62ef513b2bb8b063d64ceb4869139336ccea33653ef0e683964fb4cdb3368bbd8a7cb323f18b5942ed21642e50e33b78b461f78e823db47ab1ea90e18a3cede1f78761899d15644c4a6f28c8a5921bca6e46a886e3445db747b8da9233c88e2335db321488c13fbc0224668fed76bcbee2ef5dab06fa28574bd19e45f5d0776e9d0610d9d2d455d246455522b28d922946aca3646a51fb47f91f9767ce8e3178ecd75acfaa39dce8a3e14a7728d8b3a39d8a7548ace6248a547b28d947974fcfd644142a30ab82a20165d230bd9cd70cf8385731cb0225e47f31d98f25105c7f21055cab2bb90b5046c11a0438059434c32a1a58706434985f48b90e1616ca322148a55615ced641150cf49190cd613cd46612ce963a78bbd611ca1a2d4511344591115e1d252457d1fe457476317187615e0c7fe89c567b3eb95ab2cc8b5951ec2aa29d536330c8c79490cb2e2838b5148ccbfa0fd522b2ce8a75138ca3613852132cb8a122d5520b18ba01d435c696422d21a435504f486904d41ece8e3a18bbd30dcc3641e978130dd67a30d90891c6c71a4904c3730d984e394c7f619c4c3730d985a1f28ede2d186da1b5984661285c63a08762438922e4928f6e3e78e51478cef63bc8bbd477ca3e3bc8e3129eca3629e51d728d8b3629d51c728d8a7546ac86629b51732fb8d0d44dca3629b512309585f943ec80e34f8f8d04cc2f22288ab904bc12e009813143dcb323d44eab30a8bee3aa4e6b3518d4a2ef4e573958e6a2ef4c373ed8b5a59e8e8a2ba8f7e2bb8ae22d8936241e97820e5839a56a947a0b78a1e27f83762ae81ae30d50bf179873542dc2f60de508b0e595a9421c33a06a837541ec38a59e47171df871541dd246490506f1e18715417cb463a087d23db50472d18e821f98f6d408ce821f48c2d3f8c89a2424fd748b92293abd2323ab8a5d3f4d1763c9921a48c4f5f45c8f4748b91353abd21a45d4e5f1fb82f689c4e531c8985530bcb463b58f9e1c58f6e24ad22a1ead22e49247a73948e5e2ef47232cc8fc22d6471b49191011c5cf9e1c4ced63c946730b7a2710d1c34624a8b090f5c0860f545db03f848341b921e40044173be8ea23e1414f0ed8c3e8ed40d73a3a3b1003c4762ef400b0029d520038822765404742c9055007cbee344400b0039d960119d6a1ed9cfa0e8814e76c86222f98e1e00786e21bc86e674f9d7e149851e14a9cc67489dae02c8682309841a41b9072487922241590b6177800a09383de735865e617401f0119d6a0539db238787b673e8be618883a269f841674f848274883b614d85321c59dae731814211a908e48590ba46a85da178867e0078b863068c1e10a9da603580d23ae8ab9120c41674f804675a814e76c8e1e1ed9cfa188800e76583a21a085da42f91e641e90921209cc61509dae3228c261c4448305080b21208469105c04675a814e76c8e1e1ed9cfa188800e76583a2149851e14a9cc67489dae1a080b230985da8ba8419053c7b673e814e8f28415053c00e765804675a87b673e83a231f8b761c59d221a0867276b852a150872274f9cc676a86f202c81422ff8dbe1069072488908a116814e122a31a75f46730119d6a) (ReplayFast.packedGroup 6 0x96ca58210a63c701ca3c596ec07604ea5b792583dd96ccba6109805996bcc3210a65ab02f80b615c65a751d87c654065a30d4a3fd221c8860f7659f30ca59b02f8429965cc861186373387824e8dc83dd964c0760f7657f01c835e95f658f07680a603d658b3e0a565961c7d61f487ca5f46497925817d960c0422ef657f8be817d95ec35205f65770db819d955c0aa9556573050846195bc8be314656b3228461959c0b2955656302f80595e2c7e25e2655f3078c4d956e34210465573098411420cd5694d4a9b02c8c2210446933149196420468f01d83cd0c3c6922a6868d094c30e094655301e885a8bc81818b8cbde953a2e2333654f01d9cf5952c8f28c4654702ca5458b0c5ae8b08185951cc22427c5ae42784112d9cb662dd8ccd950d12e403653f04f846194ece2618065373238d0994ccb3a398913594bc8f62fd8092220652b2fb8bfe3b34e472f18e45949cd264888e828fa65237989ffa135a139947c0922fd88f621f5fbf3268c0613b8d11744c60a19e5ceb3008c0a3d35ce373a844a10f84527385ceb73a844e10d9d1173adfbe73a601380484ce79f609380384ce79e5d6f75ba02e7a584ba84d5d6f75b9e6e12d9e2575bc4ce130a005748de867489e01745dd6e11384367455d6f824843275b651b0c682b9945e51680a84a27a4651712a849e7885fe783a9e4e1339fe593ee51693e9e461299e1593ec4b293e65177a6a032128a0f1944e51212a84ce7fb6513795849e78a650f12ca1e1942c43610f9ff9840e50a943a10212a9eb1943c4ae1369e49942e1be83884b27a265070238c060fe65037a984a283f64ff30383f593ec4d67f85fbf1109fbd93dcc060fd64f32ca8b5993bc09629f64eb025809e29c64e72b6898d938d2524579221936d13693691c5937d1c644d8256936c09a0ac64d72ba8aee1d049272498059934cb020e141ab0ba81aa8a4c2ea0e0837e0bca291933d84a3e3584f3e1984e3e245ff2e485fd932d19641a64c70cf837d930c85a447902d92fcbd273da4bb3e0841192dc02e18042eb0cd82ea0de64b33a0869592bc61a1a564439108859099c336099628f40291bd1eae28e1ea90e192ac91626564a733e8f558ebc46e1cd4e2f38b86018e8c2f28e85223274891622392218b6c9d2245a2da8eb4b5f2cb8b5d255c9d2255514f05c914d928ca1e2d84b5f2848b5d927ceda32d8f29926d18a48e64978b79019924ccc63ca6487921a496924a0ce1339e41925c48e12e84b6791649312784a279864879219ffa78484aa7f764879219e0e1309fe1923c48e12f84b683c648b12784a684e64871258492785425309482fd920c096303840191fc09a8c2647b06f824186bcb12245a31e35fa3ad238c8e22ae520b86ba47a482a1a991ec61a188a03d86be07686ba21191dc85229b632f8cb871191cc14211661af184a1ad435c46e1d042c743887de0b385c63a090d649342bb0b1802e0ae646f31d88fd91ac14a01664673b587898e1cc9a8e1646337b8b51917c9fa3508e11916cae62d464572128b09914ce421fc644f30a91e1912cc8e2ef47f33b687f1911e2ee216644344b906990fe1622949f8990ecc0221f64370a1a31d071c05a0ce81c60dd64333498ed641d8d4a3dc81961ef838190bc8aa2ae514f2c4894e4538a5590aceda46158570b49856909ce822a7924d908cc0a21d50ef1c190ee48f49232488979907cefa3e4641b2ab8909905c89a26864132ad831d903cc0a220640b2239cfd901c386072c1c20728059900cfaa3b8a3fb3a28f7d8fdce823db63f3304a309352d0764558ed63498f6a2a58999351cd4a35187a58fbcc8e34463eb45792523dd63e72d182ce3a08ff64958f698f8c98e5e18f692bfcafe25e63df1ffa3db3be8f858f4d24e0b38a9d8f3cada3da47331cc8b098f2cc5a2954f5f3d78a558f0c88e264518f313918e46e63bf02488798eecbfe34342fb3f28b610bbc2fa0bb63b73f28b518eccfc22d463af2148a6e252914f45391798c7cb12214a31e29b63a72638d9e3ffcffe48063a30ba80593dbced63db639f32d8da58e6cc0a21f639306582358e3c916264638b2f49cf5099c2ea099638306589918dfcfee2e1637301185dd8cecbf621f62db356898d8b3cfce40e62b30278c121005cff245898d614d13647182ae21f5247026887d48bd21e0615223349898d487cfde406521b022809229c52170308ab947fcb2a2d451eb0258a790bbc2ee01651e726f8cb6476c94a2639156450486f28d886d279c83e27951cb2f89851005c3b6005472730787250f5cbea0f5506f2c9906d17dc3a617d42632f68261470c43a73f45d70eb85d546bc4428ac519f0eaa339445c3a28b6440b0e98409177c3ae17745e30eb85e1104c3a6104441b0e98419103c3a610344630ea8461116c3aa11644670ea8465117c3aa117446b0ea8469216c83e216485f20f885d218c83e21843df0e883dd264cb422644a5f28c8a5d295ca322954a6328c8a613dbcb46)) (q (ReplayFast.packedGroup 6 0x10467db0d796b5948e7da94884b612e9e99948e7da79c84ce94867db13484d612f9e619eae7da9ea9e12136a5219eac4c69ea67db8029e2a130a0319f5ca5218d99558b3c0d690b4faf3b88b323eb8f511a6ce821a6428f8b3828d98dca3628f8e798f3c99a2658a968f341bb06ea6362b98aee2698ab20dd43830b783813becefa3df67d300b80261808ba210a67cf0188bc6251a7cb22e88599f1c4ae46767c328982f99efcfb62d667bb2a18c2d961cc7231991e15fbe5865fb60c33e9a0c19aac95e9aa64772afa475960c3b696061af271a1ad90ccf9a90c64372afa435615cb466154f4726e8f45279c06e27962db26fa2d9830cb1e83067b73198ecd9eccf1a75767af3898e79907c7fa90767ab1329e159e9cbfe39e5f233b58f2977addea0809f21939cf762a5a4e59e8cc5e2ef679f3b58f7131bcc762434c6331b8c622ef645728ea45527bc1be27ba79b24689a99e5d0424494a5f3b68cba2976793164859e30d678f16980ee7555da7769a05210ca0b99e2cee23a863eb349a3ea73f667b222a6799e1cc028c26783095a77f02582c19decaca263639b29ca39a47145771fa85759ddc0960fc570f1f387d65c3677316c82319ccc232091819626d8991961c7d696145e7179a7319dbc43a955676b0ef83ba1cd67672ba8f85231c88e26e88c58a0c7fa8a0676311f857d9d7cc022ff91359d6cd3e3df67572e78d0d297c76e3ca470f2c58a5d033c0ce1c367535db973e21497519d3ca1234762ff8bf8ccd9d2cb9601650eb46290e99d1cbd20f767430e395719cfd76a16896959cecb2e2838b55443d10e36b67371788b6e0f767331faa72f1e5a3ad9cac94a9ba8f1d902c9ba90267270e395659c8c9ea2d5671f2878d1d9c6c77a5c956039c689ce27796019c6d3fe2719405582d60a58989ca5036613165a6112b6cb1e3ca8ada252671711b850d9c4c9be5d8670f2898fba2d8670b0e3956d9c1cc0221d670320aa1d99bfdd3e20e664f1c6a64d9becb1e1e0a49176ce3424064d432749db1329cd4226a492f329892d9bdc7ce86f66f347c8dad9bbccb632f94ad929cfc69294ea33a888063e466eb2138e367f566e727f8d1d297c282297517b2459309176d1ae02a85d927dc9f68a250ef45791792a3c91645591862a39cfd1fcd0ee1fc66e303584299a7cb8a9a766df713894671e66db41d8f758fcc09e8fc66d74c292492b7ca9e2b766d373a88759b3c6669b2c0960ff66c702584019b0c25618166bf2e68bb234466bb138a39a98666b732684859acc3b20ee850598be62e48d633b23ba3399abc25619186019aacc023258d099a9cc060ff66a33268d099a7cb9e342669b02d81219a5ceda3b59a054cfcb922ea8d092d2cb4a4cf440330184019a4c1be08f668f11e87419a2cc0e0ff668722989b115dc46e15d668306f89a9337ccde2ef667f3318176254647f300a47d99ecc462426677486831d443d1fa44365871f387c666557ef96197ee5fe667320e9d3e2b34fe327c8fe199bc5a21658c35632c7521d78756632666b802a48a83566676f29c6635c9c75998c84628e8ab98dac29e8da665f14d852e3e4665b2aa831d92ae12e8508a527de57ef1f197ed4c3d24a61787054c2ca322c491814b9d30a4c380593ffd2e64b880593d7cffe36a410b3d788c1041c106000810990acd263dd978692a533f0caa4294ced33a4cf80594d5d3564d6805989cc7f689c66570dfa6532bb8b59993c7561658839992c9f22d5664732d8cc65ee66431f287c25c3663f0bd88020e0663b34989be369663727f8b5591dcb1291d57ef1f087ca5fb62e3135a2e1951c43e951649f2c7a49d352cf9a352661f326a61d970c22e970653f125a53d922c48e92266173b5a615094c0ba094663302383f10f5c3a20f5426301e8261920c67692063b32cca3b1939cd269398f71249c9ae26a88a6249662f47e8dad98ac0c223788a9476c91647651e72458b1e47965170cf837588aca3a2118e8a2ae60c31d7a49d819ce663d34fd3285896d297ce423f48a5d7f5cb2a44d5d07212884627f81be2695ce37389d06110844e7f560072cb8b597f3e2268598d6688a5d272c18f55738ddba830843281951c3738a0064709fce1119d257f9e5167f966270f0a4fa134a511822ceee3d560077389d568018432822646f210884691b662328e88463a482e62ae661f1398d118c7e5363428c923df62db2238b222b1885209e8a6e8c7916e455a2d98e7c9da8e7661b2ca8a71985cf9e4174f2f1fea3d93c8c59a9844acf3c88ace3cb661332e8da561bc9628c4578b5e2986d983c3be0ee8745982c38e558509f02c909d46bc3a646b404701185e1981c0be04866031c68f7597fc6da55265fb322845d97dce1e17865f3112a5ef12e8c3597ac07696d65e72fea5e302383f9977c9425ad65db03fa5d74029065974cb9e34465cf0e3964d972ca525db65c719a8f51970cdfa16f65bf0d78a525af65b325198f5964cbe6964658311d8472) (ReplayFast.packedGroup 6 0x3d3585393f98520fc58cb52c839a5b258bf1df98ca62f50d33a082d21f387523b785c6434636b0e794218aed6c60e297bd8a3c0a622e80fe8a38c55677c0b28ae99db067903641f59cf3238dbe34451b73078c5246da34a46b59c30ea81420298fcd393ca522f6824e3938cc6a0159bb1b886091a4c44230888ba01b8bda9ea91ae32f869129ac08229a59b302e83160485963093a5f5040d12e403810164fcde20074aaf2ab8ecd545d51605e9441541c93e0819505472d1ca5d2589f19aa4f54ecc9462949611472c1761ff4bab2ea8d19439ca52020824e38786268db508729480823878626472411b5d5811a1b5993d046d9ba4ed93b21c89a261e1838a60699b206da34e67a8eda0e5961e0b786da421837665887ae2bb83361d885c62d6811a17e90e63b29d66422a19e62784420c359b31f0a34e67a598f072a29564fc39658758df8be81854e0d38291d587b32ba83d614c09e93b57e706da63d5e0c88e245a731272c88e27289995c1c91699f55df3598d8671a54eb2238916a02478f2c9878e924538345b9156902537f3ed8e8a8f64c2f2ca8e6e7f5a6ca614473305395de0e597050a8c72e1cc41af3a28fb68f741ab0a891c5053cc2e6738b2a28d87225c186da64f877a4df938293c8d1e0e2839a5f994ea0b792128aa8a92421a6763b08eb63b2a36a06a9fd62ae987a8d4805a90e814e06b91c253985b214887ae93e98dd30bd78267787226768ed63e797062c986da64f877a1e28e422a1838a30b97e61ef87ca19c998d667cd223dc547b39b94792a4c2de4218a9204657835c197820e694e95e0d7069fb82de5e0998e0c9967a6768eda3ed8b6226d921266c81ba67089162d082de2d6a4f29288aee673999e0dd930a223819645689919fbd7060e297e5351cd4690066cb2fd8ecd389cc0e9b287369358652389a3529fb684b303a6c99d9ce8a9d9a7bd9f2cbce9f268477b084fa7884da332d8da1a10e8427f2844276968430f0844e7695ca701b9ca58b5cbee34241538b58c9a0548485882e2028828d5a87d6317321813e063a31611867570ef83ba1d2672328f86059a3c2de0dd65b739087f1945c1ea0779c990b8c2e248540d710a8316035648b251a5518e7c4d62f7a5b58cfc4b27f7626b2e2a75573fdcba07f9ddd54ed53a89aa1de356a1e154ee1e687c8d8287f553754da48e922a0cd54ddffa80c849a7f8553301683429a355233a282de3ed8b5a2b88aea2bb8aba8fea33e0dd54f70c6808a088a699539c2de94554c734989ce3b5a39e47b946b455907673f8a963da543f2cba721502c08a0b0530f3319e99267c92a927480b171930e43847ff1ff946a0e2943d1ffd43e1ff94f60e58e5250247ff1ff872254d47ff1ff953a3e7899e1b594c51ffcfb63a287229ef95362b88aea2bb880a8fe8f8650f87fe0e594f6502899e0b78fa60dd8aba54ca31a8cf499f26794c7502839650f499f53987c2267953a8fd924a617943e53987c23b687621b694c5267ce8a3ed943ea10915a0e2946a0e5a7be2d8940a2b88aea2bb89b60b78aba8fe8376222899e34881962669521a10d4e650f87c23b6985e1d894c61b68396502683f115850d1fcceda17187661fc683b1df88399b6cdaa9b691eda0dc7f61cf664f99390e11c6c71a43868333fb9095a0bcfd6a054f8f3b58f9a3da4b6b3a28f8d011cb6a2df80460f7682b2fd888195ccc8695c682723b88759e5c48a3444ff32948a6a3fc8e499cdc982278658b1ae80d1944d08e8b790ba9cd61a72e78c79806e7d20ff5fa713d865a0fd40d3053842a0348ab97e4c6364455f8f10ba58a0f65f6f12991157d8c4ee979416b7d8816a7e3862e1849f917d8df627dba03a189a0157dbc61618ca0197d8df627d9861a7db5f8f05a9f8e1889fa505ac63618a861e86941671d6878663b416393ea51213684ae783402318d8a520e88be220f81660f781620088fe644b904275a817a0a54163058816a9e58295059ca5220f905641890663f3904244a82960599d690a4c24e0a4682338785dda07cbe618d807e0f665d701ba5d603f681b00a84720fe68173e79f21a04ca1e2d4680f26581de254680b91d90ef43b899190ac7e694963cf41d9156349a3ce0dba4e52a4c2260cd83750d3ccb62458b263498ed62d1888e488a3e24568a924518fd646089520d38f2906ec9fe06e520f26fa429393c24e2948e1e0a4920e39368070a4a7979e5886186aca5238791c9807c69e17e5f9709382897dce1aa7e59f72185a01d7e5c62a1849f9586ae03e7ea861e86a63eb26fa3e9a00c5fa448825e0c7579b5e7979a32d978d975e5d60f565432f388ba041a542216674b0eca74a0ff67ff023a7fb2fe83fd861ca4228d82c185de7fa8618d6e85d67fb35e8d7288c66770a9a6759b2c6769b267f7029806207680fd9eacbce46b885a4479071948e5229ea67f30d78295328cca212163cf45590768f367ef29c8e799fac0720d7817d9f9c66a9a267e3112a54d9f7c0b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2528f0e295414f4c18ea649e87f205392ad4a2ce42408414f9889c1e0b78036015804e010872205393324c7932a3ffa73a4a3a2a20bea6164bf92f62bb89b649489162238376457a381053dc1e1c892b69888b421d683264a5839a4a289162c8814e3f2a7c293c92824a487fe9b5a615053c8424f3814e408a61638d924a7f5930a4f1528b4a292129f093a94a5d3d69f0839a4a552b73b78eda4f752af4b0a7c24a9839a498527b1f287c24db8e8a707992a4ab47f34c18ea62d0927a41b92a64af832628c8b1a4d5926248487224ad92c62458eda1fc53570e692a549ed27a3a9534f168883949edc1e1c893369888036015804e010927a4e293863ff875e2c994a64dd92120e692814cdcfa23e993dd49ec7224cd927a4ca87aa1b6937149ed336438925a444924a3f5875e830927a4bf921249b85aa20e527b438924a3f5a0c21d7925a444839a1ea883a168933a1b692794ced2124d953371c89c1e4f793321d7839a4a592124ed936a83092ab168a6fd0aac7223a993064aa9a364d4805600d8042013a6224ce87c22d093563e98eda0aa934e28c8b164b383260e69272484934624587f3926a0c10aac8429869fd64b382aa38d83262c987f24cd5a379f092720e692cd4f0c7ca4ee534b0e7926d4a3ca1a91b528b4a2a73a4a353074c193494efc2ce90990e14eecede3498f714d2c38e4d283964dec7224ca536f64c93894d2c036015804e01083964b3933264c8ffe985924a0e78fd649ba7c2484931e83092fd4c1d2ba0e383964b350fb3a28fb243e52bb3ed991d41bc84200d80569869fd639b82b13a9cea64ae83964c14f6f2b0877e1c34ea74c1934a0b7a6623a98e924de4ea70b7a6622108f6e4ee9fd63a9a4f13dbda364f087d20b787224ef8f9e9988e7e3db924a3f5906e39086da4db506f68d93c241b930568dda36707c2de88a5a374c1934b0e2934964cce9264ac2f6998591b3cc8d09644d54260f819a68d59072bb9d25337ccf233759032ff8bbd63fcb322d458fb8be9036061800206758f73ed8ecd479c88e21491e563bc4de97848c7223885224588c6899899146cc3a630991b117fc5fe0ff58e33499469633e34e5ab57bf0e696a95edce623d457af3499db55b1c39a593567b223a435573cdee82255cb1c88b4d570c9b68ec55b72898d1d55fc80e527c1b60e04b4f2d396c648499129f0992a05988ae453838a0e597be57281ba548991a64c8d26488949e457a52649498e23dc8ede39798ed527d49e1f298ed52bce6e13854ab41d915634989ce939549f1ef937e64c87d61f497be39798e12d3d4ae0e696c5059d49e2d3816652a839a0e48e5259354ab8b4914e52a838a5ad94228aaa4a22c38b3229696c65b08fb61b58cb65b296aa3b590464928fd6a0586da63354ab394945252a8a5a5ee54ab8aa8b322b9a2d292897b252a9daa5ed54ab5ef964e1e18b2245394a63ed97c1529c9be32d8ed6a058d2651a9225254ced62c78cb6276891634994c651a820a4508951528c5a630d4937926a49d059d49e8b48b4e05994aa3558936528967a34594225ad96ae1ec96c616a8cb61d785be84e54a324d96ae528a2d235587223458936059914e50896ca1ec96c616a89da32d875e531a1e227c96b9528c9368b496b524dc1668b4839a528949a2c883261d6872252694a2355914e1ec94ae345a6ee9278eda7079c167a6923a462891624d94a627ca1e152acb4e527816655f839a29694a955fe492527416755fa4928aa8b321eca2d22bb838a059a67e29695b555fe2aa2cc87b22bb8a1e8b4a4a2355957e0e281663ed95b71b595b656fc2de56ec1b60dd55b734597be5eca6465fb881286f557f3558d1645396b65ab96c61d7a49e3b68fb61b592265b2a4fa5aa9076411964d527d6b21c899021e18b262d3838a0e697ae52782de54892129f081ba64198f663f98fa32d89bea05a4324894b4f2d395ba0e596b14fbc1ce45f4b4f8b28b4e554957e2cca2aa4fb557f8b495be5548b22572878632da4ee99f95cea05922641da61656d838a55f81ba0bd95c226fa43199fcfb692864ef4fb95512d3cb4e8aaa36b0e5a3692d3e2ca0e5a5ce355a2d22cc8d165ada4ee2d3839e508a4fb5b18cb606e96ba26fa34e5ab87b21d7a1e193be4a28da62cb8b2a49329696c18b2ca5a8b2644f27f8b618f7c39e55462cf2cba7bd630d8c28b3410b2af885226e888e0424cab2ba8ca98aec06e9f259273a28b6a9138f85453d14e3e5992691587228ae8fa68f764573a2a75a90bcaea9ef63df5b0838a5ee4807201a765649d14e3e5991f203a765633c77e1e196a5632c3160b88a5a90b4f472148f45490c09a21e514f4538f9e3e892421c8992a1c8a7c20e694ad490d14e3e787225b1514f1c88f9663299323e9992e490991664c99065b2a4f26498abe214839657386da2d898ce9f089b627e8e4252c914e64758cb3e5a4a26328f963e78fa21c8a31a64a43130c48ab98f6c04e015834a915636f93da4fe) (ReplayFast.packedGroup 6 0x419900a415a34a2be8af658093ca6b498f66eaa76e6d78c32032842a1ab86a23a89b961d2948a2879aa2080948e1f29481522db8a085948963dc44601a9486419900a4f29ad21599b5e02a821603f560322b9b8a0859b8a207948a6ea8c2a315985a0f0850d522c06a111948641690a2415a34a616848a9db9b5e30c8c566e98d6616b4c572fb8dde31e481f01a8446521906a4658ae26e78b5263d844636688be31543d7699881e0f54d4728d88ae22e9b9a258a705207c06a35599326e98bde2079ba2113948641a91963518dd237f9baa6e78c1e95b4d472079ba264c9ba62f78d562b88b52375a55e6ea481f2b88df637e8b510f5da660f5881e741806a2be8aaa5219056419a34a4028d466b4837602981ea580944d521d85a1229cf62f98bd26eb8ec66e84d4715085326eaa5566d7481f6ec881e35181fe6a84d472bd8a3a2b892765218fa63e8948a5238d468fe935a3d2970730a9705207d85a2be8af62bc8aa22a98aaa10c9b5e14ca65e14d852e6b49baa26c9b960e18f666448d5e6e984fe2079b910f5cae22d69aa20759a66658822a2878a126b480a604e9d0601a985a1228a36707906673d83d62f088766e65c1f8be900a05f839603d59632b88b55616d962707985a6999d0711398f5616d9626168ae27419ca616f5d072b8822e2d55c1f6169c1e16f99626168ae2729cdfe2d55c1f658985a6a88c361359c1e37a9ba5707daa270784d66e992123455c1f6588f0a5729aa213584ce6e98f3e6e4590b2948946642540b28d8a42197940968dc6e24d459632b88b594dfc8ba4df59332b88dea91849e319889e164ac75e1e196ad616db8a61684ba6a8585b6e2985a30d58f73b29ba1616c44a10b84466e89b5e699a59e1ab88226e5570728f8a3a2fba449582ca526eb53cb02981ee03f49e33d093c91cec85a1ce89e1580c38e03d5507260a56641f903606854c71249e9912fc4be5319e4212b9e61531c4da12ca0cd12fde7283584aa84e448f12384ba13284967fb448f12f9e2a1239e5512fc49a12f9e0d4f7c4ba1329b4d44de312a1291354f5c0ee5a553cf2519c3d4f2cbfe98d53c72509c454f0cabe61653b722d95054ebc8ae90e53ab102a32646753a72cb8b3294d53a321da4229b2539b27e82f94e5c8ba21753933e694c5008c07e008538f01da39d4e2c0729fc538701ca5a14dfc06e9ea537b01ba5414ddc62686a533b22393394b5c0864b55373018a58d2e9c4922e952632c792614b1cb264b150e72f890e5042cb12042536f12ea7e1218cbea218536b126a5714d7c4ee8e1535b3a298f54d4c626658534b0369ca54d1cfb69d94a6b2f88a694d0dd06053492f023a7e5055c15624b4a8f2d08a8d4cecabe86b53373e9a6114ccd60258253072c5a4514bbcb3292948630218861272cf6a5e189c9334cc8604f911a44a912e8c091d24098466334877206352d72faa4420f552cf02586660fc52b301d894207981854a5e43e86652934a49296800843e814529710d842e859529382ea0861129fc93fccbe23fc437b2c28aaa0de4dcb3268dc949cc3ba00a804e052a291498c9c25c14ea7067902a4044bb70d4a3612e9cc8a1bb845d29ccdea210cdee2d8467744d867629c414f498814e2ed93423a98bae2e99a361fe8d524d792ce68d92724d48fa234992923f0935a1e18b2652988424d152934d48bae2e587224848d0a4d2a25949cc39a49c527b1e190212edcbb6988838a4a44bb749e814e2ed838a4bb4bb72ed87fb1fe937d2edc38a2ed528b3498fa23dd4bb74de9332985924a3f58ed63e78f0a3a98bae2e98b960e48bb649b89322c7a6fa9f08d0a4b5931e35485b234994a632d882a86252872c5877e4a252634ac926205392860e692ed4a1d262394839a4a55263053928639492620e5926d254cf9a25452b30538ea64ac93061c8a7c28d38f624e693a24bb93362c793394d9d1ee98e533b1e194a54c1cf629f0872248499324ea93ae4dd93364c187d249691124bf87864d393394acd2b24d992124ed5367053a34e8b393914acc14e3a99366707a34e4aca7c23ed906e4e6a4a24bb93968b6938d4d9c14e8d393a54d5cab6962534b4d18cb64d653074eda6164dd52f734885754b9cd263a08f69233cc4a2334f2f3a28f2d4b1c786a0552c341da615210c8422128a122cb896d4afca262d852b72949fa14abcfa24f049373b68b4224589354a5d34a4a952930e392a54a3c92aa054b4b986a4827f5416398981610aacd26479414f05382aa2d287220e293292d2c14e0aa93062d2838a4a94b4b05382aa2d2a62249ec036015804e010838a3ff4b4b05382aa3a98b4a0e4838a2edd2fe484926d2d2ceda0ca8b4224583922c78bb628c930a2d2924a489838a985a0c249e8b624c78a2649b527b3ed8fca4f54bb70e4875e3c286e22eb8bb649e928e3ed8fca3c192922caa3d94a4cb1e4f294a64f1528f00d8056013804293c838a4b9527b3e58fa693c93c645be7c21ff47f3450916e)) (q (ReplayFast.packedGroup 6 0x1969a710afe30211642b7430828b8be8bb509ddb666e0866e6ca40872b8884e2bc897a28d9a866429a5901fc07e6cb828a09d8086196a7fd021c07e6cb8276023828a0219b8a2bc8a3e28d8a422b89ba20ad9b9a6a8892e6eb940a1969afa9a98a526e9897a2519896655843e1899b5e6e386a218042b728d807e6cba30e09d88f28fc828a2bc8ae225d8502196a2b109dc28a0219b8a01f9b2e699865a09d83020af9ba20ad84521409aa26e9820213da3526e644f725193790afc07e6cb828a1969a660219b8a2bc8a362b88bfa3b1a7fa6eb92328d4a6ce0099aa21409b9a25e9afa6e989462949896655843a1899b5e6e386a296b427701f9b2e0a2865a69980866e28af228d8ae20af8bfa3b1a7fa6eb92328d4a6ce0179aa212285026e6897a6be82026e9894629493b275a995644b827640981910afc07e6cb828a1969a660219b8a6e884526a882020ad848a1409ba62f18d860af9b9a22ea7ce251912a47491be2d98c510afc07e6cb8af228d8a422b8a3f28c3809e25d82be2818a0a6be940e53282821ff42b76e8807e6cb828a1969a662a8a2b26e6890622e84f6278a6c66eb82b66be44f76e69aa20219b8a2bc8ae26e9897a132a5b10adda6601f9b2e0a2865a8ac9b9a22e80866e2845228d8a52624428b0219b8a20a9b91063c9328fc40cb22ba30d021c07e6cb80ca13d8afa2bd8a3e2908086190860618081071a78741021c07e6cb80ca13e9ba613d9b926a880866998af62bc8a362b89b8e041866619a9afa6eb8f5a0d78f1a4399b9a8fca30e07f89762829445041c07e6cb80ca13d9b926e381062bd8afa1d184fa6e99aa22bc8ae28d49b9a25e89466508ae22bca35225e875a5b6410701f9b2e185861a6bea84a6eb40cb01f9b2e4819bae032807e4b39b2d032c07e6cb8afa2bd8a366bea2e66e68a520329ba22fe92327e99aa21909b926e387460d790e65c7876e5af40cb6be807e6cba2e66e68a520218aaa0c78aa20218c462419a666e688ba28d8306581408701f9b2e0238afa2bd8a362b8a7e66eb80866be80ca978a6328b98c0619686426e69ba63d69b926e387462948f1a43999fa1da8b4d032c07e6cb80866be808e9f99bae2bd8af228d8ae213d84fa6a89b926e98f5a3c6835e5db8a526e6a3f28c388f225d40870238a3629086660c682bd01fc07e6be82b6032407f61683c23a89bae5808afa2aa81060dd8ea26eb8af62908aa60639b5e14ba65e6e5807e33d874a5fb407f6e585366ea8ea26eb807e0219ba22f4985a1228afa2bd867e1a89b8e1d2824e18783de41590b246485d617786e62df9b921c986626ec8f361eb418f0419ad201f80866e8843630880b292e9485041c79e6e683c26168ea26eb8afa2bd9aa20d4810606389466e989e26e4850618a967e14e864a6e5874a6e386e65a1418f01f83c261680ca3a89bae63d810652190668be90624109aa20d48ae21e7848a2bc881e22b8192063820a0069b8a04b968e0c0897a13f9b9218a8289041c0860419ba1207c79e6e6985a0219ba212292d6041c44a10d81066e2479f0f0985a0328ea26eb98f601f80866e88bd21228a3e28d8a42024a40e30288f28c29b9e24c881e0f7860e187862a98d9b8e6e4879e181481f03280920219ba2419a2fa20783b66d784366379275207c81e64c58f7088960314189e21434ea30328ae23a896020898b55582c0929e156036b48ea2075985a122807e0219ba22f486360f790668be9aa204ea5793a8d85a122807e0219ba22f486360f790668be90568d280ca3a89b9a02496025829b5e10d8c22644927663d9933032985a1228a3a29080b60169aa204d8185644c0866e88c2210d98de63de7de6b458df032809202d812623c881e6e7560b032809202f812623c9b9e2078a3a29080ca02483b602f805a04d985a12280866e88bd20f790668be81866a85603032809228d89328efa78623c9ba66e789426a84ea3616848a01f80866e88bd218d83de419912a41890420328a5275a8a6a22b8ea1522c63e1414ea328d96021ff4087032985a1228a3694b9b9a0218bea3a8948a6be8ec66eb8a521ff86360f7906644aa30675a8a6a22b960304b83020a681726a8548b3a880ca28da52e6e68bea021985a1228a420c6808a0af812e18388ae23e83de6e7906644a885a24f9aa13a8c0ca28da52e6e68bea021985a12283c20759aa20ad9afa3a89b92141862a088822e0f79ad26e7906604e893e6374ea30f0985a03282b66be8a3694b9b9a2fa80863a89b9e08b88fa0898d463159b8a6b489e230c8c2a6eb9b5e6ea86367e34ea303282b66be9aa228da52e6e683522bc8ae226d893e25b8ea25d2866258242b728d8a420c6808a0ad4ea30328a3694b9b9a3b1a7d66eb4d4708b850d207c20e6a843d722b812d041c5326d740cb69983d66e2881e0329ba2041985a0f08d46143410769983d66e2806a1119486419900a8be985a1229aa208080fe04180120e5817d032db8a207806a1119486) (ReplayFast.packedGroup 6 0x71b476f18f80451a3c3c20118456160948902bc04618f876e0f0866e01183d21258456160860e2be8af6141914e1e78886423a2de1a3842e27886e21d085626d980ae6bd49e328f8a421b48609221cafa12596c2011813e1158af628f8a36290881e1ef8742116860a1ba9b061b3a2bd207c046125813e28f8a4211686e2182875a1a79c011e7cdba3739c811dbc076125813e1838bde0f790568c0a59519bc04618f866d1dac07601c9af11c9ca362a887691c0cbd22f29b5519bc0460ef83d2125813e2bc8a3e28e8ae219b9b12084870232397066c58d9a1c9893225b8c022ef8c1a30e9af610f85ae8b090a6000a5591c9c0460ef83d219b87025c19b12125845628d8aa21c9893e6c3876b9e1a70602489091c9db120ef97066c58d9a16085de453990e36d9b251c0db126c18ae212584561608af21449b1a25d89420d696b519bc3d2125813e11585822bc8ae201c866e144897645387020d79c0a7069c2e0848c862508d8e061990e4098dc28d79c122f18ccd1c0cae22bc866e25d8456160851212596b61c09c0a2509c191c0c4962b88456160866e1448af225d96b6011860e1c086421c9474b24f93c51c9c072125813e28d8726084893e250a7ea6d39c46719901a94ba2de6a184460f3472728d9c567169b464e389460809c3e94b9a7d1c0c60e1258ae2115858219b85122bc89765ad80462bd86421928f5a2d387027168f1a717470301c849604f8212250a7ea6d3901a8b7a74519bc0460ef83d2125813e183970619b9c5619080726d1828a9d1466f01183be0f49706115858219b835e7048642141a5f26ce466f08483be5c18072125813e183817e406a2de19b9c129d186426ce466f04f8072084849605f901a8b7860e205866e453870236696c236da7461909b591c0c3be5c1860e70d86426d283ce10b85626dd466f1158582177c64214140470f48046125813e115858228f8a3a6c085de6f6835e19b9be6084a7ea8be90aa1c08c8e1c985060f983b22ef970630e9bea6d88d9a10f85ad1c9d14e4b49bfa5c18db66fa8d9a5b047036f98af22b89bee14486ff25da5dd19bc0466c083d21779bda2059bde0d78072125813e082a7ea40690128c0866e6fb936a1bf466f8bba2de6c084561838dba19b870228289322589be275a9bf61c99bea2f383de19a9b351c9cc2a315470311585821c09bea5c183b2141a6bd1c0e3428b7860e1c0a7466cd47033238a3e28e83b23018bbe30e9b6210f8a9a1bfc56a6b5466f323858228f8a3a508926614183e65c18bbe5079bea30e843e6d845df01c849604f828a140455f36ea5350f4c3d220a8046125813e18380721578642192863e7089b3a709a56a2f98885157c49604f9bf26f6a56a423a2de140c60e19686626cd83626fd43d3011849604f860e6c09b1e95a8642192908e6bc9b228b7a5910d8cbe60f742bf1909af102bc49604f845a425859e95f404720a849604f860e01186f202b80760af9b066c286626c88be60f790568c0a56a6c785626bd842e0f4856a6b142bf02b8076125813e0ea860e09382be95a908e425a2de42e83ce0f7844a10b8b6e2dc8be61778fee19f80a214086620d845036d9a5ae704436371ba5ae6e042bf02b836201d849604f860e1408076125813e112842e6dd8ec60af9b810d8c0ae01d80461bc849604f860e0d89c0219882be70e436302b85620d845030a2868d0d8c076125813e1839c221989c860afcbe60f7828b0a290650adcc2610340af125813e0ad80ae0af8c8a95a908e425a2fa125813e11583aa160860e28d865a19a9b0670980720938362701a3f28b9893214481862588212702436338790ba20f8be23fba2c630680150afc0461bc865a700856270841a72e0846102bc2b601186f21bf87021b8860e6ce9af21989b563879b3e1ab824e01c9a4e101849604f8a2e158855e6d49aca322a56a078908e425909a42ea2fa40d90fe177a3fe0d882be204836a06781a602880ae261a5ae4629b4a4368d72307869a34c42bf04f84966d4a56a42690fe425903642390ba0788c8a2bd8aa63d88f7e0af8d320e28c1a005819d0afcd723b29b490adc046125813e0ad9b2a6ce9af219880726d585020af9b51140c24e01c86f26cf849604f850201c849604f83aa965a53e6d38b822dd866e41c87266d28bee36c8c2a15a9aca02ca7de3f3843a4468c7a69788ae23d8a6a6d0472710f8a9a15a9ac919bc072125813e4058bb5175c43e6d242b701186f21b8865a6c186d21969b6601c849604f82b60afc50295a42b770083b2115858228f8a3a70882b60f9851232397062ef9c12306843e39a813e204856a0da9ada07899dd0addc2270084962be8aaa4539c2e3de881215a8375011c2b6125813e18382be01c824e011845a6ce908e19890ba4d49b55011c04694484650afc49604f860e6c19af219880766c88be60f782be41542b70ad865a6c142b7125813e01c82b60938072125813e18385e22df8466140c28a42544f7))) (q (q (ReplayFast.packedGroup 6 0x9cd9b451a1c6861a28a2e28d87da1bd86fa1f7983660a8a4a29389862628add1e7c0861db868e0af804601f8b721e786d22be8af62a98aaa15285463e49b3e0e18b4e11b97ed1e7c072183844a198879e419a2fa8ff854a6b94b730d4868d1dbc0861a382be011807e18380ae1db8b8a30c8b7e0d78b6e01c8af62a98b721518f922de8aaa1528afa151838628f8a421129ae670da3fe2d3901a960a2de02483de2fa9c412dfdb3a1129c112dccb721ab8b7b2059b3d2dcc44a1ab881670d4b6f2db844a1119a812dbda5e1149b491dbc08602b8afa1a382be011807e1608af62a98aaa15285463e483861b4842a02f8a1613a8b4e0d7876e6ce44eb28f8a4211b84ea7444b4f5aa96ca1f9964d285db3e1119a751dbc44669c44eb0ee8a3e28e84766408519021c68e011807e0ee8af228d8ae21db8a0a28580862db8472a06a2e6303897a1969c1a7099c061329909021ca16011807e1db8a0a19a8b4e69c9a866a384ea132a2e60219a792d3ca1619a804601f876e282868e114865a01c9c1a7099c12190854a2d99bda6b69c060eb824e04e80a620f8a523f3911a0984a17011807e1db868e0af8a1619a835e1308a0a0ee8a3e28e8b4e2efa81a2db9a8e11d88852dbca3a290808e9584b4f2b88af61d38f5a0d78af228d8c120f9897a5af8b4e5ada6de2948f1a7114a17282845219a835e13080722859c6e190854a2d99bf66bb9c4e0eb824e04e80a68ff883e4874a172b88af61d38f5a080835e285854a2d9835e28d86422db9bee6f88f1a9724b6f08080da0d780721608a360eb824e2db8a5208c87fd2dbc4c27119ae23c6813a029a3fe4c9921d2d9caf228d8ae28fca30e23b8975285c58228d9c6a71986423598f1a6fa90e65dd94467108e0a285a3f1282c3ba28f8a3a3268c062ef476f1a382be011807e28d8c1a30c876e1149c6a190866a1969bea71b9c120eb8e1e130835e27884ee8b996be2949c41278dc1271b8af62b88f5a7198d663208f1a2f58cca4c991a11dbcc321a382be011807e2bd8ae21db9a8a6a084f61d384c20d7864219a9a6e6a383ae387888613b9a863d68f1a4c98e45221ca368b996be2949a791dbcb8a011807e0ee8a3a29088851a3c04601f83ba1838a3a290868e1db8b8a30c9b161149a5a221c08e02f83fa11c80591dbc60e011807e1a382be0ee8af628f8a3a2b8876e69684526c5866a1968bfa6c89b062ef84c23269b1a3d68f1a11d8b4d1dbc3ba2be8af62bc8a3a2908aa62aa8ae202380be016854a151847e11ca81a3e483866c2a2e63019b1a0a2897a13298e65ec87e2645468f0ee8a3e28e8a361da9af212e844a1119b16696854a30ca52e6b19b0e04e81e22fa83de419a2fa061828a0f4cc9a76b42bf011807e0af83d26bc868e10b88851a3c04601f82be1da83d26bc84ba1db9ac618383ce415906640aa2fa1a388871539af50f4c04601f855a0f445d710b85d5207cec219e476f011855a01f43d320a83d1177c43e2a643d30af876a011807e28d83d212285de0e9876e6b29b3a18f9b3604e81e202c84f20939b4e207843a10f9a5e6d2a52e6d0883e251922d207c13a20790124e1481f02c83a68d28fce2dea7dd1dbc48a183842e0f39056419902a42ca2fa1a39ada18f86626b59aee093a8221a085566b7468f04e81e202ca3fe192c38a06745df0f4848a0af876a011807e19284f218f86621539b2a6e09b626b39b7a04e81e27e49056419902a42ca2fa402935206192b224c89466dc9b6e177809269885560299b6a1f1819d177ca368ce887a6dd88ae23c844a4f29a610f4c2be1da804601f83d2177864b1539b65177c60e18f86621539b826d89b2a09384ba2f983de41590b2a0893521f085566da43d30af876a011807e0ee8af228d8ae20f4842e10e843e6ce9b4a69786625c1a52e6d593de1779b4d0f4cc9e0ee83d2192a5ee6ce464b2bc8a3e28e8a362b8866297b9b566d28c2a5c18bbe4f79b4e2fd85df25e990a6d043d31838c220f4863e19885de97c9ac9177c702308a7de41c905a4db9b366d5824e17785566cf43d36ce9ada12e83ce3e0a7dd0afc04601f85560af40cb03f80ca70142bf196866a190804601f83ba32783d2183855a153864a0af88166da42bf13088166b79c360af866f10f9db22a6464b6f69c266c19c127009ada6d9824e177c68210f8a9a8baa8210f4ca3e28e8c2a2fe8bbd0afdc026c2a3c66b7428b6c689466c340af12e84c26ce404719b80460f4849611580ae0af828a18f85821909b3a141835e45396c23739b590a2c04618f845616085de01180ae0af83d2125813e28f8a4219094a26cea7ea20590126cfa3021a7856a1829aca1b8a47102bc0460f4849604f860e01d80ae1a3876e0a29b0619294a26c88be60f79056419a3028be817e20786ea116428b01d83be125813e1838af62b8864a0a297063d68b4e5288886406a2de7db83de2f99c79221e7ea0618cb6706428b192849601d813e183828a1e7e7460f78be6) (ReplayFast.packedGroup 6 0x2ef8bfe6d58a5262a98a262b89823d99b463799b59063caaa1528afa15183866cf9aca3268b8a108818e2609b4609e828a2838d0d0a2c79a5fb427b3268aa63468dca3cf8ecd098cc9a6d483ba2be8af62bc8a3e28e8a362a88aa62aa8c022ef8c4215289b26b284221518f926cf838606389826d189628c28d1a00a879a9ad418f61d98a61f99791007c2be005801e196804601f826230d84ee20a8a367069c2270495de3208c1e2f18c4e46e919a0218cce0639c05098caa22a9848a13082628b99b067089c123018a0a701807235c83fa310808e1529a726b682028a3426313084ca70640cb6c69c7a2949c45007c65a0078b6600582be032827a098828a0d7969a0d69c4628d9696294866a71e435b2518d6671242630af801600780ca098827b2b88af22d9897a7069c227018d662519899032cae20078af22d9897a00580ca7069b0670189460d4968d032c0ca2b8801e2d980162bd82620a2874a0d7827a09dca365a589462149c5a23e9689098cae20078af22d9897a005835a5a340cb2b8801e2bc8b6625e80160af80ca0989a5a69e9a860d789465a342633558ae20078b660058af608082620a2874a0d7827609edc4670f8df23d59c523c5969d09dcb661d28a362519c5a5a5941e2148a225a242631308ae20078af22d9897a00582be5a3835e6c79b1a0989b0e2f68085098c2028d790ae16b40cb7069a726c19c2270184ca08080622f6894602191ce474a2ee401a2fa0988186064801209e80f5007cbfa005804601f83ba2bc8a3e28e8ae232684ee7d8801e3188dde30da2e60fe84c225b802a346a6b61e69a727019c0a22d893e623401f007804601f935e1968af62b8a5c5007c04601f9fbe24c935e2828c327d880160af8a363cf8f320079b6669c9b067089c2608080629db80aa41c907e447900a75a80c9007c04601f84ee00584c230d40170af804601f8aa22a9801609d843a13d85020078a0a13b8c42453a5e60f79a92696835e3b088866a3401f14084f609d843a10b804601f8a361da9af21759a5e94b9b421a19b3a18f866213c9b366d5914e0078a526d685a637699211a1c276175842e163ceca162c82e6d6450313d827610e842e0af85822bc8a362b885026bc85d66d49a5e6d3a52e25e9b422f6894602191ce8bb9d6a6d58662146a7da6ce4503140874e13d827610f843a0e982be011807e190866a1629b1671a9bea71b835e3098e1e278458b2b88af61d38f5a2bc8b6625e858e6969a866a3835e162458f2b88af22d9897a2bd874e3d6808e979858e6c69bee71e9c460d790e63c48eca720458f0e9858e6c79b0e6c09b223098c8220f8bda0218e1e468458f0ee8a3a29080720d7858a7219c4e2f6808647484728be805a8ff80b66bb458b0e98f1a2f593265d489467129be23098d663208e1e8d9450309d843e0e982be1969b067069c22704864219a8c823098b666f69c267018e1e2f58a5220f8b8644a826113dc4c213284f64f7865a70644f716284c2122827610e842e011807e28d83de1da9af21759a5e02b863e1989b366d5a52e007cbee3268af228d8ae26d0801e4dd8a523c287fe3468fd234343df94184f509dc0160f78276130865a6d942770f780162bc8a362b8850209da3f28c38b6625d9b7623c8452698427700585026de83de0f09af601c82be6df9b6e2f6894602191ce474a2ee8be9d6a09d835e0828191140c3de0059af60af804601f8a362a88aa632684ee3018a0a8b9914e0fe8c426db9b8600a8dda121935e1e68f326d9a5be6e043df0059af601c82be6df804601f860e2bd8a362b89b2a12e844a1119b76698a52e6db8bea0f7906a8d780866de8c9a2fb850224c893e6dc8dde8b58d123b28ec613c8f51140c60e6ca9af601c8bea0f7906644a9d6a3b19b81021cd66320894633340170af804601f860e28d868e01c80861db858e1528c320f493de1408446005a59e94b867e1a291161a190666ba9c4a8be813a0788946061468b1839c4618f86622fa9bee8dc9c791a1ca3694b860e2f791163598c82419906a8bea35e33389464e19ae1005c60e6959a8604e81e218f8662445938e69b9a8e4158e1e40a90b20058649140cc320f493de15280721838a366d49aca1a191d241990c26d38d66320868a6d0a52e18f86621409b560939352a0887c21518a151a2c01e2f68ccd0f4c3ba28f8a3a0f44687078813a01c83ba28f8a3a8be912a1a19b420079d6a0619b564f78bfe3268bbd007c93224f89466d19b4e3778c9a13c801d1a1d0368be81e204e83ba28f8a3a28da52e2fd9a5e2ef80a632681a24f789820619b4624ca825163c76e021868e0af804601f860e2db879e12e93de162858e1529b526d29aca18f86626cd9b561c0824e3878686a0890c2431916a3fe86f66d08c021a246873878aa22bc89b26b29a4e6d480be2be8af62a98aaa19f842a1518b8a3e49b3e0e186864d490c2431916a3fe868a6d086f72948e491a2ca3602488829e188ae23c8932)) (q (ReplayFast.packedGroup 6 0x12d84ba7a84a4f824a141292e03a80384c278c4a3b8349e6e12aa13528bc496130a0ed285c84621289a20534a0f54d8a0e28584921319fed285e00a12b9fdd283d53692384d299a45eb17aa395282cca23d549e32c493c1267cb3a3b98e5a3d4498b262a01212d84c278d498b7a9a03e12ea145261cb4245e44bf08e855a383449b12f849a26184965314987126a0f21309e55126c4c6132849a79145f317c86c925fc03201482c11dbc1ca8a4448f123876d25dcb3a29f476f1db8976135a33d25dde121299e41250c58208781ee77a492b2cb8b55221cef23888f9120bd1ee369481f1cd8e2e1d04817025a6c22e483fd1f6e65278745ef17b8e311dcd0e21dc899d1e8c87e29e479f3b5a61624aa6f91e6c2de0c7476f123a00a83584a279c476b7f59246138476332d8fa62b34653194a6891d2cbda01e8859120c0f6120a5551c0c6da0b046ff2f4844e73d46fb12884aa6ce46f72e2a5d1176c44201885d91acc6b22ae46f327fa6811a3c54a08c468b75d9d3a1bc9d651a1cef23bd8e6a933465b7639d923c39d85103c40e746463f24590ea1d845d79d78d0916bc02e049458f0e49425103c40e828458b3e98731140c0969fe44f30e297f513ad0de440440f1139fc10f4e09684a842e10f843a808a1ba9ff9d750f3d6720afc39251142b71d4a7190a2c7861d796d109dca429c8417305c8c360a28166572914e0ad9422484a7c25ad96c232d89d299b8c4a36b818e47b827641d87d28fd42b705c828a05988ae453838a0ad8e5254882be52694b21ea86da52442bf05c8c3605988ae45395ca1e1838a0ad952239492129f0949e1ef82be4d3992e63a86da1ea98c50afd14e440910641d8fd698598f2645a49e64b42b705c8c360a28166572914e51492129f097b25ee8cb6274a66e3128dae06391ee5ea90761fea6165f0428b0e4816622b828a54896c50a2c39205c828a39496c50a2d5ca64aa792572914e0e696ca09ec7d28ada3f509dd6ae1fe96c905cc1721b597bd098e4325eb418f32da62e83041735728f0a453817206392129f08d161b597a61cc98d61b68e5206e8cb62c787ba63498be63696aa705832624d418f1b5949505cc6d60e296a902bccb65ad408727fa479011c7f6901401f1d293ce716401702180460af8016160801e3b2a665007ceca57740171838016007876a02b82620f3905a428820a16b404705c801602b8046063807d05cc086007804601f827605c881d09dc27620a9c0109dc2be2a98af63e48276021801600780ae011807e28f8a4209e867e0a2860a207428b11b8c3509ecc361b48afa2aa854a61f838611b978909dc2760af8aa22a98c4209e88166d9427b09d860e005801e1da80ae09883ce415a34a0af827a0ad840e3089c6909ec01602b801e011807e160867e13a8c3509dceca021417328f8a421ca869e1824087021883620a9c2d021c60e005801e1da80ae09883ce41a91968d782be011807e30d84f21e8827a0a2808635d8d8a71d40870af80ae098860e005801e1da83ce41aa35e011807e30d84f246587a209e828a2bd8aa63df905a42890660ee858228d83d238389b60219b1a140893213d9c4616b820205c82766a1450330d912a0ee847628f8a3a1409c7a75a9c462fda7a1140ca3e28e8589021ca3e28e8bde02185023338cd631f8f0e721858b2fca7a1140ca3624c894613d9c49021cbde28d8c82021a2e233289323c384f61989c4d13dcbf6a09428b28d9c8a7208bde3598c820218cce71489322508bf6a099c6109ecaf62a98f7e1608e0609e9c727228bd28de427b16083d2362a665098c0ae00780160af804601f85822bd8aa66d482626d28d7209e8f7e6d6914e0a284f21e88e060f4d8b23e798b50a2c01e09e858a6ce427b00782be6d482626d28d726bc80ae005804601f858209e828a1469b3a0d7969a3798cfe6d187265a3893e6d0428b6d48d723078a3613c9b4e2f18c828dd91ba465919a42b808633385ae6d0893225082026d19a5e23ca3bd09ec0ae0058c35098c01e6bc8352160801e02b82620af9b526d38d6609e876a005828a5a6435b3e797790a2db523208d660a29b5a45387a21989b563c3969d0a2cebe37c9b566d18bd608489428bf819109edb4e6bc8af22b8851a6ce914e0d79b5a5b08df21bf9b45098c01e02b8016011807e063858e6ce418f13c8c3502bc01e1da80160af804601f848a12e93de02b9af26d4818e09e82626d0427b0f48c326ca8a3694b9a5e080a76e02a907241f897e40280fe22ba82a18f802a1989b369ad9a366d542632fb8c9a6d48a360988d0e3cf8f426d69b5635d8a5262a42632b88dda3778b51063c04601f801e4f78c9a0af84ba6bc80ae12280160ee8a3e28e8aa22a982622ef818e310426312e801e011807e0af801612293de02b82626d09b526d28d726bc8a362ff9b5629498aa33b989605e9695063c2626d09b526d28d7232683ba2bd8af228f8a3a28d8aa22a9854a15189b26b28f926cf818e) (ReplayFast.packedGroup 6 0x36d895613c839a3ab482f2738d2652a882d3abc38a394947136dc95613c8db60e686da39486d60e28e6b51692865154db725584f2158839a0e28e5251d495713c89560e58e5e33b4bdf0e69415255c95613c8d3d255c4f22558a630e58db5255c4f2255839a29883964fd4a633e987860e587d2985925a444934e4fa495713c85620e6839650549130cf87f6435463f0e2947513cc562298891225586d618f97ee2f784f21d6838a60e979e5fa8fa21c6c71a4d34bdf0e2984118fd2122c68a3206e86da2f78b4639a9a0265e9a2268c87320c987ca3b7863d39ac77a3e88e5a0c98ede39a99c666d8f2a4ab4e6b3b7832643887aa492995e2619969396cfa267c98866648d2616887d23a0a60220e4bdf1b682de06e92126899a3a62e9a4a66089be06d83762bba2aa6848c4a59e49572448a6215886d639a838a25597ee2b38bde39649573b587864848b1a06e8eae0c987ca2b386da320873265989566564eaf3ab87321b692866514eaf06e92123ab92861f486da3204e6b1b5838a39a83261e192122c68f36606983e5fba0c23e9923e4448f3f4d397a13cdd21206e82de3cd8f962d68aee56e4f3728c8ef61cc86da1f0a5b665f4ef7046a49e24d923e67298a644487c24d34e6b1e1921268199ea5fe86da3e98cb6653988a39085a299c87be52749132988e6a0e5838a335891258f95fa56883263cd4913484838a0e58b1a3b58f3e0c98912567961606e97e65898732255c986492a615244c3263e78ed6484838a0e58b462c68a323bd9592529a49e2559596489958e461891276a4ef72c681ba5f98e473e78ef61f28f9e575a61649691123914f3f57d8ef25624f373b781ba58a92124ab961a3cac9864924ef752987725764ef33e781ba57b921252995e93abcf9e5f481ba6629212529998539aca621588b1a28c83960e28cd657f964659095a60c98fa639a4ea3284897139ac1ba58b921224d8119383c80242d4a631588e0e1b58a6238392120e2a34e5fa984260e98161f48e823e88e6a5e786da5f28cce0a1934e440910641d8c5a4a28f7691d982634889f66014e6b06581be4839825298ce0e298a34e0e28bde1cc9286396c6da5f14bdf3b58f9e1e192120e28b1a2f78cb65298956a05922641da6165f797d6392e44e38bc11e3b2a3552f7cf9e5f6978e98587d22f74c833b58f9e3208cb6529a81664e92c24894c83654986264d8bde4b94acf3e787862c68e429eea465298c78638392120e28b1a8d3983e6068fa632d97a21688c821b697ce0a18e422b3923a48d9d2e47ea4762988dae602884e311811e287890d320d83e26d89d226f8b566028c8260a4e0f0e283962c68e0e39795a2569959e48487863e78ed65648956529958e5658c829924e0f0e28396383a34e5684e0f4848b1a1e18e2e8d38e0d391d34e56b4e0f5679586383959138be34e5694e232fb9361383e61632d928d37cc88e26e91568e34dcf4418839332d90698345631588b773eca455158ccca158839a3278fb63a286da90b8f7e3488dce484a44e928838a5f1981260898020a19381158c39a15848e323898c1158ccca0e287221fe8e8a3ed86da90b8f7e9d98c9e1de87ae155856a158853e3538b763e994725f298264848286605a4a24ce98052dde14682c9f3e83f859616880b205099de0678b7640ba3221184ddb353814e39a4c9f3ed8c9d373c38a51b4dcb478a3f91dec77a0a24dc32bb8375362c22e25c4ccb3328d8936dc39a5034d8b0e592ba33bc39a33b4d3f0e58d330e69411344c75a1e194fd33bc38a4f94ccb4ae8cca0e58fb62d7838a5644cd71d6878657e4ccf1de87865f24ccb3328cd69008d220e5838a8ec8a1e27f958e33395964e082865604cd70e5838a5688fa65674ccb1c88cc9333cb329008faa3b88e664d68eaa3d24ccb1fe8b1a28c838a0e5958a568959e0c9875a24d8fb69139595327c80e1f64c832b99da9318c1ce934a285315c7225db4c5327c8b610d3c9be0d34c3b3a2a52a8c74c3735ba13513ac7c21d485c620e84ea1c14c1f1b6996d306ca9208c4beb1de878665c4be726c814d2f2cab273547e31f8832a3b78be92f1c3c67854b872e18fb61c89a1a6878bca66b87d2985925a444974a1c89a1a1e18b863e58fca685934e6254b872e18be65844b872f1980e2d68aee0b7837606d8b852fccd3e2038f892fac7662024be70e597492f7c5a28ad4bcb2e197e62f24bd7349a3ce76d4bcb6038bc70e297492ede2b63dc4b871ff839a5d24b834988eae9be4b6f19d8b6d2dfcb7e2e0a02e1369e252e0c4d21359e952dfdece81884ce87b4b7b14685069d7a6a119de31219d47e73b58e820b487e6411924a4938fd64228f1e92b8f292b5e3e22b5a3e52dccd263b58b1e32d891651a9142489a7292dbe4ea44da68a4714b672d992ea1e1939d2d9c75e1d693212d3d15273b42b71df82b50a2c28a5ba875a6524adf77d9fa212c9f7529fdea688184b283f47a71e98f4d293caee1d14a4b2928a4e))))) (q (q (ReplayFast.packedGroup 6 0x39486d6071873253295421ea94f9071c6da1c88e520e683960468d122caa7be0b586d60b7a67634789b693c8f9609884f23b5830e53594b60c994de2dca0c2538922627c81ce41da39a0dd8f720a78b02348a68607143270c98ed62c9838a0e6893250fa2d253894da34992ae90c888e492925241491ee489985e45793364b187121c287062668142189a5960d998fa425430f1c88b2a9ef8e520b586da93c8f961b58d1209884f2985925a444934e52087aa51f426353494f254083263b684ea168948d046c2de1b592122caa71e2dba6769aea7be4d0a4f23e586da34787228d381b656f949e1de87ae44883221ef811a1cc82620c3997a1ea9a010c3e71e484a4f23e58d1e9858cee4968e36444876a20e8b9a1608c19098d3d26929a0662d997e2a4a69617184ea7598446805411b52787be56f83221b6a71e2ca82de99d92129ae86d68d391221c8877a09aa6e693c8f969ef8d1e04682622c68a89098c2de9c7a6e64848d1e26da4f23e58b26320826232d8b724b1922648f9076444a6164d39875098c30e61c99aa66685a231282610c3ced6985880a4968e8e620411b1ef86da1eb89b60468b220cd93da67898ba6609a0a2a485a2171830d0cdc11a0cd9996669987e1688c4a06343370468cb61ef83363bda0c26f5923e17191124d398690cdc7be62299e6168934e312910d0bcc1460e5839a0e281c21c887fe4848b860bc982e60c8fa632d833660d92c6489907698586d65f8433760b92122e1872260c8cb63eda4a22d8a44e90b97fe26d981e8fe888e2458d228e98c4a5e542f3051839a1ff83960e281c2327872234c86d61b681ba0b792122e1a34e56f949e2bb83222be83368078b5a3ad8aba22282f2307873267d87aa69042f31ef87ae2fa8d322c882f21628e828fa99ee1dc9a290bcda2e675997669199fe34f8935070c72218e8b2a93c8d1e9ef8f9626d81c24f9959e56895a69d389fe5648b7256541c30708b2a93c8e0e1b483363b0a4d9070c722070a4f23e58b2a9ef82f2590873257d940e58fa6161ea8eda484a71e49295d25858fd619d878e57185b229742f32caa7be0bc93fa4fd94161d693e90bcc722335a4f23e58b2a9ef92129c782f259195e658795fe83087c248f91124d395b10bcd21206e8cd60bc921206e8b263918ef10bccace57841c33978b2a9ef906e1c8a34e1fda27245f925e50493f650582ea0bc81c22c9927a06a8e36936463b1c8963256696361ff89921e18b2606e92125888b8632d94a658e81ae3eda7be57c8aea0c989368fe8e6a71f430f20e910244190ce432830e18e840610c9d163b29d711e8d1d61e84e8f444934d1d6c7d23e887593a1cfca93c48073ed88050d3c9fe2878a120d34e6f60998062a198150d3d7d65f7834e5f64d3334c9a3e3e89a4539acfb63a2a52a4e94e5b11b857136dc9ba8f042d70b5953d34fc5c66f54ca727e81ce9168ca534ccf9e3e99a412f2c7f60738bca2694cef2c9927906ace6e06a40470cf87f69d580452f7c29e0a981c91deccd61b687792c6c7d219f8ace1b68e5a1ea871a6194acf58a961a2a1960d2a2d99267199b666887ca93893b9162c73216299d252999bd2a1c7d29494a6328da75e8cd499358c8fa658d458b16299d1255e2b247a48c78cc8d0d1d6c75a1c6464b3708b5518fcabe26e88c5158c0ee00242871978799051c1460a1864a158863e0e2a29e1b5a7c20e68e6a51c463f1b68649158c56205182869f0839a18f478b3a38e86337464b0a181460e5a7c233b4287051a29e19282de05185629cea7c23f28b622d6a31a26d89fa1b58aee78783761ef81961b6839a1e2951a533950a54a828653a478b2c6878a2b394be53094ba52d888e245a6165e189911e2d4d2547950e54b8e424f0888e24590ed192c1468a78146158864a0e589569f0878a8a8880272a478b9ce878a0e6939a4fd94122a194069858ed60c98f29255e7c22f7464b3978396051864a296a7c234c8b469f08a320e6939a4fd93fe501a6163a08abe223924e2a782ca89c478b0e69401192c396051a7c21588bdd051c72205144f31f487ca535414713c814636d8146158895613c878a1928a620e687ca2b386da5324a630e695411e2c14613c8a61192c39a53e4147051895613c856234f839a0b5d54653f8d120b586d653b42d71f28fa243887aa49691124d38649051c39a05186d6051878a25584f20b587ca2b38fa61e186da52d871a51f41c798592ae49f928207194e1297c7ca0c98ed61e1985e3f5870a61e92c5192c6da51f42d73e9878653587d2985925a444934e52041471e2895613c81462a187ca2b383961b493f1051ced62d18fa61e18b1a28c8a860c987ca0e593f64388e821dc924a4949256500985e3f59182457943e8b4870a4b18a5e05194064cc93fe9658d262238abe4258ff626690360b586492a1c3964fe478b0e684f2158895654083965058eda3e986da53493061e292262a28a86433a26e1b594f136dc39a54f4957) (ReplayFast.packedGroup 3 0x1f4a61649691124d3944d098c7220e286da0468cce347a4f23e58b2a9ef92129b9a71e1b582621cc97c6608980260e983e60487d29858cee1ea924a494925a38d97f23f5915e44484e27f592c620e82a690ea31299185825e0846e35142631b5a71e9b992121c8838a1b6811a333a4f23e58d1e098829e39b97e90a7c34e48487d2985924a4968fd644492c64d39799098e71e9b992121c8838a1b68cce34789b693c8f962caa7be606984260a980a2c88cb6245826244191f23cf882236b8c4a5e8426332d91463f5894a071e6ea1d8411b0e5811a93c8f962caa7be1b6839a)) (ReplayFast.packedGroup 1 0x11b0e2839a0e5814607082f2046838a0e6826251b829e1b594590a7cb2a9ef94761c894721b68cce93c8f96)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,27952979976),(3,4367592538999445154),(5,14524141822477),(7,8318039591262733),(8,2110114892727458310),(17,4510438267477894276),(31,55399466),(33,27829281416),(43,3680997613063395356),(50,4403831274281687125),(51,33072684679),(52,16935916498087),(53,7401247537959558),(64,5857215542374697988),(65,4510227164474201242),(66,4088545417140809),(70,122909),(75,26883465353),(76,16933229772423),(81,43549),(83,105667),(84,4511953470075001003),(85,27702433451),(88,16243074091053),(89,45125676),(90,8597929985124405),(92,45167148),(99,1182847403522725803568),(105,20487408211466),(106,3970675299255391366),(107,66942623),(110,54345361),(113,6852974309979490876),(114,6836922119429764),(148,12528190827145),(153,23932512403),(157,28368791731),(158,4512343793888816),(161,13012316271240),(162,17342319852084),(163,203411527983025379720301572),(164,4974933056136686084),(168,7755020110751403),(170,2292234433945442889),(173,33871657525),(174,28501422229),(175,17336668012060),(177,4512334934207001),(184,16933217178247),(186,49888915),(187,6838365632402564),(190,123600),(196,16933228982933),(208,6838640511356036),(209,8812271682287243),(214,8953340531892252),(216,10281883819592196),(222,8811238468959898),(224,25543127694),(243,17338552350748),(244,1755833739226090338345),(245,20438913609),(246,10280715587439108),(247,4276848810611996680),(252,24204364420),(253,30648916133),(254,30646815364),(255,30648912516),(256,16310720350852),(258,20210784423430),(259,2143214871364120891942),(260,20217226874374),(261,34426681015),(262,20217230544390),(266,30917873286),(278,20486200251914),(279,20492646373419),(280,20492642702858),(281,10492234943190538),(282,20492646372874),(288,1024516245873188146180),(289,16105367230090),(291,16241463478317),(294,16243075666989),(303,2365533029304739111560),(312,64072340),(317,16040147130565),(320,31320001173),(343,8882917590803148),(344,7327705999888913),(349,8386755707361934),(355,12388846812700),(363,13763663172230),(373,4548088991671495372),(374,3699312110344713),(375,20217631886863),(376,10774259677816338),(377,25146780333),(378,8809175004834451),(379,8813030826407605),(380,4440104917056171155),(381,10492233063878159),(382,12806297577106),(383,6556824359488132),(384,16654588274322),(385,16655125145234),(386,16655125669522),(399,2996110820121608),(402,27959045262),(404,32930351748),(406,2365587071120497211400),(411,18499644968463),(412,25550470809),(417,4620675312551296162),(418,1755833668441002243592),(419,12117622989448),(420,3842321375579657),(422,10915891057019926),(425,64317079),(428,16933229002423),(433,204605),(444,31998186641),(445,16524544678060),(446,7436843795895821),(447,10281058110280196),(448,14589103514756),(451,1182847719083229604377),(453,13378805574973493),(454,1182883429430837669417),(455,20493313791503),(456,253),(457,8354667478227141),(460,32260022326),(461,13081982624938),(462,529828845200978394488836),(466,11407237199202829),(472,13378666927266364),(474,16798209906888),(475,6838846670840964),(482,8707133160381090),(486,21380802696),(487,4512343798345261),(488,8600683471251588),(489,2365749203880813099170),(493,14315832778760),(502,34409627289),(504,2310320022336858655),(505,1182883854808692582943),(507,25146769038),(508,996765215220675970566755396),(510,130747),(511,28491950096),(513,130743),(514,605636477998175472085530),(517,12806028872341),(519,1755833985930919228562),(523,1182883432594484518929),(528,34423036593),(534,11406618723912196),(535,11406619797654020),(536,22276404709925),(539,2254834587440967422636),(541,15696548434117),(542,14595962014340),(543,15695473642116),(544,15696547383940),(545,17556413734078),(554,15833181032070),(561,2328621563323487967386),(563,3027304756852862243336),(568,4439754451224972950),(570,8671395410422921),(580,17205151226527),(584,16247378249867),(585,2198916836179791387780),(586,106701),(587,64309897),(589,310076349532959159538972186),(592,14312722932233),(595,5984022775561750540),(596,4477020377225745),(597,8599648242584197),(604,31730014916),(605,17418832677012),(607,28501427861),(609,14680278366460442),(610,9020142181744685),(611,11759150178276422),(613,11759150178276366),(615,17626206939836),(626,605636479971938971951630),(632,23380213668425),(633,2021136646767124489),(635,31998188177),(637,16383071298190),(642,1211263591891507801577098),(643,8316454741559341),(645,62496963),(651,4185966812435077645),(654,4185967233624727597),(658,8597929716672557),(659,8811305308611754),(661,11970670340647492),(662,123593),(664,4548088989790607514),(666,22280832846357),(667,11969020535539732),(668,63298225),(669,34013014676),(670,32805062804),(671,4620002472352577581),(673,2310319200393269815),(675,3811454284453059009050),(678,20217629527567),(679,7588219999861902358),(683,34423820487),(693,158763969405764287012009438745),(694,1797563733255189152696380),(695,4258024412381469204),(703,17280321821380),(722,28639844517),(723,1736990112678251876900),(727,67213969),(729,33871709757),(730,34426707134),(731,15146926837925),(732,1966888563879658430029),(733,130801),(734,1192253933647983133416100),(735,8319480007544877),(736,2310249450124368401),(737,28507678796),(745,10492578945065515),(746,8883192468707500),(749,2310319823025371184),(753,3392481287099142668),(754,14321487279775),(757,1182883432319745286175),(759,3843903804640930447),(761,16382399448718),(764,17626477224607),(779,9024132887974069),(781,2143215219699798538288),(782,9024756607212236),(788,67215049),(789,28486707228),(790,213845),(792,14251959336598),(795,16589363972232),(808,17273598334602),(809,34423021215),(810,8390129952855210),(818,4620604876159809187),(820,1535776258602712896903684),(822,4566174034208326818),(823,4367980190405057186),(826,215881),(829,32931145362),(832,4566173758381447842),(837,17349582624940),(839,109264),(848,3027305320353377849926),(850,7444423604793548302),(866,8317625658843785),(872,3396456692783410879024),(877,11757019470533134),(880,29703875726),(882,4620674419475448994),(883,28604498475056),(886,17556010027170),(892,28391767314958),(904,16524545200295),(905,4548261677533844645),(907,17688741360273),(908,17212950832818),(914,27835839121),(915,553523470874360902855172),(916,49102489),(917,8636282440346274),(918,8386754767047822),(919,49114783),(922,17555741596381),(925,34426713278),(929,123605),(933,34289608370),(936,31729223825),(937,9466659827618822),(938,32140284616),(958,17626476174523),(968,3396511158398368111121),(969,16524007542949),(971,67239611),(977,850138490570293909512),(979,17626207213756),(983,6039334880395960368),(986,13449243308649582),(987,4512205958834713),(988,13449243308645438),(995,13449174319686254),(1003,34291968188),(1011,7009925527627107332),(1013,213885),(1014,8812407777757850),(1015,7154040715702963204),(1016,31192879752),(1017,7172055114212445188),(1018,204595),(1019,7298155903778819076),(1020,2111700601104509444),(1023,3283766948358286364),(1026,207625),(1029,201485),(1032,4477020783278135),(1034,199439),(1037,207631),(1039,203541),(1040,204565),(1041,13449243308617247),(1043,215833),(1046,201509),(1047,26268053337143),(1053,211839),(1054,17005177570466),(1056,8882917590800497),(1057,4370912536454677),(1058,215863),(1063,1034856863838970322959),(1068,199475),(1071,6697975105284778),(1076,8735306836511),(1080,26268053304887),(1085,17626208790716),(1086,66970271),(1092,222017),(1099,208709),(1102,17418838702235),(1103,219977),(1105,213837),(1106,4402949244878872597),(1107,45154860),(1109,211791),(1111,217935),(1112,16383070510219),(1113,67215565),(1115,32402090000),(1116,8882986311865004),(1117,16933231366806),(1119,49102478),(1123,539384709942891189391394),(1125,208745),(1127,20493049026603),(1129,7081983121665035268),(1130,32805067465),(1131,39487557129),(1132,7335878853892539431),(1133,1035020967602978573833),(1136,8174891275718697),(1137,32806906516),(1138,3826240002807052301),(1141,32805067412),(1142,1016519721563463126084),(1143,66976446),(1145,2255783218302982729),(1150,217969),(1151,67218128),(1153,64313509),(1154,4620283948412502069),(1155,1182883608859946286094),(1156,105105),(1157,16933216391815),(1158,29583807109),(1160,11760322838567497),(1162,66431636),(1164,31320004773),(1168,14595962014357),(1180,25546276491),(1185,8744173071925),(1186,13449173378833982),(1187,13484358689142844),(1188,4186670920545378345),(1189,2365585662922591349296),(1194,13414057041754153),(1195,26267915427387),(1197,2180107722959275461180),(1198,130719),(1199,67232401),(1203,45173397),(1211,17419645319341),(1213,6592076912598127),(1218,7516303142908367898),(1219,4258021310475557388),(1231,17349986081484),(1232,99985),(1233,130750),(1234,26349670917),(1235,11267810344335401),(1236,21043878585877),(1237,30925213335),(1238,66971880),(1241,3802339598388453743152),(1243,10281065629633037),(1244,9291426235685385),(1247,7225763712521),(1250,4974933674745406477),(1252,2292234433139597329),(1253,5840366359381545476),(1254,123599),(1256,9024132753756357),(1258,1006394290116252159494),(1259,16313948112969),(1261,3681984076846471689),(1263,605635974511324186832409),(1269,7464869124121097),(1275,54359711),(1295,106189),(1306,3811562971044052508237),(1310,29583829657),(1321,1182883855152296270396),(1323,55929492),(1337,25140474510),(1341,23795670665),(1345,1025254872427242722310),(1349,4330643164830638093),(1356,605380804738976608546262148),(1358,4295746327954907708),(1375,34267280017),(1386,131325),(1389,63285905),(1391,21381067409),(1392,129617),(1394,45152300),(1395,2365749378837780723377),(1410,16315023723145),(1473,16455825729186),(1475,17479191248412),(1504,6023011534253103689),(1517,9024618894568124),(1529,48053905),(1531,17479759379519),(1553,34423027913),(1554,8989020060222626),(1555,4620675243831819426),(1556,15146920532133),(1557,1182883853432964804127),(1563,16314620021413),(1575,32945559717),(1586,4440037300725428873),(1587,6062657872877596),(1592,3811562971044455161421),(1595,15691842144905),(1599,67238608),(1606,4638337112644110540),(1607,67239583),(1609,4620674075600714914),(1615,8354807868908204),(1635,1792762621681474276484),(1639,13456871306097726),(1644,20304695940),(1646,16654587995195),(1648,7009926146103710212),(1651,8425382100427436),(1654,10381453501928454),(1677,21053289293333),(1708,8668987530968076),(1833,34557245617),(1841,16247378249883),(1845,13081841052814),(1848,4295601049061874729),(1850,17626203261628),(1853,10280714513697284),(1854,14311925762056),(1855,6202225919533582),(1864,2236241789312253306892),(1867,219989),(1871,195393),(1882,22280833894933),(1883,8175717251600429),(1895,34423825127),(1897,2143575159334322085929),(1914,3753197108367465481),(1927,25543128217),(1992,6849983777409644604),(2010,4185966406041653301),(2012,4618312934497517621),(2021,4973807084423358980),(2031,16524537583269),(2035,2199422119911302156368),(2037,64072388),(2041,7331291516149805),(2049,131277),(2054,8034567987220133),(2073,17626205092021),(2082,9024617015507131),(2096,26130208037435),(2112,8316593791073325),(2141,4619863110059090543),(2145,28367202948),(2153,16524276779208),(2178,2254798523317816975932),(2200,10492579216119851),(2201,171849),(2202,17349582638764),(2204,49102486),(2205,25543124622),(2206,15973977526920),(2207,67214025),(2208,34426707131),(2210,16383207117454),(2213,1792762621681473227908),(2214,1088250721305268557792410),(2215,129777),(2216,123612),(2217,33073499286),(2218,57774737),(2219,8918925657080994),(2221,26336755742768),(2222,22279223282185),(2227,130765),(2228,105161),(2229,8882986311865036),(2233,51730597),(2235,203589),(2236,166669),(2237,8460566472513707),(2238,207629),(2240,199467),(2242,15696548432516),(2243,28506688165),(2244,27432946341),(2245,1966246479247972868),(2246,67232457),(2250,16933216394887),(2251,6147422235541944380),(2252,16318114931866),(2256,203559),(2257,1921456566119264700936),(2258,199463),(2259,49102481),(2260,51734693),(2262,24603604110),(2266,23123220505),(2267,9024610562562213),(2270,12674015932998184),(2271,276136600307031751799606276),(2274,10281058111080964),(2276,27955367951),(2280,6836922120737924),(2282,32936921749),(2283,13081982624941),(2284,129744),(2285,63289552),(2286,8883330312688812),(2287,14595962014345),(2288,11757088458445326),(2290,14679866991487556),(2292,3534680502528812543513),(2293,8882779749193841),(2295,11840162641937),(2296,605636479971939107771462),(2298,1182883608859946290238),(2299,8460705125734572),(2300,28507736741),(2301,13449243309407287),(2302,34426713326),(2303,4829585862192536068),(2304,66976494),(2305,1792762621682012202116),(2306,22967089928777),(2308,33191962760),(2309,16383207118025),(2310,17004903895688),(2311,34290130107),(2314,1182883430601354145311),(2315,130811),(2318,16313948932740),(2321,13975077886396932),(2323,67214993),(2326,67215563),(2327,17624593440432),(2330,3500820990655270020),(2335,16315023723157),(2337,12942928594989),(2338,1007151529888315349514),(2341,5279768801946375172),(2343,6849983638351935547),(2344,67211921),(2346,2254040225876890908720),(2348,10915891057026070),(2349,16654588274309),(2351,970293083384113794052),(2352,9541847003204100),(2353,25550470798),(2354,185125),(2357,15212555105962),(2359,8600133710210712),(2364,131285),(2365,31856875685),(2367,32930617509),(2368,4618312379886754341),(2370,3392910653373043239),(2371,2180469415755275064845),(2373,12112894108175),(2374,28501420681),(2375,31326309001),(2376,16243075663917),(2377,1182883430601354148919),(2378,34424347365),(2379,31328406153),(2380,66431684),(2382,16860746704530),(2385,2021310365301481487),(2386,14389802781321),(2387,10280714513697293),(2388,923708835992394799626),(2389,20218434833929),(2393,20218434833935),(2394,20493313791498),(2396,20493045356047),(2397,9504111942439942),(2398,4829408358172988420),(2400,2236169731246202365060),(2401,8989294796833954),(2406,30917873289),(2409,4582212391654686224),(2410,16378902418055),(2411,31320526470),(2414,923275503066725490189),(2416,16039736072329),(2419,11840967948313),(2421,665327331016819347974),(2422,5280754788997532676),(2424,30646815369),(2425,31317904009),(2426,923275503066725489162),(2429,10774465836246546),(2430,20493317462059),(2431,12459439568920),(2433,11496591528580),(2434,13764315332124),(2435,17205151221402),(2437,51304528439),(2438,55937172),(2439,8460566472516267),(2442,15833180768905),(2444,24204364425),(2445,17350251357876),(2446,3396511228766843607600),(2447,48053902),(2448,17479191262748),(2451,2310319198106840621),(2453,34409627278),(2454,28360124552),(2455,17557085577895),(2456,64587414),(2459,45146673),(2462,14320664629831),(2466,32930613892),(2467,21381067406),(2468,27971641489),(2470,10464725373572),(2471,17349582638796),(2472,8882986310277291),(2473,31856872068),(2474,17349582624453),(2475,32528492181),(2476,25279158947),(2477,16311525660298),(2479,16524537583779),(2480,16655125145237),(2483,59853461),(2484,4620602260527876796),(2486,605636407738426430880816),(2488,14455561596038),(2489,55942801),(2492,7498501159395565616),(2493,4258096012707524127),(2494,13378874296015405),(2496,9020693538703409),(2497,16315023724741),(2498,14588952198684),(2499,66970257),(2500,4546884941442751004),(2501,16242941450916),(2503,55939729),(2505,14039194287644),(2507,13081846834349),(2510,123597),(2511,16521150620188),(2512,16513104887324),(2514,6344545321684100),(2515,55941777),(2516,4547101556921633308),(2519,31869745365),(2520,8386962400025739),(2521,67239614),(2522,25550747299),(2523,20218437193225),(2524,23257750664),(2525,24204364437),(2526,11759151923371590),(2527,14592731589266),(2528,14592735267477),(2529,16315023723140),(2530,34291965111),(2531,2142997639541859570193),(2533,8460567284127789),(2534,16383207119502),(2535,13449243309431870),(2537,8883330581113012),(2539,8883328695494835),(2540,2253678104809418547208),(2541,17625267687113),(2543,130780),(2544,123537),(2545,20493049820203),(2548,12531150966405),(2553,64309892),(2554,4830008073718340106),(2557,9293627406424585),(2558,31320001156),(2559,31320001161),(2560,6556824359481992),(2563,809131289694606574377800721),(2564,34417513105),(2565,13378805572876348),(2567,20081801185813),(2571,14680627340163132),(2572,5388629661773728772),(2573,8809037429292698),(2574,11267811954944560),(2576,2143575159334315774473),(2577,3753234426817955852),(2578,64309909)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32028,get4 s32028 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32028 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f851a3492811a985910d3f8c11a0e794292b6c11a2f249e304691a246d91ce32d876248e923674b91fa2b69676594941a59a836616a89da390966636b89e23118fe259747630468f6a1d896ee3909771473c11a2a4d75655996da2e192862a451b7468811a46d91ba4928ada59d954a3b5905e46fc6d65954adb2b690d946ec11a3f581c63da89da5124adb32d8b1e04686d60e4942651287e650a41c732d8fd60718ad946dc11a2a2ca8a59851a30468302255519b0908f0a464c7ae0468fca3fd839259b918a3949571462cfca0e78ff5285c7d62854adb4518fd62b64f2334989ce3c84f6b32d89992a5cd262738f2247b91f245590763f58f6aa058a969de518746183920e79585461d3f60e39459460ccb64928fd6266517b06da771090cfc209049970e49449090c9960468fca3e597763ed977e45e82420afce5259c424326586da0468fb65df87d63f297762658f961ee82be48497521b5970a3a085b2021976290a8242483517b046874e1eb97261f286ce5c2871a5a742bf04682bd265cfc2046916a3f28f963ed838e59c8996046839e8d39445265c11a5dd977e0e396721d397263b787ca046839e51181ba48497625d48d264ab89be245946a4949102457883a488899616082435cf8196090516b3f09575454c1be27f90d544ad12a55c46b31ad86b144dc38e59d512b04691230e3966d3d1cb123d1511f22391172d18e828f4a615443c39e51250ff0e7944543bcb1e40850eb2c78b85439c38e51c421307e821272450df0819ddd436c11a25550d726a8ae62d544f34359df20819f5101ac06a11388be97684f1435c1f20769ec5433d0ce79381f277650cf07682067c250bb3de90b92e7cb8a2e746bf0468be91aec6ba1af40d702f86d610a8b8a76786da98d80d52e7cb9e34640d702f80d5431df061289ef142dd0b672745ef01b85ed086d0c60838219432e0e67dd8a5283e50c77a481fe75f50bb8779d7e22ea1c542ddd3a1289ced42bde3a7a59c9e4df9e8d42ae0ee128a02d429c08e0ff50a303088fd17ec02e17e44bb6ce9bba12e9aad3bdcef66ee506f77d9e8e2949ea1064c1927529e62081a1311bec07e1be9aad418e02e7a584a283b5053808a0e21289e89111c4467fe9d4a113a135062c0be0628eaf1b584291c4ceae1c4500783aa50e7a44ffb86d82067a24ff704694413aec0ba48548eb023a6890b8ceba66c88ea0b84eff02a8efd3d4e2ee75a41eb3d49de207a9c9d086c21a7274f873a2a3fa14f8f852bfcaea2bf4ff304695713f4c11a5a64f8b900853e4774f8374e9d8612c9c9d3decf7a87288be75e4f7b22c88b67604f5f3d7a1ed129dcee76184a674e4f5307781fe72f4c4f3088bd2313a4ca953440f3d4840d3ddc4d67a24f6705d930d3d7e02e129a0ed3d4cf5210d844273b4f5380b9d8210ca0a13d2e1e280a84d67a44f4302ca83217d47131c49e611edd4463e79449064c1921ed4f3f0e396713cde3a20e14f2b8bb8a69064c21e0809e91062c08e9814007062800606440c707480c68ca4f275508f9e54f4eff01880fd3bdc0166ab4ef38fc88ee47f47b772782121ed4eaf3ab9c9e0789cbd3abc1ee0809de10b8c1260b8812d031c0c60744e8f7099c062949b05327cc3232744471119cee114a02d111c44a1119d8128ac8ae28a487f22b887d39bc8ae31e4e4f1b4a5ad391c0a607c81a1383c4d67a94cef02d8ced370c8ae0494db701aa49613c4d472f6a4890fec48a0fe4d3f36ea3ed1afc6be2ae4d3330184fa9784d1304e81e63334cef0898125335cc2a3c94ccf22c893e2f3a551332c1765d340eb507954e03a9689327ceba0344c830e4966d307c9fa074465f387865d306c1b6203a6552fae6425ca87d25bc45bf12285bd2f9c39e55e4bcb0e794351bfc2de1bf4bab598965e21496692dcc8525c44b275d588525d04b23940a03d2c6c4a27a94ad75128acf05d97552a4c6d65be4a8b0e49435297c3924f84a171f2945d266cb1e7c849931f587c667a4957252941a0e79549252c3920e393e102bc0ae5b0974e331977502bc0ae5728cbe5d440af32e80ad249c16e05e9519246d2729ad48c721187fd212e75e23148473b5830d205e4fe25583f11e3c48a1e3480b2e48ba91f7de161889e811eae0367a784a283d478f948a4869d7a2f51e1ccc67b7424328782411dec9c61d6cac63a087591dcc9be2dc475b349888e2b5474b39787ad1c4dd4a0769f151c3c082393470b1f492891c1e3be49087991bfcdc22d6468727a891a2f2467703a80ee56c43672c78365197c0823fc43373b78335193ca16249463b3bb8cc90adc2b60a245ef2f39395171caaa4d5458b193881513cc06a1bf44eb25187490e6cefe17b439713e989d0e2cbd24db43673e794a50d3c44246d43371f788090c9c0daa10430f2b0870d0bcdf9e0d49e95011e3a201142d7197866213842a73498f5e488429f2458db5098c8462128be5051c686613411b051839a0468fca9f081c393c87fd) (ReplayFast.packedGroup 6 0x90c11a2638f961d39676090879659385961b4811a4644243263811a59d8ed63e5874e59687ca48491ce29782410b5c2d63ed8fc21d38f9607187ae1a1874a39790d91d2c11a43f811a436910e046839e509942a21191a21ff8fe246e8ad91a1c11a26381c63e5874e55d954a4f8957a16a827a1d295590b5cfc23ed82d61a1811a1d3875a1e586d243f811a443811a0e787fe50a94222c591a232ea82d1d6c68604690fe3e58686046910e1b48ed61d691991a1c2d604681c655e95761d3956e2c586861e586d2554955a32e928e9854687071811a55e9576021955e1ec812e071811a4f8898e552874e2b2955a3a482f68b495660d9956a27c868645d4acb046a6164928fd68b4a0c2559498f3ed838e263811a0718f961d3916a55e87d63b5921255983663da956a297d22627f907648d498f071811a25246f30468a5d0f3ce5248741c73f081c50afe2d25b542a70e49671071c6da1eb8086036874e0f3811e3ed92120468f96071977e5d482be5a7973e1f585a22748c4a20e82a6442976233aa6e65dba7522af88d1071d212046a34e1c586f2592965e07196611c5c11a5d596a25d081c732d85a22748c4a071a6f11bcd2123b587d619c89fe9b98b562b98b0e1c58f6a48990761bc8f711c5c11a5b6968e2e185a2390883a74f871519cced604686720d98f6a4aa969119cc11a5d1968e34985a22ed43cf1b687ae1d383ce3ed811a0c08f962b282be19c944a487943646091d10afc11a0af467316a811a46d96765d5867226387be37351b70c091b616a811a09e91bd49cc11a0c09272394967549cd1ce46dd1b6474898e49251cf04696620d996652b2c11a3e58392511944a50d87d63da923e444899620e498f27681c50f3cfb61b687ae04680863e5874e1b58e520f3898e487811a4739675263cb2e2d589b68b4943e04683924489426512943a2238ed61f58d263dc924a4948fd6457898e2b2871638d8e421ff831a13852635be871a5c5525f2ca9479495c11a4be5247046966948ec11a596522f046942d487c11a50651e3046965d448c11a50c46f334886f1352cd4a47b4f072d193bd278c9e29459cfd278c21607d820a72449573c18fd9212ca36212476f0ba876d1d8c7623fd468716a8cb62769c5a13f9bc1090d6629279659021c08648482410a1cd2655a42433ed811a1a1944a2f98fb6046868651282423c282861eb839e39495791a1c242021811a3e5874e3b58686448895645e943e2788d263dc925a44491ce4d3941d473c11a16a8392464c27a595517b04687d61f49655255d12204686d625551231a182423c282861eb80863e5874e1d28e523f8ced6046875a47393e216a82791d2cf0a1d246870908f0a46482873ed8686046944a0a18be70e496750a1c11a51282862f946873e58fca0908fb602186862a5c6da43649e3046943a0e49665265c11a16885aa50746873b58996046874e0a189e21e586d21a18a9698592521d691fa4f895523c895692a5ced6046942a5aa8cba2a596fd278c2863b58996046874e1b48bea1d6955a557871a553475b2cb811a0e7a2d250f8b5650a943250e89b61d649970468ff63208ff604682861d8c39e55c40873ed82423c2811a3f28f961d3899627887ae1ee8fe28d3912259d97560e3957a1b5970e16c80865d989be071910647841c73f581c61d85123046917a48795661b59121487c11a0e3966145ec11a3da83664899076985917a48b96fd45ecf6a48990760d98ed6046917a1b5954a55a87d606f85b24bd8f7145ec3664874fe3046977a5b9974e3b5a34e59b838e55c86d61cc9286411827a5da9252160a6e69c7915e5d797825ce49e304689e245e8fe259d838e1b695793f8c11a1d38ed648e96621f5838e55986ce5be8fe2411523b3b5811a1d38f6a0d9922641da6161b496565bf87d627f923706f999e435522f16c8085487c5b2046838e021966545ec9e2046917a5d597e68d3811a1d3972a462cbea830923e44491e145ec74e2788a8a04697e6448d6fa98587d23f8d25a444934e5a34a8b06e811a3da8366489907698597e65bf49e304689e21b69571278c11a448811a5de974e3c2874e5f98732985924a3f5899a45e80ad265cfb6090811a3e589e23f8918a4878a8a26596752a2c11a1d38a8a4f894363da922641da6161b394292a2c11a1d386d24888f6a2a25223046922641da6160e49655487c11a1d3828655e95663da922641da61647ac6d2556518b3ed811a4438fe22788fb6090811a3e58ed61b4919a1e5839e508943650a918a9be519b046839e50b943650aa0c2462cfd64684fe3278811a3f28ff646295720a18c81278cfb60908f0a3e5874e1eb919a2788fe246d91ea3f591ba1d851eb0cf811a441924a474957a78787be478d34e5a851d3046a61639791cf394955946dc11a5d5943639785aa09e96f93f8c74e3e582423ed8f0a1eb919a2788ada46d87623f58fe146dc74e3e582423ed8f0a1eb919a2788ada46e8fe34688e5e)) (q (ReplayFast.packedGroup 6 0x1eb47070e4965113dc39e55a42d71c882d50c2c8522c4898d0b5c706021a4f21d2a4a21c581c60c28c462d889fe9ef8aea8fe8d221d68e8a0b593a230e84f61d886da982a70a32d88521d347631b6a7411d6d76e5dd973e5d88abe223a40a8998d411d2c4f61b689491c5c1c6021a7be0c28b622ba8dc68fe44f71c8808693c87060718e8a9ef830a2d88aea3df8d2237184f692889fe1c5966a59c966e59791e659944f702182d60718b620c28e8a9ef8aea3df8dc630e8d2293c84f62c387061c5967259b941a32d874a2ea874f3e9a2211d2ccb62d889b63118c52599964a24585a636891ee47c9156451a80d1c5c08664781c51c1c1c60b592ba598838e29746f337c91411a1cb1603a80ee55841c704681c519ccf9a3da42a7694801669a41c71c881c509ec2827eb41c702182a60b5874e071977e1bc977a09e8672928871519cc6da071957a44d86f20a981c65df827a5de874e1d241c702182a60b5874e07192be913a4f292886861b5917a1c1875a09e87b21e586725b988c25da475b5d497765c296725d8973e3e8a4291c1c6da07146870a980862d68aee56f41c71d380860b582a607187621bc8b6227f86861e195751a1c6863cf46f39f082a51a1c38e1d641c702182a61d3a4a29f0a4f21a181c639786d21eb41c706e81c65d8973e5dd970a1a5cfa22a141c706e827a1e18a8a07197691a1c0860a9a4f206ea7c292882d61d3975255997465cb974e2e18a623b5877a2b296fa39786850a9c7220a944ff2af8f450f3c17672d42a70a988c60a987b61e78a560f3957a5df8be62c780862d889b627e976624587b90f3c2a63e782a633087b50a9c79e295874e0f382a651193e25128ff63da922641da61626142a70f3879e29586960a9957a5de85aa2f9977e5de8cb60b580862d88b5a27c8b2a5d097721c18852888a16213f8d150a9c6960f3879e29580860a98bca1bc874e3208f6a1b592211bcc6f25524bcb0218bca1d395723da922641d91d298591ea1eb42a755d82a62f2c1ce1bf46971e7869655e8bca2f9469734a8086295879e0f386960b5874e0e4875934ac36a0218a561e783ce1a582d61d387862d68b2a1b687ae49c8e5e5b98b275da92861cc478755a836655c46975dd95765d886961f686fe1ef81964838e821b597090f3c79e1e193e251283ce4e694390f3d4460218b6228691220f3921e070888e28c8abe61589871b594290f3c36a1b683ce1eb47874e68a563308b1e1e7878655e976627089162f987bb0b580862d886fe2d68a1a0658b2a5d086da8f097725bb915a2c98abe390a3c91e1ca56330879e021874e1e18a5a1ee83925979652230a4f259a48c32c789851eec39297f4787330879e021a4f21e187ae3978e52555956e4a195591e5d6d65cd92865bd4787021a4f2295879e330874e2d8878628689b63b58b1e35587961b686d25578bea4a8929a55a956255b955a43889162238abe2148e82408924e496a3e238f8e3a33a911234b8d2a23080da463478702187ba1b687865544cc31e795760a98bcb1b68e521eb479f1e7839e1ed48c709e977e3e897751e1c176164878637b9e7d1e1c1761e1479f44380861d3879e0e7a4f250988c65114bb710d9d352c5c30203980e91e7ca560b5879e0e7944648b8b163fd86d24664b17021a4f21ff8ac228ca31a4e691221b4943a50a888e3c14adb3b58ede5c9479f1e586d20e7a36a511879e50a4a571c882d60218a5693c8b85295c2d62958a932989751295c2d629597522918ada0b58a912b6c74e0b58a565d48acb5d588465b64a633e79755295c2d62958a5f1b69565295c2d62f2498f22391d9261c8522af8e428cb8a551eccb865b692865be47639c996611d6d1ce59b46970e485cd198c11a5d845d30469775173c11a59c435b3c98fa23e995450c2c6624d642d72cb80862d6427b3e98359071cac228c975e5ce977a4478731043cb1643a40c302e80c28a940873f28085036c59e20e408704381c609e80868d3811a1d8408709e81c60468fb65de8fc25dd810e55c93124c68086036874e5c882d606e92125d7974e2c797e61cc82ce9859022492924e38d8fd6413a8163308cb2173976a138a71e09a973a2b18309173c7ca3a082ce985924e422869617485ce413924a3b58a322b08986445830a0cc8892225827e8df42d7071811a043876109ec1c6046912a043c1c6046810e3f09775043c2d63c2811a071925e1eb810e394966d043c1c604682d64978f0a1eb87ba3ed977a0218f961d382422ca921a3c2811a4c7931609e83921608d1e5108a1e484810e2db8342298a7150b5c1c60468fb65de976a1b696e64a182431b58731071cfc23ed82d626381c63e5874e1d682421eba34e0469676594954a211966a4848d1e27f91cd1d6c11a3e5977e59c81ba48497625d4875a8d397251d6c9be349811a1f28ede51a91024d3969d090cf961d382421d2e34e484811a1a197565ca97e646246874848a8a1b4811a5c587ca498968d) (ReplayFast.packedGroup 6 0x5d7888e4458d8d1a6c11a5ce8ac61c885d21d787ca0218b5a0e3966e06e975e22397e61cc82ce9859116493925a42291123b2869a20e8fd210f9c0d036c722174811a5de86da01580da93c86d62c9400f0038165363d7e61cc475301295a9101c11a5de42d31f4a4b1036c0560128f963f08fb6174811a5de80da1b587324a1976a0e4a6e651040db363977a17480565d782421f590d20b4928698597225da8392492924e494925a34794423f5908a45791122878a121a6883a5ce974e10185820a7a40a26681963488e5a02b404b046804a3ed9779012c11a3e5966e03694421b686d601587320468e5256f97221d48049036cf963f085d20468f6239486d65c88bea1cc875e8fd925a44480da5a64efb8259d7686ca1ba1a4a1bd3bcc4c67b34a0b9ad8a090f6c11a507404797683d900dc03601145ff00d85fd003c036003476700d8765295c036295476f00d876d3a2c0363cd4dcb00d8dc92f7c0362f7478b00d878906ac03606a47a700d87a539ec03641e4e5700da405051c0360514cdf00d8cdd336c0363364e0f00d992537cc03696142ef00d82ed0d0c0360d04dcf00da2ad371c0363954da300d9849367c0368a64bbf00d8bbd016c0360164d531f3a0fe79784ce7fd4cfb9c49751332ccca818849e8434ccb13484ae7fa463b18e8f4930be1de1369ebd18ec63a13484da7884bbb85ea1361369e6d2ecc16214aa5212ebc11a5984b9789d87ee94e4b1b2ffa7ad283dbbe4529afd25fdee27ae8a52781482f7fc84ce79647cf1f3849e2c647cf80f84aa78d47c71f1a03e78d84da81c47c71f18e0e88147c713484ce7b7463b81584ce7b0451322e85d905bd51605b8cc90efc08643d42b333e8165012c3220cd403300c8fb60128d51053cdee058404b93c814d00cc516144841604680324b2804a0e3929d012c11a4b28d5202185820128fc28ec86d60ac92e23e890d24c592ea37b86390accd5202183b20ef8fc27dc920a398897d012c11a4b293221df8f9e3b586d64b8a2b64114033354811a02183b2014803201283be00f87c63ff86d60ac816a3b0811a02183b201480320ef86d60ac9f723e787224c847c704687c602185822ec83ba0ec8b9a0538d1e93c8dfe3e593161f3930227c943e1da991a05847cf04692660ee83b220b8cae05847c706e9302053a71e56da74e93c92f24c592563e5a525053c0860ec805200c83be0b0814e05a45131448517046932d144c3ba0ef80861ef873604687ca4ba44170218415142c77e43b44170ee83b29aca48605942631428a0e059414f2ee8b9a1c88e79015c11a5b9404f00d83ba91a40431339fe900dd34200d804204692a5010c39e046926d00dc5121c8811a4ca877e00d804e010814e015860e2eb8b96021943e4e692fe105931e3428cb684ea74a0988161144c11a1b692dd126c49a11fc512059441749b85aa4c74163145816205941733b88faa5ed41670468172554a5ce059847e10596aa1f098cd105d7e611f417305c96ca05987d21f587ca5aa964e39796ad05cc166368964e1f387c65aa96ae3ed8415059c1725ae95ca3c2808611f914e0598a1e2898a125ac96c234580ae5ad8dc65b28fb63a2a2061d7877e5ab96a63be8c2e3488d9d371d5ca0738d26367416711f921205c96ba05995ca3c2847e4538df237196c23738d263ed96c937cc47e9f081665728f0a5b08d1602ba236886853e99ba169367d1e6367417337c81725544df311f81ba9734dcf2d78d1602ba23d371e7c211f416711f8dc637396ba059943e27496b5373c47e059a7c227196c1371e7c25b04da355f847f50881728f7404711f8045367c11a5af4cc31608cc23344d8f04685d21df96e5354c11a4b646b71ad86aa1cd4d43770843283147535b987525c84d2f3568d6288c4d2b0469649340e176865a252366a241338c9ba859a17a358a17d26ec9ba3608d6e86249bb26ea169334dfce35e8d8e8924cc335c8d9a88d4c830c99da68d19cf9314c4427824c4f8549f82294a181098c52a14982612f9c9be2638d2647b8d9d2c0c11a55649b30779cc9229d1aa51947671d98ab2229a2951d9d16226c8b023cd45ff3388d0241ea7b50c3ceda1d9830d17ec5fa17f4bcb3c59dc92c5c6664714b132e48ba231e4acb7749da22949cdd2a2c9621464a872e4860129bce2a9ab4a6300e8601297d9b24858121295e76a54c48cf3238d51003c51a14483e600345af00e85ad17ac08617a48572158a6d0e1c0ee233413399881ca66383862be813126ecd5a85b498f26f98e1252cf9a3c8493710d8c4d1c6cfa21c6470f189870d0c2c9ba0c248c73bca311230c11a5c347bb046a6411edc08642f47b302192ed19ec08619e47af0218fad1c6c7ca1c643df0f7a4f5063cfa6063477312c8cd1073cf9a1dc41cb073814e072479f921a6b694847870c8837d1d8c11a59d475b2bb9cc51d3c11a5df474b07394391c5c5865a642d77e1a156294a18d071cb1e24d4087046872202181c60b58f2e))) (q (q (ReplayFast.packedGroup 6 0x15470b3a087090afc11a1e587863cd81ba5b789be27182bd203c11a3e9a3b25ba478704687865b781ba203478704687865b69212203c7963cd47871e58f362b1811a1c896ea2c7a34e06d8f2e0ad8eda830836648996ee2a3880e1e14ac70468d265bb8a6f3ed8c190afc2be5b647c31c896e91e5ce523cb811a25396ce4ae96ee3e890e24928fd61f094261c892121e547c31c88e523cb811a25396ce4ae96ee3e890e216a87c249691120ad8839253d7e61b58f351ecc6d655547975b6a0c25ba476b3e8821201244ff04681c2296876a1e584fe043a73a3b48ed61eca7511e5e73a04681c20ef87968a797511e5c086046839259887da1bf8e5214e97161d7a1451dae73a046876a1e597451daca5a1da879727e8b611dac11a3b98f1113fe73a021811a05d9ea679f87821d5a75213f98fe2cc95cd00dc3ba00d43872718385143cd5e34b41732ce8171123c48e14346f392185051aac6aa29b463f0218f4d13dc11a1e5410f29682120708fca046a73a02189c204384f616481767b29e7e7a98dee3eb87568fc9eba9d4876a13f44f70438a5a0848fca9ce808616d84f61bc863e85846f32968fca046a73a56aa75118fc0869c0410f296811a9ce8fca07082120ef8b8216d863e043859e5a2463f02184f6046a146858875e13f8e520e48ba913fcb725c744f79c1a3f2146410f070a73a043811a167969607bc9c221484fe08081ee1bc894d0efca5a08481c23f2811a9ce939a0ef956e559956255a84f608584fd13dc11a55983cf075868604b9d620f385b509fc11a13d42133f2a31a3f2a4f23e7811a08487225cf42133d8a73a09f872208443bf0e781c109fcf9e0468c560708f9e3f2811a0e7872255d939a5d8839217386fe065863e03b969d070c11a9f081c23e7827b1c89445070e7c20be8a1a448811a499a73a50d8fca02181c24f88ac6511827e9b483be1ff8e6621494260ae82792b1e7c20be8a1a448811a07093e22b189fa50e888e3b58e861ff8a323db911650986d250a41c39f0811a3f286da1b5942650a872251192860704ee72149759380cc062fe8e010efc0860ef8f4e7678ee63364fe33738f5513fc63e07884fd3ebc5b637b87c5146e5221464fab33785b60034a4f2ba8a4d3dfde9a37a9e613c4c11a5cc4ce310d9d1d1a1c1d604686852f2e48637a81612a4c11a5cf47b71df969d196c7ea1ed464f196864e2f29dd1193cf123c69dcd17ccb2a8ed421f8a285ae19342130468a9107ec21e00281fa0849cb9087cce2087404f05283ba01382ee17c4f6b876a1ea7a993b676449ab91689a9250cc8a0508469084c9420844f4b1dd87563cb412b22b81291cec8b201e8bce24f873936dc11a36d41fb07e81e67264ce307c8ce1087ddea08790dd3d1e49673d469f1a8869e15b4f3f368a41d352cc9a1e3494b2738d4a2524f3704695560e794253cbc11a5b447930468791338c94277a81da79a4cd3863a172360a18125bca122cb896d17fc11a17f496f25c896e301891e11e4cc33388cc23618cd1282cc422ef4267199864209945ff1e087565c942d38419eba128a04d090d24e42282d1012c69a0908b2a012432f3f085fd090c32e090448b1228a093c9c48a481480b1228809205c48a205479f122879d3c8c48a61441678eb81652a2ca8a0594a5729581652e7c48a2e74f07122a269212c48a2124eeb122a77534fc48a34f491b122891902bc48a02b478b1e28165244c91205946f712286f52d2c48a2d24153122815139cc48a45c43df12283dd396c48a9ad4e3f12292cd337ccde0594e3b122a36d363c48a64f4d1b12299cd345c48a9784d0fa118165341c48a48c4cff122a4fd328c48a3284cf3122a3b915dc5760594ce79cb8165179c5e605947b31ec8165100c48a1004cb3122a6bd316c48a9794b7b122a5c12c9e582059499f122a631266c48a93d4897122a2e5224cce605944fb13e81650f8c3e205944ef13b8165137c4de05944e7139816511dc476059447311c81650fdc48a0fd43f312283f116dc5b6059486f33f816516cc5b205948571228d151e3c48a34644871228485146c51a059450f14381651d4cd06059450b33c81650fac3ea05943e70f98165141c506059447b1228d0d11bc46e059440711e8165012c39e0128ff10cbc32e2cb804b0e4804a2d642431a6824217483921d4832f0e78ff1090c32e1a68406046974e0e78ff21b68056390850a090476b2cca08917fd1fe2ca808648a8e6294c899e1da83be3d3809a3ba896290e85fe21b476b0219cea39c9fd51a6c0da10187223e785d10ccc78e2de81650cbc11a5da427f0218e6294c9cea1da40db036811a5de8ff63fc827e0e3a34e59b427f046827e484974d09fcff204697221a6a2aa1c885d2046931a4c48b2a5da838e59b81ba5d78d8e2458ac228c8b1e1d78ed62d1a61640891164928e3e38e88922258c5a3f5930a266832e0cc8cb28df827e215469b1c885d2046973a2b1869a2ca976a28c838e59b81ba) (ReplayFast.packedGroup 6 0x512875e07094420a9c71a507428f04680860bd9446201941e1d7944a04c87ca070a1c25108eca265a1ba20e8c4a440912241d8c624ab94390a2c38e09dc11a4f8415f397942904ccf6207087220d641172c787f1041c11a49a40df20f808217b99c244640cb02180de0458a3629081069df80c9041caf62b88c0e98d8ec23d540cb2bc8ae228d80168c380de045897a2be8af628f8a42032840609d86021378105045c99a13e40df0218666190866a03284fa045807e04680dd045cc0613e83fa00a8afa2bd8e5a148873d037cc060fe805e2be8a36005a30e2bd83aa11587460459c063a39aae6f69b060f7883e5cd969604f824e03780f20a3411728d84aa6ad9a966b09aaa2948289032cae22be8a36005a30e2bd8af225e8f5a10184de01f874604580ca1b2815e7098b726fd86ee5c540cb28d9c1a04c9bee032828b1bb971d045c11a28d80168c3976e9d497263a386ee6f8401728d80168b4a3f1005c1161998015007c11a5d44017045866a04580868b488ae0ec8a3e2908aa22a98aaa0078906240828a0de82a61168a0e0059a966ad9aa61dc8a6a5c18dde7ef911a6af807e8d2a302322a76e2e984921179a9e6aaa2621b8860a1b09ab1005ca0e116860e28d80160189afe6ef8a6a0d7912644b8a5641090265c7938a0a68756006a7ea0399695283dac20059bd10dec01e0de477328d8ae22bd8f5a6ae815e046976d0a2c116007828a0de8a0d0a2c5820a2401f045801e34c811a1dc8a0e0a2c28a0059ac11dccd321168a362a1971e1d5875e13b976e01f82b21bba73e1dc4a872be8086301808e2bd86420fe84ee1d14a571b89bd26bf9bbe29a911a42c93521dcc6426ed445b0218ef50a2ca0e0058289007c11a007415f28d86ca3c68e8e2e141336ae9c1a0d79b19007c1168b480861018af62b88f5a22b8a3604c8b865db86ca6ae9c1a7119c7a005801e1d7807a2f8885e6f2822e44684de1ffa30201f815e11646cb1b289467138f1a70146cb6ab8f1a6b041338b48116021840622b80ca1b2828a2bd8ae204580863d6a2d23a380ca22b84061b28f1a5d483e602383b2005801e2518a0e23e84de2869c420218afa2bd8a3e2908aa62aa97763569c4a14f8dda1b4874204c97ee70c46cb0218e8e7139ac201e84ea2f68946005877228384de01f44072bd8ae23d6811a1b28e8e03284061369ac11b2ca362e1976e331878270644073a380ca136828b6a58a526ad41172ce899e0218115056c15a01641172ce892e2ce808e9a9828a2a18ae22ce808e0ec8af6290849a3d686ca045805a1018a552dcdb226b0835e70946cb2cea7fe2be8aa223f808e2aa86ca0dd82269a64b3b2a889062b88ac73b28b59295ca4228f8606295428b28d8a429df828a0de4a5701582b62b1437b2b88afa2a889022bd8af22aaa65a1b2837a14e83751b2ca1e436428b2be8aa22aa808e9ff88fe08b828a9a68376436428b0238afa26784de2bc83b22908116016815a14c85420218af62b88d3223a8f5a28f8aa62aa853a0728a563e486061b297ee7009b0a6f786160a244932ce9aae1249aa52cec4aa1259bb92b1db0670986266f64a8f046956d2a1c096861449f1279a9912dc4b612e49c727184a212a9f65271df761339f5d0c2de520c29e95249d052792849e78647b31ec89265d444b76a984b66a6482f19089991eac7aa20b84aa1279e2d0a1c28655e4647191a6c1253c67a05a8055246df660c19ced207e0467ac84ce86f480f22f88b67ad410322ea2ba01b81011fec52693189191f3dec212aa1091c1d0c61c147c330180960fe458f1639e52136a10d163c4ae12a9ecd010d06201084aa16347b3249817651147977b6a1fe133a06d1c1ddda775849e778458f1279e250caccca3d7414f05386f10c2c49279b42eb12c90c90afc7ce79741c748485bd010c04279441730fc83f600b8a85043cdfa3778519015c10e015811a0af832a509410f04682be509810e3e5870690b80863e996ea2038b32900817227f8a122878f5634896e25b796da5b58cae0c2410f046810e594858e07182e90cae70e1c141c704687c204687961c18d4e5b78f0a04396520218fb61fe8b5e3cb828a5b6832a70a81c51e5c70690b87873eda3f915dc5b215d470704687065b3810e594838e1ec47071e5811a1c896ea1e1870601596ee0439652985924a4948fd647e881e5b68cb619c83920e3882a509955698ea4a238b96dd207e2d21e5c11a0439652163811a1c180565bb87963488d2645496dd1e5c11a5b596ee1c896ea3b587861c1805604396521f58f7249292523f591fa48496da32d89d219c882a3694787046876a5bb470704696ee07082bf0468706043c10e0af82eb9f08055043c11a04382be01582125bba42e3e58bf1043c11a509810e16482be01580863cd8e529cea29e3d296da5ba8cc605d8f7e7a9410f0af805604687865bb82ea3cb8ede9ce8fca5b68ca693c810e5b742eb25380860cf87f611b82ea20747870af90fa)) (q (ReplayFast.packedGroup 6 0x1968d8235ba06d196e056356a05917fc6aa90445ef3688f91019c06601b9df917ac3061c345bf0219ea507bc11a167968e5a7968a5a596922c781ed00dc0860cf87f617a80361d045bb3b58cb62f9459704685961c545b72cd8f2105cc6a205c44ff0a08275133d07e40da575129c15216f448b1ea8d6a01043cf83e84a27a8432b004a5d50bdc3b20ee82610bac4a620740af04680ad099d666273966d054c1520728c060ca41cb09986d609985ba072852698f90d9072c1ca3758dd22d841cb07286d609941cb07285b6054889602185ba0ba8a562258c5a17b42eb04b8f8203ac68609d912204680f203a41cb0bd815202185b60ba81ca0f38f4e19a8e390f3c5b61dd85fe19680550bdc3ce37d8dfe16d8152225808616e90060bd85ee243821a3de91210f3c5b628385b63ee8fc6072865a17f42f73ec82f50ceca1696942f71b581c90b4cf560afceee32841533f282d214a85222da81ca1b585ba436858216d85ba02182d24e682be14a85222da84ce072851e04682f68d69cd62bb8afa2c1833a6118152122812e0f3863a17f8dfa10344cf26d91fe046a73a19d8a5a1da87c613fa706813a1da1339eb90b4c11a0afa73a02185ba16d8582058837a36f8dee47f9fe626a82d219dd76651289c25d542bf16e85b69ce82be0468086149816237b91fe160837a2b582d3296876a9c184fe0b442bf14985b6021853a0af882624942eb16da2822aa85fd099c37a072c2ea072835a2bb8acd072c5b616e80860998a1a07288960ca8bfa17b86de3038dfe0468b4a30189020ef864e5d0867651242670ca81ca2fe8c0e0ba8fca8ed8e023b38aee14f8ab609945ef023812e0488a1a42841cb16e81ca37a85ee1afe31a04b45ef0ca81ca3008dee3788dea16d85ba0ba8aaa021890e1af9fe601086ca8ed86c217f85ee0468f7a42d852e2fa8ffa44846cb04683cd1afc1ca0ba85b614887f9072c5b60ba808605885221b285260ca8b8e072802a45f8485072c2ea148852689d851e14a832a2e686be0cf87f6072a7623a243ef1b68055099cb9a1b782660fb8e550fcc6da38f899e0c7435b0b7837614e9e1d0bac2fa27e8dfe37e8dee26da73a0ba8aaa0ca8b8a02185ba16d835a205889638f8a96015817226783f21dd802600a842a0748efa1cf8776210894e2298442734862675948a787e88a687b494f82ca0a6229cf0e2ce484387d9d8e110a0ad205cb923058a1a9cea4f2490887a253802e2a586010d6c32a2e68b8e2e285b63038dc622980550baca72148808605885220ba86de3f28642021835a20442eb148832a02182ea3788bfa05842eb14e852e1488aaa02185ba16d86da0ba81622f288410bac05620488962668cfe05c88162678eea29387769ce8fca8ed8a7e27e8b3a2d3811a47282ea390a2012d3de9a33190ad2cec7b21d386621739de206681312b3dca62d64aab0ca80863ef8b8a2e48b9a3368b8e1e942eb0ba91c91dcc8121dc4a871109fb9283c77601547871e1a07e10c9d411e1c44e10d9d0d129c4a682d843276644a71138ce10f0c44e10d9d290caca0e1e185b624087822a186da0be83c202185ba16d8dee37e8a1a04b840e14784a611383292a1c6da0468fca0de8a8628683cf9ce85ba16088c25a383ce5074a870468fca0de91fe0ef96a1295ca1a31b4a0f3f2878602185ba16d811a2408782283821280f86da2258b4a0ef4a0f0dea73a512975605d8f667858dee2258d161b68c6e1a19c9d240c11a02189020de977e04680862408fca9ce858208481c229697521b683cd240cfca8ec8dee81948c304682125a8481f207a0411e1c5b601583f61e18b76229c8a60f185b616ea73a3f28b7601580860468776201a03e78582122b348a702185b63f2811a1dd96a20848fae87a481f7f1844273c478716d808601583f61e1881e22995c29ce8fca2c88d4a1f148a704682129ce837a5d596a205d8bc5207c5ba201c11a2dd87f307094491e1c0561dd85b51dcd7ee84047572b98ca91cfc8c234a46cb20786ca13684d278646cb3dda0211b0c7f6935461f81a9fda1109d0917bcb4e113843674644937f4a0621109d01101ca26385437b10183790d7c35e1249b0218a9b35124c6161849af10dec37a021849217b866a14645ef9ef8aea1e18fb639d84920de808617b8cfe155847d17bc49212dc08614644939ef8b762ba8e6a1e1445f12d84ba13084ce6cc445b3f48fa65a7437b101837a4d68b76021a42e1e18eaa3358519101cfb690b8f850ded35a0de8fb637c8f862dd935a31c8c660de8fb63838dca15587ae89f8c3a0f7c086126437b00c837a39987ad0decfb62dd80868b383ba0ec8c3a058435f6f69b3a1879b050d6ca4e2d6428f1d7942d0a2c35a20182760a390e60d682760a380863b6875e0a2947604c87ca070a1c2036944e168883a1b48ec23b29106515a1ba3f58f6e31286721ff88a6518435b09d828e4d190e6461875e0e394760708ff61c6944d0a3d3460a3811a511942a) (ReplayFast.packedGroup 6 0x72c53282941a302084a5061c98239141470219f3a80c9e9a146816205181a2761808602981da04e8522147a1be061a0a5068c08614681a237e816202088fa147812e16b8b128298b7a11b85221b5a1be182a1a21a087320218eca3b1a2069d98f4e20241a30218162146a03287b83a60218162146851e021a03287b9e9a01d851a020a0a6959907241684a68e2414702183ba7ce9e9a348a1e207989820519d86068a1ee54e873a8738092020821e0549525068c0860519d860209f3a7a6a1e2079810626083ba01d813a0e88d22147a0a602c81a240c902e8bb8fde40581ca873897224f95122188182087826e0229fa1072ca4e94b41470219f3a8789e9a079813a021a1e205184320a441470219f3a0518291020c08602081ca76140df029836e67691ad020c08602080de05881d61209f3a7a6813a121822e87884ce829814614aa1fd165c11a24944cf0218082037851e0584487021859687b80de058a03202083a710d8293147a0a5072c0861209f3a0378162020851e82980b2148a1be14aa1fe80c9e9a04e81d6061c432133a555037c0860379fa20208e3e16c414702c9505037c08606180829f081ca1478146037822e14d8755037c0867618082072851e051a1ee83c84820379f39072c08606184827ce9e9a04e8082075a0a602c81ca878822e76183064dc90028d2902a959a1fe14f840a9bd819d072c48226d823602184827ce9e9a04e8082075835216c8c5a225a1ee333a1cd061c08206185b1069cbfa9b3418702180820619d8608ba1e27a684827ce8c5a225a1ee8738d120d48a2d061c0861209f3a7a6813a02080a601881a687b8bfa061a0f2137851e14a889634183fa829a1fe873802a02583a6309883e7e88f26190a2028688be20938e1e8df8fee31f90c268d8485061c086069a1ee2fe9e9a01884827ce80a604e81d69b39fa20728a463b1a202294a1ce8d4a3f21908932868824e22583aa06141cb07285b202041cb02181a687b8bfa9b39fa20ea9e9a01884827ce80a604e88963418f26873860e190a20220fa1a20938fce40e911a0a480f229a41472fe83b2020a7c230c85b214b81ca3af8145069c0861209f3a0208442829851e83c80df03785b1061c18640690123f7a30206940df02188963c98e3e873a2027e88a52037824e86881731908171020c08212d4597021a7c23b28ec68818f4e15ac37a1f1408302184827cea13a17ba0a60e980b215a843a10f9d8687b808e9ff892e1998bfa7a6813a020a1ce23d87a294b456b021a13a15aa1fe177808684e84827ce856a87f81d6309909e9f0859517bc08628e45df35d87163b2a205051c086881814622987c515ac08615aa0a6153849915ac836021849a021a1ee021a13a1209f3a177907e40d80b20759e9a04e819e0db855686f448302185ee84e848215a8821120c0861b282267619e9a01885ee126851a84e81d687f8a721c58bfa152a0a6292843a02a848129fc37a1a648373b288351b2c08617b88368788a721b28eca87b4a7317b88363e5a7c2075837a0364837021a13a20da2051d5d53a3f445ef14980867a6822a878822276181d605883b216c854214c81b614e8896829a1be8738972144893e87b8bfa2d58bae2ba875693585ee2644a4f3b291fd292c3069b39fa128ec49a84e85462084a2f38f9fa1020c086183883e190866628ba1a27e8824e0208fe6410811a0a54a2f021892e19992b68804823208a1bd285c08610e89ab152a0a5261c11a1c894460de944a070813203682a648789aa50d86da2c78cb604c811a01587e62614a0b263936526ac11a1c894461f5813250f943a349a79e49691121b68056265a8390a9ce5248b811a51281c204c80da1c886d6511942a0a382a525fc37a512494f17980551f1c80a01246571958b191a3caa61a344af02187c5072c08612681ca021816212684a607588960de8ea21a68eca3d3880a02b8a7e84484aa12b9edd13fc4fe1ff42034a58aca080897d249c0763d1480b3e98fa21d347df27f89f244847b384c8c3684f47773b2a05d0fcd68e5a4969e0d996a105de29e9f084a60fc8fca015a73a02181762918926146880a326a7a61e38a4a94a8e42253a7c21aa87761ec87dd253c3f2021851a9ce8926326878e01581762028a469e98a4a3908c021dd906e9f087b1249c3f21bcc0861bc41770fca73a00c8086249880a2e781763008bbe32686f105dc3f202186f29ce89260fc8fca0158086326878e2ffa52a7f58b861dd8a4a25386aa26a817645b49ab785863677d494f9ce8b8601580869f087fe05d87dd249c4b60fccfca3418cfe3b38ab63a483f21b749032ff8841122c48a35442d30218b320b448a70218b323f8484332684791f3d0061f384da12b9e4d209c6d633d481f07f83d9205c11a05f473f1309cb1131c4c61369c991c5e13a87b8d7287f430b0c28a2e28e470f8fca2d28c346cb3608d9a84e440302384011a3caa228f8a091a1deea0769dfd19dc51e1a3465b)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8b5a2b88dea329c1d6064871227e80c503ac1529f08ca620180ea07b8519376c1760ac80562dd8dd937ae7c22014ddb084877e1d348277378dd218c88267744dd71df8a91374dd7273786160ce4dcb153848d36fc11a5a04da30b982da180410302a8101240c1061bc84b63cc8901334cb8e86947b3334a22e361a239021c0861ec4d9f02190b9122c086122414f021814d35dc0863e0470702187051eac0861ea430b02183090bdc0860bd4d6b021a8350d7c0860d7440f021840d271c086271445f021845d2c8c0862c847cf02187cd1dcc0861dc46c302186c1246c0862464d530218f690f3c0860f3404302180411e5c0861e5410f021810d193c0861934d4f02190b5352c0863ea4d2f0218ef9244c086244468b02186892ecc0862ec4c2f0218c2d18ec08618e4bbb0218bb91e7c0861e746b702186b5003c086003416702181652a2c0862a2419302181911bec0861be4ce302190a912ec08612e444702184451c4c0861c442f302182f1086c08608641eb02181e9336c08692a4cd7021913911fc08611f4b7f0218b7d2b7c0862b747a702187a50ccc0860cc43d302183d1333c0863894ccb021a209141c086141416b0218169331c0867dc4cab021a60d328c08675b4c730219fe531bc0868404c67021a4d5318c0864824c570219f6930ec0863674c370219e39306c0867f04c170219e952fcc0868284be7021a02d2f2c08682b4bc7021a1d52eac0867a34ba70219f2d2e7c08686c4b830219d792dec0868394b73021a12d2dac0868724b4f021a0992cec0868714b370218f592c6c0867cc4b13021a1d12c1c0868794ad7021a13d2b3c0867624acb021a1f12aac0867a74aa7021a20d2a5c08682a4a73021a03d293c08680d4a4b0219fe128ec0867854a2f021a025285c08673b49ab0219df5262c0867e64983021a19d25cc0867de49270219bb9231c0867ea48870219cd1218c08675948370219bfd1d0c0861d04823021a119207c08675d47f3021a1dd1fbc08676047c7021a1351e8c08687d4757021a1411d1c086763473b021a0391cdc08682047330219ff91c7c08684c4717021a09d1b2c0867a446af0219c9d182c08680a45fb0219d7d17bc0867e745df0219f0116bc08674645870219e61146c08675244cf0219f35132c0867bc44c30219de112ac0861d1449f0218735126c0867c14487021a079120c08683b4463021a0f910ec08674e442f0219cbd0f6c0867c543af021a1e90e9c08687e43a3021a0b10cec08676442e3021a2110a4c086851426f021a1c1098c4c21328001087c4c6756420b32e8001078ca1212941cb021833e1fd8741058c086058407f021807e1be84aa12741a30469685040c442040418b3a7a65d05fc08632786d21ab86a205982b5051c11a07096a1041c0862624083021a50a84d842e80b40730219e3a12ca079000c00201c8105000c086051808201c8ff6000a1fe04685a284e853e150a1be0de944a1f587ca1f4921e48b87ee50a41470de8072020811a1fc40730218072051a13901cc08601c9f3a000854287f407302181de7a6400302180728789e9a083800101cc08601ca13a00081470829e99000c002041c0820f64073051807206884dd01cc08683c808601c9d860218002020881e7a64073021800205183b2020808e1299e9a0419f3a0468071041c11a507839234a853a1db4073021813e051871e07790968be817e001807a24ca54a8734003021808201c84a60729f3a05184de83c871e425a2fa7a6813a07781060008815041c08601c80820729f3a0519e9a07784a6137a0f21c7909640d813a067836a028c986436407302181460879d8602381ca7cea13a7a68082098818a429a6ce18386427e8a1a20d4824e0eb8072078810604ea3fe406903e3f79f960288302048418b02181460729f3a84e9e9a078821e761826234880822e28bfa87b8716951818a8294263021858684e421f02181ca7cea13a7a681e21268146029845210e806287ba0a62fe8c32151a6ce16180867e881ca7ce9e9a04e81460ec8d2211b84762ef821e19086a217e421f021a1be020810686883ae09391a640b819e0da833a2218e95072c0860989d86072a13a2858499072c08605182627a6808207284a608784de83c8c8a04f8462423a2ee0218bfa9b39fa20548ec631ea20222b8eca29aa1ce89f88c5087c08602081461299d8614ca0a602a821e7a68ba2149853a83ca1be322813e118908e8d0841a19f8682868864292da7f9072c0860989d8687b844207242630219e9a051826209b808212984de83c813e878a56a425a2fa02194f67e88072083a57909bc086020808e706a13a126854a829843e0b8a1ed098c0867a68082051808e02d812623ea1ee098a13a126843e26a4263021814602084a6137a0f204f8086051808212984de83c80b6023812623ca1ce22ba56a24b94f6423a2023ca9fa1087c08630981c9051c1460878086051a13a09880861548821087c0861498161) (ReplayFast.packedGroup 6 0x57814625f415f0468282057942a3a0897d057c11a261837a512815e4364283046897e046828a50a815e487838e1b58275057c15e046803639486d21ff827601582ba0a088460a3c8c63f094450a2c98609d811a25f82ce0e3921e00d87f61ff8ac21f4815e20d8b46046880611fa4c6065874a483870a50d924e2a7a2d2068888e50f9439057c0a200d87fe28c811a397942a2068832201847e394a2724fb917e09d82ca50e81962b08b4206b944a3a0928a483924e50d8a9e8b4888e06840eb1df805500dc11a00d922e03a94460a3828a261827503ac80604692660cb40370de82c60cf811a1fd8e5209d837a51280363bb9446134816617080ea0574037046837a512813239487f60cf8b2a2018d6a24481ca13480369378b9616d852624044d3201847e2ca811a511884a0ebccba0eb42c7201811a499832e201847e0469436512944607393ee50e428b0a28056046837a512880629f86d207bc1ee50a428b0e3921e04692660c0880629f832e0de880a51282c650a88020a244bf15685421bc4493046966511fc37a012445b0469565101c11a5d943f3382855a0f743d347080d90f0cb7e10383d213483c10f4c40e2df84921368c52725401728d80168c343bf04781a10ebc78200043a312984dd0e2c90e068437304697190d9e2d2068433790581a10c8dd9a1fb86ea75042b30f786f2090cc0634241a304681a20de9741068c72206841ef1c680d9068c336046973a2a4824207b83225bd87d2985924a4968fd644482b255881a21b68672015972ea0e921216a91210acca9204681ee0cd82b25ce432307b8336046973a2a486d60ac956107bc11a07b832255841ef04697360cd973a2a48ed609081ee3db80560e391e239796f603a85c24fb87f68d3917e3c48ce6448819625243373f2a4f20ef83230cd8a91090cf9e3e8821268341ef07b811a5cf97125ce824255883220cdc6d61b684f50c8c11a5cf971207b973a09095621b680560dc83661d7811a4bc87e20cd9022478832238da68e2f784e10dcc11a1b680561d78ad20cd83671b596f50accd1e046839e50c87de9d38f12073972d090c75e046839e0e39432478921206e972e0d98f1107bc11a07b80565cf971209095621b58e8613d4243046830e09041ef04686da07b82433a1973507bca460ef41a304692f20cb925e3758055051cf621da403729d8eee0ab803503ae6160b38241036c11a1c8837a03a81a25a796a23e780da0dca73a0518fca29681520a4a4f207b40db5a796a23e780ea06880da50782b29ce8fca29689fa5a383ae2759689036d69e5a88f9e03a81a207581ba27f81460368d2a0e3954e2d88d1e48496965a38e2e32d968a0008852274a7062ce40eb0de83d23f483a20de83d20ac83720e283f25a8968a03a92125a340eb3f4969e24c8cb627480ea1e0885600040eb5a78cb63e780ea3698d2206f85750f4c37a10183d10fcc3d20de83f2101c39205143f35a7837a5a88dbe985925a44483d21f58f9e0e2838ea0e83ee55343d30de96a25a7964a3978dbe985925245783d20ac81ba0dc43d3592a73a0518a5a5a3968a0e7954e539939a065829e5a443a335582b20dc83a2392954d0e8cd560ac837206e838e34a438b0ac837216089fe9a443730ac92123f4837220a83f10dcd6925a796a23b5845a3f483725a38cb6282437348482b30ac941e1b5839e55340eb5a791f23f5a0c219c968603a894d0acd6a236f87d25a7941e0e7954e985925a4448fd2265845a5a7a83a0fb41a3068811a1d7969d09bc94622e8c15080cb8225186ad064e7e606482023c687ee10f85ad080dd3210f9dbd064e7b2146417702384b5031c0821cd844a306403300c80c60438b6100cc176031815208082b200c82b611b86f103ac11a1ed40339f081520318d5600c8a720a483a611280ea1414033080850a0ac80321e28ece98d815291780c62dd826e93ca7a62e898ca064426f0318b7605488c21af8445080c0c605484b5064c446230412f11b82b503acbd216f838a24d906a0e89196153a37a2a940d71a88a6210a40c79ce80c62ca98462db40c703181760548b7600c80ea9ff808e3818e161018d3a34d8a1a1e9812e0358cee1b583de1bf846e15597ee0ad83d2230826d03ac0c605d815203a847e031817600c847611b8e7a31a820103ae73a8fc8a560318176054803211f847611b84720808c6a31788a62ef82b628f819228988061c48ca615487da03a419312f819220142030548032381840634e855a20187a60ad8711031c1760aca4f200c878a0808ece9e98ba2142a636054a45e13b90a621ba3f2295a6a6009802a22a8aba1718b6236e8a2615c856e0dc80c5080c17600c878a14284ee93c82b2429879a21ba3f229581520158c5e36c8dde9fe85023b18cde8ed802e2ba8e321a786de9f08d522018dd6209811a08093d51e6cdda054a6a6009802a0258df21e6a7c22018192307871137ccdda9a9802a05d886e8fc8a5600c878a0ac8152)) (q (ReplayFast.packedGroup 6 0x258886606880fa00d816e3e2804903ecc0200582ca98789621498235011c2ca30080468c3887625880fa8ec884105bc9de17e83622778b1903cc0f203640fb0688c721c88d4e22f8f0631e8041017c4861288c35011c2ca300801622b821a2588d3e23b88561bd8cb29e5a61e9e1a47e8fc8b323738c961be8d4e00a802e0178b0a0118a3a03e81fe00d40fb28e8a4a04f8d4e1ea8016075822a1c1891a02980fa400a30240a894206786e20da8349011c8562cc80169878d4e0108d3e22b8bd2113816e26a834e075822aa0487063cc80a60f38636011434f005a61e0108d4e1138bd22158d3e1ea835614c8c3646b834e41c848a4168f32a0783cd05bc04235388562cc88ae00589c612883a21188f32a04848a05b43a3128844ea079066402a7f6126832f08a84a5086c21a0cb896a8aa436307c81da1b2435707a80350cbc2ca0c2e3b221542cb05480150b1c90606842472d798fe215423337382172cf8b35005c24608c80160858ea228980020afc72202b423300580020f782160af824628888ee11f822e15682310afc01612d82168c4a74e8c3401700586f2091832e61b832e06880160b2830a03182be22e82c50cbc24628782150b2c7220918dde0858a12215424709182150b1c6ae12584390afcbaa1258b7906cc6f631e40170858c9a0b282c60cb815e08e8c02152814a06ca7962108e5a0af835600584b90d5c4163f683d202783410cbc2c6085832e2848fc2215432f0b182ca32682160758a1e28481a29e588567ef8c022ff810632880c61eb8d961a642c70b282160b18a2608e855a38442c70b28216379815e08ea73a15282c50b2c21609182162fb8c9a3778a129e5421700d832e08582ca00d432f16485190c3ca0606842cf3568ace2a586922c4422f08b8ad63618ac9031c51a03187c50b2c1fe16142c708e83f230087260528c9a1e381be0af8f323ce81560b1a3120f442c708e83f20528e5a3268416906a27a2ef8e321cb8b090a9c66a2c5421b08680350a3e84a0a2c4b62ff813109ec5521bc423308c82790a0c676152827b278803509dcc2210da4bd09cc5ee2da8a521e8426b10b85de10c84c9092c4421cd40c722e8b71020c0820318bf108bcd6635687c507bc5ae2d388ba2fc415f2438d9e068414318b8361049cd1e1c3406f2069d99019c06e22584a63059eb60199e520499cae63b8d32362822e2678c0e7b38c2e7b5893a3c69ed67ad8c160508666780414309a8356294975225d8b85049c06e30581263ba8cfe78082767b5412719081267b3806e2259eb67a1866619a9e0217a9ed5049c066794806e2259eb6301899a1f09e0205488427ef8f0a24c866a1909ed64219e85019c066423903201b84a622582a677b8c16115858e34c9cae029899a05081d6067836e7ab853e7b4828a250406701b84a622582a677b8c16115858e34c9cae02987c20199e0226681420ea9eb620f8fde093827901bc5b21379e520499dee05084fa7b382828d49eb62f6883e32183aa30580360579e3e0a380b217d908e8d0a2ee07b9cae092806e00b80963f79e0209c8632185885e7b59e8603ba53a19f840907bc15e78f828e0a08c16032808e23a9ed618686327a19e021aa831a29741270a0a35213e9ece1379e520a9815e78f81ee0b1812672b42c70b182828d482a61509ed21379e5213e9ece321815e78f9eb620f8bda07b909a46c8e1a309908e8d0828e09280aa00b841a18185ca7a142c70a0a3520a985427b484de79484fa7b38c860579e3e7ad883e2f681ee42691b23868c26423a34214e849e0499cae09280aa00b841a19f86010a9c22a0889ebe2439cae20381a10a0c28278f85b2057428f01582831379e5213e9ece305828207b415f1298c160e89e5213e9ece14b9eae1ba82a642486c60579e860b1828e1e483e23c28f1a3cb8cce7b542c77a18c1618382c67b5863278086a29b38b9274842c718386521a8a7d1057dece7948c167ab86ea170815e1278f2e18686167b5a84a780415f30586ee18382a642486c605742a797ea5727b4856677b428f1298c160e89e5213e9ece1949ed63c6852e7ab86ea1e490f28c0a5fa14d9ed10a0c2820a2c6ee09ec6427a1424b129a3527ad806e20f83fe2e483a279483aa13e9ece3218c1600d827a1b886ea1bb9eae7a1853a14b860677b9e3e09281423d0427b8d49eb601b8c169a29ed63c683fe2f08b92794a7c642390928bb86c61e486321869e027a19d221a8867e78f80aa4ea80ee2178a469e04127423a2ee12983a279484fa7b3808e02da69a04988ae09e828223aa3527b59eb629a831a780428342486c6305860e057c15e1e4427b30586e21bb9e8616286527809ed6190827718c805507bcc86305919e17d86ea77b853a7ab415f3c6866a7b5413312da6a21bc40a322681a100dc80611f811a057922e0de944a09e81ee028827a046837a5128132057922e00d82a61ff82761b480560ae830e13f828d09ec15e48b811a1d78279057c11a) (ReplayFast.packedGroup 6 0x16886d65c28e8203d81a29288a1e0478e2e1988cfa2f5a67a8fa40f73a081d607085d216887d6274a42a312866227f81be4358d229b640f3484975207582de06e86620de874e07085d25f981b65c2864a1a5816d037c9f206840b311d86f102bc85612b40ab1bc864212a40a711280d9025c9da273974501cc11a59540630469549017ca0e005404708b8001010e14e22ea165007c11a5bc401702c801e029809601784ca076803608d805e007801602980b202584ca07680360118a2e01c8062010407f1b8864501cc0722fb80a602c8096007805e13281da00d82ca02b401702980b2025801e01784ca0768036005807201f8c9a14780da1038a12363407f01c8c9a02980b2025801e01784ca076803604e804628b82ca4d28016057860a39c88b624f8b32068852aa048a4e3cc81861ce90322f8a445017c0da01c805e326809602980b2011801e4d2801610c83ca129851e14a840e09a8b4e2a58d8e04e8932284817a1c5405f029809601c82ca00780b2005870601f81da00d80da1138432338805e14d8e2230c89f61718c9e3b28e922388245025c0160cb801e01c801614980a60b280b2011815e31c820600d80963b28b21029c01602984c214c80b20078a3a30d843202a801602984c20118baa4d284be2aa8c26104907e40284a6075822a03f88b61b240a708080a60078a3a0118baa01c82ca02c80ca22b88ba3058e2230d843203640cb05b8035029e39200d407300080460b2817200781620498015007c04600580720078dee378815d007c072011801e03e80a605780963b285bd029c07200780b20118baa0328c16018c8ba05b401f01c801e02c801601880a612980ca01c830a0058046129a3b225b40a7011801605784a6075822a2e984ce14485dd018c01602c81da01180de0188072007818206881ee0298e3e0e5899a0bc8a7a09c86da03c956d029c0a622e84422a6907e40280f60c187c2262418302c81da00d80460378a1e05740df02c81da00d819601c8236032cc0602bca1e28481b1025cf96091407300780b201180160008072025815e03781ee02a80ae22e826e1298c16075822a133813a1488d2e0db819e38f8f2640c85ee3d487a102bc0b200780460258016000807205780de07b8baa2da80ae03240df0378baa2d38b6a03281d617640df12981d608a80de13a912e403818213385de1108efd060c13a0468d45037cc161a48c35032c03607685262e940af075822a2e9813a03785222e74097005809637d92be12940972fe80160fe802a129807200080463a880960b480ad025cfc202b407300580b20118002025807212981d603281733a882bd032c0022f68d5637e87ce24e89e501cc002007807202c818a11080d9025cbaa12c8b79007c3b2005851e12980ca0608a2614b8096009841e1db81721278772477801d062c48212c8c15025c01614784a60328182289822a0258b8a10aa63e303853614b8c6e000804605c849e11f801e32fa78a0628afe085418b2648bad025c01614784a60328182289822a00083b202c83f60fe80962b7830605c866a14b847e1278cbe0078cd60df81e21dc842a3b88189078c4221b38232116401f000847e32f8cba284801d060c0460578bfa34183fa0098e4d032c172032417b22da4c206140cb30183fa009899a01180ca393815d032c016147852e1278c060fe802e00a802614c815203281e221586f69e58b3210aa33298f834902cc0161ab80b235d8d4e10e813e05e85ae1f0888614d8ace322852e05c843a218868a11a90923fa93520e5874505ec0fa02c843a35d8d4e1ab821a21882ce05e87c2221417b1d18e1e0118b822f88c0620f807a005824e1898182294893205e8296346904a2b38c8a46c42cf02c8d4e35d8396005421b02c8d4e20b8d75060c0462e08746075813e01e9d6a44b90260d48181080c19607a40b300584a6080801602c8de23268e7214a8d8e27b85222078ace149842e1fe836e11f84923e28d261d840b31ab8016080852610b813a1fb84a614781d614885ae20780b2308836e06790328d0821a106840e1a0899a1908861049c12600d4203005834e01186ae00082020d5815e37f87ee147852a0b3847d0d5c0161358a1614785ae0118b8201e8bfa12983fa14885260758096207842e22180b204e83520db8ea6060434f00586ae00084d628580460808b822d2834e2fe84a60fe8ea20258b862218a523c987450d3c33a0118002005815e1fb8d7e1298a2611f421b1498a9a10b40470058046129412714981e9012c5fa0d88b19011c01605480460128126225863e058801614780da3b283c1049c046000847e32e8cbe0078016284821a0498161086c00214a8896086404b011800211f88960d38bb2012434f3568d5e2df8ebe12b421b18e8d62012416f28781a1012caaa1358a4d011c72201280460b28c02215847a258886621c816e0fe8d4d05bc1a22258cd231c88be01040fb1298015012c0460b28c020058526210a61e))) (q (q (ReplayFast.packedGroup 6 0xceca4228da65a02687010ccc51e0584327300855d0bec7867398a867fa42830a086f10b3c4b6300813248a82f1055c09e12d414f1c8809e0be847e9ce832605582ce12d850a377887e024814e0f4854a1c442cf0be8419055c2fa11f83264e6a73a027833237b8dfe03680ee0b3814e05583390b3e4f20b3433b0ee80f2009802a024809a1938c0a0bc8a362ca81aa03c80560ad834a0a88f1637443330be847e9ce80f202784b6142887e0bc809a1df94ae01542fb0cc834e0d5833216082fa03c89b6027884e0368c4a03b843a33a91f636b8cae0ce43570de88090d2dd0218a9cd90cec1621d782a90cccd560278a8a04c8c0212d42fb355809e0be834a0ce82f22ca834e0cc433b0278c020dc42fb02789b603c82fa355835616a8fa621380da31280ee10e8cea47d8dae36a8cae32d8d22107833a3b287ed107d256947809201181d60e480b60588bae14887650bec9b6027884e25889ea2a281620368c4a03b8526148846e10e801e44c907607a823e0e0839212492ae0be43a30d08c39021c3a20218d9a35e8ac90e9c3a63618291027c09e8d442a71b0801d027c09e8fc8b2a0a9409f0278c12107443b2328a82234442f85e87c63c6a181107c3660b4a7e69b391d5106c15211f441306e847d0fcc07a0fc440b02f8121046c11a97a43ff046a5b90cbc11a0cb42870468285099c11a09943fb046a73d0fdc11a34443f3046a3fd0a6c11a0a6400704680050f5c11a5c043cf04697710f2c6ea43343bf84786e685243a302187f235c8b05043cbfa043420b03c8a0e08243773b08cc50dcc34e12d436f0378b550bec37a1d840333f28031003cb8a2e4875200341b74e6847d00dc34e06d80350b7cb8a2e48d490aac46e007423b397801d07dc5e6007403300c815206e823a3858e123238d3a3718ece2ab81f639e418b7718d8276e41870628185033c0ce074421b30a8e6d085c34e06f803507dcc020b241e7119879231f8f0a34241cf08b8eba06841c33ae8129035c6421a8a01a2e48b8a035411f3308e0a11f401f04781c20de81e61c880f200782fa2ca81ce2d5401f036872203c821607d801e2b08a320de81c22028b5624a8ae608682de0708cb60de81e600785a20e3923a445a616222925206d89a647ea63a0dc4217070837a07980ca0d2834608682aa0dc41f7070837a079801e3cb80f220282b621141c3047847e0de81c2079411f0e7801f007837a079401f085801e11f86da0db401f047924a1c880f298583be007411f085872203c811e0dc943e0868fd60dd8671078c0be075411f085811e3a083a1047cd2608581e20f289de1c880f23e68ed63e389ca49481f647e811e36a43cb085872203c81e20f28372254836608643cb085872203c8f9a07880de50f80a22d5821a2b88ae60f28cb62688d220f38f8e49491fa36985a603643cf0858e7e3a08aba0b9801d0f2c21607889da270847e4e683710f0cf9663f88090efc6d608543973ae8aba07582610dbcfca00c42fb046971d073c3460d2837207382190b7c6d200741e303681e20328b562cc80f22d88f962c38aee0ea821a0de86d60be81e600782de11f923a32d87e60db41e30ea821a0e5837a1b581e22d58b620be8aee11f82de27497ee2048eca88543ab0d28929078c3260d1847e0dc837a1c881e207943a31b5801d0e5cc4a0dfcdea11f43771b682b50dbc6da3cb42df0b781b60dd436b02882c90d8c0a226b41d70758dc10d5c1d628a41230758121074c1d6074423f07583d500dc23e00d411304480350d4c3be00d434f16c80350d2ca1200d434727f80350c9ca2600d4227089803506fc1be00d41b706d8035088c22200d417305c832502bc72202b432f12ca315071e73a071430b3c083450a0c51e0a043071c88cf10bdc72221542f322b88750b4c8ae22042cf22b8879068c90a06842cb23f81a10afc8ee068429723c81a109cc866068426f21a81a109ac8e6068426323781a1093c8da068424723581a108ecc76068423723d81a108cc8fa068411304481a108bc8a2068422b22781a1087c11a5be421b0469715085c11a55742070469569080c11a5bf41f3046975507bc11a55e41e70469729013ce9a013400f0bd800d005c78200541e320285ba03c41db1878d421138bb506eca1a06841b31c880f1067ca02068418b0629ca20799cc1062c1f20819de5061df427aa81da765418308e8035010c90e06881820618042754418722c88be753418324381a28599d5622da15103ec0fa005417b258a78505cc77610c8eca82f416f047847d057c81a0ba412713381de305411f31280d9025c11a02540ff2ee82623bc8c1503ec21e131873d03dcc0634540f304680f255d838e0e785ce00d81ba19897e629ba34e06d970a1d397262fa8ada1da81c2174a64e1de85b20688a1e08f40f31b680f200d8392173837a1d3876a39497261f28ada036859e0ad883a44086d641d905e5c240f303680f2173837a1d381d607085d21da87d64849752) (ReplayFast.packedGroup 6 0x26c9cad00fceca11f80da31280ee1fba78e14e806d00ac02a017804e9ce8722005889200f80ba03c8cae11f89ea0678b2e26d83aa0368c4a1698dae47b920241d913e0de808e0e18abe1b581d648683d698583cd00fc03e39e8eb9023c0f2101a6161b58201013c02a005819e9ce83aa013808e13b84fa11f80da0758c4a169a5aa0869bc5013c05e28f8a420c686da0fb86d6180835d00ac3aa9ce819e2cb801600b897a2bc805e8018eca24789221d68afe27a8fc200a841605d8e7a3ae81d500ac47e0368c4a0d6802a049804e32a8b65013ce7a3ae81d6023804e058405f067823e0ea402b07480ce00f8e79005c01602c80f601780b225689661c880ba07183aa1bc81061178c9a3798306030845e00a808a1e782a219e40c31838eb6030405f02c872202e81c60ea805e28384020158106379847e16687320f180d902cc1c612d80b231680fe9ce816e06740b3071872203c83aa03ea73a11f859a02c40bb9ce856902cccba07f9e71025c2820f440531d780f1012c89612d40171c8801603c40336f09bc635b9bcd002c0320d38152009804a00280520d9847e00b809e27780960b48bf60368c82026c0b6075409700b8d1d014c0320028526009802e0278162347a785002c0da00b803202580320d3802600b8052027804a05c800a054847e02680b202ea0528169ef635681de34340bb00ba3b203c80320d38026014809e0128172002815211f809a02c80ba10d9b721c580e33ad877e030ceba0fb812102edf4e0779ebd02cc23694b8eb203081d5026d1fe817a0be890916694b8436143960a8894097054847e0de83c1014c032054847e0d389de00b8362025404b00c815211f834e00b853214b804a27783620268382014409b00c853200b815211f834e01289de0d88099025c9de0d98095026c47e273827d014c392099404b00c851e14c80260d3802e0278162300805221fa79a0788049014c09e00c851e0588c0214b8532009834e00b809a014a30a2998b55014c09e0588c020ed802e09c8722257889202c8186014801e127865609580ba1098bbe38a839a0b040bb0d0815902cc31a102409b00b892a026404b2248722147852e14c83b6054847e0d38186002804a01484f20078f3e03680f2039877e0fb8285026c03200b809e147816230080268c280b202680d902cc02602780321478162300a30a28d81521c880be098a69e1ae8429026ca46147852e14c834e061800a012805203884f21a190ce039801e97e8c6642391c640f8e620a680371df80f1009c032054847e0d3802e0278026024803614c851e058809a00284f203680e603b826e0d8837a8ec82869a78ead026c9de09b8362025405300283ca012403700ba3b20248032054847e0d3802e036803609b89de1584037027802e00c834e0548036036809211f835601481720024053054847e2778096093836226885269aa816100dc032054847e0d3802e02780da0248c82277826e02580a2068403300b809e036809a00c809205e91c100cc02e026814e02780b200c8036105868d00dc02e02780b205a80523ae8035014c14e1058e7900dc036036809a0278032020802e05a872205381be2ae822a04a86f2013c6da04b4037027809a00c816a00b814e02c8ab22ad80ba0c58c42048803601481ba1ac86f20138579014c31602e86de09482fe014825e371867900cc02e026811e05a814e027815e2e884221bc81da02fa6e202780b20ed8e7a1c8846e2c982da09681c200c837a2558181057c02e053816a02780b20ed8e7a07a80be2ef842a28f8aba05782ed07acab22a88c3e06f416b00b809a036809e05a91c1076c09e2908b261bc41cb3408e1211f41bf2ae8396098a62a21f81be9e641bb1058bbd026c02e053809e02c81ba8ec81da02684b6072826e00c8d09072c1ca0b385f20bc41db00b814e0768d1e8c241db00b81cb3b2916506ec3ba1bc41831c8813105ec09205ac6f215281fa060415f11c86f1053cc022fd811d00bc0da00b814e0af8296027816a057801e06e91c214f817906ec536372417b470840e0ba852a1ba82f9057c16a053802e0af8296027846e123853614f815e103416b027814e0af829605e81ba11f816a03280de0de831105ec02e055802e027833100bc09e053819e06e80ca1c882e603684e60c9802e2be8af605a847e03782be0a5837a05e8312007852e1d0402f036802e007872205ec14e06e80ca06782be0a5809e03c82e605e85321d781e905ec75e103402f300816a05381ba11f80ca037819e0af82460a5809e11b8722342a69e32481ca1c883260d580da0c7817a009802a00b81d20ce8aba1ad8eb610a81d90cec5c60bf87ea15f431f036837a93c8eb62ae85c60c4dce20e782850b9cc0204c416b1c8814e06e847e0d5829602783120c7816a1a983760fb416b05382960c4831e0b981ba067809e0fb86da05aa802368846e4cf81610c4c14e06e847e0d58296067833a091809e8ea831217f83ee3ad8c61)) (q (ReplayFast.packedGroup 6 0x198046004a001002c0e613980460029e6a004c0da05980c9002c0e61398c46004801a010806a002401b0048bd201980e61398c4600b801a0088bd23118db6165811a470862a184862e7339d4675782561a88cf5008c01204e80da01980e61398c4611391c21529cb9006c44614680c62dc832a165401303984e601980121c8811d004cbd201980e61398046311801204e83fe165860e05984360d486de006862e184a08e1a8a125006c9261c7808209a86b9004c0e6139804600483da089871d004c04603984e6326806201280762f480727ca862e050811a4158136004801a42c80227b9805a2069f1a00aa5f67c4405b02280e613983ba09d9efe02f85460169f1a09586e67c4407301d80e601984e60ee8226052a17218b81420469056004801a42c80b60089f7e022805a095a11e38785e209e83bd012e14e0899f1d011c16e05d819e011804a03984e63268066018a1628569e667ff820e2f480720ff855a7c740732dc862e3b0a15d01ac06603984e615383d1012c04a05d804605c8156855404b0128046137852a05b817226d8c468879eda07f820e2f480720ff811a7d68012088806a0624073000862a18b9fb206fa255012c04605b81720128796225a21d012c52a011817605c804a855404705d817226d804601c81ea1569f260fd9e7101cc04605b817201c820e14a9ed901ccc4621389b622c838a011816e05c822214a9f5a0fd9ed9011c8b22f3817605b80e6139807279d87220114073083893e01e885a8bc8005011c8b221389b6311836a026837a01140631c88c02065405f0368062043872203c821e017811605983920de814e02380ba07e87620668ed603b91ee47c90763f5905e078807203a408f1d7818e028808d01cc1f602e8071017c72203680620fb821e03c80621df8392023805e07e80ba028c6d60778219017c21e03c8062053810e07481e248f911220e87be1f282aa02e805e0db8491023c37a07c876202e86d607087ba48f9112076406306c8062023809305980d9023c22e018839e041837a07b8f0a061819a04381d20818c4603780a206882ca024808e7168002038a23d023cc0202381c60cd41070de814607b406308b822a043839e0e48186018823a2c0872203c821e06680ee47b9076985810607b422f05a839e061422b043839e061818e06c414f1c880c203c4047053804500cc032011421f0d5804504cc3a6011400f011800e04c412f04b8045021c086011420b082804504ac00e04a804507cc00e07c418b0628045086c00e0874123011800e048411f011800e04740ff011800e03f40af00380ae01140fb00380fa01142131ec804503dc04600380f507fc65a01141fb0038bad039c00e0398045033c0ce01141eb26e8045079c98e01141e319c8045077c71a011418f0638045076d34e01141d7332804502cc00e02c8045074d39201141cf003a785026c0460038099023c08e011406f003806e01141c7011800e4204067011800e01941c3927804506fc00e8ea41bb35c804506dc5a601141af1688045067cd92011419b32d8045065c00e8f58045064c00e2e141870038459060c9be011417b274804505dcd9a0114173360804505bcd6e011416b2768045059cc4a0114117277804503bcdae01140c3003804603983ad013ceb60734047013804656a404f10680f203b81160aa8166030816a0a9804d05ac77e0df83920e783ee0184167043837d045c0f20df875e030810f16780d9030c41a04380c103bc10e0df85921e080c303b8291005c016030410f04381b63e5837e0de840605981ee045819606686fe1d84117003816a0de810e07c837e06d840627089163e5829e045a4f20f3411745588522af811606c416b3e584122d841670e7837d058c00e4eb415f11480d9003c00e24a415b86682923c6a191054c22e0b1414f35588cd007c3a2007413335585d504bcd5639b412b35581e502ac0aa00741270c2801d048cd560a3411f3558289043c21211f410706b801d03fcd5604c40af35580ad03ecd560ac40f7355824103bcfca11f40e735582f5033cd560fe40c3059801d02ece5200740b3355a2d5026cd569a7408f355a6a901bcd564cf40673559fbd017cc66007404f8a8847d011cfc611f403f0cf801d00ac72a00740171fa801d003c0160ea802a2e6875200f800e0c3810e03680ee0b781521c884b60f780f20fa846e15282b6000809a064400f00f801600b802a1d4875a2bf847e067804e1d483aa017852611b800e12d87222fe82b6011405f0f7816214e8bfa0fa80da1d080ee312801e0268321013c55a15083dd00fe73a0368b2e2b1801600a875200f816212d83aa148819e11f8c4a01384ce2069f45013c1de305881a7ab403f005802e00a87520ea89322fe80da01384de9ce819e11f8c4a01981de7d29f5600f9f0d013c01600a872203c80da3038bfa1d483aa9ce819e11f8c4a169842d00fc07a0cb402b0eaa73a067802a2cb847e0368c4a03b8b5a00f8eca) (ReplayFast.packedGroup 5 0x2c00a9b3800f017800603c801203681ae003842e0b58cda05981723c680ca084400f01780c20d3400b03c8006004a6ce030805e29e819206680021df805619080da033834e85ea18e848a15600a9f85001c0f200480e60268006003800a301806613e80f6324801626d801e9b3809e29e80da033802619080d601590a61df851a09287c5009c0ce00980561df89721898821009c0ce036819218386da2a380261d7818e2dc8972208802b059865d009c0aa00f838e491401f017809e0ec8e4201586660f8864203681ae3138cda059875e007811205440170028c0607180e602784fa01983b2003809a08780f202181ca00d80560f886420368eb602181ae1d7804200c8eba007400b00980e61bc82aa002800e001806e03c802a315877e01f80162f9402b00980da003809a015805202084461b4a599002c05e039800a0d386f1005c622260400f039801a02680b23268bee3b2812e0368006039821e03f81a6027805e06b9e7e0a4a0de7e2a16204f8a6a8bca7e9001c0da03c8012003805e06b801600980e61d59e7a860875e1df8006002901240780fa836a3021b18b8e04f8129009c05e00e401706b805e039821e0048eca0d3a199003c09a039821e004800e02c8bee04b8c9a3238eca7b89c8e0b8a25e845817e04fa0ca95a90968be801681d81a613e9fb686681b69fa401701d84322059dd205a8232891400f06b837a004801600a8036015821e03c86d2017875e011851600383ce009834603284060598109009c0e600b817a06080260da840500bc34e85c40270398c0207381c6009400f039801228d94ae7f58b2a0ab802e0038b5204981aa058804d011c05e2c780e632b8ed63c7922641d81e698582020d1821500ac0e61d587a22f284fa10d8739005c06e026821e00480e600a805e039803a86687566f4a1828498eb600280d283686ee005403b039834d00ac0d61a8842a00e99ba0aa801a1bc402306b80d9004c21e004866a3b0811e02b8019004c0120398209004c012006c05e0d3401300480e60878ec23b18bfe07181ca00b806e9e9812298640130878ec63b0801a03c8056004a19281c80a6893401b0878ec63b0892e03c8056004a192773815e89340131df8131002c00a02980da006801200281ba01980e61398046311843e0088226816854e4a440237be854e7bb401b0248c9a018800a03281ba0398066011a05a788a04a15383f219b9fc9004cc4603980661398095002c0e6139800a))))) (q (ReplayFast.packedGroup 2 0x6400300480f208780060008eca0088159000c14e00180020068155000c00600080f2030805e0dc400303c80c2001801200283e6015877e000819a0039fd6064400f03c8006030800a0f980561df800206680da06b8012291800e390a51a0ae81d62f187461d587a20c085360408bc9) (ReplayFast.packedGroup 0 0x6c8f0a000814e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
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
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1373:=zu 26 0 [24,30,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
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
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1478:=zu 28 0 [30,24,12] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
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
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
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
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3259:=zl 62 1 [63,60,58,54,30] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  intro h16 h32 h70 h78 h84 h87 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u108 := (R u124 (R u112 (R u107 (zu 43 1 [42,47,59] (by decide)) 107) 112) 124)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32028 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 3 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z934,(zp true [7,11,37] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u87 Z1615 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.2.2.1,(zp false [29,30] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z165,(zb 31 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z165⟩,⟨Z1139,(zp true [7,28,62] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨(R Z1885 u108 108),(zp true [21,35,61] [] 0 0 (by decide)),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2778,(zp false [3,17,53] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z365,(zb 55 4 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z365⟩,⟨Z1304,(zp true [11,35,38] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u112 Z2086 112),(zp true [28,55,61] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2887,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z565,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1484,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1484,Z1484⟩,⟨bk109.1.2.1.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 9 3 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z999,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2626,(zp false [33,51] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1184 87),(zp true [7,55,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1959,(zp true [25,28,37] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u87 Z2823 87),(zp false [3,20,51] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z404 u80 80),(zb 62 0 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨(R u92 Z1335 92),(zp true [11,55,62] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [41,55,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2965,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2965,Z2965⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1516,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,33] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3202,(zp false [6,30,39] [] 0 0 (by decide)),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 5 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1083 87),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1781,(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk49.2.2.1.1.2.2,(zp false [53,63] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z269,(zb 42 2 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z269⟩,⟨Z1201,(zp true [11,14,25] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2006,(zp true [25,61,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2852,(zp false [3,29,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z475,(zp true [7,26] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1371,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,51] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [26,55] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u32 Z1534 32),(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk49.1.1.2.2.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3259,(zp false [9,23,51] [] 0 0 (by decide)),Z3259,Z3259⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 4 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1109,(zp true [7,25,38] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1858,(zp true [21,25,37] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2751,(zp false [3,6,30] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R u87 Z340 87),(zb 51 5 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨Z1254,(zp true [11,21,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2053,(zp true [26,38,55] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2871,(zp false [3,51,63] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,55] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1397,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z883,(zp true [38,62] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u32 Z1573 32),(zp true [14,21,62] [] 0 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2522,(zp false [23,39] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨(R u124 (R u112 Z3302 112) 124),(zp false [17,18,29] [] 0 0 (by decide)),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 5 0 (by decide)),(zp false [17,23,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z959 u23 23),(zp true [7,11,61] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1621 u96 96),(zp true [14,37,55] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z174,(zb 31 5 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),Z174⟩,⟨(R Z1145 u70 70),(zp true [7,37,38] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1890,(zp true [21,37,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2783,(zp false [3,18,23] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z369,(zb 57 5 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z369⟩,⟨Z1312,(zp true [11,37,41] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u112 Z2090 112),(zp true [35,61,62] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2891,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [13,55] [16] 0 0 (by decide)) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1494,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨bk45.2.1.2.2.1,(zp false [9,39] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3171,(zp false [6,23,24] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 0 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1008,(zp true [7,14,21] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1742,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨Z2651,(zp false [33,63] [40] 1 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 37 4 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1188 87),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1967,(zp true [25,37,38] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2834,(zp false [3,23,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 3 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1342,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨Z2175,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z2175,Z2175⟩,⟨(R u124 Z2973 124),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z682 16),(zp true [14,55] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1520 32),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),(zp false [17,54] [40] 1 0 (by decide)),(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,⟨Z3207,(zp false [6,39,54] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 3 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1097,(zp true [7,21,25] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z273,(zb 44 2 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),Z273⟩,⟨(R u32 Z1215 32),(zp true [11,14,37] [] 0 0 (by decide)),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,(zp true [26,28,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2857,(zp false [3,29,63] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z483,(zp true [7,61] [32] 0 1 (by decide)),Z483,Z483⟩,⟨(R Z1382 u28 28),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,63] [40] 1 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(zp true [28,37] [32] 0 1 (by decide)),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1544,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1544,Z1544⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R Z3263 u111 111),(zp false [9,24,57] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1113,(zp true [7,25,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1863,(zp true [21,26,28] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2759,(zp false [3,9,29] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z348,(zb 53 4 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z348⟩,⟨Z1267,(zp true [11,25,55] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2061,(zp true [26,41,61] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2875,(zp false [3,57,63] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3105,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z905,(zp true [55,62] [16] 1 0 (by decide)),Z905,Z905⟩,⟨(R u32 Z1579 32),(zp true [14,26,28] [] 0 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk49.1.2.1.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3318,(zp false [17,18,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 4 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u87 Z980 87),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp true [14,38,55] [] 0 0 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 33 2 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨(R u87 Z1176 87),(zp true [7,38,41] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨bk109.1.1.2.1.2,(zp true [21,41,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2787,(zp false [3,18,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z385,(m.conC 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z385⟩,⟨Z1316,(zp true [11,38,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2094,(zp true [37,55,61] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z618,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1498,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1498,Z1498⟩,⟨bk45.2.1.2.1.1,(zp false [9,57] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3180,(zp false [6,23,39] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 17 3 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z1065 u23 23),(zp true [7,14,35] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1756,(R (zp true [19,25,37] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨Z2660,(zp false [39,63] [40] 1 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z255,(zb 38 4 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),Z255⟩,⟨(R u87 Z1192 87),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1981,(zp true [25,37,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2843,(zp false [3,23,63] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1346 92),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2180,(zp false [3,18] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨(R u124 Z2984 124),(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z689,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),Z689,Z689⟩,⟨Z1525,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(zp false [18,24] [40] 1 0 (by decide)),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩,⟨Z3211,(zp false [9,17,24] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,(zb 23 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z88⟩,⟨Z1101,(zp true [7,21,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 48 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨(R u32 Z1219 32),(zp true [11,14,61] [] 0 0 (by decide)),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2043 u111 111),(zp true [26,35,61] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2863,(zp false [3,33,63] [] 0 0 (by decide)),Z2863,Z2863⟩⟩,⟨⟨Z495,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨(R u92 Z1388 92),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1563,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1563,Z1563⟩,⟨bk113.1.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u32 Z3273 32),(zp false [9,29,53] [] 0 0 (by decide)),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨Z153,(zb 28 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z153⟩,⟨Z1123,(zp true [7,26,38] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1869,(zp true [21,26,61] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2769,(zp false [3,17,18] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z356,(zb 54 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z356⟩,⟨Z1279,(zp true [11,26,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2072,(zp true [26,61,62] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2879,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1466,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,33] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z926,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨Z1588,(zp true [14,26,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3322,(zp false [17,20,29] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 6 2 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z992,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp true [14,41,61] [] 0 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.2.1.2.1.1,(zp false [30,33] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 35 0 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨(R u87 Z1180 87),(zp true [7,41,55] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1943,(zp true [21,61,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2809 u23 23),(zp false [3,18,57] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zb 61 2 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80)⟩,⟨Z1326,(zp true [11,41,55] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [38,55,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2942,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2942,Z2942⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1510,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [17,23] [40] 1 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,⟨Z3195,(zp false [6,29,39] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 1 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u87 Z1071 87),(zp true [7,14,61] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1775,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1775,Z1775⟩,⟨(R u124 Z2668 124),(zp false [51,63] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,(zb 41 1 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),Z262⟩,⟨(R u87 Z1197 87),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1992 u70 70),(zp true [25,41,61] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2847,(zp false [3,24,63] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z469,(zp true [7,14] [32] 0 1 (by decide)),Z469,Z469⟩,⟨Z1352,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨(R Z2203 u108 108),(zp false [3,29] [40] 1 0 (by decide)),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2989,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2989,Z2989⟩⟩,⟨⟨Z767,(zp true [25,61] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1529,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1529,Z1529⟩,⟨bk49.1.1.1.1.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3235,(zp false [9,17,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 0 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1105,(zp true [7,21,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1849,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨Z2742,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z332 87),(zb 48 5 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R u87 Z1230 87),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2048 u111 111),(zp true [26,37,55] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2867,(zp false [3,39,57] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,28] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1392 92),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u124 Z3083 124),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [37,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1569 u78 78) u96 96),(zp true [14,21,37] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u124 Z3295 124),(zp false [9,53,54] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z161,(zb 29 0 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z161⟩,⟨Z1130,(zp true [7,26,62] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1876,(zp true [21,28,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2773,(zp false [3,17,30] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z360,(zb 55 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z360⟩,⟨Z1296,(zp true [11,28,41] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R u112 Z2080 112),(zp true [28,38,61] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2883,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2883,Z2883⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1477,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z930 u84 84),(zp true [7,11,25] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1611,(zp true [14,28,55] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.2.1.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3326,(zp false [17,20,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 3 2 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z936,(zp true [7,11,38] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u87 Z1616 87),(zp true [14,35,61] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.2.2.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z166,(zb 31 1 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),Z166⟩,⟨(R Z1142 u70 70),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1887 u108 108),(zp true [21,35,62] [] 0 0 (by decide)),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2779,(zp false [3,17,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z366,(zb 57 0 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z366⟩,⟨Z1305,(zp true [11,35,41] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2087,(zp true [28,55,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2888,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1489,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3153,(zp false [6,20,29] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 9 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1001,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,21,25] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2628,(zp false [33,53] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 37 1 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R u87 Z1185 87),(zp true [7,61,62] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,(zp true [25,28,55] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u87 Z2828 87),(zp false [3,23,24] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(m.conC 6 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1336 92),(zp true [11,61,62] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2155,(zp true [41,61,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z2968 u60 60),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1517,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3204,(zp false [6,30,51] [] 0 0 (by decide)),Z3204,Z3204⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 0 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1093,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),Z1093,Z1093⟩,⟨Z1782,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk49.2.1.2.2.2.2,(zp false [54,57] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z270,(zb 42 4 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),Z270⟩,⟨(R u32 Z1212 32),(zp true [11,14,26] [] 0 0 (by decide)),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2012,(zp true [26,28,37] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2853,(zp false [3,29,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z478,(zp true [7,28] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1372,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1372,Z1372⟩,⟨bk43.2.1.1.1.1,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [26,61] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 Z1535 32),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2505 49),(zp false [18,63] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u111 111),(zp false [9,23,53] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 5 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1110,(zp true [7,25,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1859,(zp true [21,25,55] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2754,(zp false [3,6,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z341,(zb 53 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z341⟩,⟨Z1255,(zp true [11,21,55] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2055,(zp true [26,38,61] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2872,(zp false [3,53,54] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R Z511 u78 78),(zp true [11,61] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1400,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z894,(zp true [41,55] [32] 0 1 (by decide)),Z894,Z894⟩,⟨(R u32 Z1575 32),(zp true [14,25,55] [] 0 0 (by decide)),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk49.1.2.1.2.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u112 Z3304 112),(zp false [17,18,30] [] 0 0 (by decide)),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 5 1 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z960,(zp true [7,11,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u32 Z1627 32),(zp true [14,37,61] [] 0 0 (by decide)),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2574,(zp false [29,53] [40] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z176,(m.conC 11 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),Z176⟩,⟨(R Z1146 u70 70),(zp true [7,37,55] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨bk45.1.1.2.2.1,(zp true [21,37,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2784,(zp false [3,18,24] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z370 16),(m.conC 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1313,(zp true [11,37,55] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2091,(zp true [37,41,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2892,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2892,Z2892⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1495,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1495,Z1495⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3173,(zp false [6,23,29] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1042,(zp true [7,14,25] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1749,(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),Z1749,Z1749⟩,⟨(R Z2653 u60 60),(zp false [39,51] [40] 1 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u87 Z1189 87),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1969,(zp true [25,37,41] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2840,(zp false [3,23,51] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 62 4 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1343,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨Z2176,(zp false [3,6] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R u124 Z2976 124),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z683 16),(zp true [14,61] [16] 1 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1521 32),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(zp false [17,57] [40] 1 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩,⟨Z3208,(zp false [6,51,53] [] 0 0 (by decide)),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 4 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1098,(zp true [7,21,26] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z300,(zb 44 4 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),Z300⟩,⟨(R u32 Z1216 32),(zp true [11,14,38] [] 0 0 (by decide)),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,(zp true [26,28,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2858,(zp false [3,30,39] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z484,(zp true [7,62] [32] 0 1 (by decide)),Z484,Z484⟩,⟨(R Z1383 u28 28),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(zp true [28,41] [32] 0 1 (by decide)),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1550,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1550,Z1550⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3264,(zp false [9,24,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1114,(zp true [7,26,28] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1864,(zp true [21,26,37] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2760,(zp false [3,9,39] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z353,(zb 53 5 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z353⟩,⟨Z1275,(zp true [11,26,37] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2062,(zp true [26,41,62] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2876,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2876,Z2876⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk45.1.2.2.1.1,(zp false [6,24] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z906,(zp true [55,62] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R u32 Z1582 32),(zp true [14,26,35] [] 0 0 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk49.1.2.2.2.1,(zp false [24,29] [40] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3319,(zp false [17,18,54] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 5 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u87 Z981 87),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp true [14,38,61] [] 0 0 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 33 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R u87 Z1177 87),(zp true [7,38,55] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2795,(zp false [3,18,51] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z386,(zb 61 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z386⟩,⟨Z1317,(zp true [11,38,55] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u112 Z2095 112),(zp true [37,61,62] [] 0 0 (by decide)),(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1499,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1499,Z1499⟩,⟨bk45.2.2.1.2.1,(zp false [9,63] [40] 1 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3181,(zp false [6,23,53] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 4 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1067,(zp true [7,14,37] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1768,(R (zp true [19,25,61] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨(R u124 Z2662 124),(zp false [51,53] [40] 1 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z256,(zb 39 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z256⟩,⟨(R u87 Z1193 87),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1983,(zp true [25,38,55] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2844,(zp false [3,24,29] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z455,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z455,Z455⟩,⟨(R u92 Z1347 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2199,(zp false [3,20] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨(R u124 Z2985 124),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z696,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),Z696,Z696⟩,⟨Z1526,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3220,(zp false [9,17,29] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1102,(zp true [7,21,38] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z324 u23 23),(zb 48 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R Z324 u23 23)⟩,⟨Z1220,(zp true [11,14,62] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨(R Z2044 u111 111),(zp true [26,35,62] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2864,(zp false [3,39,51] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z500,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z500,Z500⟩,⟨(R u92 Z1389 92),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u124 Z3079 124),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [28,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1566 u78 78) u96 96),(zp true [14,21,26] [] 0 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u32 Z3279 32),(zp false [9,29,57] [] 0 0 (by decide)),(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨Z158,(zb 28 2 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z158⟩,⟨Z1125,(zp true [7,26,41] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1870,(zp true [21,28,37] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2770,(zp false [3,17,20] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z357,(m.conC 3 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z357⟩,⟨Z1281,(zp true [11,26,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R Z2075 u48 48),(zp true [28,35,62] [] 0 0 (by decide)),(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2880,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),Z2880,Z2880⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1467,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk109.1.2.2.2.1,(zp false [6,51] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z927,(zp true [7,11,14] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1591,(zp true [14,26,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3323,(zp false [17,20,39] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 4 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z993,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R u32 (R u16 Z1645 16) 32),(zp true [14,41,62] [] 0 0 (by decide)),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk113.2.1.1.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z194,(zb 35 1 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z194⟩,⟨(R u87 Z1181 87),(zp true [7,41,61] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1947,(zp true [25,26,37] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R u87 Z2817 87),(zp false [3,18,63] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 61 3 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨Z1327,(zp true [11,41,61] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [38,55,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2946,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,25] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1513,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨bk109.2.1.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3197,(zp false [6,29,51] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 18 2 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u87 Z1072 87),(zp true [7,14,62] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1778,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨(R u124 Z2671 124),(zp false [53,54] [40] 1 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z263,(zb 41 2 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),Z263⟩,⟨(R u87 Z1198 87),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1993 u70 70),(zp true [25,41,62] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2849,(zp false [3,29,30] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z471,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),Z471,Z471⟩,⟨Z1353,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨(R Z2204 u108 108),(zp false [3,30] [40] 1 0 (by decide)),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2991,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [26,37] [32] 0 1 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u32 Z1530 32),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk49.1.1.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3236,(zp false [9,20,29] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 1 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1106,(zp true [7,25,26] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1850,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨Z2748,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z334 87),(zb 51 0 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨(R u87 Z1231 87),(zp true [11,21,26] [] 0 0 (by decide)),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2049,(zp true [26,37,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2868,(zp false [3,39,63] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,37] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1393 92),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [37,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1570 u78 78),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u124 (R u112 Z3296 112) 124),(zp false [9,57,63] [] 0 0 (by decide)),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩⟩,⟨⟨⟨Z162,(zb 29 2 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z162⟩,⟨Z1132,(zp true [7,28,41] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1879,(zp true [21,35,37] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2774,(zp false [3,17,33] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z361 16),(zb 55 2 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1299,(zp true [11,28,55] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2082,(zp true [28,41,55] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2884,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z2884,Z2884⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1478,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1478,Z1478⟩,⟨bk109.1.2.2.1.1,(zp false [9,18] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z931 u84 84),(zp true [7,11,26] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u87 Z1612 87),(zp true [14,28,61] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.2.1.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3327,(zp false [17,20,63] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 4 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z957 u23 23),(zp true [7,11,41] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1617,(zp true [14,35,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.1.1,(zp false [29,39] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z167,(zb 31 2 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z167⟩,⟨Z1143,(zp true [7,35,61] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨(R Z1888 u108 108),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2781,(zp false [3,17,63] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z367 16),(zb 57 3 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1306,(zp true [11,35,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2088,(zp true [28,61,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2889,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2889,Z2889⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1490,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,30] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3158,(zp false [6,20,39] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 9 5 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1002,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2647,(zp false [33,54] [40] 1 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 37 2 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1186 87),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1964,(zp true [25,28,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u87 Z2831 87),(zp false [3,23,29] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z406,(zb 62 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z406⟩,⟨(R u92 Z1337 92),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2171,(zp true [55,61,62] [] 0 0 (by decide)),Z2171,Z2171⟩,⟨(R Z2970 u60 60),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [14,38] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1518,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3205,(zp false [6,33,51] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1095,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),Z1095,Z1095⟩,⟨Z1784,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk49.2.2.1.2.1,(zp false [54,63] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z271,(zb 44 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z271⟩,⟨Z1213,(zp true [11,14,28] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2015,(zp true [26,28,38] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2855,(zp false [3,29,54] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨Z480,(zp true [7,37] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1373,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1373,Z1373⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,54] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(zp true [26,62] [32] 0 1 (by decide)),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1538,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1538,Z1538⟩,⟨bk113.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3261 u111 111),(zp false [9,23,63] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 25 1 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1111,(zp true [7,25,55] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1860,(zp true [21,25,61] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨Z2756,(zp false [3,6,51] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R u87 Z343 87),(zb 53 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨Z1258,(zp true [11,21,61] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2056,(zp true [26,38,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2873,(zp false [3,53,57] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z512,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1412,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk45.1.2.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z896,(zp true [41,62] [32] 0 1 (by decide)),Z896,Z896⟩,⟨(R u32 Z1576 32),(zp true [14,25,61] [] 0 0 (by decide)),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk49.1.2.2.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R u124 (R u112 Z3307 112) 124),(zp false [17,18,39] [] 0 0 (by decide)),(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 2 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z962 u23 23),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp true [14,37,62] [] 0 0 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨Z2575,(zp false [29,53] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z178,(zb 33 0 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z178⟩,⟨(R Z1147 u70 70),(zp true [7,37,61] [] 0 0 (by decide)),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨bk109.1.1.2.1.1,(zp true [21,38,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2785,(zp false [3,18,29] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z371 16),(m.conC 8 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1314,(zp true [11,37,61] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u112 Z2092 112),(zp true [37,41,61] [] 0 0 (by decide)),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2893,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,55] [32] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1496,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1496,Z1496⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3176,(zp false [6,23,30] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 1 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),(zp true [7,14,26] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1754,(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨(R Z2654 u60 60),(zp false [39,53] [40] 1 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z244 u70 70),(zb 38 1 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨(R u87 Z1190 87),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1972,(zp true [25,37,55] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2841,(zp false [3,23,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 62 5 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.2⟩,⟨(R u92 Z1344 92),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2177,(zp false [3,9] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2978,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z685 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u32 Z1522 32),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(zp false [17,63] [40] 1 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩,⟨Z3209,(zp false [6,53,54] [] 0 0 (by decide)),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 5 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1099,(zp true [7,21,28] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z309,(m.conC 4 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),Z309⟩,⟨Z1217,(zp true [11,14,41] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2021,(zp true [26,35,37] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2859,(zp false [3,30,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z485,(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),Z485,Z485⟩,⟨(R Z1385 u28 28),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(zp true [28,55] [32] 0 1 (by decide)),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1552,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1552,Z1552⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3266,(zp false [9,29,33] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z141,(zb 26 4 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z141⟩,⟨Z1115,(zp true [7,26,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1866,(zp true [21,26,38] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2762,(zp false [3,9,53] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z354,(zb 54 0 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z354⟩,⟨Z1276,(zp true [11,26,38] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2065,(zp true [26,55,61] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2877,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),Z2877,Z2877⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z907,(zp true [61,62] [16] 1 0 (by decide)),Z907,Z907⟩,⟨Z1584,(zp true [14,26,37] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.1.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3320,(zp false [17,18,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 6 0 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z986 u84 84),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp true [14,38,62] [] 0 0 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,63] [40] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 33 4 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨(R u87 Z1178 87),(zp true [7,38,61] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨bk109.1.2.1.1.1,(zp true [21,55,61] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2801,(zp false [3,18,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z389,(zb 61 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z389⟩,⟨Z1324,(zp true [11,38,61] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2098,(zp true [38,41,61] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1503,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [17,18] [40] 1 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,⟨Z3182,(zp false [6,23,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 5 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z1068 u23 23),(zp true [7,14,41] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1770,(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),Z1770,Z1770⟩,⟨(R u124 Z2665 124),(zp false [51,54] [40] 1 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z257,(zb 39 4 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z257⟩,⟨(R u87 Z1194 87),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1986,(zp true [25,38,61] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2845,(zp false [3,24,39] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨Z459,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u92 Z1348 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2201,(zp false [3,23] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u124 Z2987 124),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z724,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z724,Z724⟩,⟨Z1527,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1527,Z1527⟩,⟨bk49.1.1.1.2.1,(zp false [18,30] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3232,(zp false [9,17,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 4 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1103,(zp true [7,21,55] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1833,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨Z2731,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2731,Z2731⟩⟩,⟨⟨Z328,(zb 48 2 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z328⟩,⟨(R u32 Z1221 32),(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2046 u111 111),(zp true [26,37,38] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2865,(zp false [3,39,53] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z501,(zp true [11,14] [32] 0 1 (by decide)),Z501,Z501⟩,⟨(R u92 Z1390 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 Z3080 124),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1567 u96 96),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk113.1.2.1.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u124 Z3291 124),(zp false [9,29,63] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z159,(zb 28 4 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z159⟩,⟨Z1126,(zp true [7,26,55] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1873,(zp true [21,28,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2771,(zp false [3,17,23] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z358 16),(zb 54 5 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1286,(zp true [11,28,37] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R u112 Z2077 112),(zp true [28,37,62] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2881,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z2881,Z2881⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1468,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk109.2.1.1.1.1,(zp false [6,54] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [6,9,39] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z928,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z928,Z928⟩,⟨(R u87 Z1609 87),(zp true [14,26,61] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.2.1.1.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3324,(zp false [17,20,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 0 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z995,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u32 (R Z1647 u28 28) 32),(zp true [14,55,61] [] 0 0 (by decide)),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨bk113.2.1.1.1.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 35 2 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1182 87),(zp true [7,41,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1955,(zp true [25,26,38] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u87 Z2820 87),(zp false [3,20,29] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z402 u70 70),(zb 61 4 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨(R Z1328 u28 28),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [38,61,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2952,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2952,Z2952⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1514,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3198,(zp false [6,29,53] [] 0 0 (by decide)),Z3198,Z3198⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 18 3 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1076,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z1076,Z1076⟩,⟨Z1779,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨(R Z2677 u84 84),(zp false [53,57] [40] 1 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z267,(zb 41 3 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z267⟩,⟨(R u87 Z1199 87),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1994 u70 70),(zp true [25,55,61] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2850,(zp false [3,29,33] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z472,(zp true [7,25] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1358,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),Z1358,Z1358⟩,⟨(R Z2205 u108 108),(zp false [3,33] [40] 1 0 (by decide)),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2997,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2997,Z2997⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 Z1531 32),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk49.1.1.2.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3246,(zp false [9,23,29] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 2 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1107,(zp true [7,25,35] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1853,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨Z2749,(zp false [3,6,23] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z335,(zb 51 1 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z335⟩,⟨(R u87 Z1237 87),(zp true [11,21,35] [] 0 0 (by decide)),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2050,(zp true [26,37,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2869,(zp false [3,51,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,38] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1394 92),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp true [14,21,55] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u112 Z3298 112),(zp false [17,18,20] [] 0 0 (by decide)),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨Z163,(zb 29 3 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z163⟩,⟨Z1134,(zp true [7,28,55] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1882,(zp true [21,35,38] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2775,(zp false [3,17,39] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨Z363,(zb 55 3 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z363⟩,⟨Z1301,(zp true [11,28,61] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u112 Z2083 112),(zp true [28,41,61] [] 0 0 (by decide)),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2885,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1479,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1479,Z1479⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z932 u84 84),(zp true [7,11,28] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u87 Z1613 87),(zp true [14,28,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.2.1.2.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3328,(zp false [17,23,29] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 3 5 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R Z958 u23 23),(zp true [7,11,55] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1618 87),(zp true [14,37,41] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.2.2.2.2.2,(zp false [29,51] [40] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z172,(zb 31 3 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z172⟩,⟨(R Z1144 u70 70),(zp true [7,35,62] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1889 u108 108),(zp true [21,37,55] [] 0 0 (by decide)),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2782,(zp false [3,18,20] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z368 16),(zb 57 4 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨Z1307,(zp true [11,35,61] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u112 Z2089 112),(zp true [35,55,61] [] 0 0 (by decide)),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2890,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2890,Z2890⟩⟩,⟨⟨Z593,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z593,Z593⟩,⟨Z1493,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨Z2329,(zp false [9,33] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3169,(zp false [6,20,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 2 (by decide)),(zp false [17,33,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1005,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z1731,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨(R Z2650 u60 60),(zp false [33,57] [40] 1 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 37 3 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R u87 Z1187 87),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1965,(zp true [25,28,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u87 Z2833 87),(zp false [3,23,33] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 2 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1341,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨Z2174,(zp false [17] [40,46] 1 0 (by decide)),Z2174,Z2174⟩,⟨Z2971,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2971,Z2971⟩⟩,⟨⟨Z679,(zp true [14,41] [32] 0 1 (by decide)),Z679,Z679⟩,⟨Z1519,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨(R u112 Z2475 112),(zp false [17,53] [40] 1 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3206,(zp false [6,39,51] [] 0 0 (by decide)),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 2 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1096,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z1096,Z1096⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z272,(zb 44 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z272⟩,⟨Z1214,(zp true [11,14,35] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2017,(zp true [26,28,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2856,(zp false [3,29,57] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z481,(zp true [7,55] [32] 0 1 (by decide)),Z481,Z481⟩,⟨(R Z1381 u28 28),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,57] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [28,35] [32] 0 1 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1539,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1539,Z1539⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3262 u111 111),(zp false [9,24,29] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 0 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1112,(zp true [7,25,61] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1862,(zp true [21,25,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2757,(zp false [3,9,23] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R u87 Z346 87),(zb 53 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨Z1266,(zp true [11,21,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2059,(zp true [26,41,55] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2874,(zp false [3,53,63] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1442 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk45.2.1.1.1.1,(zp false [6,18] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z904,(zp true [55,61] [32] 0 1 (by decide)),Z904,Z904⟩,⟨(R u32 Z1578 32),(zp true [14,25,62] [] 0 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3317,(zp false [17,18,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 5 3 (by decide)),(zp false [17,24,63] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R u87 Z979 87),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u32 Z1629 32),(zp true [14,38,41] [] 0 0 (by decide)),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,53] [46] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(zb 33 1 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z185⟩,⟨(R u87 Z1175 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨bk109.1.1.2.2.1,(zp true [21,38,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2786,(zp false [3,18,30] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨Z372,(m.conC 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z372⟩,⟨Z1315,(zp true [11,37,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u112 Z2093 112),(zp true [37,41,62] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1497,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3179,(zp false [6,23,33] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z35,(zb 17 2 (by decide)),(zp false [17,39,63] [] 0 0 (by decide)),Z35⟩,⟨(R Z1064 u23 23),(zp true [7,14,28] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1755,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨(R u124 Z2659 124),(zp false [39,57] [40] 1 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z251,(zb 38 3 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),Z251⟩,⟨(R u87 Z1191 87),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1975,(zp true [25,37,61] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2842,(zp false [3,23,57] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11] [16] 1 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1345 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2178,(zp false [3,17] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u124 Z2983 124),(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z688,(zp true [14,62] [32] 0 1 (by decide)),Z688,Z688⟩,⟨(R u32 Z1523 32),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [18,20] [40] 1 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨Z3210,(zp false [9,17,20] [] 0 0 (by decide)),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1100,(zp true [7,21,35] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z321 u23 23),(m.conC 10 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨(R u32 Z1218 32),(zp true [11,14,55] [] 0 0 (by decide)),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2041,(zp true [26,35,55] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2861,(zp false [3,33,39] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨Z489,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z489,Z489⟩,⟨(R u92 Z1387 92),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2225 43),(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(zp true [28,61] [16] 1 0 (by decide)),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1554,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1554,Z1554⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u32 Z3268 32),(zp false [9,29,51] [] 0 0 (by decide)),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨Z151,(zb 28 0 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),Z151⟩,⟨Z1122,(zp true [7,26,37] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1867,(zp true [21,26,55] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2764,(zp false [3,9,63] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z355 16),(zb 54 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1278,(zp true [11,26,55] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2068,(zp true [26,55,62] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2878,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 Z2312 45),(zp false [6,30] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z908,(zp true [61,62] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1585,(zp true [14,26,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.2.1.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3321,(zp false [17,20,23] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 6 1 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z990,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u32 Z1640 32),(zp true [14,41,55] [] 0 0 (by decide)),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨bk113.2.1.2.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 33 5 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨(R u87 Z1179 87),(zp true [7,38,62] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1939,(zp true [21,55,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2804,(zp false [3,18,54] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z398,(m.conC 7 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z398⟩,⟨Z1325,(zp true [11,38,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2102,(zp true [38,41,62] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1509,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(zp false [17,20] [40] 1 0 (by decide)),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩,⟨Z3184,(zp false [6,29,33] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u87 Z1070 87),(zp true [7,14,55] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1771,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1771,Z1771⟩,⟨Z2666,(zp false [51,57] [40] 1 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z261,(zb 41 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z261⟩,⟨(R u87 Z1196 87),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1991 u70 70),(zp true [25,41,55] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2846,(zp false [3,24,51] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z466,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z466,Z466⟩,⟨Z1351,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨(R Z2202 u108 108),(zp false [3,24] [40] 1 0 (by decide)),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u124 Z2988 124),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [25,38] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1528,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1528,Z1528⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3234,(zp false [9,17,57] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 23 5 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨Z1104,(zp true [7,21,61] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1837,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨Z2734,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z331,(zb 48 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),Z331⟩,⟨(R Z1224 u23 23),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2047 u111 111),(zp true [26,37,41] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2866,(zp false [3,39,54] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨Z505,(zp true [11,26] [32] 0 1 (by decide)),Z505,Z505⟩,⟨(R u92 Z1391 92),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [37,61] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1568 u78 78) u96 96),(zp true [14,21,35] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u112 Z3293 112),(zp false [9,33,63] [] 0 0 (by decide)),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨Z160,(zb 28 5 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z160⟩,⟨Z1128,(zp true [7,26,61] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1875,(zp true [21,28,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2772,(zp false [3,17,29] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z359,(zb 55 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z359⟩,⟨Z1287,(zp true [11,28,38] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2079,(zp true [28,38,41] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2882,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1471,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk109.1.2.2.1.2,(zp false [6,57] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [6,17,18] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z929,(zp true [7,11,21] [] 0 0 (by decide)),Z929,Z929⟩,⟨Z1610,(zp true [14,26,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3325,(zp false [17,20,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 2 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z996,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,55,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 35 4 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R u87 Z1183 87),(zp true [7,55,61] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1956,(zp true [25,26,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u87 Z2822 87),(zp false [3,20,39] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zb 61 5 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),(R (R Z403 u70 70) u80 80)⟩,⟨(R u92 Z1334 92),(zp true [11,55,61] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [41,55,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2963,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2963,Z2963⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1515,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk109.2.1.2.1.2,(zp false [17,30] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3199,(zp false [6,29,63] [] 0 0 (by decide)),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 4 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1082 87),(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1780,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨Z2681,(zp false [53,63] [40] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z268,(zb 41 4 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),Z268⟩,⟨(R u87 Z1200 87),(zp true [11,14,21] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1995 u70 70),(zp true [25,55,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2851,(zp false [3,29,39] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z474,(zp true [7,26] [16] 1 0 (by decide)),Z474,Z474⟩,⟨Z1360,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1360,Z1360⟩,⟨Z2206,(zp false [3,39] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2999,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),Z2999,Z2999⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [26,55] [16] 1 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 Z1532 32),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,54] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R Z3258 u111 111),(zp false [9,23,39] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 3 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1108,(zp true [7,25,37] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1856,(zp true [21,25,28] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2750,(zp false [3,6,29] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z336 87),(zb 51 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R (R Z1253 u84 84) u96 96),(zp true [11,21,37] [] 0 0 (by decide)),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2052,(zp true [26,38,41] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2870,(zp false [3,51,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z509,(zp true [11,41] [32] 0 1 (by decide)),Z509,Z509⟩,⟨(R u92 Z1395 92),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,54] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u124 Z3089 124),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,61] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1572,(zp true [14,21,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u113 Z2521 113),(zp false [23,33] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3301 124),(zp false [17,18,23] [] 0 0 (by decide)),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨Z164,(m.conC 5 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),Z164⟩,⟨Z1136,(zp true [7,28,61] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨(R Z1884 u108 108),(zp true [21,35,55] [] 0 0 (by decide)),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2776,(zp false [3,17,51] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z364 16),(m.conC 9 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1302,(zp true [11,28,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u112 Z2084 112),(zp true [28,41,62] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2886,(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),Z2886,Z2886⟩⟩,⟨⟨Z559,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z559,Z559⟩,⟨Z1483,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1483,Z1483⟩,⟨bk109.1.2.1.2.1,(zp false [9,23] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z933 u84 84),(zp true [7,11,35] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1614,(zp true [14,35,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.2.2.1,(zp false [29,30] [40] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3337,(zp false [17,23,33] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
