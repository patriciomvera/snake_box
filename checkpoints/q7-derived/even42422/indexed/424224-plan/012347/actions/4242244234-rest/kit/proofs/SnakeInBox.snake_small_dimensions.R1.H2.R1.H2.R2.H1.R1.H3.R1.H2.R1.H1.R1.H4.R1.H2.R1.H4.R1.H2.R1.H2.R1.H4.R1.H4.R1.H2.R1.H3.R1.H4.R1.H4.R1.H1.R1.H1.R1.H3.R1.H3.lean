import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33112 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206083) (lf 3589) (lf 3589)) (node (lf 8200149547) (lf 17068242825280) (lf 8200149547) (lf 8200149547)) (node (lf 54365831) (lf 8883527583068206) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 7331424369671176) (lf 61196997) (lf 61196997))) (node (node (lf 11279883) (lf 209815) (lf 11279883) (lf 11279883)) (node (lf 8386960926004366) (lf 28499290156) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732934) (lf 8741145926484052) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16805844557) (lf 8174890991509540) (lf 16805844557) (lf 16805844557))) (node (node (lf 77335) (lf 218023) (lf 77335) (lf 77335)) (node (lf 21449081646104) (lf 33881651296) (lf 21449081646104) (lf 21449081646104)) (node (lf 126681) (lf 16246159497252) (lf 126681) (lf 126681)) (node (lf 30729779) (lf 9023989657692202) (lf 30729779) (lf 30729779))) (node (node (lf 84643) (lf 65095288) (lf 84643) (lf 84643)) (node (lf 6768549873409182) (lf 7260508821941278) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 32815701) (lf 31197024316) (lf 32815701) (lf 32815701)) (node (lf 33356411) (lf 9023998516062316) (lf 33356411) (lf 33356411)))) (node (node (node (lf 99979) (lf 215327) (lf 99979) (lf 99979)) (node (lf 46488229) (lf 27431599180) (lf 46488229) (lf 46488229)) (node (lf 28104297097) (lf 8881879389356086) (lf 28104297097) (lf 28104297097)) (node (lf 27037223) (lf 8314800894396430) (lf 27037223) (lf 27037223))) (node (node (lf 105133) (lf 210255) (lf 105133) (lf 105133)) (node (lf 50684589) (lf 25012237366) (lf 50684589) (lf 50684589)) (node (lf 10892384841) (lf 29966235656) (lf 10892384841) (lf 10892384841)) (node (lf 66443981) (lf 9020278000614436) (lf 66443981) (lf 66443981))) (node (node (lf 7656975893) (lf 212349) (lf 7656975893) (lf 7656975893)) (node (lf 25145726619) (lf 7189452077160472) (lf 25145726619) (lf 25145726619)) (node (lf 23374361) (lf 14523744937002) (lf 23374361) (lf 23374361)) (node (lf 34022484723) (lf 8598479459878960) (lf 34022484723) (lf 34022484723))) (node (node (lf 10347922430116870) (lf 14044985595928) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 17070649) (lf 8880226900676638) (lf 17070649) (lf 17070649)) (node (lf 48671) (lf 17622166470718) (lf 48671) (lf 48671)) (lf 6849983639570143292))) (node (node (node (lf 51718789) (lf 197931) (lf 51718789) (lf 51718789)) (node (lf 14910510631) (lf 23393754136) (lf 14910510631) (lf 14910510631)) (node (lf 61709003) (lf 8881879926227002) (lf 61709003) (lf 61709003)) (node (lf 24755145328712) (lf 16374323247118) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 14177456166022) (lf 210267) (lf 14177456166022) (lf 14177456166022)) (node (lf 64317077) (lf 48823354) (lf 64317077) (lf 64317077)) (node (lf 15421268400328) (lf 28357195790) (lf 15421268400328) (lf 15421268400328)) (node (lf 62772911) (lf 15965226039334) (lf 62772911) (lf 62772911))) (node (node (lf 81563) (lf 39880216) (lf 81563) (lf 81563)) (node (lf 97855) (lf 12802256827416) (lf 97855) (lf 97855)) (node (lf 65385113) (lf 16385210637354) (lf 65385113) (lf 65385113)) (node (lf 33354359) (lf 17618526308408) (lf 33354359) (lf 33354359))) (node (node (lf 61165193) (lf 13425307579436) (lf 61165193) (lf 61165193)) (node (lf 35395) (lf 8738529217639468) (lf 35395) (lf 35395)) (node (lf 58983) (lf 9776435043336) (lf 58983) (lf 58983)) (lf 17076903487))) (node (node (node (lf 9804452359) (lf 207155) (lf 9804452359) (lf 9804452359)) (node (lf 25682075279) (lf 25811255326) (lf 25682075279) (lf 25682075279)) (node (lf 54893259) (lf 8881880731533376) (lf 54893259) (lf 54893259)) (node (lf 32299627) (lf 17612083853332) (lf 32299627) (lf 32299627))) (node (node (lf 11415071237) (lf 199017) (lf 11415071237) (lf 11415071237)) (node (lf 8470154775) (lf 27702369356) (lf 8470154775) (lf 8470154775)) (node (lf 6128982939130169364) (lf 16246155302932) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 62247633) (lf 17615036641322) (lf 62247633) (lf 62247633))) (node (node (lf 25677344399) (lf 50366016) (lf 25677344399) (lf 25677344399)) (node (lf 8470158879) (lf 8883524630278168) (lf 8470158879) (lf 8470158879)) (node (lf 114387) (lf 16247773255728) (lf 114387) (lf 114387)) (node (lf 17345860153) (lf 16795500060732) (lf 17345860153) (lf 17345860153))) (node (node (lf 5370334616419582986) (lf 13218609922102) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 28642216581) (lf 8738529486074926) (lf 28642216581) (lf 28642216581)) (node (lf 124579) (lf 12112896221192) (lf 124579) (lf 124579)) (lf 17345856065)))) (node (node (node (node (lf 4650039322884967428) (lf 200969) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14645746219) (lf 25812597824) (lf 14645746219) (lf 14645746219)) (node (lf 9816541705) (lf 7894105623393334) (lf 9816541705) (lf 9816541705)) (node (lf 62245541) (lf 8317823746088968) (lf 62245541) (lf 62245541))) (node (node (lf 79499) (lf 198981) (lf 79499) (lf 79499)) (node (lf 20899323730988) (lf 45153324) (lf 20899323730988) (lf 20899323730988)) (node (lf 6020685853350202382) (lf 8883534293954656) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16805829165) (lf 12254094320676) (lf 16805829165) (lf 16805829165))) (node (node (lf 5009904806540354566) (lf 199029) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 8471737907) (lf 66124924) (lf 8471737907) (lf 8471737907)) (node (lf 108183) (lf 17620549042212) (lf 108183) (lf 108183)) (node (lf 65923827) (lf 17615841947696) (lf 65923827) (lf 65923827))) (node (node (lf 84517) (lf 66123843) (lf 84517) (lf 84517)) (node (lf 13219822918814) (lf 7190414955148318) (lf 13219822918814) (lf 13219822918814)) (node (lf 66437853) (lf 31733897276) (lf 66437853) (lf 66437853)) (lf 66451179))) (node (node (node (lf 9703941) (lf 198949) (lf 9703941) (lf 9703941)) (node (lf 89647) (lf 28505341012) (lf 89647) (lf 89647)) (node (lf 8177645701663940) (lf 8738943413551162) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62770887) (lf 6907838317220878) (lf 62770887) (lf 62770887))) (node (node (lf 9502945590383622) (lf 206161) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 10774259678340642) (lf 30112530486) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 11828556983736392) (lf 16247762769928) (lf 11828556983736392) (lf 11828556983736392)) (node (lf 122479) (lf 8390120394250276) (lf 122479) (lf 122479))) (node (node (lf 7656974857) (lf 221565) (lf 7656974857) (lf 7656974857)) (node (lf 17205419664538) (lf 11840184145944) (lf 17205419664538) (lf 17205419664538)) (node (lf 31765065) (lf 29975148586) (lf 31765065) (lf 31765065)) (node (lf 64349909) (lf 9023440707180592) (lf 64349909) (lf 64349909))) (node (node (lf 48062119) (lf 17068642594840) (lf 48062119) (lf 48062119)) (node (lf 17068593) (lf 14177451678750) (lf 17068593) (lf 17068593)) (node (lf 115297) (lf 17620557430852) (lf 115297) (lf 115297)) (lf 34560407285))) (node (node (node (lf 10228231) (lf 211245) (lf 10228231) (lf 10228231)) (node (lf 8468057615) (lf 26883428376) (lf 8468057615) (lf 8468057615)) (node (lf 8247326714725514) (lf 7895069038252096) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61198025) (lf 6203739358644244) (lf 61198025) (lf 61198025))) (node (node (lf 7259959083209862) (lf 207763) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 64054420) (lf 28504533056) (lf 64054420) (lf 64054420)) (node (lf 58963) (lf 15972886433806) (lf 58963) (lf 58963)) (node (lf 16455422287022) (lf 12117459623978) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 41760403) (lf 51199006) (lf 41760403) (lf 41760403)) (node (lf 17062723131) (lf 7895063669542936) (lf 17062723131) (lf 17062723131)) (node (lf 63069) (lf 17622161227818) (lf 63069) (lf 63069)) (node (lf 33353271) (lf 16243326221372) (lf 33353271) (lf 33353271))) (node (node (lf 61170313) (lf 15419380383788) (lf 61170313) (lf 61170313)) (node (lf 102083) (lf 7895890987624492) (lf 102083) (lf 102083)) (node (lf 120549) (lf 8313700577454088) (lf 120549) (lf 120549)) (lf 6886012573489609790))) (node (node (node (lf 9293625257364484) (lf 214327) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 23533014671) (lf 28495620126) (lf 23533014671) (lf 23533014671)) (node (lf 54893253) (lf 17343111034944) (lf 54893253) (lf 54893253)) (node (lf 6525512327493358634) (lf 11704337454116) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 40184467) (lf 207209) (lf 40184467) (lf 40184467)) (node (lf 25683650215) (lf 33876408396) (lf 25683650215) (lf 25683650215)) (node (lf 7755433910044820) (lf 14522669618212) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 62235313) (lf 15965762910250) (lf 62235313) (lf 62235313))) (node (node (lf 15281266961550) (lf 53516355) (lf 15281266961550) (lf 15281266961550)) (node (lf 5733016363415923758) (lf 7893140329486366) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 108235) (lf 17622162800688) (lf 108235) (lf 108235)) (node (lf 6777679273082794040) (lf 16798721298492) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 5372024291182003210) (lf 17343528368182) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8036632260609156) (lf 7261198164197422) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28627557) (lf 7330599735944200) (lf 28627557) (lf 28627557)) (lf 67500769)))) (node (node (node (node (lf 83589) (lf 197903) (lf 83589) (lf 83589)) (node (lf 14645746213) (lf 15420057501768) (lf 14645746213) (lf 14645746213)) (node (lf 10890807817) (lf 13218600222774) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 8601222870259720) (lf 118375) (lf 118375))) (node (node (lf 44899979) (lf 209221) (lf 44899979) (lf 44899979)) (node (lf 40818991660) (lf 26889195566) (lf 40818991660) (lf 40818991660)) (node (lf 32132404879) (lf 28364553770) (lf 32132404879) (lf 32132404879)) (node (lf 6561611424266754092) (lf 13491047004196) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 48050839) (lf 213369) (lf 48050839) (lf 48050839)) (node (lf 8202774059) (lf 7047752515075096) (lf 8202774059) (lf 8202774059)) (node (lf 126663) (lf 15348109172774) (lf 126663) (lf 126663)) (node (lf 125557) (lf 15966568216624) (lf 125557) (lf 125557))) (node (node (lf 20079518696452) (lf 99966) (lf 20079518696452) (lf 20079518696452)) (node (lf 8740698673) (lf 8879264827995166) (lf 8740698673) (lf 8740698673)) (node (lf 113365) (lf 32807643196) (lf 113365) (lf 113365)) (lf 17351060346042))) (node (node (node (lf 70277) (lf 207141) (lf 70277) (lf 70277)) (node (lf 14911036971) (lf 17347424090208) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701663880) (lf 8739493169369146) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119401) (lf 6908250634084366) (lf 119401) (lf 119401))) (node (node (lf 23529856651) (lf 217429) (lf 23529856651) (lf 23529856651)) (node (lf 48064147) (lf 25818595386) (lf 48064147) (lf 48064147)) (node (lf 54894285) (lf 14521858541582) (lf 54894285) (lf 54894285)) (node (lf 17074802255) (lf 11704606938150) (lf 17074802255) (lf 17074802255))) (node (node (lf 20574709896) (lf 215423) (lf 20574709896) (lf 20574709896)) (node (lf 8740173357) (lf 8737701899557912) (lf 8740173357) (lf 8740173357)) (node (lf 56994505) (lf 15350794586154) (lf 56994505) (lf 56994505)) (node (lf 33484557013) (lf 17616110385202) (lf 33484557013) (lf 33484557013))) (node (node (lf 60649127) (lf 12528168758302) (lf 60649127) (lf 60649127)) (node (lf 5769115597764849712) (lf 8883525435584542) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 15491736383696) (lf 16386969361516) (lf 15491736383696) (lf 15491736383696)) (lf 17626208790764))) (node (node (node (lf 39654023) (lf 203057) (lf 39654023) (lf 39654023)) (node (lf 5444222897855681550) (lf 30104666136) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14649955909) (lf 8880506341988416) (lf 14649955909) (lf 14649955909)) (node (lf 65393381) (lf 12114506833940) (lf 65393381) (lf 65393381))) (node (node (lf 13380115) (lf 217441) (lf 13380115) (lf 13380115)) (node (lf 8470687283) (lf 50396224) (lf 8470687283) (lf 8470687283)) (node (lf 124627) (lf 16385203297294) (lf 124627) (lf 124627)) (node (lf 62773937) (lf 8174891796815914) (lf 62773937) (lf 62773937))) (node (node (lf 49100427) (lf 51207214) (lf 49100427) (lf 49100427)) (node (lf 17062723119) (lf 8880500973279256) (lf 17062723119) (lf 17062723119)) (node (lf 63051) (lf 28366108720) (lf 63051) (lf 63051)) (node (lf 64874167) (lf 14319978842172) (lf 64874167) (lf 64874167))) (node (node (lf 31182112904) (lf 13426113413166) (lf 31182112904) (lf 31182112904)) (node (lf 13578310213) (lf 8883527314632748) (lf 13578310213) (lf 13578310213)) (node (lf 120551) (lf 7329637663262728) (lf 120551) (lf 120551)) (lf 17347443297))) (node (node (node (lf 27017941639) (lf 219451) (lf 27017941639) (lf 27017941639)) (node (lf 32123999887) (lf 41483294) (lf 32123999887) (lf 32123999887)) (node (lf 62233285) (lf 15420039413832) (lf 62233285) (lf 62233285)) (node (lf 62248619) (lf 7330053738222628) (lf 62248619) (lf 62248619))) (node (node (lf 78485) (lf 200045) (lf 78485) (lf 78485)) (node (lf 16930540709030) (lf 33340059726) (lf 16930540709030) (lf 16930540709030)) (node (lf 48729) (lf 15348377084964) (lf 48729) (lf 48729)) (node (lf 67478193) (lf 17615036643370) (lf 67478193) (lf 67478193))) (node (node (lf 25461279) (lf 55617571) (lf 25461279) (lf 25461279)) (node (lf 25954186911) (lf 6767377853209630) (lf 25954186911) (lf 25954186911)) (node (lf 104091) (lf 58488888) (lf 104091) (lf 104091)) (node (lf 34559355609) (lf 17623895038012) (lf 34559355609) (lf 34559355609))) (node (node (lf 31590276779) (lf 15418170064954) (lf 31590276779) (lf 31590276779)) (node (lf 27038279) (lf 8879679292342318) (lf 27038279) (lf 27038279)) (node (lf 30726757) (lf 13074970474504) (lf 30726757) (lf 30726757)) (lf 67498689)))) (node (node (node (node (lf 83591) (lf 205079) (lf 83591) (lf 83591)) (node (lf 31856089771) (lf 14595960645708) (lf 31856089771) (lf 31856089771)) (node (lf 5911824443228325896) (lf 14180672904246) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 6202639041701902) (lf 27577895) (lf 27577895))) (node (node (lf 88715) (lf 211277) (lf 88715) (lf 88715)) (node (lf 90799) (lf 30110433326) (lf 90799) (lf 90799)) (node (lf 8389164252632206) (lf 14522662278152) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 62248621) (lf 16377276037156) (lf 62248621) (lf 62248621))) (node (node (lf 48053911) (lf 221561) (lf 48053911) (lf 48053911)) (node (lf 25684698795) (lf 8877339877325848) (lf 25684698795) (lf 25684698795)) (node (lf 111193) (lf 16247770634278) (lf 111193) (lf 111193)) (node (lf 16271067733) (lf 17615841949744) (lf 16271067733) (lf 16271067733))) (node (node (lf 84613) (lf 13424765463576) (lf 84613) (lf 84613)) (node (lf 17331158585) (lf 7472302250819614) (lf 17331158585) (lf 17331158585)) (node (lf 114271) (lf 34418262076) (lf 114271) (lf 114271)) (lf 17346914877))) (node (node (node (lf 76421) (lf 202023) (lf 76421) (lf 76421)) (node (lf 14914708015) (lf 33337179256) (lf 14914708015) (lf 14914708015)) (node (lf 28088907) (lf 8739768047278138) (lf 28088907) (lf 28088907)) (node (lf 24755145329764) (lf 13075775780878) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 27824823943) (lf 213335) (lf 27824823943) (lf 27824823943)) (node (lf 32664022707) (lf 28502960186) (lf 32664022707) (lf 32664022707)) (node (lf 30253882057) (lf 15347297571854) (lf 30253882057) (lf 30253882057)) (node (lf 12885122300288046) (lf 22295900198) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 29031214216) (lf 83523) (lf 29031214216) (lf 29031214216)) (node (lf 21723960603692) (lf 7190414149841944) (lf 21723960603692) (lf 21723960603692)) (node (lf 65389273) (lf 15972893773866) (lf 65389273) (lf 65389273)) (node (lf 66448085) (lf 31165806648) (lf 66448085) (lf 66448085))) (node (node (lf 43862665) (lf 17339227109406) (lf 43862665) (lf 43862665)) (node (lf 67207870) (lf 8738254339730476) (lf 67207870) (lf 67207870)) (node (lf 52837) (lf 17623919951980) (lf 52837) (lf 52837)) (lf 17626207213788))) (node (node (node (lf 43851399) (lf 197939) (lf 43851399) (lf 43851399)) (node (lf 32124526251) (lf 23126890526) (lf 32124526251) (lf 32124526251)) (node (lf 11687544482993220) (lf 7895893671979072) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 119497) (lf 16237689073684) (lf 119497) (lf 119497))) (node (node (lf 47003283) (lf 200035) (lf 47003283) (lf 47003283)) (node (lf 7664848407) (lf 30117249096) (lf 7664848407) (lf 7664848407)) (node (lf 15725791765) (lf 14522665423892) (lf 15725791765) (lf 15725791765)) (node (lf 67493585) (lf 9019316733239338) (lf 67493585) (lf 67493585))) (node (node (lf 81439) (lf 48793146) (lf 81439) (lf 81439)) (node (lf 17062196791) (lf 14588963235864) (lf 17062196791) (lf 17062196791)) (node (lf 113363) (lf 15350796159024) (lf 113363) (lf 113363)) (node (lf 16271600233) (lf 16793889441852) (lf 16271600233) (lf 16271600233))) (node (node (lf 7931189803) (lf 15419380908078) (lf 7931189803) (lf 7931189803)) (node (lf 5840189336935760900) (lf 7893829671742510) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124651) (lf 6204150064894984) (lf 124651) (lf 124651)) (lf 17347428929))) (node (node (node (lf 52761221) (lf 203069) (lf 52761221) (lf 52761221)) (node (lf 32128196239) (lf 25814925356) (lf 32128196239) (lf 32128196239)) (node (lf 10892381711) (lf 15420576284748) (lf 10892381711) (lf 10892381711)) (node (lf 65918635) (lf 9018903611069476) (lf 65918635) (lf 65918635))) (node (node (lf 76421) (lf 197999) (lf 76421) (lf 76421)) (node (lf 8739122713) (lf 33341632596) (lf 8739122713) (lf 8739122713)) (node (lf 6165082517612825622) (lf 15349987703844) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17624191836336) (lf 8319477576945706) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 18979) (lf 58769443) (lf 18979) (lf 18979)) (node (lf 25684700847) (lf 11978428406814) (lf 25684700847) (lf 25684700847)) (node (lf 25475669) (lf 29980392508) (lf 25475669) (lf 25475669)) (node (lf 17144231350488) (lf 9023442586228798) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 8245948021818506) (lf 14044996081728) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54366919) (lf 7895891256059950) (lf 54366919) (lf 54366919)) (node (lf 30722597) (lf 16236078462984) (lf 30722597) (lf 30722597)) (lf 199555))))) (node (node (node (node (node (lf 5637) (lf 209815) (lf 5637) (lf 5637)) (node (lf 14642600491) (lf 17068653080640) (lf 14642600491) (lf 14642600491)) (node (lf 60657287) (lf 17065817206830) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 7331836686534664) (lf 61196965) (lf 61196965))) (node (node (lf 11286027) (lf 211265) (lf 11286027) (lf 11286027)) (node (lf 8386960926002318) (lf 30109909036) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020121941324106766) (lf 8881883415887956) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16805844525) (lf 8315628480913444) (lf 16805844525) (lf 16805844525))) (node (node (lf 8139287) (lf 210291) (lf 8139287) (lf 8139287)) (node (lf 21456599675446) (lf 58784864) (lf 21456599675446) (lf 21456599675446)) (node (lf 111255) (lf 16247770109988) (lf 111255) (lf 111255)) (node (lf 31254067) (lf 23638077488) (lf 31254067) (lf 31254067))) (node (node (lf 85667) (lf 65073219) (lf 85667) (lf 85667)) (node (lf 13219823971502) (lf 7471615056047134) (lf 13219823971502) (lf 13219823971502)) (node (lf 32815693) (lf 31703737916) (lf 32815693) (lf 32815693)) (node (lf 32831035) (lf 9023998784497774) (lf 32831035) (lf 32831035)))) (node (node (node (lf 99987) (lf 218399) (lf 99987) (lf 99987)) (node (lf 62218925) (lf 15421668114516) (lf 62218925) (lf 62218925)) (node (lf 29178038921) (lf 15417623494710) (lf 29178038921) (lf 29178038921)) (node (lf 62771943) (lf 11426507803662) (lf 62771943) (lf 62771943))) (node (node (lf 27425576068) (lf 213327) (lf 27425576068) (lf 27425576068)) (node (lf 98993) (lf 25817546806) (lf 98993) (lf 98993)) (node (lf 13040393805) (lf 14527762571272) (lf 13040393805) (lf 13040393805)) (node (lf 66443949) (lf 8317002870458404) (lf 66443949) (lf 66443949))) (node (node (lf 14955031) (lf 213919) (lf 14955031) (lf 14955031)) (node (lf 33737762475) (lf 7893139524179992) (lf 33737762475) (lf 33737762475)) (node (lf 25473609) (lf 28364533802) (lf 25473609) (lf 25473609)) (node (lf 33484564181) (lf 8319478382252080) (lf 33484564181) (lf 33484564181))) (node (node (lf 10351222040579618) (lf 14594741413912) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 17331157561) (lf 8739764289181726) (lf 17331157561) (lf 17331157561)) (node (lf 115423) (lf 16246167885892) (lf 115423) (lf 115423)) (lf 6849983639570135100))) (node (node (node (lf 51726981) (lf 199979) (lf 51726981) (lf 51726981)) (node (lf 8468059663) (lf 24467500056) (lf 8468059663) (lf 8468059663)) (node (lf 53843595) (lf 15418160365626) (lf 53843595) (lf 53843595)) (node (lf 65393383) (lf 16786641680398) (lf 65393383) (lf 65393383))) (node (node (lf 14179603649670) (lf 212315) (lf 14179603649670) (lf 14179603649670)) (node (lf 64309909) (lf 26893914176) (lf 64309909) (lf 64309909)) (node (lf 108115) (lf 29967808526) (lf 108115) (lf 108115)) (node (lf 62770895) (lf 16240104994854) (lf 62770895) (lf 62770895))) (node (node (lf 79507) (lf 51195928) (lf 79507) (lf 79507)) (node (lf 8740697655) (lf 7894513913724952) (lf 8740697655) (lf 8740697655)) (node (lf 48733) (lf 16795916888106) (lf 48733) (lf 48733)) (node (lf 31780407) (lf 17623895038008) (lf 31780407) (lf 31780407))) (node (node (lf 46484105) (lf 13426112888876) (lf 46484105) (lf 46484105)) (node (lf 36419) (lf 12804941181996) (lf 36419) (lf 36419)) (node (lf 58987) (lf 7328125834763272) (lf 58987) (lf 58987)) (lf 6886012574028586078))) (node (node (node (lf 9804452357) (lf 208179) (lf 9804452357) (lf 9804452357)) (node (lf 32128197295) (lf 26885001246) (lf 32128197295) (lf 32128197295)) (node (lf 53843653) (lf 15418965672000) (lf 53843653) (lf 53843653)) (node (lf 28628555) (lf 5992772710976548) (lf 28628555) (lf 28628555))) (node (node (lf 18969802318852) (lf 201065) (lf 18969802318852) (lf 18969802318852)) (node (lf 15988452903) (lf 28507678796) (lf 15988452903) (lf 15988452903)) (node (lf 32940337861) (lf 16247765915668) (lf 32940337861) (lf 32940337861)) (node (lf 62247601) (lf 13079533877290) (lf 62247601) (lf 62247601))) (node (node (lf 15277104901262) (lf 51216448) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194735) (lf 17062864416792) (lf 17062194735) (lf 17062194735)) (node (lf 114379) (lf 16385212210224) (lf 114379) (lf 114379)) (node (lf 16267915833) (lf 17620136927292) (lf 16267915833) (lf 16267915833))) (node (node (lf 5372024291182269986) (lf 13426115510326) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632798268098) (lf 12805209617454) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 100003) (lf 12112897269768) (lf 100003) (lf 100003)) (lf 67500793)))) (node (node (node (node (lf 69253) (lf 201993) (lf 69253) (lf 69253)) (node (lf 8200149541) (lf 26222853184) (lf 8200149541) (lf 8200149541)) (node (lf 14114132551) (lf 8738530559816758) (lf 14114132551) (lf 14114132551)) (node (lf 64342725) (lf 8388192490790920) (lf 64342725) (lf 64342725))) (node (node (lf 87691) (lf 200005) (lf 87691) (lf 87691)) (node (lf 20899323730988) (lf 24473267246) (lf 20899323730988) (lf 20899323730988)) (node (lf 28105873039) (lf 17072528093280) (lf 28105873039) (lf 28105873039)) (node (lf 12815647313021004) (lf 22027464740) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 40185491) (lf 200053) (lf 40185491) (lf 40185491)) (node (lf 8471737899) (lf 6062590089247768) (lf 8471737899) (lf 8471737899)) (node (lf 114375) (lf 17622159654948) (lf 114375) (lf 114375)) (node (lf 64349875) (lf 13080339183664) (lf 64349875) (lf 64349875))) (node (node (lf 20072002503684) (lf 66160252) (lf 20072002503684) (lf 20072002503684)) (node (lf 13150432353438) (lf 7260783699850270) (lf 13150432353438) (lf 13150432353438)) (node (lf 115421) (lf 31999188028) (lf 115421) (lf 115421)) (lf 66451131))) (node (node (node (lf 18092549) (lf 199973) (lf 18092549) (lf 18092549)) (node (lf 6589011495) (lf 17072546181216) (lf 6589011495) (lf 6589011495)) (node (lf 7614145052117128) (lf 13219137093690) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62770855) (lf 8315213211259918) (lf 62770855) (lf 62770855))) (node (node (lf 9505146761122822) (lf 211285) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 10774259140674578) (lf 33333768246) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 23100636305480) (lf 16385201724424) (lf 23100636305480) (lf 23100636305480)) (node (lf 17074804303) (lf 8601226628356132) (lf 17074804303) (lf 17074804303))) (node (node (lf 14955017) (lf 210303) (lf 14955017) (lf 14955017)) (node (lf 17205419660442) (lf 7189589516114968) (lf 17205419660442) (lf 17205419660442)) (node (lf 23368217) (lf 14525355555882) (lf 23368217) (lf 23368217)) (node (lf 34022484709) (lf 9023990462998576) (lf 34022484709) (lf 34022484709))) (node (node (lf 45960839) (lf 17343520503832) (lf 45960839) (lf 45960839)) (node (lf 17331155505) (lf 7895889108576286) (lf 17331155505) (lf 17331155505)) (node (lf 33866321) (lf 16247781644368) (lf 33866321) (lf 33866321)) (lf 34560404205))) (node (node (node (lf 10231303) (lf 216367) (lf 10231303) (lf 10231303)) (node (lf 14914706983) (lf 27420301336) (lf 14914706983) (lf 14914706983)) (node (lf 105037) (lf 8880231464079424) (lf 105037) (lf 105037)) (node (lf 65393381) (lf 11289874155540) (lf 65393381) (lf 65393381))) (node (node (lf 75283) (lf 211297) (lf 75283) (lf 75283)) (node (lf 32795871380) (lf 30115151936) (lf 32795871380) (lf 32795871380)) (node (lf 42515) (lf 16246153730062) (lf 42515) (lf 42515)) (node (lf 62773993) (lf 12117460672554) (lf 62773993) (lf 62773993))) (node (node (lf 41760395) (lf 45172268) (lf 41760395) (lf 41760395)) (node (lf 8740695583) (lf 8739488605966360) (lf 8740695583) (lf 8740695583)) (node (lf 42571) (lf 15348380230704) (lf 42571) (lf 42571)) (node (lf 65400563) (lf 16380765699132) (lf 65400563) (lf 65400563))) (node (node (lf 23665920136) (lf 17068647837740) (lf 23665920136) (lf 23665920136)) (node (lf 104131) (lf 8741140557774892) (lf 104131) (lf 104131)) (node (lf 124645) (lf 5992631513925640) (lf 124645) (lf 124645)) (lf 6885977045520137278))) (node (node (node (lf 18151611830790) (lf 198969) (lf 18151611830790) (lf 18151611830790)) (node (lf 32123999911) (lf 30106239006) (lf 32123999911) (lf 32123999911)) (node (lf 58041037) (lf 7895894745720904) (lf 58041037) (lf 58041037)) (node (lf 62773995) (lf 11704338502692) (lf 62773995) (lf 62773995))) (node (node (lf 76435) (lf 209257) (lf 76435) (lf 76435)) (node (lf 33201942195) (lf 53541964) (lf 33201942195) (lf 33201942195)) (node (lf 8600134121530516) (lf 15347303339044) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 67490513) (lf 16240641865770) (lf 67490513) (lf 67490513))) (node (node (lf 7824008685366414) (lf 53577292) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5733016363415919646) (lf 11840989452318) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 128723) (lf 28366633010) (lf 128723) (lf 128723)) (node (lf 6777925770114281528) (lf 17623358165052) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 25144679083) (lf 26220231734) (lf 25144679083) (lf 25144679083)) (node (lf 8036632797480068) (lf 7472304398303278) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30724709) (lf 18269368328) (lf 30724709) (lf 30724709)) (lf 67500737)))) (node (node (node (node (lf 99973) (lf 206095) (lf 99973) (lf 99973)) (node (lf 10562741395018788) (lf 17344202864712) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 11964549641) (lf 7895067696074806) (lf 11964549641) (lf 11964549641)) (node (lf 29151847) (lf 9023435338471432) (lf 29151847) (lf 29151847))) (node (node (lf 53288587) (lf 206151) (lf 53288587) (lf 53288587)) (node (lf 46489261) (lf 27426068526) (lf 46489261) (lf 46489261)) (node (lf 32132402831) (lf 29976733232) (lf 32132402831) (lf 32132402831)) (node (lf 12815647311435820) (lf 14315683870756) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 41758355) (lf 214393) (lf 41758355) (lf 41758355)) (node (lf 8471209515) (lf 7188490004479000) (lf 8471209515) (lf 8471209515)) (node (lf 102039) (lf 28363487270) (lf 102039) (lf 102039)) (node (lf 16271074901) (lf 16241447172144) (lf 16271074901) (lf 16271074901))) (node (node (lf 10280714512909316) (lf 13421544225816) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17071677) (lf 12803062133790) (lf 17071677) (lf 17071677)) (node (lf 66435789) (lf 34393335356) (lf 66435789) (lf 66435789)) (lf 129661))) (node (node (node (lf 39129733) (lf 208165) (lf 39129733) (lf 39129733)) (node (lf 8468586023) (lf 30115953760) (lf 8468586023) (lf 8468586023)) (node (lf 8177645701662856) (lf 13768892911674) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16267923017) (lf 8315625528123406) (lf 16267923017) (lf 16267923017))) (node (node (lf 27824823947) (lf 218453) (lf 27824823947) (lf 27824823947)) (node (lf 63794867) (lf 26892341306) (lf 63794867) (lf 63794867)) (node (lf 30253883081) (lf 15346492262414) (lf 30253883081) (lf 30253883081)) (node (lf 17074789935) (lf 8315216432485414) (lf 17074789935) (lf 17074789935))) (node (node (lf 14863981684872) (lf 217471) (lf 14863981684872) (lf 14863981684872)) (node (lf 16794286651) (lf 7190139271932952) (lf 16794286651) (lf 16794286651)) (node (lf 65385173) (lf 14527771484202) (lf 65385173) (lf 65385173)) (node (lf 65399525) (lf 8316592432643122) (lf 65399525) (lf 65399525))) (node (node (lf 60640903) (lf 12803046667294) (lf 60640903) (lf 60640903)) (node (lf 34544647857) (lf 6415536008748076) (lf 34544647857) (lf 34544647857)) (node (lf 17622443342040) (lf 16799283079276) (lf 17622443342040) (lf 17622443342040)) (lf 17626208790748))) (node (node (node (lf 43848327) (lf 204081) (lf 43848327) (lf 43848327)) (node (lf 23802500775) (lf 33325903896) (lf 23802500775) (lf 23802500775)) (node (lf 14651005509) (lf 14044576127040) (lf 14651005509) (lf 14651005509)) (node (lf 61197001) (lf 12114507882516) (lf 61197001) (lf 61197001))) (node (node (lf 39660179) (lf 218465) (lf 39660179) (lf 39660179)) (node (lf 7664854567) (lf 27432884296) (lf 7664854567) (lf 7664854567)) (node (lf 108179) (lf 16797520160782) (lf 108179) (lf 108179)) (node (lf 67493609) (lf 8315629286219818) (lf 67493609) (lf 67493609))) (node (node (lf 79509) (lf 47744566) (lf 79509) (lf 79509)) (node (lf 17062723103) (lf 7895475986406424) (lf 17062723103) (lf 17062723103)) (node (lf 63003) (lf 29976721456) (lf 63003) (lf 63003)) (node (lf 64868023) (lf 15969252575292) (lf 64868023) (lf 64868023))) (node (node (lf 31184735368) (lf 14044991363118) (lf 31184735368) (lf 31184735368)) (node (lf 13578312261) (lf 17065548771372) (lf 13578312261) (lf 13578312261)) (node (lf 124647) (lf 8314800089090056) (lf 124647) (lf 124647)) (lf 17347443265))) (node (node (node (lf 52761223) (lf 220475) (lf 52761223) (lf 52761223)) (node (lf 25681546895) (lf 23398997036) (lf 25681546895) (lf 25681546895)) (node (lf 62241485) (lf 17344184776776) (lf 62241485) (lf 62241485)) (node (lf 65920747) (lf 8174478674646052) (lf 65920747) (lf 65920747))) (node (node (lf 55915157) (lf 203117) (lf 55915157) (lf 55915157)) (node (lf 16930540709014) (lf 33876932686) (lf 16930540709014) (lf 16930540709014)) (node (lf 45639) (lf 29973573668) (lf 45639) (lf 45639)) (node (lf 17624191848656) (lf 8316591358901290) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 25461273) (lf 55658068) (lf 25461273) (lf 25461273)) (node (lf 25954184879) (lf 7189590321421342) (lf 25954184879) (lf 25954184879)) (node (lf 128667) (lf 25523158072) (lf 128667) (lf 128667)) (node (lf 9024343486091480) (lf 17624163474492) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 6556273527833738) (lf 15419384053818) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 19172871) (lf 13217526480942) (lf 19172871) (lf 19172871)) (node (lf 28625477) (lf 13487288907784) (lf 28625477) (lf 28625477)) (lf 34559345345)))) (node (node (node (node (lf 99975) (lf 211225) (lf 99975) (lf 99975)) (node (lf 45438629) (lf 15420594372684) (lf 45438629) (lf 45438629)) (node (lf 5912387943877872648) (lf 7895892329801782) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150791) (lf 10189557213198) (lf 29150791) (lf 29150791))) (node (node (lf 105099) (lf 212301) (lf 105099) (lf 105099)) (node (lf 50684591) (lf 33331671086) (lf 50684591) (lf 50684591)) (node (lf 8389164252630158) (lf 15347295998984) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66444005) (lf 16789594470436) (lf 66444005) (lf 66444005))) (node (node (lf 48049799) (lf 199555) (lf 48049799) (lf 48049799)) (node (lf 33738815155) (lf 10878111464472) (lf 33738815155) (lf 33738815155)) (node (lf 25473621) (lf 16385209588774) (lf 25473621) (lf 25473621)) (node (lf 16807938645) (lf 6909217270168624) (lf 16807938645) (lf 16807938645))) (node (node (lf 117413) (lf 13425302336536) (lf 117413) (lf 117413)) (node (lf 17071665) (lf 7894514719031326) (lf 17071665) (lf 17071665)) (node (lf 49759) (lf 15972899016766) (lf 49759) (lf 49759)) (lf 17346910781))) (node (node (node (lf 84613) (lf 204071) (lf 84613) (lf 84613)) (node (lf 14911036943) (lf 33874050172) (lf 14911036943) (lf 14911036943)) (node (lf 20223499) (lf 8739905486232634) (lf 20223499) (lf 20223499)) (node (lf 24753131276360) (lf 13488094214158) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 27829018247) (lf 214359) (lf 27829018247) (lf 27829018247)) (node (lf 8527424342803602) (lf 30113579066) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 54893257) (lf 14523469160462) (lf 54893257) (lf 54893257)) (node (lf 12886153764576302) (lf 13078997006374) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 29031213192) (lf 26212320792) (lf 29031213192) (lf 29031213192)) (node (lf 11126791401141292) (lf 7894101596861464) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 59093657) (lf 16246161070122) (lf 59093657) (lf 59093657)) (node (lf 64342741) (lf 31703726136) (lf 64342741) (lf 64342741))) (node (node (lf 61165221) (lf 17343522076702) (lf 61165221) (lf 61165221)) (node (lf 34410429616) (lf 12530063273004) (lf 34410429616) (lf 34410429616)) (node (lf 54885) (lf 16799554660462) (lf 54885) (lf 54885)) (lf 17347440239))) (node (node (node (lf 52240007) (lf 199987) (lf 52240007) (lf 52240007)) (node (lf 25682075303) (lf 23395327006) (lf 25682075303) (lf 25682075303)) (node (lf 11688645606021706) (lf 8881056097806400) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65393353) (lf 13076581087252) (lf 65393353) (lf 65393353))) (node (node (lf 7400970914441363) (lf 202083) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15986880039) (lf 33338486856) (lf 15986880039) (lf 15986880039)) (node (lf 6128983214411523140) (lf 15347299144724) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 67493553) (lf 8315766725174314) (lf 67493553) (lf 67493553))) (node (node (lf 16530959) (lf 51213370) (lf 16530959) (lf 16530959)) (node (lf 8471207455) (lf 8741137873420312) (lf 8471207455) (lf 8471207455)) (node (lf 113355) (lf 15352406777904) (lf 113355) (lf 113355)) (node (lf 16271594041) (lf 17618526308412) (lf 16271594041) (lf 16271594041))) (node (node (lf 14373115403) (lf 17340704815150) (lf 14373115403) (lf 14373115403)) (node (lf 28642218693) (lf 12530331708462) (lf 28642218693) (lf 28642218693)) (node (lf 120515) (lf 11700580406280) (lf 120515) (lf 120515)) (lf 17346916961))) (node (node (node (lf 52769417) (lf 205117) (lf 52769417) (lf 52769417)) (node (lf 6697148857535630) (lf 26888671276) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14919441935) (lf 17344721647692) (lf 14919441935) (lf 14919441935)) (node (lf 61707947) (lf 12116655366180) (lf 61707947) (lf 61707947))) (node (node (lf 55913093) (lf 203119) (lf 55913093) (lf 55913093)) (node (lf 16257413687) (lf 33878505556) (lf 16257413687) (lf 16257413687)) (node (lf 111315) (lf 15350793013284) (lf 111315) (lf 111315)) (node (lf 17624190787760) (lf 8390121199556650) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 20003) (lf 58803808) (lf 20003) (lf 20003)) (node (lf 25684700831) (lf 6556821374921758) (lf 25684700831) (lf 25684700831)) (node (lf 25475661) (lf 28371355708) (lf 25475661) (lf 25475661)) (node (lf 17625670865112) (lf 9023993147353156) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 8245948290253962) (lf 14594751899712) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 60658375) (lf 8741140826210350) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 16373517940744) (lf 26511909) (lf 26511909)) (lf 201607))))) (node (node (node (node (node (lf 5639) (lf 222127) (lf 5639) (lf 5639)) (node (lf 8199099941) (lf 17343120734272) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 17340695115822) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 8598474091169800) (lf 64346853) (lf 64346853))) (node (node (lf 19682827) (lf 220481) (lf 19682827) (lf 19682827)) (node (lf 90673) (lf 33331146796) (lf 90673) (lf 90673)) (node (lf 6020685853485732878) (lf 15421650026580) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 14657821229) (lf 8597103459721252) (lf 14657821229) (lf 14657821229))) (node (node (lf 14430743) (lf 212339) (lf 14430743) (lf 14430743)) (node (lf 21456599675416) (lf 33887942776) (lf 21456599675416) (lf 21456599675416)) (node (lf 108231) (lf 16385209064484) (lf 108231) (lf 108231)) (node (lf 6669628066400871474) (lf 13080339181616) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 87715) (lf 65111672) (lf 87715) (lf 87715)) (node (lf 13219823971486) (lf 12528184224798) (lf 13219823971486) (lf 13219823971486)) (node (lf 59095765) (lf 31730751548) (lf 59095765) (lf 59095765)) (lf 33355323))) (node (node (node (lf 6836920372497540) (lf 205089) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 62216869) (lf 17345813477460) (lf 62216869) (lf 62216869)) (node (lf 31325522569) (lf 17341768857654) (lf 31325522569) (lf 31325522569)) (node (lf 61197991) (lf 6204150870201358) (lf 61197991) (lf 61197991))) (node (node (lf 73231) (lf 215375) (lf 73231) (lf 73231)) (node (lf 91699) (lf 27428165686) (lf 91699) (lf 91699)) (node (lf 13040393801) (lf 15352396292104) (lf 13040393801) (lf 13040393801)) (node (lf 62233261) (lf 8317827504185380) (lf 62233261) (lf 62233261))) (node (node (lf 6564361) (lf 215421) (lf 6564361) (lf 6564361)) (node (lf 13081846043802) (lf 8737564460603416) (lf 13081846043802) (lf 13081846043802)) (node (lf 31769177) (lf 29975146538) (lf 31769177) (lf 31769177)) (node (lf 65399539) (lf 9023165829271600) (lf 65399539) (lf 65399539))) (node (node (lf 10351220965000198) (lf 15415080173592) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 17070641) (lf 8880501778585630) (lf 17070641) (lf 17070641)) (node (lf 114383) (lf 16247778498628) (lf 114383) (lf 114383)) (lf 6849983639568037948))) (node (node (node (lf 69127) (lf 203051) (lf 69127) (lf 69127)) (node (lf 14914706987) (lf 25004373016) (lf 14914706987) (lf 14914706987)) (node (lf 61710027) (lf 8883529193680954) (lf 61710027) (lf 61710027)) (node (lf 119527) (lf 17611278546958) (lf 119527) (lf 119527))) (node (node (lf 14179607584394) (lf 215387) (lf 14179607584394) (lf 14179607584394)) (node (lf 46745748) (lf 27430787136) (lf 46745748) (lf 46745748)) (node (lf 43603) (lf 15349981936654) (lf 43603) (lf 43603)) (node (lf 62770863) (lf 16377544472614) (lf 62770863) (lf 62770863))) (node (node (lf 79499) (lf 42810398) (lf 79499) (lf 79499)) (node (lf 8740697647) (lf 8879676339552280) (lf 8740697647) (lf 8740697647)) (node (lf 47699) (lf 16797527500842) (lf 47699) (lf 47699)) (node (lf 33353331) (lf 13494536666172) (lf 33353331) (lf 33353331))) (node (node (lf 61170341) (lf 14594746656812) (lf 61170341) (lf 61170341)) (node (lf 38467) (lf 8880503657633836) (lf 38467) (lf 38467)) (node (lf 6381115388755739682) (lf 10188751906824) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 6886012574028577854))) (node (node (node (lf 18145165446148) (lf 210231) (lf 18145165446148) (lf 18145165446148)) (node (lf 32124526223) (lf 27421874206) (lf 32124526223) (lf 32124526223)) (node (lf 62233291) (lf 8883529998987328) (lf 62233291) (lf 62233291)) (node (lf 28628523) (lf 11429460593700) (lf 28628523) (lf 28628523))) (node (node (lf 9716662359303172) (lf 202089) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 5588619561984091158) (lf 30118297676) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32939281045) (lf 17620544847892) (lf 32939281045) (lf 32939281045)) (node (lf 67492561) (lf 13491852310570) (lf 67492561) (lf 67492561))) (node (node (lf 15281266963606) (lf 52528712) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062194719) (lf 17337742325784) (lf 17062194719) (lf 17062194719)) (node (lf 128735) (lf 16795918460976) (lf 128735) (lf 128735)) (node (lf 6777925770117435480) (lf 16248963387452) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 5372023466279846922) (lf 14044993460278) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 7473132551373956) (lf 7050091930091566) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8530729332999330) (lf 7330462296989704) (lf 8530729332999330) (lf 8530729332999330)) (lf 34560406241)))) (node (node (node (node (lf 71301) (lf 206089) (lf 71301) (lf 71301)) (node (lf 14642600485) (lf 14045667956808) (lf 14642600485) (lf 14642600485)) (node (lf 14112034313) (lf 8879268049220662) (lf 14112034313) (lf 14112034313)) (node (lf 64342693) (lf 8599298724896776) (lf 64342693) (lf 64342693))) (node (node (lf 104075) (lf 202053) (lf 104075) (lf 104075)) (node (lf 40815057964) (lf 25010140206) (lf 40815057964) (lf 40815057964)) (node (lf 32132931215) (lf 17347406002272) (lf 32132931215) (lf 32132931215)) (node (lf 12815647313020972) (lf 16239836557348) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 41759383) (lf 203659) (lf 41759383) (lf 41759383)) (node (lf 8471737883) (lf 6132958833949720) (lf 8471737883) (lf 8471737883)) (node (lf 126687) (lf 14522670142502) (lf 126687) (lf 126687)) (node (lf 64874163) (lf 13492657616944) (lf 64874163) (lf 64874163))) (node (node (lf 20079520533026) (lf 83582) (lf 20079520533026) (lf 20079520533026)) (node (lf 98881) (lf 7894102402167838) (lf 98881) (lf 98881)) (node (lf 58043085) (lf 32002333756) (lf 58043085) (lf 58043085)) (lf 65922747))) (node (node (node (lf 9710085) (lf 202021) (lf 9710085) (lf 9710085)) (node (lf 8468586027) (lf 17347405463587) (lf 8468586027) (lf 8468586027)) (node (lf 8177095005538440) (lf 7191380785926202) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64868007) (lf 8596688190067726) (lf 64868007) (lf 64868007))) (node (node (lf 9505146765057546) (lf 212309) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 10774259677545490) (lf 33870641206) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 28105874121) (lf 16797518587912) (lf 28105874121) (lf 28105874121)) (node (lf 17074804271) (lf 9023439096567844) (lf 17074804271) (lf 17074804271))) (node (node (lf 23360025) (lf 211867) (lf 23360025) (lf 23360025)) (node (lf 17205014647962) (lf 7259958260816920) (lf 17205014647962) (lf 17205014647962)) (node (lf 31765017) (lf 15349989276714) (lf 31765017) (lf 31765017)) (node (lf 34022484693) (lf 23906512946) (lf 34022484693) (lf 34022484693))) (node (node (lf 60645031) (lf 26212367384) (lf 60645031) (lf 60645031)) (node (lf 33849913) (lf 8881876168130590) (lf 33849913) (lf 33849913)) (node (lf 6345578553394901072) (lf 16248993536104) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 34021432029))) (node (node (node (lf 18632199) (lf 198961) (lf 18632199) (lf 18632199)) (node (lf 14910508559) (lf 27688737816) (lf 14910508559) (lf 14910508559)) (node (lf 10891859525) (lf 13769698218048) (lf 10891859525) (lf 10891859525)) (node (lf 119525) (lf 6204151675507732) (lf 119525) (lf 119525))) (node (node (lf 6040083) (lf 213345) (lf 6040083) (lf 6040083)) (node (lf 64047252) (lf 33336389696) (lf 64047252) (lf 64047252)) (node (lf 109267) (lf 16247764342798) (lf 109267) (lf 109267)) (node (lf 67493613) (lf 6697148158074922) (lf 67493613) (lf 67493613))) (node (node (lf 49102491) (lf 51206188) (lf 49102491) (lf 49102491)) (node (lf 17062723127) (lf 7895338547451928) (lf 17062723127) (lf 17062723127)) (node (lf 63059) (lf 28366106672) (lf 63059) (lf 63059)) (node (lf 65400551) (lf 16793084132412) (lf 65400551) (lf 65400551))) (node (node (lf 31184735396) (lf 17343525746732) (lf 31184735396) (lf 31184735396)) (node (lf 100933) (lf 8881878047178796) (lf 100933) (lf 100933)) (node (lf 117443) (lf 6203737748031496) (lf 117443) (lf 117443)) (lf 131713))) (node (node (node (lf 18151611830788) (lf 205113) (lf 18151611830788) (lf 18151611830788)) (node (lf 25681548943) (lf 33327476766) (lf 25681548943) (lf 25681548943)) (node (lf 62235341) (lf 8741144315871304) (lf 62235341) (lf 62235341)) (node (lf 65919723) (lf 6696735035905060) (lf 65919723) (lf 65919723))) (node (node (lf 55913107) (lf 212331) (lf 55913107) (lf 55913107)) (node (lf 33201942183) (lf 28508203086) (lf 33201942183) (lf 33201942183)) (node (lf 8599858840176788) (lf 14523474927652) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 67490481) (lf 16378081343530) (lf 67490481) (lf 67490481))) (node (node (lf 17055257) (lf 54041667) (lf 17055257) (lf 17055257)) (node (lf 25954186935) (lf 6415534129699870) (lf 25954186935) (lf 25954186935)) (node (lf 108187) (lf 16247773780018) (lf 108187) (lf 108187)) (node (lf 34559356661) (lf 16386939738172) (lf 34559356661) (lf 34559356661))) (node (node (lf 31587130027) (lf 13426116558906) (lf 31587130027) (lf 31587130027)) (node (lf 101959) (lf 7894516866514990) (lf 101959) (lf 101959)) (node (lf 27576901) (lf 14311925772296) (lf 27576901) (lf 27576901)) (lf 34560393921)))) (node (node (node (node (lf 71303) (lf 199957) (lf 71303) (lf 71303)) (node (lf 23801976485) (lf 26894728264) (lf 23801976485) (lf 23801976485)) (node (lf 14112033289) (lf 13768356040758) (lf 14112033289) (lf 14112033289)) (node (lf 31248999) (lf 9023985094289416) (lf 31248999) (lf 31248999))) (node (node (lf 44906123) (lf 211273) (lf 44906123) (lf 44906123)) (node (lf 25950510765) (lf 27694505006) (lf 25950510765) (lf 25950510765)) (node (lf 8389164252632262) (lf 15343537888264) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66444011) (lf 15964957603876) (lf 66444011) (lf 66444011))) (node (node (lf 48049811) (lf 215971) (lf 48049811) (lf 48049811)) (node (lf 5660817894048293914) (lf 7469964983286808) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126615) (lf 29974100006) (lf 126615) (lf 126615)) (node (lf 16807945813) (lf 16378886649904) (lf 16807945813) (lf 16807945813))) (node (node (lf 88741) (lf 13423423281176) (lf 88741) (lf 88741)) (node (lf 8740696625) (lf 7050089782607902) (lf 8740696625) (lf 8740696625)) (node (lf 113357) (lf 34415116348) (lf 113357) (lf 113357)) (lf 16809519725))) (node (node (node (lf 43324037) (lf 197927) (lf 43324037) (lf 43324037)) (node (lf 6589009423) (lf 17350645315704) (lf 6589009423) (lf 6589009423)) (node (lf 104011) (lf 7262024408537146) (lf 104011) (lf 104011)) (node (lf 16267921993) (lf 8597100506931214) (lf 16267921993) (lf 16267921993))) (node (node (lf 27829018251) (lf 221525) (lf 27829018251) (lf 27829018251)) (node (lf 49112723) (lf 27429214266) (lf 49112723) (lf 49112723)) (node (lf 54894281) (lf 15346760698894) (lf 54894281) (lf 54894281)) (node (lf 12886153764588622) (lf 12116923801638) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 29031214228) (lf 219519) (lf 29031214228) (lf 29031214228)) (node (lf 16793237037) (lf 7893826718952472) (lf 16793237037) (lf 16793237037)) (node (lf 56994457) (lf 15352405205034) (lf 56994457) (lf 56994457)) (node (lf 65399509) (lf 25517652024) (lf 65399509) (lf 65399509))) (node (node (lf 8104935922943110) (lf 14044987168798) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 50691248) (lf 6767379732257836) (lf 50691248) (lf 50691248)) (node (lf 17622443342032) (lf 16799286225004) (lf 17622443342032) (lf 17622443342032)) (lf 17626208786652))) (node (node (node (lf 52236935) (lf 207153) (lf 52236935) (lf 52236935)) (node (lf 25682075307) (lf 33862776856) (lf 25682075307) (lf 25682075307)) (node (lf 14654151237) (lf 8739906291539008) (lf 14654151237) (lf 14654151237)) (node (lf 65393353) (lf 6697145205284884) (lf 65393353) (lf 65393353))) (node (node (lf 40708755) (lf 220075) (lf 40708755) (lf 40708755)) (node (lf 8470687271) (lf 27701320776) (lf 8470687271) (lf 8470687271)) (node (lf 109141) (lf 17620543275022) (lf 109141) (lf 109141)) (node (lf 62771921) (lf 8385998030921770) (lf 62771921) (lf 62771921))) (node (node (lf 113301) (lf 51211318) (lf 113301) (lf 113301)) (node (lf 8471211567) (lf 7895888303269912) (lf 8471211567) (lf 8471211567)) (node (lf 6237280849675981850) (lf 15349990849584) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17075645566134) (lf 16244131530812) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 31184734344) (lf 14594747181102) (lf 31184734344) (lf 31184734344)) (node (lf 5840188786643076100) (lf 6556823522405422) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118467) (lf 11425702497288) (lf 118467) (lf 118467)) (lf 17347441249))) (node (node (node (lf 40178309) (lf 198973) (lf 40178309) (lf 40178309)) (node (lf 32128196263) (lf 24472742956) (lf 32128196263) (lf 32128196263)) (node (lf 8318658068976836) (lf 8741144852742220) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62772939) (lf 8315216164049956) (lf 62772939) (lf 62772939))) (node (node (lf 40184453) (lf 207213) (lf 40184453) (lf 40184453)) (node (lf 16929599868054) (lf 54066254) (lf 16929599868054) (lf 16929599868054)) (node (lf 61017) (lf 28362962980) (lf 61017) (lf 61017)) (node (lf 17624191848624) (lf 8317003675764778) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 38679886872) (lf 55617603) (lf 38679886872) (lf 38679886872)) (node (lf 25954184863) (lf 7893277768440862) (lf 25954184863) (lf 25954184863)) (node (lf 8811378329097370) (lf 29980392504) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17625670871272) (lf 17624968783932) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 8245948290520738) (lf 26221280314) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 27041351) (lf 7261747920015406) (lf 27041351) (lf 27041351)) (node (lf 28625445) (lf 14311925774344) (lf 28625445) (lf 28625445)) (lf 67486401)))) (node (node (node (node (lf 75403) (lf 214297) (lf 75403) (lf 75403)) (node (lf 31855040165) (lf 17069861826636) (lf 31855040165) (lf 31855040165)) (node (lf 27030030985) (lf 14592989767734) (lf 27030030985) (lf 27030030985)) (node (lf 29150759) (lf 5992632319232014) (lf 29150759) (lf 29150759))) (node (node (lf 88709) (lf 215373) (lf 88709) (lf 88709)) (node (lf 50684589) (lf 33868544046) (lf 50684589) (lf 50684589)) (node (lf 8389164117101710) (lf 15348101308424) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62245581) (lf 17614231336996) (lf 62245581) (lf 62245581))) (node (node (lf 78361) (lf 201607) (lf 78361) (lf 78361)) (node (lf 25684694683) (lf 6133920906631192) (lf 25684694683) (lf 25684694683)) (node (lf 23374409) (lf 14523476500522) (lf 23374409) (lf 23374409)) (node (lf 13097123769017444) (lf 8316592164207664) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 60119717) (lf 13426107645976) (lf 60119717) (lf 60119717)) (node (lf 17331158577) (lf 8879677144858654) (lf 17331158577) (lf 17331158577)) (node (lf 48719) (lf 16247776925758) (lf 48719) (lf 48719)) (lf 16807942717))) (node (node (node (lf 100997) (lf 207143) (lf 100997) (lf 100997)) (node (lf 8468059687) (lf 21246262296) (lf 8468059687) (lf 8468059687)) (node (lf 28089931) (lf 7895892866672698) (lf 28089931) (lf 28089931)) (node (lf 12674634408839240) (lf 15962004813838) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27829026447) (lf 217431) (lf 27829026447) (lf 27829026447)) (node (lf 47008405) (lf 33334816826) (lf 47008405) (lf 47008405)) (node (lf 59089613) (lf 15348102881294) (lf 59089613) (lf 59089613)) (node (lf 12886153763527726) (lf 13491315439654) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 79387) (lf 30115938339) (lf 79387) (lf 79387)) (node (lf 21732014455354) (lf 8738526533284888) (lf 21732014455354) (lf 21732014455354)) (node (lf 65385161) (lf 16247771682858) (lf 65385161) (lf 65385161)) (node (lf 8883537143515348) (lf 31972685880) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 46485129) (lf 26213940254) (lf 46485129) (lf 46485129)) (node (lf 67207856) (lf 6768204365984812) (lf 67207856) (lf 67207856)) (node (lf 58981) (lf 17624990548084) (lf 58981) (lf 58981)) (lf 17347436095))) (node (node (node (lf 6977933276680327) (lf 202035) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23802498703) (lf 24469072926) (lf 23802498703) (lf 23802498703)) (node (lf 11688645606021700) (lf 14594331945024) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 120427) (lf 16237689075732) (lf 120427) (lf 120427))) (node (node (lf 76309) (lf 207203) (lf 76309) (lf 76309)) (node (lf 8470160935) (lf 33875359816) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 15348104454164) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 62759601) (lf 22832771114) (lf 62759601) (lf 62759601))) (node (node (lf 5155429569463331854) (lf 50364451) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196783) (lf 8881875362824216) (lf 17062196783) (lf 17062196783)) (node (lf 128733) (lf 15972895346736) (lf 128733) (lf 128733)) (node (lf 17345866297) (lf 16245742149692) (lf 17345866297) (lf 17345866297))) (node (node (lf 14376787499) (lf 17343526271022) (lf 14376787499) (lf 14376787499)) (node (lf 30789702341) (lf 6768204634420270) (lf 30789702341) (lf 30789702341)) (node (lf 120483) (lf 7330049980126216) (lf 120483) (lf 120483)) (lf 17346916929))) (node (node (node (lf 13764332424324) (lf 208189) (lf 13764332424324) (lf 13764332424324)) (node (lf 8386960926004390) (lf 27425544236) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14918915599) (lf 8741145121177678) (lf 14918915599) (lf 14918915599)) (node (lf 8812479994762410) (lf 6697147352768548) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 109205) (lf 205711) (lf 109205) (lf 109205)) (node (lf 16255315481) (lf 55639124) (lf 16255315481) (lf 16255315481)) (node (lf 114393) (lf 15352403632164) (lf 114393) (lf 114393)) (node (lf 17623922352304) (lf 8601227433662506) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 22051) (lf 58769475) (lf 22051) (lf 22051)) (node (lf 25684696735) (lf 6767927609027614) (lf 25684696735) (lf 25684696735)) (node (lf 32817757) (lf 29985120316) (lf 32817757) (lf 32817757)) (node (lf 17625670340824) (lf 9023582441102416) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 88621) (lf 15418975371328) (lf 88621) (lf 88621)) (node (lf 52792967) (lf 8881878315614254) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 16785836374024) (lf 62247653) (lf 62247653)) (lf 203659))))) (node (node (node (node (node (lf 9735) (lf 198921) (lf 9735) (lf 9735)) (node (lf 14641550885) (lf 17343530989632) (lf 14641550885) (lf 14641550885)) (node (lf 14112034373) (lf 6768205708162102) (lf 14112034373) (lf 14112034373)) (node (lf 62245573) (lf 8177086256685064) (lf 62245573) (lf 62245573))) (node (node (lf 73355) (lf 222127) (lf 73355) (lf 73355)) (node (lf 8737021485) (lf 33868019756) (lf 8737021485) (lf 8737021485)) (node (lf 6020685853485730830) (lf 17345795389524) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16805841485) (lf 9019315927932964) (lf 16805841485) (lf 16805841485))) (node (node (lf 14433815) (lf 214387) (lf 14433815) (lf 14433815)) (node (lf 95803) (lf 65076344) (lf 95803) (lf 95803)) (node (lf 126675) (lf 16797525927972) (lf 126675) (lf 126675)) (node (lf 64875251) (lf 16241447170096) (lf 64875251) (lf 64875251))) (node (node (lf 91811) (lf 66143868) (lf 91811) (lf 91811)) (node (lf 13219823967390) (lf 6768202486936606) (lf 13219823967390) (lf 13219823967390)) (node (lf 59095757) (lf 31703744060) (lf 59095757) (lf 59095757)) (lf 66451187))) (node (node (node (lf 5509637) (lf 206113) (lf 5509637) (lf 5509637)) (node (lf 16241464267940) (lf 28496952404) (lf 16241464267940) (lf 16241464267940)) (node (lf 31327621769) (lf 7894518477127738) (lf 31327621769) (lf 31327621769)) (node (lf 64872167) (lf 11701385712654) (lf 64872167) (lf 64872167))) (node (node (lf 10615537167) (lf 216399) (lf 10615537167) (lf 10615537167)) (node (lf 10770410849977362) (lf 28501911606) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 13040392777) (lf 15972884860936) (lf 13040392777) (lf 13040392777)) (node (lf 8882779749193900) (lf 8319476771639332) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14955029) (lf 219517) (lf 14955029) (lf 14955029)) (node (lf 17205419664554) (lf 8878301950007320) (lf 17205419664554) (lf 17205419664554)) (node (lf 25473561) (lf 28364535850) (lf 25473561) (lf 25473561)) (node (lf 66448115) (lf 8601228238968880) (lf 66448115) (lf 66448115))) (node (node (lf 10351222038742022) (lf 15419375140888) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 33849917) (lf 8880639217540126) (lf 33849917) (lf 33849917)) (node (lf 114335) (lf 16797534316612) (lf 114335) (lf 114335)) (lf 6849983638762731580))) (node (node (node (lf 3936775) (lf 208171) (lf 3936775) (lf 3936775)) (node (lf 14910510607) (lf 25809682456) (lf 14910510607) (lf 14910510607)) (node (lf 54367883) (lf 17067427819578) (lf 54367883) (lf 54367883)) (node (lf 65393383) (lf 5992633124538388) (lf 65393383) (lf 65393383))) (node (node (lf 14179607584390) (lf 218459) (lf 14179607584390) (lf 14179607584390)) (node (lf 64054436) (lf 27699223616) (lf 64054436) (lf 64054436)) (node (lf 42563) (lf 15352397864974) (lf 42563) (lf 42563)) (node (lf 62758575) (lf 17614499772454) (lf 62758575) (lf 62758575))) (node (node (lf 95899) (lf 41453086) (lf 95899) (lf 95899)) (node (lf 8740697631) (lf 7472851201331224) (lf 8740697631) (lf 8740697631)) (node (lf 47691) (lf 17620550615082) (lf 47691) (lf 47691)) (node (lf 33353319) (lf 15968447265852) (lf 33353319) (lf 33353319))) (node (node (lf 61164169) (lf 15416291016748) (lf 61164169) (lf 61164169)) (node (lf 101059) (lf 14041891772460) (lf 101059) (lf 101059)) (node (lf 118501) (lf 7328538151626760) (lf 118501) (lf 118501)) (lf 6886012574026480702))) (node (node (node (lf 18151607897092) (lf 213303) (lf 18151607897092) (lf 18151607897092)) (node (lf 25681548967) (lf 27690310686) (lf 25681548967) (lf 25681548967)) (node (lf 29717011141) (lf 17068233125952) (lf 29717011141) (lf 29717011141)) (node (lf 29152811) (lf 6204153822991396) (lf 29152811) (lf 29152811))) (node (node (lf 40184467) (lf 204137) (lf 40184467) (lf 40184467)) (node (lf 5588619561984085014) (lf 33339535436) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600134121530564) (lf 15346766466084) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 67492529) (lf 14316489177130) (lf 67492529) (lf 67492529))) (node (node (lf 15281266963598) (lf 53560908) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062190623) (lf 6556134180149278) (lf 17062190623) (lf 17062190623)) (node (lf 114331) (lf 16797529073712) (lf 114331) (lf 114331)) (node (lf 6777925770117427256) (lf 16386402865212) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 5372024290913567754) (lf 15419383005238) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8036082504795268) (lf 7190829419495470) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117349) (lf 8315624722817032) (lf 117349) (lf 117349)) (lf 34560406209)))) (node (node (node (node (lf 75397) (lf 208137) (lf 75397) (lf 75397)) (node (lf 14645748269) (lf 14183106911304) (lf 14645748269) (lf 14645748269)) (node (lf 14114132549) (lf 12806283359286) (lf 14114132549) (lf 14114132549)) (node (lf 60132005) (lf 9021511193108488) (lf 60132005) (lf 60132005))) (node (node (lf 40705675) (lf 206149) (lf 40705675) (lf 40705675)) (node (lf 40818991662) (lf 25815449646) (lf 40818991662) (lf 40818991662)) (node (lf 27836386959) (lf 17350627227768) (lf 27836386959) (lf 27836386959)) (node (lf 12814616116631596) (lf 13078728570916) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 40185479) (lf 211321) (lf 40185479) (lf 40185479)) (node (lf 16525326907) (lf 6555171302161432) (lf 16525326907) (lf 16525326907)) (node (lf 114327) (lf 15347303863334) (lf 114327) (lf 114327)) (node (lf 65922739) (lf 14317294483504) (lf 65922739) (lf 65922739))) (node (node (lf 10280714512909316) (lf 64579) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740698681) (lf 8738527338591262) (lf 8740698681) (lf 8740698681)) (node (lf 66435797) (lf 32804497468) (lf 66435797) (lf 66435797)) (lf 65918651))) (node (node (node (lf 18106885) (lf 204069) (lf 18106885) (lf 18106885)) (node (lf 6589011471) (lf 17347405463619) (lf 6589011471) (lf 6589011471)) (node (lf 8177644761352328) (lf 7895068232945722) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8671741968485542) (lf 12113702576142) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9505146765057542) (lf 214357) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 49114803) (lf 47774774) (lf 49114803) (lf 49114803)) (node (lf 30253883085) (lf 14519711049742) (lf 30253883085) (lf 30253883085)) (node (lf 14926257711) (lf 6204154091426854) (lf 14926257711) (lf 14926257711))) (node (node (lf 5047131659050690568) (lf 213375) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8809174868251802) (lf 7893276963134488) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 59093717) (lf 14526160865322) (lf 59093717) (lf 59093717)) (node (lf 66450165) (lf 16241715607602) (lf 66450165) (lf 66450165))) (node (node (lf 48057991) (lf 13423424854046) (lf 48057991) (lf 48057991)) (node (lf 33849905) (lf 15414402269214) (lf 33849905) (lf 33849905)) (node (lf 9022690991124688) (lf 16798749354088) (lf 9022690991124688) (lf 9022690991124688)) (lf 9024618900871388))) (node (node (node (lf 37556871) (lf 201009) (lf 37556871) (lf 37556871)) (node (lf 14914706959) (lf 28494047256) (lf 14914706959) (lf 14914706959)) (node (lf 14651005515) (lf 7895343916161088) (lf 14651005515) (lf 14651005515)) (node (lf 33481411273) (lf 11702191019028) (lf 33481411273) (lf 33481411273))) (node (node (lf 7088659) (lf 215393) (lf 7088659) (lf 7088659)) (node (lf 93751) (lf 33873262656) (lf 93751) (lf 93751)) (node (lf 108227) (lf 16383592684558) (lf 108227) (lf 108227)) (node (lf 62773969) (lf 7330466860392490) (lf 62773969) (lf 62773969))) (node (node (lf 49100435) (lf 45647406) (lf 49100435) (lf 49100435)) (node (lf 8740691487) (lf 8739763483875352) (lf 8740691487) (lf 8740691487)) (node (lf 42523) (lf 29976719408) (lf 42523) (lf 42523)) (node (lf 65400503) (lf 17617720998972) (lf 65400503) (lf 65400503))) (node (node (lf 15966584522888) (lf 13217536180270) (lf 15966584522888) (lf 15966584522888)) (node (lf 11428729413) (lf 15416281317420) (lf 11428729413) (lf 11428729413)) (node (lf 117411) (lf 11288263542792) (lf 117411) (lf 117411)) (lf 17347443321))) (node (node (node (lf 40178311) (lf 212283) (lf 40178311) (lf 40178311)) (node (lf 32128196267) (lf 33864349726) (lf 32128196267) (lf 32128196267)) (node (lf 58038981) (lf 8881881805275208) (lf 58038981) (lf 58038981)) (node (lf 62248651) (lf 6907841270010916) (lf 62248651) (lf 62248651))) (node (node (lf 40184453) (lf 199021) (lf 40184453) (lf 40184453)) (node (lf 13081309170838) (lf 30118821966) (lf 13081309170838) (lf 13081309170838)) (node (lf 8600133718083732) (lf 15348108648484) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 61186737) (lf 16790399776810) (lf 61186737) (lf 61186737))) (node (node (lf 25443865) (lf 54101582) (lf 25443865) (lf 25443865)) (node (lf 25954186927) (lf 6556271619103774) (lf 25954186927) (lf 25954186927)) (node (lf 128715) (lf 55343160) (lf 128715) (lf 128715)) (node (lf 34559355625) (lf 16799258171452) (lf 34559355625) (lf 34559355625))) (node (node (lf 25144678027) (lf 13770116599866) (lf 25144678027) (lf 25144678027)) (node (lf 20746823) (lf 8738941802938414) (lf 20746823) (lf 20746823)) (node (lf 27576869) (lf 16236078460936) (lf 27576869) (lf 27576869)) (lf 67498721)))) (node (node (node (node (lf 75399) (lf 205077) (lf 75399) (lf 75399)) (node (lf 46488235) (lf 14183643782220) (lf 46488235) (lf 46488235)) (node (lf 14114132489) (lf 7895342573983798) (lf 14114132489) (lf 14114132489)) (node (lf 27577927) (lf 5991532807596046) (lf 27577927) (lf 27577927))) (node (node (lf 53302923) (lf 213321) (lf 53302923) (lf 53302923)) (node (lf 46489261) (lf 28499814446) (lf 46489261) (lf 46489261)) (node (lf 7825252091006094) (lf 15346759126024) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62248653) (lf 16239836559396) (lf 62248653) (lf 62248653))) (node (node (lf 41758343) (lf 219513) (lf 41758343) (lf 41758343)) (node (lf 5660817894048289818) (lf 7892177451498520) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8670640303869078) (lf 15972892725286) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16808995413) (lf 16791205083184) (lf 16808995413) (lf 16808995413))) (node (node (lf 60119717) (lf 13423691717656) (lf 60119717) (lf 60119717)) (node (lf 17071673) (lf 7190827272011806) (lf 17071673) (lf 17071673)) (node (lf 129757) (lf 34393341500) (lf 129757) (lf 129757)) (lf 17346914925))) (node (node (node (lf 51712645) (lf 200999) (lf 51712645) (lf 51712645)) (node (lf 14911036967) (lf 33328790648) (lf 14911036967) (lf 14911036967)) (node (lf 20748875) (lf 7895343110854714) (lf 20748875) (lf 20748875)) (node (lf 12674634408839240) (lf 19074674702) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 23529856647) (lf 210263) (lf 23529856647) (lf 23529856647)) (node (lf 63796915) (lf 27697650746) (lf 63796915) (lf 63796915)) (node (lf 59089615) (lf 14522663851022) (lf 59089615) (lf 59089615)) (node (lf 12886153764588590) (lf 8315628749348902) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 14863981684872) (lf 221567) (lf 14863981684872) (lf 14863981684872)) (node (lf 16794286637) (lf 12527378918424) (lf 16794286637) (lf 16794286637)) (node (lf 59093705) (lf 15971283161130) (lf 59093705) (lf 59093705)) (node (lf 66448101) (lf 26324531256) (lf 66448101) (lf 66448101))) (node (node (lf 46485157) (lf 14594742986782) (lf 46485157) (lf 46485157)) (node (lf 34410429616) (lf 8737704583912492) (lf 34410429616) (lf 34410429616)) (node (lf 17622443339984) (lf 17623916806252) (lf 17622443339984) (lf 17622443339984)) (lf 17419646130396))) (node (node (node (lf 39657095) (lf 208177) (lf 39657095) (lf 39657095)) (node (lf 23802500751) (lf 39910424) (lf 23802500751) (lf 23802500751)) (node (lf 5984586550283113540) (lf 8880643780942912) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 127721) (lf 19879981076) (lf 127721) (lf 127721))) (node (node (lf 47000211) (lf 197987) (lf 47000211) (lf 47000211)) (node (lf 8470687255) (lf 28506630216) (lf 8470687255) (lf 8470687255)) (node (lf 11967695381) (lf 17622153887758) (lf 11967695381) (lf 11967695381)) (node (lf 62771889) (lf 8597104265027626) (lf 62771889) (lf 62771889))) (node (node (lf 57750676) (lf 48842298) (lf 57750676) (lf 57750676)) (node (lf 8471211551) (lf 8740313239693336) (lf 8471211551) (lf 8471211551)) (node (lf 114397) (lf 14526162438192) (lf 114397) (lf 114397)) (node (lf 127609) (lf 16381571008572) (lf 127609) (lf 127609))) (node (node (lf 87595) (lf 15416559452206) (lf 87595) (lf 87595)) (node (lf 5840189336398889988) (lf 6767929756511278) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118435) (lf 7329775102217224) (lf 118435) (lf 118435)) (lf 17347441217))) (node (node (node (lf 27017941637) (lf 199997) (lf 27017941637) (lf 27017941637)) (node (lf 32123997839) (lf 25009615916) (lf 32123997839) (lf 32123997839)) (node (lf 106063) (lf 8881882342146124) (lf 106063) (lf 106063)) (node (lf 62772907) (lf 8385584908751908) (lf 62772907) (lf 62772907))) (node (node (lf 55915157) (lf 209261) (lf 55915157) (lf 55915157)) (node (lf 16930540702870) (lf 30120394836) (lf 16930540702870) (lf 16930540702870)) (node (lf 60999) (lf 29973575716) (lf 60999) (lf 60999)) (node (lf 16386971771056) (lf 8317828309491754) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 38679904286) (lf 55674452) (lf 38679904286) (lf 38679904286)) (node (lf 25954180767) (lf 8878440194268190) (lf 25954180767) (lf 25954180767)) (node (lf 113245) (lf 34418262072) (lf 113245) (lf 113245)) (node (lf 17625670871256) (lf 9020693807138878) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 8245123388097674) (lf 13770118172736) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5876288089845695494) (lf 8739903875619886) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30722629) (lf 15961199507464) (lf 30722629) (lf 30722629)) (lf 17694793515200)))) (node (node (node (node (lf 83595) (lf 220441) (lf 83595) (lf 83595)) (node (lf 62216875) (lf 17344739735628) (lf 62216875) (lf 62216875)) (node (lf 31327621829) (lf 8741141899952182) (lf 31327621829) (lf 31327621829)) (node (lf 31247911) (lf 11289068849166) (lf 31247911) (lf 31247911))) (node (node (lf 105093) (lf 216397) (lf 105093) (lf 105093)) (node (lf 90797) (lf 45677614) (lf 90797) (lf 90797)) (node (lf 107089) (lf 28355622920) (lf 107089) (lf 107089)) (node (lf 62245549) (lf 8316590553594916) (lf 62245549) (lf 62245549))) (node (node (lf 3361483273) (lf 211325) (lf 3361483273) (lf 3361483273)) (node (lf 33738815147) (lf 6556133374842904) (lf 33738815147) (lf 33738815147)) (node (lf 31765077) (lf 15348110221354) (lf 31765077) (lf 31765077)) (node (lf 13097123769010260) (lf 8598067143015472) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 85543) (lf 13770107686936) (lf 85543) (lf 85543)) (node (lf 8740172337) (lf 13215378997278) (lf 8740172337) (lf 8740172337)) (node (lf 65119) (lf 16385215880254) (lf 65119) (lf 65119)) (lf 6849983639570143324))) (node (node (node (lf 43330181) (lf 208167) (lf 43330181) (lf 43330181)) (node (lf 6319525391) (lf 23125317656) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 8741142436823098) (lf 54368971) (lf 54368971)) (node (lf 24755145329736) (lf 16236883769358) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 11978432910470) (lf 218455) (lf 11978432910470) (lf 11978432910470)) (node (lf 64317093) (lf 33871689786) (lf 64317093) (lf 64317093)) (node (lf 59089609) (lf 29967806478) (lf 59089609) (lf 59089609)) (node (lf 62772943) (lf 14315952306214) (lf 62772943) (lf 62772943))) (node (node (lf 15482395) (lf 42807320) (lf 15482395) (lf 15482395)) (node (lf 21732014455340) (lf 8879264022688792) (lf 21732014455340) (lf 21732014455340)) (node (lf 56988313) (lf 16383600024618) (lf 56988313) (lf 56988313)) (node (lf 126583) (lf 34393323576) (lf 126583) (lf 126583))) (node (node (lf 61170343) (lf 13424770706476) (lf 61170343) (lf 61170343)) (node (lf 99907) (lf 7894104281216044) (lf 99907) (lf 99907)) (node (lf 54887) (lf 17624993693812) (lf 54887) (lf 54887)) (lf 17077952063))) (node (node (node (lf 70153) (lf 205107) (lf 70153) (lf 70153)) (node (lf 32124526247) (lf 25005945886) (lf 32124526247) (lf 32124526247)) (node (lf 28105348805) (lf 8741143242129472) (lf 28105348805) (lf 28105348805)) (node (lf 29153899) (lf 16375128553492) (lf 29153899) (lf 29153899))) (node (node (lf 11415071251) (lf 209251) (lf 11415071251) (lf 11415071251)) (node (lf 7395364375) (lf 52493384) (lf 7395364375) (lf 7395364375)) (node (lf 6128983214411523092) (lf 28358768660) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 67492585) (lf 16240641863722) (lf 67492585) (lf 67492585))) (node (node (lf 25677346447) (lf 50415168) (lf 25677346447) (lf 25677346447)) (node (lf 17062196767) (lf 15413596962840) (lf 17062196767) (lf 17062196767)) (node (lf 113307) (lf 16246162642992) (lf 113307) (lf 113307)) (node (lf 16271069753) (lf 16383181627452) (lf 16271069753) (lf 16271069753))) (node (node (lf 14373639691) (lf 23396678702) (lf 14373639691) (lf 14373639691)) (node (lf 28641168005) (lf 7894104549651502) (lf 28641168005) (lf 28641168005)) (node (lf 124611) (lf 8315212405953544) (lf 124611) (lf 124611)) (lf 17346904641))) (node (node (node (lf 71179) (lf 205119) (lf 71179) (lf 71179)) (node (lf 8385998717799566) (lf 27693980716) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14918913551) (lf 15420844720206) (lf 14918913551) (lf 14918913551)) (node (lf 121453) (lf 7330466055086116) (lf 121453) (lf 121453))) (node (node (lf 55913093) (lf 209263) (lf 55913093) (lf 55913093)) (node (lf 16257413657) (lf 33344778336) (lf 16257413657) (lf 16257413657)) (node (lf 111303) (lf 15972892200996) (lf 111303) (lf 111303)) (node (lf 124531) (lf 9023439901874218) (lf 124531) (lf 124531))) (node (node (lf 26147) (lf 58820192) (lf 26147) (lf 26147)) (node (lf 25683648159) (lf 7190140077239326) (lf 25683648159) (lf 25683648159)) (node (lf 24422989) (lf 31193878588) (lf 24422989) (lf 24422989)) (node (lf 128635) (lf 9023994757965904) (lf 128635) (lf 128635))) (node (node (lf 6588487205) (lf 15419385626688) (lf 6588487205) (lf 6588487205)) (node (lf 60661447) (lf 15416549752878) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 17610473240584) (lf 64344805) (lf 64344805)) (lf 205711))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef9bca43b84521369b8665187d543bc472700832a19e83be6f283020f983ee33b9c1611b976a1b69765219c4d202c83ee2e8836911cc1162198ff241a84721a083360cc832a6f6867a0ef9bca0c083f20fb860e114a04e1459bae42790a20dd83560d484d60d68ff63fe9c0e37b90ee472937e1689bd215f9bea70686762f5a0314dfd37e0128bca15a9b8d11cdbda0ef9bca3388cee7058dee11c83766eb82f616a8c3a0d148670ca867a0ef9bca0c0909a045851611484722195fc711c8515701c60e19c5b8f2ef8f1a012829e194594b0bd85a615447d7114a04e0259c021f58349651d06a42cd236426851138fd21a43c467b0ef9bca80b83fa0ef9bca0c09bea100841e6ee9c120458ce20fc83ee183845219e9c1a161857e6e39bda6f4873e0bf81a238f9bae1339c02168854e42c8ff2426851d38fc2fe11485a615390b63fd906e813834670087d730e84de705467b0fe9bea0ef9bca1079c121009bba6f699460458ce21f59c062fb83020fc860e0fb8076652867a3fc906a42ca04a6f4857a191864215a86326e39c0280ea04e6eb83760d59fc6703804a4718ebe1e58ff62ba92162398e3e3c98d4d813c4520bd85aa0d1834230e809670584e26e15fc70dd84d67f1604b0bf8e02812855119ec3be6f2873e651811633887d67018bee0c083f218390ea470867a80ccf327078d9a36f9fc77059c0e3af9fc51f5c0761e388e21f58d4e07e8e7280c604b16885a670084ce6eb604733c8ae9810dffe147603f8018d4d80ec9aa26c9c0680dc78e23887d580cc78e1f58d4e8038b1e29889d580bcc12704841e6fa503f48d90b1402d00a40f4f633d88aba3dc602b1e387d5809cd1a145a023478a01f48e909d806c4520ef9bca0c0846e11a9c166e181227cf51ef2e2906e48e91b1401d00647b601748d906946fcffa41c50a72e2900646f504b42991fa412601333283c5801ccda3378ae9800dbba6f29f9e11685d27005fff41a92364265ff342685197efd06e42fd23a42143bf0db83bd3d6c6166fa43bf0ef9be90f3c1a215343bf0ef9c028009c1a0f3861280143cf0f38f5a6ee4fff3ff90bd3d6dbae1109bda0ef9c0216aa00270682f67fc9b8e0c081160e2857e7039bd230c81a215390b63fd906e0d1845212588670fb8cee70543cf6f683be7009bae16aa00270682f67fc9b8e11e86160e2857e7039bd230c81a20d19ffe15343bf8009c1a3d69bea70488666ee84123329bae0bd9ff26e39bda0e2857e7039bd230c8bd206885a6188854e42d90ba3fd8ffa41b908a0d183be0f348678009c1a6eb9ff21109bda0c084aa01d838a15f9c0e6f485a60459b8e6f481a230c82f6651994a0fb83e62ed8cf633b860e18e9c1615390b63fd906e0d18866126808a6e1804a06d8a260b0892a0644f5b6faa0027068c1a1109bda0c099466528dc63739c0e7079fbe3b0a0126ee8ce212a83ea0fb863a18f812e2ba8f5a2ca8d4d804e0027069bae0bd9ff26e39bda15f9bd206885a6188854e18190b248d90d5801c57e6f460036eba0020e29c0d800dbea8018f3a3cca00270460076f68ebe2f58c328018c71803c78e0218c1e1f3600b1e3808630787d1801dbda3af8bd67fc9b8e4718ff6478921638f8e3a26a89b22e19c061e3808630787d622588e23459c117fdd2364205ff37fd9c120e2857a1619c0e6fa9bd27068bd67fc8f32800cdce7075fff41b9ffb48e90b57fdc57a1619bea6f49c1a3ce8be27fcce020bf9bda0db838a6eb9c0e1698ebe38e92123fc906a42c88667fbc00e1555feb00a83ed7f9ca7e2185fe32989fdf2c889d5446d21a4465fdb12a83e50efc44203f8076051889630c84820ef9c1636d8da27079c1234791e23fd91c631c8ec26f65fd74799fd348690597f3ccf604b83f146dcffa46d8b897f2ccee0fb5fc73098c717f0cb0a2978b61410c2fa025847e0d2418f27c904248a9175062c18a00a818d7efdbea70787466f65fbb0248c320d25fb70b694c57ecc12e2ba5faf3858bfe39e5fab3618bc97e9c12233883f57e8cc563358d917e7dbae6f284566ee5f9b2d18a723f78b657e5cb46257887e24b5f930a082c5731cb4a7d25ab30bd82f20be9cc56abdab26ab8a2d7e3ccf20fb5f8b1c499f17e1c65a7e0cf1e3c68bc97dfc2960125f7b1fd87fa0da486730c834d216c86627f88597ddc78e2728c161f55f7333a8ce62ba426f29f826d7dbc2860a280497daca7e09c5f674668c83491915931fcc822dc8c7d7d8d2464665f5f21b88b17d6c88e24e5f570c083060e85f533c59f4f0f586557d2c7f224d5f473c58f6d7d0c87e23a5f3f33b83f57ceca8209c464f41191aa49a42770f983ee0a38cf233d8ae9098c2762818261192c64e2b986497cdccca3465f333098cce35c5f2f13b83697cac29a0b25f272888a0203d885d7c8ca5a17e8ecd7c7d59a57f8a870b894d9278c98a2788a8626f5f1b0a082c97c5db8e0939bd97c4c1120468ae97c3c2fa12286160f15f0b0bc831d) (ReplayFast.packedGroup 6 0x84fcf02812613b0188145432d25a43261372298f3d823cb160a08b4e0868a767e4a08e0ab604f2c8a04d84cc1e284bc28e3fc612b0758049849c282814612381a921d847c7de45bd25a45b89f17f7c99a7f7611b29a89d5845cb4625f8a6e2d7510b4439109844c1ba0ab610f0788ff1842d266453d20245361073f6a1032c48b6583fc6da1da60fb0a0a08983dc1e209860f32688ae983bdf1201260eb0588049839c1e209a60e3321a0da3c38f6580bcb4629ca02d837cb0e25e8b5d836cc962f28f5f34a8f123d760d32d3a0d1835ca1a28aa0d31b89f29833cb1e27557672669765832cae63d950d348a90d140ed22a40e60c73a68e962f241db0768049830cb2e3c58f6582fc48e78a60bb2668b1a27549cf26689d51edc7b627360b726689cd469d1aa46960b307989d582bc7fa28b60ab2c48f65829ce4a3998bc9828c55e192609f3c186663d1609b2cb8f69825c55e19460932a08269823c272043809e80c608b2d386ea08c82c9821ca827dd60832c582ad81fca7a81eccaa3bd515b7f0915981dc2160878049800cb4629ca00181ccce20fb606f465a06b4969255819cf16818cb263508f69817ce9e08ca05b15785e5815cb3e3a4869a3e2605307882ad813c1e60ab604b2cf8e921b28f8980ece921a69c1d80cc1de07380497c5cb467c5602f2c58b65807c7f2218601b4919241457d15e3d1922a49260032c58fe62d9512f491912d7fbca827e75feb48a915d7f6c6f608c9f29707cb3e3c08fa67078f8a7f2d2427f0d2464975f1729c9f157e7c21a09a5f637d892417ddc22209a4e433908e562f2504746a90457c5cb123f28b657c3d1a646a922d707cfa6706cf023d15c170869f29704cb467f0431f017831d703ca622c889d1700c1161359fc96f6c0ce41ad06a48d900d0c8c2f20c8507341c8f7a48691f635b5bd301c80496f2cce2045843e0fc5bbb42785116ebe01e415577b31297796e3c12a2ba5b870459fd91f5c30e1f5505b005814538fce3e41657833158cee7fa83695dec0b20da537f333848e04083c9421c09611f82f2421834a2dc8b7e0c6937e5db50870bc906a41b923648e9052421831a2dd976d43dd1fa43d576f040847e0f243170bc83155dad02e47e905d5d9cb0a275538729e8cb63bc51cb04891c94e0cb2e3d9537f7fd9051447d19244751cb12b83ed435e01641450b32cb8ae9420c8ca2398ae93fec7f62184ff32cb82ad3d6c42e0fc45db11781021764efb0c38ba22ec836a00b8575386ccce7c347d700a803a0da8ba615d467b0bc8bf20c645db0bc83fe0f044732988a2d0c9c2f22f783250efc0827dd43bb0ca8e1a6f684726ee83be6f2867a0ee845a3fc9c028009bea1cf85d919edbea0ef9bca6f6873e1f584726ee8e1a3339c163329c122df8b760dd9c0e6f6867a0ef9bca1458d9a4289c1e3fe8ec24728c71386c7d60dd9c0e6f683be6f290d63099c166fa873e42c8f5a15f9c0238685d21838ff24204eeb3ba8a023be50d76fa87d60dd9c0e6f6867a0ef9bca1cf90b215f9c1a2f58ebe3d69c021748ff242ec51631c90a242dd21a4724e1b1f585d23fc9bda0dd9c0e7068ebe19e830213a8c565da976e0da802e15d8e1a3f88ee93fcc7d611c9bba0ef9bca0c08ff13d6c4726ee83be6f2845a3d6908142cc3be6f29bda1cf84726ee9bd2188908211685da70050830ef9bca6f6873e11c9bba0be867a0f18ff742c9081176c3360cc87d60dd9c0e6f684726ee867a0ef9bca0c08452118845e7059b8631580b20da85da3fd977a1ba96ce42d8dfa3f88fea5e0977e3af82de706963e161826142dc67a4e087d631583360dd9c0e6f683023358d9a2f29c1e3b097823928ee93fdc6da4e19f860a8c2a20a780493fcc4621179c166e18c5602c9f2d1f5c4720ef9f9e6eb9bba0be867a6f68ff21f59bd2169834641b8ff642190b66fa86226528b860f147d70ef9bda6f287d63fc84720ef9f9e6eb9bba19e9bea15f9c1a42e9c123328f3a4df90d542ec3be0e98d9670583be6f284727e79bda42e867a6ee9bae3fc8cce43bd0b2435c2fa41a90820d2800a0f250bb0ef87d66f24ff30ca9bea43b83be6eb8b7e6f684727e79bba0be867a6f2873e3fc83ca00299460d04ff30ef9bca6f6873e43b9bae11c9f9e6ee82fa42090863fc8ff6435906e180834200290ba6f4857a7c5537f3fc90ea19f50ef11c83be7e79bda0e98b722df9bae30e9c166fa9bca1cf85aa7009bba0be867a43b8ff242083ca0409b8613c8da61de976943bdbda6eb85a66f49bea15f9c1a43a91c20ef9bca1cf867a19f8f3a80c9c1142ec4720ef9f9e6eb9bba0be867a2df8b820f290864228ff63fe9bda41b90ba1699fee0d04be342291be41044730ef9bca6f684721f5c73e6fa4473045847270087d66eb84ce0dd832a0ef83020fb8ce233b8ded1f5c472700832a6f6867a0ef9bca0c087d61699bd218c857e6faa01a70681160fc8cba3389c122f88f3a80947d704582f611c9c026f6867a)) (q (ReplayFast.packedGroup 6 0x8aa2418a6c062051802a03e62973c28e823ea8f89248df72248889186ac5fa86a62931fc892d8a3e1868728f658a2c13601262871f789058a0cc7289fd182471627b01b87c989dc8822ba627329c8fde2db520f08d920d89bca723f78b5d3f2ca723f28b5d89acf023cf5f677d989b5899d13622d62638428901897d13e458517f45f9269896c1fa39e62570898049894ce82893cf023e2624b0b1829a1c162472819f9148dca7a32d9236217624315881b588fcc161f3623b21f892988dcb162d862333a18a422628e2e2c09f22487922245b8c8220489b588bdf0a6eb852188ac7de21b8905889caf23ed8e2e2d69f6626f622308981b5838c9de836e00e166601300491857eacf0a3e247ef1fb91857e2cc021f35f2f32c88596e1c35217b57833ed976f38b9f21496c86e240524715e837617a523b15785dd48dca223bc522b0d485dd489c7f2214521b019806e274521733f8f3d483c22a012520b22b89024509131481cc8683652033359fa947fcfc683842770c2827547ecb4e7e2431f2fd831d219c30a21951f310b9b853d6c30a3d651e30bd976d476c30a5e043cf0bf83cd46ac2fa80443430bd8341443c3067cb45570bf8555154c2fe154455b0bf8559153c2fe153434b0bd83490d1c2f60d143cb0be83c90f0c2fa0f043c70be83c50f4c2fa0f447ab1e087a91ebc7821eb47b31e087b1270c98a270431b0bc8319241cb3a24149bf26289bd26dc98a26d4b5b2cd8b593e2cb3e3e242bb2d082b93e3cb3e3e34f872cf8f853e5cb3e3e549132ce8911243cb3a24349032ce8901242cb3a24250e744390e545fd1aa45f512746a9125405d21a405518348e9181475d23a485511748e911540ad23a40a505748e905546ed23a478513f480913d382d22a382517348a917146cd22a489518b4919189334d2463345177491917544dd24644d518f496918d45ed25a45e510344091fd464d102475512344091211fbd1921fb51534649151413d19241350274649025406d192406421347e821143fd1fa43f50db47e90d940bd1fa40b4b8b48d8b8946bd23647c502348d9021382d20e382518f4818e09462d20a3824cd34768cd12e2d1ae2e2518746e8b89460d1b22e24aab4628aa945fd18e2aa517b4608aa945dd1862aa49f345e89f145cd17627c512745f89f140cd17227c47ef44987ed084d032084621f30c834f0bd834d1edca622c687b5886c28286cc21a0b24f932cf8f917c8ce867c861072a0a1b17d2c96a7d25c0f2669c0d7e9cb46841577b0c197794dfc2fa4df51cb0c291c9700c30a7005f932d39f917e3c30a7e95f7b0c19f797d6c30a7e35f3f2d29f596e8c30a7cf47c71e387c51f4c78e1f441b726981b50dac3060da43e70c283e52dacb462da4b632d18b612d7cb462d749df26689dd274c99a27449db26689d9224c79622447cb1e387c91f3c78e1f3492f2d2892d2dbcb462db43f70c283f50fac30a0fa43f30c283f10fbc30a0fb49332d2893124acb4a24a49372d2893524ecb4a24e43bb0ee9ba115dc30e15d62170889f390b4cb4e0b442c72d382c50b2cb4e0b2497329b89716f2c30a6f25fcf0c29fcd884cb16845602f3e6a02d883cb162d18a6e25f8b61882c2321bf82d72d382d5838cb2e397a0e23ba62071a09f1b2d39f19275ca662754c9f2cb8a7a3978eee3ba8f663a68c9e87249d72c8899a07e8e6a275620329e8fc632a8ee587fc29a1be82cf2d382cd87ee1223b361f702f825d874cafa3c08e8287461f308285cd859cb2226681fa8594f7334d8e6e3dc61ef28a826987acb4a1fc8a2d879cf9a3c08f4632a8e223bc61e31bd823217949732d18971877d16649360df2d1a0dd44bc7de7d7883244b913525ccb0e25c8b61874ca4a3eda1d1876c5e23d161d72c3895e23a61d34908f45873d2223b261cb3c48f0e2f261c72afa1c32b98f6d86fcbca3908e963b961bb34da1b9862cb1286261bb34a8bc97d2cd8e7d24b672d18b123f48b6586dced648792574968b3e4958f89840cb468405fc33c28b3e1ac8e923e250df7f090dd86cce9e3bd61af3978ee986ace863b560b329aa0b1869d14244a5f4b2d3817a7d249bb26289b9864cb4e2c4a191868cb462d960cf299a0cd400c3021634013004919240060b339ca0b1867c98a06e89bd866ca26099516746a9165865cb46864ca762d951434969141863cf1682560730c2a071862cfd284560cf266a0cd1edc99a1ed61873a68c863b960cf396a0cd705cb4e7055f2b2d39f2982cc99a2c7a0b1731c96a731618349990974809095854ce522f252433b385e317892416f4e1523b341ff0759bd1076c1fe076617f3f5a17b14d876d846c99a2c881fa84645e34919221177c5de28a85e185dc1e6088a17329a826985bcaba2af865185ac98a38b89bd859ce722755fdb2d39fd9858ca76857c222839615b2468189855c55e16461533209221853ce827075fe32669fe1852ca7e09a50cf172862a433a14749190dd850c98a1e789b5) (ReplayFast.packedGroup 6 0x4884d20fb659b0149f0910ccce210c91c9965dfd63476593210a00d963e4120f26587025a585962c4e20fb658730ca58311aa57f1469ffe0d2657b2dc8b7e3476577033a573448901d95bcd663e3656b1f7894a24165672998b1e396a0b5958cd861ff8929894cf9e89462d72c9a2d5957c84a300806e1f4655b291894a2d641ab06a811e01265572be8b59279d26649a914e46989022798b59954c1160fd654f01b8c0221287cd952c4b20fb654707989d1950cc0e3058f61740dd027749d2a0ff9e21740dd0210084167395d03740840a768653f33ba3c994ec59a06b857573edcfa94e9d3e1079d1d94ec4161069e9173edcfa78e8422785653755da53352282de52f652f1358cee0fa652b03a80de012510f315910d949cb0a297a1a1903ccb29035fab3a09fa9948caf62d6651f2bd894e2d6651b05ca5170598049944c982943cdfa2468de989fe27e31d650b25d8d4237e62678999199941cb225ea64df3228d8a37d60eb0b48ae2289893907de4b29379f1a0a082ce07d822e83a65032ae8abe19564ff32c886193ec35a31764f73e78f023b3a1223e164f3289822e24ba4ef223804993aca6221864e71b1a2618dbc0728db626335987de21ba2623e55c9b6ec824a72649f3241914e27c64e32fe839d7dfe4b20b482ce08b9f7d937cb227c6a4b20a08a0608b82ce274810e01e8049936cf063d164d70438185934cc76933d19241964cb0a08b2a0ab64c71b88775930cf0a495641f2cba41e3d964bf0a682cd92eca06289885d412ce8241264b73f5a06192cc29208982c992bce9217264ab8e387a9888c29288864a7089a0d1928cb2e927c2820ab649b31d80ce925d01a47464931518775923cd463da648b0f58649921cf161946483834a25708ba25591fc53a1dd568f28f8a525a3647b018a2d9847cb3a84764232c3a42191cc17a0b357ab0a382ad5c7ce8690952333448f4945ac6b21b2971d40dd7be3ea97c5402c3fe10684167754ed3102840e78946c31b08ed21b386ba5bd4ed35b686be5ea46c31b086b21b296dd1b0c6c21aa86c65c949e3292a471203c98a203915645a8c8245b900a488825e2068ed1270c08280a480f26289e2270a47a0979036402916e48c880d91ec81220a916e4878ed191dcf9281be06e2d6647328f8a5a5aa646f2bf89bd917e45e24b646b2bc89bd5abd6ae2939901917c4f224a63e32ffa3e1412cfaa91742fb0be83fe0c74e3f102841676c467f0c68e3e19f42ef0bb904a14863b78ed825d919cd423518145495d2562d664632d38715914ce82914645f2bca3056dfdb723ce9b7d916c79e26e64578779c19914ce86557644f3c0a1fa3e2583b3a08e8660e5f0f3b39f0e2d6566f3a08e8659b644b3a08e866116447529a44353682de57f643f5848faa580643b1949f5a19264371e7a25d90cc10211783c190bc96e2da607310fa07190ac6de7d3642728f8e2e2c0a305908c97a2da641f2b982ad906df22905e1227f0641342f909d903c7f225a8861902c0f60889f69703c7be07d9c0d901c93627f8b5d8efe3be21464034018d1d8afe18a2c4897a350a2be81863ff3509f41480cf663d88ade3c39201495d25646563fb2c98d4223a520348089298fdce2e3b363f329e8caa21463ef31283698fac01a03e63e70488049219c12221963e32fe8f618f7c17a24e63db25b8d8e37d63d72ad8b5d8f4cf0a1ae8f898f0e3c23d863cf02f833e0e963cb04583ed8f1c96224c63c33718ee98efc06e80a63bb1e58ae98edc0be21663b33068e79203c80e3b463af14d86de1db63ab27f892946dd1b619c63a72818a021b6a0598e8c6da329639f0d48399863c3360e64ca70a3a18d324cc923298bc98e6cc0a8e5ccd62f263937c2a38f44890658e2ca768e0638730387cd0a5c29605982c58e0cb16868637f48f8f3d897cafe7d7a25e26d637b3c191798ddc20e84fa3733a4925345c926146dd1b643c50e743992518dbc07a274636b28888618d9c7f224a6363037821e099635f21b91798d6cb2e3888f658d5c07a1f263532a0a1ee8d0634f01ea34b30587d18d1c7de49663432a0a33f32b8ef58ceccae3ba6337058816e01263332cba1c1443c0b244361c38708ff18cbcb2a8cadf6e0ab5f432589f41893ce928934ca33288bc98c9ce228306323307a0298c7c21a7e4631b2ac82ad7ebc58a7eb8599468d14e468631701ea0298c4c0a60e6630f350897623a8ade3db630b297a1658c1dbd226f630301c9f118bfc24e3b362fb07e89d18bdc07a1f362f38778f3d8bbc1727e462eb04381458b9c14a8a4c96a8a448b722d8aa23cf62e301b80f98b7c14a0b562db02780f982bd262082917102bc0ae82b62d78728ae98b4c8da051619f388a19d22eccfe22e62cf3c08f858b2c85e8b1ca223bd62c3350a0623dca2bf2b788ea01e87d18aecaa23e15f137c481458adcbca8acc88a35f89298abc92a8aacd7e2f262a746e91c58a8cf023a08f858a7e04a8489f21890cba639e422b))) (q (q (ReplayFast.packedGroup 6 0xf0845213684ce137997a6889ac6025a47d168cf3634643c36b08bea0c6905e43d9aaa6a98b4e0f0859e1c487161c69c050f0daa60f085631d09a9d0f0dac22fa831a41790f64369aa6701a5522e48bb26a786021818eae19f8f263ce9ace0938e7a07e99b90adc3da0ca83fa2b38aca2d386820ad860e19586520f5855e10b9aa610f9ac22fa831a41790f60f085625ed96da1a9876a5eb45636a985621a58671158c6822d396f21a6876a5b843c30f09a9e16a9a2296aa5d665e849e6b143c32d28b4e0f097025c28d666b1a5da97583990f0c69e19c42b70f0842e0f083da0fe9aa610f9ac22fa831a414905e80590da15882b668885a216a9a9d168c4520d1834230e80966b184e265e42b76a983fa10f9ac22fa831a414a01641790da158906640182f22d28b4e13584d26b1997a0d485a20ad85ae5d486b25c045af2d286be1ab98310adc8fa0ad99266a986820fe8b4e16b970a1a1876a5cf45af18786121868cbe2cc8b4e1ac8f8235893622e28d1e3468b063ce8e0a2aa45a332f8bea0c6905e43d905264982f22d28b322d382b65c993665c596f63e08f7e3de869a35888f623f9ad219d970e2e29ab63758f3a3f89aba45a9a9e3b185a216b918a40c4563045830a0fd9ba22e88bb22ed9ac63869a2296a997a127856200b835e15d86c26a586125f145631a08a1a287836a16785e66a785621c78602012806201c993a09499b9386cb4a2d38c3a125834a022809606499790f0c3da0ca83fa2d28b4614f9aa61139a3e185872241490668059ff64648e1a6b18d963359aba2f783c27e88d923669a223088c726b4847a40d43c311483c60f08b7e00281020d2997a13b9a211c8c2f22858a1a28789fa0c7831619e9aae0169ace23883be66e44fb0bc83fa0c783160c680520168bde2fc8bea13e8446149d9526719b6a6d289ca95744fb1119b5912ddfd20c643db0ca83da67f872212d9a0a1498d96142844d12dc72211499d60fe8cce12d871a14a99ee67784fa67ca57e1c68cce11484e66738c3a43b44fb1148ff638644b71c884b613e852714999dd13ecd522d28b4e142850213e810e02c818147ec25603244b71c8845267583fa2d384b667791fa67b996618386221c285d267851fb0fe99d61c884b611491fa67359e78059ff147ecc3a67783fa2d399ee659860e47e870a16799460d144b712d99f630e99cd659d9d633383fa0f19ff642699ee14591fb1cf99e51c8cb4e96e996667799ee961872247e596796e996636b9a09659d9ee6758b4a2d3818a8549966683848e972870e546861667c65bb1c6853a961d9d60fe8b4a2d399de1138d966828cce118818a95fd966040a58d91fcc3a0d261536758b4a2d3818a659953e12191fb67c91fa7efe5ca1c359ff0ca83da7ef99fd683cace2b28b4e47e871219586c32d386c167fd9fe6758ace2b28a1a2d18b4e2ab89fa0aba1526838659854d9ee67f8ace2868b462d38aae27e82ae94d86226789a0f16099e66838ef23afa4457efc1e296e59fb043818167dc4b613184c26739a0a65990427ef937d0f6c32a0fe843e10b99ee68199de91fa57e0f699f61d2843e68199fe2f4842e67784520fe8b4a2d18516428909e42d91be46e99fa6828dee32f8c269776027202898167ec45213884d665999ce0258c320d259f7114830a96199ce13584ce1348c4a68299f26598cbe1c88f7a1459a1642691ae67d8d7223d8dd667e59f7145909e46e8b7295ea0262258f3a6838bfe37599fa22999f61e3807a854a029961c45296199669789a0a13799f21c88da69609a162dc8b7e3cda025978cc3a960658711481162d28b4e13684e267c9a0a1c88c3a14590a246f834a022818195fc42e67781160fe8b4a2d3a5869769a0a97899ce11b8c3a9609966064808a95f6583025a581978e5da682842e677a5aa65984762d28b4654a953223d8cae67e95363758faa685658710b843e0fea58696a996697599fe6828c2667784766818cbe2f48b4a2d1851a428909e37b90b646ea5df31d8d1e202889626065d72d2a5e9961c42e0fe8b4a2d3a5d667399fe96199dd91fc32a10b99de10f9a060fe8b4a91fa5e296a996697999fe9779a0a97accee3158d91977ccbe11d8c2697765e796a996610b99de9769a0a11d953d978d9de673839a9769a0a32f846e97865db2d28cee3118d91975c18a659647f0ca842e677843e68183fa2868a1e2d3a5d691f9a0a13784d667c99ce17b99e616a970991fcb4e2d2975211499ee0fe8cbe97899ce13384d267c99661c888f6145973e67e909a91f8dd646b99fe3098d6d975c4526779a06975a5da68265d713784e297565db32fa5da673a5e330ea5df35b91ae7fc65db13384d2975d9f20ad9965974c1226e865cb2b38aca97265cf3bd8eee321a0a5972c55e19665c70d28c76970d19241f65bf027818196ecace2ab82ad96dc57a0ab65b3040845e963e58e14465af16182ad96acb4a2d3812202c8191969ca823bd65a316389ca162659f) (ReplayFast.packedGroup 6 0x68c836e68149c36a09b1a11f840a2704e1b17685ae6968db638645af176876616b4e4b5a285da46297b639296f623d8dce3789b5669a84126be4e4b176968a392973a6d04e4b176918a2b28ac62868b4627e981e3bb8ef63218bfe3978e4a37199c633e953e4ed90ee3e883024ec8bc94edd3b64ee8bc95f9d7da5f98faa5f7581f2d196e354f95363ea9531462caca2868aae27e8da236d8dae3da994e3bd918a5b857b71769b3e5cec54616b568b0ad85623e0c54653c4e1b1239b3d270da0a0db9a35176c54627082b62b38aca2ab811681c83e61948e1a37682ae16085d9386c5622b38aca2d18b4e2ab8f6a0ab81e21609086630973a0b796892ccd8ce35998a9270c2b62d28a162878b4e2ab89c20e1836e06280ba386a4622cc97a9386c9c260c830a1b691f1270cb4e270981e270830a0ad8b4a2858a1a2878b4e27e876606291f238686323bd858a0e480ba2cc49c328689fa0df89c21d98ef6386c30a0ad8aca2ab811647ca0720fb86323da8b922ec858a896858d270c37a27082b63e099f21628b330c2811601c83ee2eda129158c2b62d3871a38699e215897b664d85321c485ae1578b320d781160fb858a2ed81fd64dd93664e59ff1959957045a0715edd956158871a67f8dce5ed59ff158836e386871a15f853235859f713a83a567cca162878b4e02e99b60d78711678cace2b299cf0c3830a19659c76719a521039b11671c40a1089a7966ec2f67ee59b72858a1e0d580b965ec55e1c4596b6b49a161059b31659c3fe67b4e1b2d3871a386870e14c8561655d9561d387426bb59576b8875a6cc59536c49aa610699ed653db326a484126dc593b6bc872e6b84e1b1c68a1a28799366bc83c26e18e1964dc7261d09ae964bd7ba0c8592704583e560ccb4e12a836e607cb321c445db2b28a1a2d18aae27e8f6e176580f31ca4ce0c857c746b91c15c4c6a61a497115eed01a41857b72b28aae3db8a1a2d189fa3fb8dda3bc57af1a0876945acf3645a57531b98769158d7521d285615d4daa61d49ae15ccc0a602784fd5cad7321e79729386cb4e38697522f3973f19d973d5d4ce1a2d396fa60897171af980d5c3cb7a155570333283c945acb4690f96092ccca1a28785ee17a8f8216b45271118f690f0cb4e0f0916a1498b315b8cb4660297fa3ea98014d9d366126848265c536765a848e687516b45a83c30f0936545acb4e2cc970e1b398552cccb4e5f98b3245a96e15bdcb4a54a56f332f8d1d5b8d6de5b8869a5b656df1a986ca5eb53672d393665f186a65b753672d3868e1a496f14d8cfbe3e997fd462cb4646297fe3ed9805462cfa23e797f545acace2b2a09543dd7da3e897e543bda1667b8f3668150874219b226cc8f2e6c450876df8f363cc9b6940dc08e0334ff743584f93e0cb4e18c870d386cb4e3868f7f1a9869a1a496f5386cb4e386981e1a39709386cb4e1a186965c94e0b0f58659358cace2b28a1a2878b4e19485ea1c44bcf1b286b25c34b332d397ba5b886be5f949c3134a5a923ec09291f46771ab9855176cef23fb45271ad86ba5cf43db16a83450f0cb4e1a8869e1a297250adc3fa0ad85260f083da0148316415909e0ca85da146845202f850a19da5d6976839d1c8c0920d3467b3f08fba64646770fe82b614983c20f680520c59056427867a6c645db14283fa113851a2d28b4e114818a1c843c314982b614283da0ca8b4a2d383c211385da11487220438676064993602c845664b47231148b4a1c89fa223e9972115996923ec45e11a9a1d1c8da8211799a1176c3fa1769a826c6995619d99a2040874a144a58e4288b7612d46772d28b4e1c845db2d28b4e365867669c994e176872266445db3659b022d2908668b9fa213a851a6cd909a1859ff61764723043a5bd19dcbde0c6852f415909e14643c310f85260ad83da0fe81160f09056427867614b867b1d2852114bc4522d28b4e6c699429759a2a11a998602781910f0c2f20c783160c6867a0168bde2fa83c1149c3da0ad852614b46c32d28b4e062452714983fa1b0845211b84761488722661873e65f472396a874a68a46c314986770fe851914bc3da14b82b5187ccce0f2452f14983fa14b8519179cc2631d452f2d28b4e114846211b8476687997202c810e06445270bc83fa428909a7f49ff60c783160c68006014805a2f38b762f78bf22fa83c210f852611883c9149da6266d9a8a23889ca27043c31499b590adc3c210b82b513ec096126a47d0adc3c214b83da0f084fa41990064149ff60ad83fa2d28b4e1799a5a6bc84466ce8bea1879b3e4df818a662461f36d9f363cd9b41179c54216b45a332f85a116bcb4e7ef87110f0c2b60f6832a0fe8b4a2d39aaa0f0844e68f8722414a0167fd85ae1799ac64df997a043819202c808a688848291f45e72d28b4e7e89a22421818a65e45af16b9ac613a84f2688908665e45af1148cce4df83ca65e800a139a47e68843c30ad9aaa0f683fa10f9ac22fa831a414a016)) (q (ReplayFast.packedGroup 6 0x1f8ca6285941c30ec862d06fc9ba07081be036917226d887221d87e61f88e32389a01195fcb2e07e8e72838632b25397271afa4c13dfc13a8ca468f3df868e5c9654b005801a05f654729b89668074e0b0a38f1638264f71bc923993bca5a17f8ed5918c5e23cf64437418ed27695f4f3a18e826085e67078a15176dc28e7d35c4371f9c421029c55188c32a0e546171859de679986227a446171859dd61849db5185c6261859e5d90fddbe3af9df9905c7922678a2d84ada6a29aa23e84a63fb15aa3f308581b587bc9f628482697a6ca0287b5e3f08780b978dc30e0c185e972adcaa1cd87267869e2e26c9ca572ade9a1d29e3e72a89b278d5e9b72d9e8a26c9e99866c9fe8665e0b78287421d49e31782de121d29e7d5c2d70a1d0872e1d49e155c2d70a782874a79a570b1cd8726781468f1a3970986ada6a2c88a6a86a61d70a282860788262018a1d58dec2860c385762ef9f6d8c3d6020b894dd8bed4d20b895ed8bcc97e2d840db2628afe45d40d7035800203662bf363a365889c27e8de56f728f96f5875c1460ca9f3f166858a385857505ac16a7cf55431a3869655053734dc937601261c308780e209961ab84a8c168db87cd0f7c3de0f58145854c0f6098612b0799fdd22ec8ba8cc5fa31a486667e860971be9f2907fc1fe3fc60733a086a6707603738b8a3e3a086a67e8a2521d0a1f97fccb220a39fbf07e82ad7eee12e01c9bd17e8ce822bf8e2e7075f5329b89662d85c072c1879e6ae5bd33c59f5219583de0514ca71bc8ca56e1ce226dccb166dc5b7f27f8b616dcca5e07e89cd6d6c2321bf9f196d5ca9a6b15b432bfa459069c22e06980495c2c6861a497096cfd47a6cec2e25285b373a0a4f5412ca4a4125b1b3f4a2bd248cab62485afb2c9a30d2f3c69a2f356df1b396dd6bcc2260b14ed30ff8ed15abc9e25ab518f296a1a9264c9924635ad33eb9ad15cecaf25ce53b730593b54d9cf024d9568f33ba5490c7ca5a5a342f30bc831d47cc30a47c51db13591d96bbc21a834568b29796896baca767e94fcb2c48fc96b4cf0a1a49ac73a08f89177c93624c880293b433315783360cc85dd11cc99a11c5abb38b9bd226d490325287de24049230498921490ce824909c19482c86e4825ab7166858a3858e796abc29a2d38f162c98ae96aac29a0b15a9f1e38b228be546b51a8fbe3ed940551ad40e3f094696a5cfce6a4ce5e3d85a8b3f88779457ca362c08e2e3ed915e26f5a83078a08569ec32a0515a73497a01a3cf5a6b2c89951698c78e1e5a1d5696c6e61414b0b2978b0a82d5a531e39a4b2978b0a8be5a3f1e3995168dcf222ba56f738b96f568bcb2e07e8e728705a0b3f59a09688c1e25ea5a1f2d29985683ce829305a0b68381e26825a0768192fd683c0260108b9a6819a0a07e877a15081468af92fd682cb2e00980420ab8ae69198f69681c2de4a159f32b98f69678cfce397a3c21de59df1518cae0e959d72b9938166bcae63fc59a318e8ae9666e55211359933c58f69663c5461de598b1508779661cb2e1e5899e65fc28e65ccf162ba542f2589965507c93e64e996650b8946253941d50bd42e2529419659c78e1e5a3f9654ca6a951594f0a08ae951cd94e3f08fb251c594f5018faa505593b1e387928fc59372998b22274592b29989d163eca8226787923a7822228b58ab392865960cc32a14e83a9607d3f21e793f55edd44250a879e5144f5b106840e7819dba0458f59177c5de0d783620a89f8219457a30ca858d5e6c88e24b573b28d8b595bdcb028bc89bd489c96a489568b2c289d14edc9ca1f453673e9a055328ce5a8304c8f3238ca13d3cc463398bc93d0cf422a48f4d473ca4a889518b0488cee962516b296a41686a50ef39287693bbceee43b9a5210599d543bc4026594eef6a999de1029a3d392c11681c86de6f24e1b005802a0514aaf6548aae10584226b04aaf677841e68149c301e8c0e80d46c33628d822f245631588b4e53085622b38b462ab95960b782ae078948d176c66a94d45af6a4840a6cc42b714c82b50f0c2de52b42b72b38aca17682b61a0865615183c1064cb4a2d3801600681910adc5da27082b61b099710adc9c20ad8e1a16b86c266b8e4a3bb998e2d590ee36899a20e499ae65f8b4a2868b4627e99923bd8ec25fd991635998f943bd9ae6618aca2d18aae3da999a1048f365e64eef1b099ae65f99862b28a1a2ab89fa3748dde3da999a6648ef61048f363b097a1392c6c266b997e6618a1e27e992a09c82563928b5666399ae65f99862b28a1a2ab89fa3748dde3da999a6648ef63cd8ec25824e4b2d28b46581964659796a61048d666668da26684e1b1b09989270d68a05285da28689fa3928e1a3bb89c212393666929a920db99d643b837e3bd50ef1588b462d3837e69c8c263b08bde31c91ce436860b91086093bbce4a386968a1768aca2868aae27e8da236b99c63da994e3bd8eee694916a69e4eef11f8eee1049a2a0db99ed3bbcda2) (ReplayFast.packedGroup 6 0x1ad563709f82062968b425818f0a6b195ee497926a2bf8c820369046916886a21b82ba56ca2e657749cf07e81ba273868298286b5273cb062968b42273827e3c19606894925e22895ed394c27e3c1a2ad273d88661ea252456a1691adc6b61af86ce5ef46b762186b65ff48b722d8e52273962e58d96d284b97595b4d62e5d78b0658d97aa9418aba5d58e2e7c8921e488a06a806a25289a86821b196d276d96e958dd71a5d7820a7f086b27289261273ce5222d89ce528963617e820e3a1889658186ca84f8f02498a29e4348e2238b85ca152859657ba1372c89fe285960e33028e7958de12e58049cf27394a294d96365815ca317e8e8646c90d27c885ca3889ca1832dde276c841673c563717e9635273d4a2225a0ca6218f028a78e2238b987a2c889cd832c5fa0838e861ab8f06581a13e8a7926238890d21729ca31528591394c8b639494d56f0cb222ba4e5322d8e5252858333f5877158dce8229686be3c29ac6498960246c8fd62cb8ece0ab8e22832562309f97fe1ad963511ccb4a1fc8471394c8b639496225548a5a225a5ee94d96063a086be3c29ac649792625808c8246c8fd695f8ff257b8ae68d6a611588d62255456373c18b065e790e65ff562315196223c1827e2c182062d096061afa252681925e49a877a1da92f680688a241186e68ca95ee0ae95325418b22052814e04e8f7e0ab95de60c88022b88dd624b4e5322d8e52151877a3f59601588c89697ba535587dca20929bc1394c8b658796222968e5294d96063a086be913561f22d961e588ce2238b9fe257b561f22d889658795525888b2270382ae151828a1daa5f205156232c18a5a581824e94d86be57b89be456a251587c8b6394c89697b955122de2aa394a136292a6065888af62538b5a465a06a22588b658c8fd695f962a58d9f668d69fc23c5961d22dce8646791b2466889683888b63b29616318854204e9831838ce2238ba0e258a660729288969899196988a06a98194e27f094bd989e52225394c5988d19e46c9f225e08e22534a0e32c8a0e1985d19a2a8913622c61370b78a4a2bd922e2d69196980a61684d641f2c889dd48bc94e5244e538aa8e5248b94798edc79a26ca3b548bd22e981a6227c88e2290794dd981e12e537522f9819f2248ba623487a06a94c9fc2538661b1508df1981ce2238b9fe2534522f17e8a4a7c8922e469a52224f894653397aa2ada3665388d526cd4e530b78e5284da605907cfd690766070b78a4a52a87e29809196948a606527660381aa5327f083c184de12e52a4e530b7a61a84d82de3a1859e2928af6980921e465923e3b2a522318893e681a532981854649f8f06527876a3cf9fe239d871633f8e521b08ded987cab62b882ad84dc2de84da61b3888e2e7f8949d84dca4a2bda61694883c2941a13e3c0949e84d925d985d196980e06a84f83c18c4e3120ea62ff093915d8abc8a2497a2518aae2ae8aaa615439e32a19a83b243962ab8bf9fe23948e761f88a626a78b2222594ba97b94e294ca2aa15094b298094dd8e7c6ba49562ab5378a4a980928a52ca39e948893e25194ce0ab87f22b8892a958a2a98e7ce82465a06a8f4a39e52d66032bda32a48fa06a98065f332c832a16285d20e6632b3c1a5f18abca4a225a2ae979a5ee0b794ae3a08af6524a32a5224d3334c8bc960cd8320caa3138c480f98abe2fe2c88a4a2bd88967038a627f89a9e39d8e52979a5ee0f08e820b7a5320ab927e1af8f0a2b38ae20a29f6e495920e1fe893e25184725268ea68ab65ff0a182298bfe2fe97fa617538889652ea5ee94c8a4a2bd94c6980894e81b65ff97fa616225a5ee97959ff67f8f69985e60697e62ff8bfa5e9984cece093a46d90fe43e77c50e7439862d5c8dac68948f0a5c8567f6b1a2520b78f0a59f62ff8bf94d297fc2de52762ff225a5ee2928af697f893e251a606538947a52f94ce3a0a602497926232091b28bf94de3f58b2e3fc877a2b88ae68d98da23da62ff38ba2fe85a660f1da87721508fd652ca26a53766033c28e82980660b14d8769981ca4a2bd8b360b7a5320f086be09f8f0a6b1925e32088a203694aa2268fd63fc89b62b9a35997fc89697b8a4a2bd8b5a465a06a97ea5fe3a0a5323c2a6038f49ac61a0876a14d94b597fc89697b94e297eca4a2bd8b5a465a06a0f0a53297dc6be7ea65f319a923197bc6da97c86da97b639f32c832a8e765f3157864a10d858997bc55e192858a0458076051626b38b8d1289a65eb52ea5e70b79485977cfd683062bf25aa2bd976c07669e65d707e8b2292765cb8ba9f91069c2820699f197bec9463599ef9069c2ce04381a596ec6ca96acf02495658f1f889c2216658b1da837a17b6137320a01a84d89b5961c1e296148a38068c822c18a3e38b89b622880d97d9c94e1e79f662d6658729aa1aa813a1c27db49cf96189cd228c8a23cf6587298a0e122de01a44d8b0634488b5859e00e2776013253925521dc30216247e7388a119)))) (q (q (q (ReplayFast.packedGroup 6 0x2968b423a081bd39dce7695f9562568a5de5644e772259a4a6dc8e762978b168bca2f5979ccb237b65df22886be4979ac5968c3fe74e657f3c08f066155fb37ec827591bd02e0715b3b3a185f63b3568791b816a6ce968594ec86e036632b2c1a32991bc2da67f61ef1668c0a6ad5a3738b8f451a7c6a61a797fd65ec65a65e865567fc16a56550e73c18b0643948072018c5d63fcf0a45f9ad1186d14e458416b225861a05a985f2c5a1620789a22875a0815e4c36a1ff8c5624e577f31583a55aacbaa2ef8eaa90556a72ef8bb61e59a35149c3965de83a905ac61a05a88960788fd61de8b2e09882ae87b80622b38ae61499f1105ac16a663568324e8db224b416b05a9601591c10e94c4e532a888b105ac61a078a0f691b88963ab816a5a086821d986de1b696465a98e51591c0de0ca9ab67eb8b8e67f4e532c18e523449505394d45e581416b91b96a618681e283d8062394859a4f8a46e0ca8169588e25258153e31518769394c2b218681e283d80622c1a46e2258eae38885461da868205a81323948cfe57b8a3e59187165888c8226d879e22893e64f8985e29fa1c209a821601248a32d0827e3c188a1588e44a4888eca3189621591c1e204c876a97f96a9588c32a1138f3f1338399394cb060ac945e64298862628a3e3c196463cf886a21b924e63f916626d879e6388a7e870a2be05fa29105ac6822d08896051816a344977e5e78e525e4416b1a08b062d0945e64298862628a3e09f8f06588964622886e621ba44a61198fe0838d8e05a87da40c6533027817d5a0c76a09896825a4646f18681e69418b2268f8a6a69a889691b889686a861991bdc0e870a04e85da5868de830296863cf2d0957e8f395e58c8c0868c8645b1f287c6803806e30083a98e8c98a2bfa3a18f3c27e3c2a3a321b917e6b14aab45c8aa98dfe5421f141bf3c286be6b1925e4988c8206f635b3f687798c5d15a91b630704583f18b9e53a16362af043817d7f8cb922e58f21480cb222779fe2480a2f58aae31203983a9889dede7938416755617f297976688f96891f3c84248687cd85ac2a62ba6167305a2f57eec12e0fd5f8b1059d596f7cce20fc56d35b4915d6e4ca0228185e920fc83e7e25a7328fa16967fc36a0e658d744790620c858ab14a975161ecfea66258333848f211fec7fa039885d517cf0251757232e48bb239e56d309382566e456b30939cb95aae5da6ad9fae162839a2e585d215d56a738b95ed5a4e5025ea5683018967f10b8d0159dcc168c556473c1889a8df56373c18f02621545f69ca251516c9fa2ba52033028c0e277515f72c824a6f7461b1c682b218688b73fa998d226cb4288946b728f8a52635461b22d86b6535861a2264d0f21b894635989e63e4489f1fe8861226d34a53747ef388a46d186c61a51e8e8606e85fa90987ed21ccce20fa461b18694e252e8a4a2bd81ba1b681fa534a16a7fa924a983461b53894be3c08f262928af62cd81ba18687ef07e94d1186e16a457889e455861a81a97211adc8b622586b61fb82de343889a0a3887252a489b22d86b61fb81ba0b78a4a2bd8b4207e949e262a6020f0915646589ba948a532226827e3c2917e7f04f73251a521343c1ba0b78a4a2bd81fa52b8d0e84f47ef1fb94a130dc58262a86511fbc8b61ad8c3622587ee0a3960221ccfd62cba5de3c592023da86de655858219647ef1ad85fa29688b630d820e3a18b4206e81fa58186ca58d898a2bfa3065168e2638ca5366818e223f58b2e3dc92f24be92f609f8f0a7f0938249792628728c8203690d245c8c22916886e21c85ce02687ed516ce8617e8afe296a30638c8e2626286ca0838b42517945a620827e3c29fc2497926232080da46c90d245ca45a21b887246385ce0268c2e1fb5637641934b3f5998d30dc1ba2c18c365afa13e4978c8207e89e285a96a930dce8606e85fa9098c3543acc628f34c3707e95ed1adc6b630da5e5227ca4a2bd889d30dc8b61ad90ea30d52030a38fd63c59fba67f50f39188ecd43ac6da22581f2157864a83f8542340c1160514c370b78c3606e83c207e94aa60c86e63a08a4a2bd8b4294c9482527827e3c2a3d297e925e32080da22689b930dcf260b78a4a2bd81ba07e8c363c08d021a0967e343d25e320a16a5274d031daa5325278542457866a51f4c372928af62d096825ac827e3c1889f26291ce85a96f62279fea2aa46b722d86b659a96be06e8c3659d828e1b681fa157a3a227896aa194864a5ae8afe85a8efe45596f681a8d1289496461b383d65974c374d2934e2d081ba09f86be3c29ac64978c8207e89e25aa8afe22880da91ba45a5ae886e38896923f58b2e3dc96a625a87f248046b722d86b630d95528e8960130dc8b607e86b618381ba58195ee273cf023a08b060818a5a2d0898a38ba16a5bd91563209fea3438d12340a06a45b9222492a2523e18c363b29c1a1b3867243c90ea42d91ae31d87de35c46b727381ba07ea53658096361a0a17e) (ReplayFast.packedGroup 6 0x98446b729286b56d0ca3a6d05af329fa1c10a4c2926bc4efb33d9fb91f5c5d213386321f58efa0fd43330c0833188cc20a88c62c32cba2c1481cfc64816263250a2618ddce929394227089a4f18b1cb3e8dd512f250912d33ec88233e58e727fa2c5625d8963ec98e5647d8ca3ec991d998dfb21954f1f3c68f1e3239f823a68ef13d2cf023d2665f397a0c1996d8ce3e898c9879e07e29ea1e5995ca6682e518738a8e36461665330588e9993c036010879205f892d992cc963ba66473f8876d4aec9464ae664301da0b198fc32a162663b1b3a25198dddb653c63bb267a3b998ccafa3d263b38ec858998bdede777840678b662b2be9c19989cd4225d88e921dc30e21d662321f8931984caf226d5e3f0d59e3d8f1ccb22145e8721fa3c5770de7e7a18412770660f2d2887e258a5627d08d3a34ba0f1981c14e579660323688ca24a65ff95d87a997ecc761eaa5f344591c597bd19694865df075a5fd95fc87e256a36543ad0ea17360f32f29f8283c44a30ec84a1480ce7207e92023d863638d8925d83bca12087a0ed951c7fe28b464f19382b9343caf634364f70798261923c6ce5f66363851862d1fbc30e0c0858a16381ba1fb59cf0a399cd19dd71619d98211f0ca6a8d889d21f080498fdc0522fa83218fcc5f617f96694edc0824ed609f2c9a09d8bcc3a6491839587ed10241f61b73a0a1b55dac1c65da9f09827cd427d1429f074829d81cd0560c85f4f3a0a1fa6b45c071579f4d6dcc30e0c2864920cc7de25088313b2d26246c8ec943ce25245698ad433c2566ed47bf3a08f026ae816a22990f11a5c09e012431f43382e2036831e922a16287587bd0c7c2e203690ce1a5a2f249891b23a082da5259b7225c96860c7949e3b38b021d0a071552ca3e8fd50cf1a5a2f2497a1463c086a60b682e20ac9b3e4bf92f603695ca8cc814255d90ce09fa3f218a52cf2949c051a5e48e1a58a7693d82e287580da5d987bd433c66619b94ed1efd2d6552956a4b387be5718a3e2c08e2e6ce85e282747bf69aa1aa1efa5851a5e48e93d82e203695524bf92f65728e8617d8696083a33255d827e1998f06433a3f3152a28b078826203a80de7dba3f28a264f7923a1620b896056dcce2238b9b72527648f0b694ad922ca765d943d312383d18fed5f656e879e574429f0a7a3f907ac50e54e40eb03a81ea09863cf234a3558d1ce2e82763332ca9a21329cca646661d72c59a2180dcb165ea5f4f1bca4897c3c1ba9095b7f02c817d6b9c9428d15a730a3a04d5d9cb0e5d958ff06e98af2c09a715d9c97a2d8568725e9c113e2cb0282748bb2c3895e6dfa239228d10241947cf2be816b2929f0d036d68622e80da29d81e62259a6a2c58b625d98c161f38261036c16a03695925a188ba29d8b162d8889607888a269aa1aa2108261228d68622e8b16688a1620788896875816a5a188ba29d8b162d880da8589a2222885f655348a30ac896e1c2954e1a595fa57d95da55c8b0621b9ae663f40db5a188ba29d8b162d8a38a05aa0368589a227d3896e3f495a25c595622d0827e3c28f8a49788a2036886e62b57171b2971580de33222e96862c59a2229d8b628e286a62bf898a25b8fd280da3cd8ccc8ba5a1a1628cc85f6557633322e9686858a48e8cca389875e1d63fc633328f8fd25578e868cc9611923de665a163bf1e791618ccdc0656f516328f8afe26d513f1e79835394d156458a06a44f8e523e2630b03da40d855c1e285560b310d8d0167fc3fa7c44e6f0ca9f111f1cc0e1f148bb5a19e6639b99fe5a1a0b257b95b21e7a0b257b8afe28f898a07896062cba10e6888ae22b9828a55d9ad263f925e21b913632095de26d8e228cc8f6622e893e9198d9a018a19a24a4e6f05a959639b9602581a03657b4e6f5a188962c89a3e39b9c0e4bda58548ccb0619b9231860cb068274e6f225a1a9393ce6e3938bc985fe1821285f5321a91755a1c16a5a1a17e06fa3be7d494ae8c2a18a524630b5268942294886e2c58fd28c2949e2628afe1e798fe5228f168308e2226d8f6a4588cfe44f88ad63fcb4209f98fd8efdf528e8cb168dbcfd290b617f05aa17e5a15f5306f9f5252a632733d88917d4e20e7d462f31a9a2517d4cb0685f81be7d4831e52794ae524879e38b86a6894915a26d617f06f948d7d4c89639d5acb6c79aca1079b654aec9ee4964ca78068f4106fc2da06f49cf3f4a48d06fe20e06f480f3c5828e329855e4ae41bf20385fa06f88960a38e762c582ae06e89ce3c5828e2c595463f48ca61578f6a4aed956196480f06f92ba20381ba84b480f4ae81be2258e7656495860818a5a2d095a23a08fd28c9880d4aec1be2258e762c592b9692c35293d52bb0a382ae06e89cf567860e56489ce5684e7707e8b16297a36e85f41bf0b681bd259c9661fc8a6e8efa54506fd56239d8b168c281be09f8b425689f525648f0a1afa3a256341bf56895864b092ba06f959139dc2da39d959d06fc79e2bf898a09f8206)) (q (ReplayFast.packedGroup 6 0x57b80c69c1a2f90c7cd6621b89e695b418f3518fc66a440c757d801206395729ce95ee57e8afa3ef82e253482324bb92e60b9949e7e480c657c9ad249a91a697781e2857826229f809e56ba55a57680ea94540c757d801206395729ce95ee57e8afa3ef82e253482327e482e65278666031952e1a88f024bb92e63a7a08688581de073809e0128166576a56e497926a80691a6879a55a56b418f57e801257ba2fa0b99fda9c2949d031c0128be801257b95f63ef82e6527821a6d6a0960c79571004c0c63e680129c394d1031c0125348b5203195f67c595f292d80da57140c70318012534831e06395f229c82da857949d063c0129b394d1031d57200494d20b6a1d652740c32d087de053818e89840132c5a74257c910a5538e8617d92ee4b892ea4b9a20e56b8a5249b95f63ee9b5657e831e88a8b3e1a68f028939572527a1b6497926249a820a31a8c6644d91b240e90d217297aa3b38e0206e81f209781a603080c620b881a20a86fa449952e2a28a9626588b215695c643090c6050801242995023418d5a0ed8cd16d5d26e57d910a553914e499936657e526f9d095f288395ae2948b16442954e3a1a4b62d9a36e5718a0629d95da2509f1a7e4949e2ce87de21b8682052820a24195fa452914e3eb91724999b55442e74257c92ee4b982320a09b5a7c69f927f6952e1a095fa55c8e826b48fae3c2926249b91b2442a16252785fe87d8762198866654095f6050813257181fe05c95da898a20e56b61f7527a4ee318850a1439502883813a0caa31106aca7606aa4f11a1ce9e816431f553a74657ca73a1a195fa89392660c7914e534a1f6527a22b086a72a7e4893e25e896e052a20e57195da88a95ad87dc66655386869d195f217da24e49b910a1d8850a0c794d249890d240e91b2497a01a49a8b3e3a1a73a0828a5a46385ce318833e2c5828287d9502143a32a54b95c6883976625e95ae2819f1a7e484f205e8dee5768cfe1f7a6ba2a2912587dc32a0ab839e06ea1f59d1e73a9d0cb167e6673f3f7a38906ac1aa0b2673b57b8afa55386863c1860e1c6a2fa0b9949e086a21a078826a7e48a3229f95ae1c1817a57e95da252890d9cde00257b60779cb813a04ca0759caca7688d670b2d4a70a57da2fa9caa733086a72f078a0919cad5ee8be82e6527821a7e4a21a553869a3ec8afa3c08f261c695f23fb8a4a17d890e86d893e318a72a1c1a3325719e6625395ad9cac4c213c8df59c9e40a56b490b24291959c8c142571671f1bda2199c2d5ee9c282e29aa94d19c6c2327c667131be8651994c21e0389f6992dcd422cb9b1a57ba4b63db8f622b98fd699464b76c695ee350814254095fa2cb81369c482ae161a4b63c58f5299a95729c68e5e57c671b3eaa716198998e56467177b89d3a1039de192de7126c695ee92da65399495919c4db1a2b9828292da2fa564670f8e282da527670b0b9949d9c1c282994c2e6843949d6c6c97a3508fd22c48f6a3d89b1a2b7a6519c0c0da53466ff3f48b122da8dd21de66fb34e8bc9399ce662fe8ee99bdc2320b24a9b251a5222a691959bcc51642891be13e66ef0fb86de0fc4be32f891e19bacc021f466e722988221ea45a301685a19b8c8f625545a32fa84221689fd67c2546b51aa6df4ff94623ee94559b6e6da9b797f63ee97d99b7cfbe3ed97dd9b6d8025fe8fc25f84ff73fd83219b5c8f654a624b89287119b4cfb61f366cf3ee831d9b2e6ca3ea8fb658466cb5818f9e58066c72d595952fccbf201683215eec0565ee80cd9b0cbde0c8667f169a67d423d07e423a6bf0d2800a0f266bb3e98f499adcfea90b64731bba4719acdb421868905839ca2627fa0e59abc09e93566ab0a0a10d9a9d58a53282e257266a351fa69f0b694b19a6c1a2071669753c82e65415b3f6cf948d9a4dbfe20a9eb59a3c0420098145008c03e00881459a2c88a24e668700b803a06157bb5ee82f19a0c3aa0e680a60da667f805903e1c88b8215565732f6882a035a5721ea41ab09c826a027806606a667b04883e5792de4a3af9e5599dcbd230c882e31d60732fda07199cc21a83d81e27e48062932a2e97efcb227ef666f2c5a49d99accf20fc63c3397a3c1999e4a208681de97266633e68b2e3978f662b9a10d996cb4e0a0a3b991ae46a1c5490b450a06a242664b29685fe3b366131ba87714aece9a3a58bca390a6493e1e06a4508d664ae8f852dbca722db480324a8932200817d8d7c09611a83490b3c2820b345cf3a485cd842ccf20fa4aa72cb99912a6cb3a2bda35d243ce923ec9255242c90e24289ee8ae418f2a98a9a06382b9244cf92842891193cc21a0b464e720a87a96e8c6326e8646b8858392841643b33d83ed8eccf16998637b8ec8591848c2720de8769675d9d6843590f848936562ec28e04d814290e58b73f1a07d626d89a3ec8fbe643589b62d8fa262e58976258fa23ef9899647e65a3ef991d550c28e8de468f550868d248cae224861c328da4697eeca36) (ReplayFast.packedGroup 6 0x6d6818557ece2e3a0a44d57dc86e9ac52032cb8e7207e89de48088e23d849039568d66465914281aa2ba24055f339aa65532dccb655c55ef3f68b69576ca5238ba435571cfb21a88d0d33ac1fa7f7489333a889156bca7a87a431f2bd89460c755931ae8d663c28f9555cca7a218554f2f6a4e52e0cb820d3552f30e8cce120a6bd478e0167fd90422df91e1540ddd2760847e71e54d30d2a5c231c549f7b99de21209d8d4e6cb0238ba14d4e5d60e3e895fd4d7d5963e895a14bbc0f67da41d308581d282452eb8cd84da92c52e7087a2ed4b8dfce3389b8e0fc526f397a339197c30e0c2865d463ce867c3515f08682c544dd3964e6a6ce4d7510b53090eb0369589049c12606150e760793ed437e1aa1f24703088821a1c050c7085a0ed430c28e18f9fb13b4c6f68174d7f35f900a3b49d9535fdcf674b84067354cd3088a15e83d8a0296241c3070a12d319c58284b4c371b886ea15d49e72798ec23ae9ed1279deea3af9ed5192cd7e8d944330138bd620a89b21eba5f231e43b711b8d71069c21a6aa4013004959266381a60ed843287595ed10cc1aa57c8a4a004959206983b66bb94d2279954e3a18f9a688a13231995fa2bba5ba57d43b7004959219281a6004959210c95f60ed81aa57c89e6553949e17e92ee4b982de53486e20a6a4a60b2822e15682ae932a5025718116012813a01d9502344a1ee72c443352781a600495924bb92e63f695ee0b794d21b8855a92843b706e81aa57c89e6553949e17e81a600495924bb92e60a383b653486e20b3a4a6928a4ca0b297aa04395f6571822e940804a04e80625408d121da843245743b706981ba52797aa2c583b5279c01256481a61b6a3a648e89e6088a121279d49e0049592279864b3fa95ed172c6da157864a48e84a61da41ab004959206981aa57b8c365278cd21728fe71b88771356c1f25a44c37004959230d8cd283d83921de4cd30048fe25644c37004959225ce72e28a8fe296941c30a38fce3c58aa630da0c106ac0128009591069c1aa55381a6004959214e81c257b998a1da8f9a3f986ea25c95f106ac01256481a66628f9a07095ee3f995f206a897353480da9c841ab07095ee2c5801256481a604c813a55c95fa6628f9a7f0926246c8fe657c832a14e92ee4b9828282382ae52781d6463804a318a2a9069c1c257b8012564897257d9fa6004959207095ee25c95f62c481a63e6957229b95ae06a94d29848b6a57e954e24f8f0a8db9b1a57695c68dd952e2a7c6ee85e41ab07095ee25c95f62c481a63e68b6a2a781aa5714a9f25ca4b657d41ab07095ee29b92e64bb8012564897257d81aa57c9aea0698f9a55c8a9e25b95d92a7d49e08195ae296801256495fa3a086be030952e14d877925cc1a625c95f23e795f925cc01256481c29cd41a707095ee0049592069a00257c41ab29c8fe62c49a963978e668a341a754081c257b957200495924bb92e60698a322968a527e9949e56b95f625c8f06571a32a2a7923e534a06a08681aa57e86826b141a707081a657da4b6571a70207095ee00495923f69aea527957298495fa5539fc249891b27c88e229bf8f61069c1c257b801256481a65348a9e20695c52a7c1c2036481b3faa421031c6ba03190de8f441a7004959207095ee57e8e822cf95723c195024bb92e683e828299c8b16553949e0ab86b27f085fa08281ba07c925e498926a86d81a6851a01a40e86ee8ca825e54b95c603189722a795ae2069125070c1c257e4c6b0ab855b07c81a5070d2ee4b981c23e88faa57d91fe57c41c30049592070952e14d9572156954e3a48a8a53482de527877a3f88fd657c95f62928afa5c98c6783d806207892ee4b99e6603795ae8cb894e5714a8b1bb8769070d572156954e7f09262434903a46c8e921ac801256481c2527820a29385461de8fe257c9ca217e918e06e90ea097455b00495922a285592d0ca46253a32a7d8a5212a2c222004959255ca0fa078a0f65349e9a1afa58a07086e654b455b156949d279c0121569591172c2de534455b0b7a0fa53443b70b795ed070c012564957207095f63c192ee4b981e20ed95f215694d2823a0fa7e7a4ca92795ee28c8a7e5718aee57e983a80495ad156c3b657c8012564a0f601881e207095f655c84524bb92e6172814204c95c62c1855a012a5de265c53a0ca88b36ad9fae2e3a681156c0da292a65256b894e2d6919681a8559172d57209f83b657c81c257d9502031a146497855b97d95f90ede0f601881e207095f655c92ee4b98a829cb9f9e08580a2534a32e012827e57181324399501070c1c257c83b657e8e82004959257e821a6ba95ee4bb92e692da6669289f925718132343a03205c95d90edc0125648fd600495921dc95fa00495926ba95ee92d95c62bd957207095f229284523c28e821c59256253a725070c01256484523f381c21dca46a1de41c32a0821a09a8272019821a4bb92e692da6667e481ce04c8695031cf0619a81c1004c012))) (q (q (ReplayFast.packedGroup 6 0xda515507c7a24b153471e892c64aa8e9e3f8a3414cfcfa250552771e8a0024b147a397192869cf87a1226cb06262879e28e889a44c915622b8f8f3cb89b51e8c7a24bf4e8f3c28f0651d47a31e88e8b0b892911e8d426971860e4b78bb62ef87a23c98f062be8f229cc935a1a482829968b222ca93464d08a36251886e0c78f7224392564cb91964cc89ee1bf91428b747a35098b4e97187a251d935663e93d27f0926a469941e1e3973a69a94491e8d42697192de1e3877e959a73249d935a4d18f0a1a48a362bc941e5ce890e49591964cc8e8e3a2a06a9408f8e95b8a7a355932e4cf8fc61bf9eee1e787a24d08b8a35091de3459ef1509cfb24c8541f4b7894a24f941e64e9425971e5c6995c2da4a460df29c8fde83765c72ef860e2eda5c63c98f229968b1699565c71838bb62ef82da99993763c8a65a2c5a5c58b7c90608ca2dd999df16995c2e64bf6373082a3727f066131e38796972cb2a23a65c70b99461970c04200d82326d681867e465bb3c5a3b989fce6a89f63bb2d3829a8ee658b2d199851efce2e2be8fb629287bd95adf1a7e486ee935627f29aa27d945e21a7e486ee06165033a78b4e08ca415913cad62b28a2d67ccce296758d32af99f135ed7fe1a2988535dcd762df8d7919ec67a647991519ec67a6348fb66314d3334f8d318edcb122d761a723490dd85cc7de494565f205905b3faa4222c5a382281987a8e34997043905a93548331f7879e21b88328698905205c6e21bb951a93c86ea1bb88160a0983a078a6728438995545c1ee85c481793c86ee205965e52086ee54f86ee913953a1bb95361ba86ee1a0a2523a0926254591b217e954a5fce5d6004565f1ba86ee1a097b25ff97f659797f25fe481793c86ee54ca50292881ba1ba86ee1a0a5d654594823a48f0a2cd8a4e082801254d898a2bc8faa17e9ac6412925686d925e498893e3188c8240e917226e88168ed9521940c6ee54f64f33f8998d8a3e28e1e3a565939ccae37a57f329685fa3e795fa97597f18a3ca668a3644f9138faa3ed9809913d8063e8980190dc24e43c63ef3e795f972bc2f630e90a56e2e3ee72b82566e263ef093824a6f562630e5a3ee0ea4d0f1b18d0d5e3d2664539ae527cd50e3f4950e5e3a2628649f1651f950a8e0820a3a18a5a2819f9205289f18dbc17a1c149f394980122628b122da893e590a36e90894fe53e8b3a1f7886e27c626389894e95e3d50e8ae950e7c5a6a253c8fda5e36263544950e8989b5a7c58fd25e3512f2bf912d8ffcaea2309f118aeca762d96263898a16251f6263543a2ba898a69d8aed50e89894f23f69f165e3cb5252ca4225e36263898a2b98d6df72364602f3a7a02d8b2ce9e8cf626353986a22c49fda5909f163f4a36e908950a53b94fe53e8e823c2a2618aee0fa53c627f07b89d987fca763faa381840c1ee57c40f303c8a7a903602f29c8fde8cf5f3b03d9f395e3c0c247f94f95e2c97e704564f086a095590e20e53d51ef05ea1fd38cce0247b4e2738c8e2689f51ff0369509030cf9a47f80c288494f5030c0c247f8f9a2c5a42e53f40c380b91fe3e6a38a2c580c259096523e78fae3a0964e53ca3fe8d6877214d8dd21a094e63da8efe89840c347f8b1680b8a523e6a1a2281978e53c95123a0a2ca8d6a42290da38e1dc853652c86825398206030564347f978a5908b0e25ea3fd5e2d1fe29da02e3e6a1968408b0e5e2578f8aea02d5e2d78e3e7978990dd4fa47f8f9a908602f80b950989ee44e89e82618ffd1fe3e68b698f0c3060c0839980be02e47f59d712ba6794e3d4fa25394f547fd38e54191fe397a43547fd38e3e699d647f639b2c9a3fd7c9c21e09c579f3a68c863bd57973a68e965e5426f28a9f2603d83be09b579737ea39a37d51ff47f938f54195123e8950d47fd79e8f094f24e4938e47f97955e7e3c253c8fb25e763c35418f9a1dea3c290d5fd77f582f1553c05655364b7078887591add6a717847e765644f02087c98a3e5663968b1e950a28d07dc6ee07d64375428faa54463d325aa3658e3c282972a37701c82ad44bc79e44b62fb24f97a58b2d5123e7950d5e9cb162da579f0b996515e5d7965e98fc25e757973eb8fb25e562bb3eb951188ac08e20a80ce9258c7d410c47e0259042054902641e411f0af811e885c802062483f234883d87dc92e36461eb300a2f5857cebe20b8c7d853cc32025847e5346137094804e03460ef3098c76470a01612099b9824cc3231da5c2410608f46b8d7181ee016474901e1c88c7a17e80d181cc1a299f605f30c8096971601321090de03e5fdf81c91c57e7cc325345f6b01ba3857d8cc7a92580d17c3c1fa84d5e9b2ec8d4d72cc0de83d59933519991728ca7a8b25b5729e8e9e81e5b1b2fd87ae6bae38e0bc5a9701880f92a8e25628b4a93043a465242c90a5ce4a8f3ea8a4a2528a8e95a914245391964998b5a2a49ac52a3ca4a3a08aa22a3925560ecb22079a49d5a4df922d3803601096aa) (ReplayFast.packedGroup 6 0x1c0d2922d381a63ab821a3e18ede29d87013b7d2923e19aee08687be2d381a63ab92de1e5899e4ff94663a08fae7f6964e70593ce5aa93b21a085f628c8a6a29f919a3599446508926657e914e5189ae63b74f874a487be14093e62ea81a63ab821a2d38a769058bbe3aa8282086804200d82ca0b186fe06147bf4a487be1408f864ad52ab3a1820a45b49d382d85862744f871b8a4be01080364c949ef25192d51efd29214087be4f689ee14092921ef81a64b7821a8869f921a0814a3e193de2a393e93e1d29229f81a63ab96911efd2aa06992de1ef8f865058e824cb940e2be9a9e2818a624fb890282593a14cbcb1e96e4f871ef878e69a89051efc1a62d48eae1efa5ba3fb93224b193160698bbe3ab8b9a96e8e7a00492aa0698e2e4cc82e63e19a224cb4f8759392851efcb2a3e18b4e66181a64b78e824d087be50395c64cf93b91efd2aa4b781a629293423dc919681a87be281a20689453432ef81a63ab8b9a2d3998639e8b523fb8b2a4aa943e4fc943238b93324e9933f1bea21a24153334b78bb62ea84523598d927c1519b35986a23e447bf2ca87be3e1d41651092aa4b781a62928f7246791b22d399862059b3a7f693d51efcb2a2bb8aba4aa81a62928b4e4b78e8266187be4fc93f650389463dc8f02465919a4958f8680686824e8a26a98d47bf2d399860698e822bb8aba4aa8a4a4b787be51294323c089463dc95c6495919a4ea86828069db648c93891efc1a62d399867f68b4e3ab96aa08682e64d593324d085f61ef52ab0698eae51c81a63ea85024fa8f9a3f9525b8998f71468cb461e5899e2c49971069c1a64bfa7424c24edf6ab943527bc2e64cd49eb2518af627a89ee2d691a249641a73b781a64c241ab29e885d069c1a614092b64b592aa4c88fe24b789462d4878e4a49a0a681931669a8fa23c0a3ae06a973a4a88f8646552ab4b181a63a24edf4c281a64aa8ede4c581a668292913b7c1a63b792ab3a292c53b7c1a64a492162d492de4c88ede4aa9a061a1c6da08886853b7cfa22bea13e49a91a69568ede4b241a7485804200d81a6010803624192c61b8a4be4d18185485c5024ad4edf25d99393a3ce8e3ec8fbe51d4e8f4cf940d1c0dfda5aa41a7069964e061450314087012a6ce822928f0a3eaa39d1e8cf9e510450314092de2a687a23fa8b162da893e694941e20680124b2931657692d51f3cf9e51947a31e887ce6814a9b1e89a0a14048175148e2e51d47cf4c8850287f878e69a87a24b78e823c2827e1e387964bf80122928af23ea898a5c98a9a97d9a0a24f92d649793162ca88ea8068e2e48547a34a485021e8860e4b7899e01080362d3828283e8ede4d4936e20585360619f920b38a065979a9e5a98b2a1f3481783e82822d3860e26796a62c88b2a1f388161da47cf3a3935a4dc94663ed87cd4dcce823e795921ae926249a91b246993724f3831e4f2537327893723dc934e5db94454dcd3428739f214d6ce8e4f4946250f94761ac8faa0c747cf4f594664d694425148e8617e894638b87cd4dbc5022ed8baa3f58a9e364936e4dc53777739d9e1059ce14dcd9663f58026010a466986a68d4dbc5023f58b2e1e387964dba626662a68d4dbc5023f58026010a4663d88a9e2eaa0fa2ed8d9292885864db854637a536f009803603e8dde898535314080363fa93528e0536b5a99fa64d4ca0695a5327982818544dcaf20044edf3b78503140913688392fd2a5ca968d151374b1890614092c61e88a7e5a48e893d1ce2e3d14a971789549241c2e64a147031e89309140d2c614092ca1e887023e68fd269489064c28b162ef860e2ed8f229968b52009804601080362a5943e03693712a5cb162ef860e2ed8f22996a6ce4da937a7e8936d241cb162ef860e2ed8f229969a5225e81429ca913624193564d4a6ce4c94907198930a0b693764de99ae4db470390887028e292851c0e6562c587a24b7a5c28e08b6a281893e7e4814a4c28a561f78b3a1c089062a5886e51093ca3eba3711c0d14e499870166bc6924e656930869691140d2ca4bf85024b79eee4b187a22918f72465a06a4c287036b49321140d2d64bf8502010803606192c618382e63a282ce4a182821c082c5140d2c64bf85021838bb62ca8bbe3c8a65a3a245032ca92c67bb8d428f1850266b63c714c9e098b7dde278c84067b8450305099661838bb601083f22ca803636c8de23d4a65a060850213f83521c259af4bf92c63db82e666b81e24a161cf388878e50e8e2e50c9f6707ea41d7bbc7a25a2d2c65a29472515568b3f08fae519542738b93f52c2d68a1618b093d1cf46806a1cd507c78e1e48a6e25fa3c549dc4ee061497328d9f651e8d3221e892c649d89724a492a24d1cfe22a7527725c93464a4497349d8972681534749d92fe2ed92de1ae8f0a1838bbe6638f9a3f3831e3c892d62caa6593b7c21a5094973507934625c81e218380462ef859e15d826216285920e18ede1de497325c941d509c042)) (q (ReplayFast.packedGroup 6 0x17b42472668245153c67a4f5991e62f425b02480c9003c00e6869a4e1539a3a1cf85520e09932095825917bc9a22678bfa8e545531539a3a693841669b8bde0c69056427873e148454f1539a7e69385526a38746368943203085426a39a4e2b58ab269d8f6a3cd959d154c54e36d9a7d153c54e69b8c262f7800e686899a0de9932014a6c2419919231c8c763af880a20a9a868d39a5d153c00e0df9a19096d9320149a3a0c483aa1539a768fd841a418825a406808a032454f014899a2709a5e2fd8322418901a03588223709a65096c3120c5905e41590da4278602144859e114a261091c80a20a882e697a3ce699400f2668552153906240685ee697805e09185a6690830e003869664c824f02491f9003c24e15385ee697805e65b8ff669f800e091859e693905e43687420969a3a105846a1fa425b2b68a120b18ab227d825a86883926a38a0e27d9a6e3bd8ec2182425b1318766892424f15385ee697805e65b8096418901a47e9931091da4e15385ee697805e41790da414a0161d0824e181860266c8eae08e8256096824601c99321fb9a3a105867e19587ae69b46573c9831226889866a1858e3ce830e69d86962fe865665b49872ffa2591fbc7ae0e49a6d1ebd06244790528059922261a21e3ad808a026809603e903265b880a32086961ea87ee1eb424f1d0824d195c9a226780963fd834e69f8c228e546133ce950d17bd0664649062406899a01e85ee69ba55e9ba99322028052024825603445ef266807a30c8c7631c880a3afa34a6a1454f266854e2668551003c99a00385532fd8bea69789c269d400f003906e415899a153c3220c6805e69789c250c9a4d003da5616a899a003903e414854e887834e69b8b720c8805e0149a5e9579931153c99a00080920c8a6c264c8bf669ba55e697400f6939a5616a8a0e284833e17b8ada2b589a2269865615d9a42184854e154800e2e04697018899e269810e1a5543750c9a0210499d150cc4221029a7550bc9f6516542330e84fa87e8d71507e07240353ff23d84fa41e90260555217309805220b92154fac99a6f0467b3ab86794f9c036010817d19ec67a4f58faa3e798c14f7ca3a85053db25395fd247cb4a282891e2ba53d719e8fb23eb8fa664453d3048817d4f3d60a3e9960d4f2c2f22da9ea94f1c63e66853bb2078edd4ece60654e53ab2be8a4a81b93694e9ce2e8ef53a3597a21949dc10e24680b249d539311da6d54e2c05695c533f2c0933d3b7c05e3b7537b3f1a28d4dcc0de78f536f0179b194adcbe69b949732bd89712d9cbf64ad488b1018b65192c88a192536b3e7a2a14d6c4de6e8532f1e5932d248cad2248412f04ba3254d5c12e90e535369881a52c6d42e06947c32c687c14d0c0168aa4f5b1088f594cfca3e6ae533b480a2c14cdc99e5a953333e7945d4cbe64e06953273e8a629273cb1227352df1a997154adc05e1ec527b3a68c4a969522f1ce9fc5485e4d20c551b709480d1468cb2a2c8a0293b7cbf692a82f13b3c07a27088e293aa3852dacbea7c24b6711781025c049ef2d38aea28482c9264d22e52842672faa59903bca7e03b82651fac5124289fd246f9f0a2dca35d1c0c4e2974424f0938601140c32a7eb41a71fa85022649a062d9921669c89920a3870214081a64b7802601093164bf92d60048fb629289ee3dc91ce46581ba81a97aa2ae814690a92a298e93212d9e332485499314081a62d48026010899222580da05189df3e69989264c81a4b547eb4b1870214081a69b393151efd3923518aa51e9cb123c589cd1dfcb122da47031c085021df82e24bf477f1409a0a4b147039629215140c5021df92921ef93e62c582822d3899e5a987022818b651c0c5021df899e4a48b4e0a087be4f98b165a98fd24a4828214087be1df93e62c5899e2d396a606987024cd87a64f685fe4fa8fae9968efe7c686826b1926246c8a5a3a08ece388802601087cf9198f611e9d29214087be1df93e62c582822d3899e00d93691dfc7021ef92922d381a63b7934e6619462277a0fa83493ce2818e8617e9a9e511877e06e87ce909477f1ef8ede06992922d39986277a0d22819a9e511a0fa4f386e21c694621c0934e49e85024b7877e5eaa4ca85b943615294663e78e2e17e8a5a6cd8d563c08b022628e862ce954a6ae921e48887a64aaa01a1fa9c1a89a899246d49df3b787be4a48b4e661946206987024d38a5a3ab93fe9b785fe46893ce3a192b627794464c99549277cb4e66194621e38b222778e226ce932764394654add34e4f38e864ff85fe3aba6de51881ba90981fa51151a37f692913b7d2927f68edd453ce2e6cd4edf45392de06992921c08ede281829a4688b3a5d98eae1e38bbe2e680368e0941e6a78f9a3fa93ee39e93f64ce940e4f1981e6a58e2e88c9c09453c1a64a48ede281914e8e08de288d514f69497660a691a200980422c581468ee8bbe3ab8b9a39e970a18d97a13e1cf9e5054edf4a4804200da0960619aa9) (ReplayFast.packedGroup 4 0x18085866a19a4e0d39a3a2b58ab269d8f6e10786111cfc73e00399d218085866a1857a6908e026918ad62b6865a0d39a3a0c08a0e2848ab21eb838e0dd924664c9a1a169994a6068ffe3db907615485ee69f47af00399d21809a461619a8628389f61eb473f00399d21809a461619a8628389f61cf87af69b8ef23af800e67486026918ad62b6857a1969a422838a12078967a09599320dc9a1a17a85a6605473f00399d218085866a19a4e3ce9a763cc867f36f9a8d19eda6e6869a4600399d22838a1227d858615e9a863bc9a4217a8ebe1699771195c5ee11b994510cc99a28289f62178862234a3210d3c65664c800e674843216199b2013836e0e29a1a6919a6e0248c3219e9a5e20a91b6403a0160d385a615f9a4119ec09200399d216199b2013899a802880a15f91b65079a4110cc65600399d22668a0a27d9a8610c836e0e29a1a6919a6e2f58ebe19ea32280288d2218467b69b8c3264c809200399d2697882a31e91c2805834e169857a6904433691865664c99b2013800e674899a094836e0e29a1a69b809230c8bd63af8432697a00a2029f61195c00e0e199d1003c00e691460b30ca35d181cbde30c8c75180cada8c645ef11b88f9154cc46))))) (q (q (ReplayFast.packedGroup 3 0x266873e18489c26978bee09c866a09186960e3837265b9a6e686860a3af906e4758e39091c2fe00399d21809a461619a8664c867a69b84323af824607882565a5467b2b58ab200399d2180858619e8f6636f861119ec00e67486021619a861849a4619e8ebe3ae867e69b467b0bf873e693827219a860269181e209596c10bfda4e1cf827219a800e67486021619a8626686122709a5e2fb878215e9a4238082fe0c089a22678a0e27d8eae3bc8c8e38e83761548cba4849a1a69f8c3a2e242736918a1227d867a64c8272095947d19ec00e67486020e3837219e461300399d2) (ReplayFast.packedGroup 1 0xd085f203242ff118861d09cd11e47a91d295e8c75091e5f231d400f00399d20ca800e67486021619a8615e9a423809a46693834e68e8302)) (ReplayFast.packedGroup 0 0x10cc5a60d1434f)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,55399466),(4,108628),(8,53565603),(43,4439367835581750919),(48,45154860),(49,1182883855491456064026),(53,35452366857),(54,8812358572575),(58,78469),(59,13833189533829),(60,33474581125),(71,4294759101666768527),(73,14183504092806),(75,27702433451),(90,1182775522677467684920),(98,27694546063),(99,66450093),(100,29976239749),(105,105667),(106,8776878598490248),(109,12252775786643),(111,4060003876428070425),(112,34022458043),(116,65352339),(118,7507624615810182),(122,8878435615400493),(125,7507628783387807),(127,8914999500674182),(132,7189647026187674630),(137,1922197201079376878724),(138,24602290323),(145,22347949590600),(147,18149602497028),(150,18147182645764),(152,40183944),(153,20080728492553),(155,8707407369835161),(156,5858521841126117420),(157,4006951485453719178),(164,41756302),(165,27824827531),(167,49099411),(168,6838640511356036),(173,114353),(174,10066995192540174),(177,21381065870),(178,25543128214),(179,49888910),(180,25543126158),(181,13078081645710),(187,6605672568862),(188,39209687077),(190,20075361097253),(191,10492577332614666),(197,39203129860),(198,39217813541),(199,1182883748497923013679),(200,39217809924),(201,20080191621636),(204,13357128969893),(208,20210785996294),(209,20217230548007),(210,20217228447238),(211,1390811889125984011815940),(218,15829952974470),(237,6597182617747481127),(238,14311925762056),(239,32936921749),(240,20434174495),(241,10492234943715371),(242,10492233332577802),(243,21035958691349),(244,5372203513187933706),(246,10351223251426343),(247,14043917932164),(249,12805221734026),(250,16105367754923),(251,16103756617354),(252,16105367230090),(253,16105367754378),(268,10351222444547111),(284,16933634019990),(296,2787442124458158742030),(301,53310674981),(318,39489129999),(320,8883535525010068),(329,6415673745022600),(331,39338662956),(339,17350652952705),(340,16455825729186),(341,21043474884114),(342,13357122403989),(344,114368),(349,16655125669522),(360,4546426507119125),(363,9022546548644389),(370,25953136303),(371,5588936221332884502),(374,4041780437443705389),(375,2198916836179791387780),(376,195449),(377,24753937369160),(379,20218437193225),(384,108180),(385,24753123380773),(386,20217631886863),(389,8316592448919611),(390,174927),(392,23667756168),(402,31595798217),(403,13479879285156878),(405,3909869936594441),(407,17205419656858),(413,6768205708164639),(417,17137102843545),(419,12806291751487),(421,28362481289),(423,7893269438823967),(429,15421669438041),(432,8531072653024930),(448,32126883471),(456,20217230544393),(479,34426176208),(488,7191029551002188),(489,34016163501),(490,11406618723912196),(492,11406619798702596),(493,32805067465),(495,4620603083950178348),(496,1968278032465825703050),(497,16315023724741),(498,14595962014340),(499,17626207163524),(500,15696547383940),(501,25682597543),(504,66431689),(505,55915125),(510,15971962423431),(512,4294759446740548746),(513,8671741968469127),(515,34019309239),(517,8881056501002869),(518,59087553),(524,813190783305485917192),(527,31327619716),(534,15970888681608),(537,12530075127439),(540,16311526185131),(541,83604),(546,20493046666767),(548,16451657373322),(550,610339731838715503605279),(551,8177645701632135),(552,188197),(556,2328764795735250651284),(557,115393),(558,32002907853),(574,20218436406793),(576,1182883607762180018735),(577,26212352577),(578,1182883326286264049166),(579,600867545352616945155127),(580,605636407630738981682190),(583,8811239142405263),(584,16453804856975),(586,16383207118022),(587,14321487285390),(588,16383207117966),(589,16383207115918),(590,16383071587470),(601,4187377981426866377),(604,4511584128113225),(612,7895063665613336),(613,14183638325391),(621,11970670340647492),(622,11969020535539732),(623,11970670340647444),(624,62236869),(627,34022736557),(628,15147331848357),(629,127701),(630,16796599290004),(631,50682497),(632,15421656855129),(633,9023997977327673),(634,4511792034520653),(635,8811238468959898),(636,30244141100),(673,17063668138561),(674,25950248607),(675,2292092596138572814),(676,34019286660),(677,605618015212230605567544),(678,2292092597885236783),(679,34410421919),(680,595841864647958121852769412),(681,34426181819),(682,295536007888346133676176406),(683,16247773284397),(706,30254925989),(710,66427587),(716,4474832021276622895),(720,2310247731867973165),(726,12393708111573072),(727,17622442815696),(728,30256771280),(729,22276404709925),(730,20080728492548),(731,34425127632),(755,6768202503454263),(760,3736558744915471),(764,39222266389),(781,8527906587098770),(793,34021406387),(794,7753918981947034),(799,48349893192),(800,213845),(804,8530729728574626),(807,9024618755359906),(808,17626208512699),(809,12428896248059964),(813,17139119787144),(820,25953922713),(826,64073941),(830,8812479994763946),(832,27425592964),(835,1182883607760434654767),(844,8530935482505890),(854,25550476421),(856,7859334260808870),(861,25168269057070),(862,4041781533458072127),(863,8315629300906029),(898,17411173080749),(902,53565575),(905,572487392183160968086562),(908,2723006172064035399202),(911,4617890167421950501),(912,4566420599288202402),(914,31860293291),(915,8918513877615778),(916,1611509854265965989365822),(921,34425133797),(923,4511425704498383492),(925,30254930120),(930,26213925441),(931,17343530992225),(946,6904026559683809368),(947,8354667072948872),(948,33469329055),(951,5232362018853),(954,34425137384),(955,15348110280749),(958,27295046827),(967,2319560567163282093730),(975,8175923412948644),(976,13378874294458428),(977,310076433066993405409667644),(978,6849983777409644604),(979,4530145099213014178),(982,8245939535895077),(983,17626207213276),(984,34426185964),(988,12393708110519885),(991,7753916700240006),(992,23801659436),(993,6874164043772480),(994,6849983638756688443),(995,3138274755487652162116),(996,13449243307596862),(997,13449173917031486),(1010,34022474448),(1017,34410428063),(1020,66401428),(1021,3912342493732356),(1022,8178677569393288),(1024,64054435),(1025,208749),(1026,16240626391589),(1029,203529),(1030,207625),(1032,199439),(1033,207631),(1034,201493),(1035,204565),(1037,18151609471492),(1038,215833),(1040,3591766132923914),(1041,219935),(1042,2292093904227692564),(1043,207649),(1045,201509),(1046,59081375),(1050,151305),(1052,5318793986412412462),(1056,8812409389685402),(1057,17624997150333),(1059,7317582353863300647),(1061,217903),(1065,7335878509758284834),(1068,8918855859147930),(1069,203625),(1070,1108699751952572242988),(1071,201515),(1072,2051559161722549393579),(1073,2309849959598020439684),(1074,211767),(1075,5990697171964953),(1076,215863),(1077,151333),(1079,14045668520580),(1081,3826243866034473536),(1082,3681701507733946399),(1083,31860285611),(1084,4477021452532756),(1085,4041992640100859950),(1087,204607),(1088,208751),(1090,3681703570264342592),(1091,32125832847),(1093,201541),(1094,203589),(1095,207685),(1096,208709),(1097,7732335187937758230),(1099,3102076522762760),(1101,55624285),(1103,2069860798902623832630),(1104,211791),(1107,2292234987059063352),(1108,207697),(1110,196437),(1111,21381067406),(1112,11971017158466116),(1113,219989),(1114,2310319753499799065),(1115,7444104811786046486),(1116,7588219999861902358),(1117,7516303143849202714),(1118,7444245549811274778),(1119,6903813594526815258),(1120,7083676930625537058),(1121,3728498226572526126114),(1122,32123213455),(1123,2688657583737434167),(1124,208745),(1126,6886012573481468463),(1128,30659676804),(1129,220001),(1130,10492441102145579),(1131,199535),(1132,215929),(1134,201581),(1135,203559),(1138,16104159270543),(1139,4406374609231892),(1142,16448427742887),(1144,26737793322511),(1147,27832180383),(1148,25684435627),(1150,18149594631172),(1151,4473631351348942879),(1152,67238613),(1153,2338007312201352840354),(1154,1016519721563463126084),(1155,6838365632402564),(1157,2003299476452690441),(1158,15147331818117),(1161,15971963998916),(1162,25549431983),(1163,10704928842211884),(1164,6849983639559897645),(1165,17143951624328),(1166,25550483110),(1168,605636534121101682309176),(1172,6903672856501586966),(1173,605636479971047367548990),(1174,605460784626970627185226),(1179,67238649),(1181,32132910735),(1182,17625666899609),(1194,3811435706829984263705),(1197,11407237869474308),(1198,4620604808928789666),(1203,1182847685960446284344),(1207,6768205724679711),(1208,2310120247737564354731),(1209,27824829063),(1210,3500962348770598532),(1211,52769430),(1225,13378805574976060),(1227,27968494750),(1228,2292234987869616190),(1229,8881747069334682),(1230,17626197760712),(1231,2310249386641492024),(1232,15966583992455),(1233,33470897823),(1234,129729),(1236,31734471363),(1237,27291900075),(1238,16449637537418),(1239,15418966473280),(1240,7893273883738670),(1241,26267918565943),(1242,26267918594670),(1243,5782117832741),(1244,13629984676999),(1245,3753199043803634218),(1246,34022468258),(1247,20493313791503),(1248,34426189044),(1249,33484826825),(1250,7225763704841),(1251,7191378912387628),(1252,7259952758678031),(1253,17072528882296),(1254,2292234983697579068),(1256,25945780782),(1257,11971292707461705),(1258,2310320030672798288),(1260,8880641364999695),(1261,32935873173),(1262,3699935565600805),(1265,4006951489216804523),(1266,5268521353663760900),(1267,17350628012097),(1268,11980181675654),(1270,8741133568219721),(1271,11970670339856969),(1272,99006),(1273,26218151055),(1274,17209721459866),(1279,2002451335026054150),(1288,3912760047455759),(1289,3825926647516031552),(1291,17209454072986),(1293,8318034482592301),(1306,8883534312603777),(1308,17068653085281),(1319,4620071603609303087),(1332,2165429203027643910),(1344,4185333223974271023),(1349,55915158),(1355,10505161318356519),(1360,12531010440324),(1362,6777926045398510136),(1363,22279223282185),(1372,8776879538801800),(1387,8777841881485974),(1393,2291987043023356463),(1398,2256062974621686345),(1403,17416284381377),(1404,33476156052),(1405,785430559880025483278),(1415,6202638238507033),(1416,13455840109707326),(1421,15418160117344),(1424,30244114476),(1425,23395376777),(1427,25144671897),(1431,25954172462),(1435,12527377640984),(1437,32939022533),(1439,27426903684),(1440,17688741645454),(1441,59091661),(1442,17072546218113),(1443,16447756654218),(1451,8741145934869076),(1452,8313696806793753),(1460,16237696440345),(1463,6767929773030943),(1464,17072540680750),(1468,12814753958238252),(1469,2310249455769659924),(1472,10492439491008010),(1474,49897537),(1475,21041730053650),(1476,3681492463885779519),(1479,2310249382204698132),(1480,17350658479828),(1481,605636407174237379393055),(1482,1958964517782580133918),(1484,8385998717784711),(1486,24206461151824),(1487,3465319681634631223),(1492,25952084143),(1497,59093197),(1498,1802990509167485956),(1502,16036111404687),(1503,16455154098312),(1504,6777820214174445081),(1506,59091657),(1507,26334344288841),(1508,3736100264967216262),(1509,1211226897444379904532642),(1510,14321486208139),(1511,34425130712),(1512,64054445),(1513,67224272),(1514,57767572),(1515,50683967),(1517,7473132550814789),(1518,2538022349574662),(1521,188265),(1529,4475465347226697774),(1532,81492),(1539,4229353912158724),(1548,17351061132474),(1550,55918233),(1559,59087001),(1566,59081389),(1573,8880231465402952),(1574,8881056099123796),(1578,25952083629),(1579,23381431069204),(1581,34022485193),(1582,14113043211438),(1588,34426181787),(1589,43646994948),(1593,34425131207),(1598,17140997254809),(1599,23384653361749),(1609,25010198699),(1610,17140733544596),(1611,35593931268),(1613,33476151444),(1619,8811378329097375),(1620,29583837337),(1621,62217387),(1626,9022547363430445),(1630,4510367900752231578),(1631,8916931445363899),(1634,67207853),(1635,131265),(1636,17626200897197),(1638,4259643996797229732),(1645,15347968708743),(1646,20217631100425),(1649,16247771650597),(1651,65631907),(1653,12805624387215),(1655,33470893192),(1656,66450113),(1657,39607098412),(1660,16309646347919),(1661,8425033529646728),(1662,27690344070),(1663,4511425704498366509),(1665,30115967007),(1667,605636461217432907840571),(1671,34011449019),(1672,57767577),(1675,66443477),(1677,3507191623460580272700),(1679,29583836825),(1682,49114799),(1684,59091651),(1686,4294230028402379918),(1690,55937177),(1692,55932569),(1694,27423741060),(1696,65367705),(1698,65372848),(1700,34426188524),(1701,26883461766),(1706,25140472974),(1708,22860613667),(1709,8883534853916820),(1713,13449243308651070),(1714,8601232952322093),(1716,26267917517371),(1721,22967089928777),(1722,43638872101),(1723,25953123993),(1724,27017947271),(1726,17418830582468),(1741,2292234987870138424),(1742,6777925769841639991),(1743,15418974089240),(1744,23376050819604),(1749,34425115319),(1750,48062111),(1756,49903267),(1759,11979644804746),(1761,59091573),(1762,19899906073),(1763,4511425704497862283),(1764,29173310630),(1771,156453),(1774,26946637683756),(1778,62223531),(1780,4564833516650312836),(1782,20281911675908),(1783,16311525660298),(1792,32123213479),(1793,25146777261),(1795,55939717),(1796,59091664),(1798,6849983777411741756),(1799,1173624208233972661308),(1808,4257390680574286350),(1830,3176525669672703001),(1832,9024341595752584),(1834,4402422453604756033),(1835,7335878853892539431),(1836,78471),(1841,31998186126),(1854,8316592178887725),(1856,8174891812573229),(1904,9023439901847597),(1922,34405941313),(1933,33065617046),(1938,2365586929557300343344),(1945,103065),(1953,31998188174),(1958,8883192468707500),(1982,1211124733666630624385583),(1986,20079520532996),(1987,32805066917),(1988,4511425704498387076),(1989,66450145),(1990,49888918),(1991,17072545414264),(1992,13238136269205017),(1993,29031207047),(1994,25550470806),(1995,27970078856),(1996,12885122159762475),(1997,12815647311419435),(1998,33472983702),(1999,12806293366930),(2000,16247378778820),(2001,17418838718651),(2002,27835850399),(2003,1182883714620425795128),(2004,7519155002404807706),(2005,60901000),(2006,17271987721866),(2007,11687544483519044),(2009,64072388),(2010,16313948932745),(2011,13353362459780),(2012,8425243860378778),(2013,29039080084),(2014,13839371951271),(2015,6838846670838916),(2016,8847113526539938),(2017,2125489689979423114394),(2018,2365440418530687476269),(2019,16311526184591),(2020,41757838),(2021,15489719176334),(2022,65389276),(2023,4229353629568518),(2025,34016178369),(2026,13449243308358715),(2028,2309849960699147671194),(2029,13765120655897),(2030,23380216818244),(2031,109210),(2032,26268053304887),(2034,196477),(2035,27295045803),(2036,203557),(2037,49007581221),(2038,49114783),(2039,48470706692),(2040,33888783034),(2041,8177095005516424),(2042,215893),(2043,33461973652),(2044,109243),(2045,199467),(2046,201523),(2047,156455),(2048,65389249),(2049,8354875116201114),(2050,28506688165),(2051,27432946341),(2052,7367579016694916),(2053,199463),(2054,213885),(2055,8177645703238280),(2056,187185),(2057,15421268400201),(2058,15696548432516),(2059,65389239),(2060,6836921314907270),(2061,59078292),(2062,2292234641039718455),(2063,1192226407964822465501338),(2064,39611032110),(2065,4241209726855632538),(2066,13449243308617247),(2067,55915673),(2068,57750681),(2069,13449243308622391),(2070,16930541760150),(2071,3701240692755983),(2072,34426189005),(2073,34426165947),(2074,211839),(2077,17137233380505),(2078,257834140663280590942507838475268),(2079,34425138377),(2080,59061396),(2081,33468265108),(2082,25952075418),(2083,13694362858331182),(2084,3701240691969551),(2085,25144671894),(2086,34426189036),(2087,34021153467),(2088,25550483114),(2089,8777776389260450),(2090,17626208790753),(2091,3534680502528812543513),(2092,27425327748),(2094,16796599294612),(2095,4293623424367744527),(2096,34426185915),(2097,8777913827689634),(2098,4617890172271352362),(2099,34022468244),(2100,25953123990),(2101,33202468511),(2102,16794985269908),(2103,65389261),(2104,8883537143519956),(2105,102041),(2106,8388131031955086),(2107,2003299475244469769),(2108,566865534806481813436712090),(2109,78472),(2110,50687647),(2111,25953136304),(2112,33476156057),(2113,17625667169945),(2114,17273598859435),(2115,66401433),(2116,57750549),(2117,34418833609),(2118,64072345),(2119,7444104398663094806),(2120,7613112775422614),(2121,57753241),(2122,14664681468548),(2123,66418324),(2124,66418329),(2125,9293629689696774),(2126,27425576073),(2127,13449243309403679),(2129,213819),(2130,27017948308),(2131,4229353628782095),(2132,52769428),(2133,32798240409),(2134,16452052139151),(2135,12674428244881929),(2136,59076249),(2137,32936923333),(2138,8811378329097365),(2140,3534680502528814912022),(2141,55930521),(2142,34410429615),(2143,6903389177123722254),(2144,6849983638754591291),(2145,17625670340312),(2146,66437833),(2147,31198634150),(2148,17626202193561),(2149,34418833561),(2150,26749511816),(2151,11979542804607061),(2152,34418833624),(2153,14389265904260),(2154,28641955993),(2155,34426188520),(2156,25543128217),(2157,1182883750150548782136),(2158,8918308121838754),(2159,620167079206041196209210530),(2160,23380216818196),(2161,34021169307),(2162,8918925657080994),(2164,2292234987866716216),(2165,59078297),(2166,6795940444041689148),(2167,195413),(2168,16930138055839),(2169,3509375628418902964284),(2170,31326310597),(2171,8883536061876372),(2172,5588619561984085017),(2173,2208609392785905769614),(2174,188199),(2176,17419512441033),(2178,12599194104974),(2179,115401),(2180,67224265),(2181,4294759099380866698),(2182,49888921),(2183,20217633197574),(2184,23932512403),(2185,4403828864796645421),(2186,4229349460677124),(2187,3522841843616260),(2189,59093200),(2190,16383207119558),(2191,16863704746628),(2192,8883537140631764),(2193,56966798),(2195,13449243309407287),(2196,26267918594622),(2197,6836922120737924),(2198,8883537143515285),(2199,2092772303757417028),(2203,33479309520),(2204,65389264),(2205,4511883240118262426),(2206,14595962014361),(2207,33476151449),(2208,1108862022625356973090),(2209,11757088458445326),(2210,14113577714841),(2212,27836125838),(2213,13449173777284155),(2214,14045661966473),(2215,1182883750152150728217),(2217,187241),(2219,23395376774),(2220,31595798214),(2221,2236207380934359090338),(2222,66437785),(2223,27836125871),(2225,1182883853432964804127),(2226,34425122999),(2227,13449243309436014),(2228,16314612651140),(2229,612804715951486085588665498),(2230,13764333998724),(2231,4620001647718856749),(2232,13770376155782),(2233,16800081865892),(2234,27425578628),(2235,27824827527),(2236,4437992890372270728),(2237,30655221957),(2238,67224145),(2239,1155123525211240034841),(2240,4511425704498387093),(2241,31455795371),(2242,29045396121),(2243,17347414390849),(2244,8176541885345924),(2245,13483597802805780),(2247,41759374),(2248,28507736741),(2250,13378874284209709),(2251,7226149638835332),(2252,53835417),(2253,3500961729889246852),(2254,67236596),(2255,34425138392),(2256,34425138329),(2257,3507191623387966636603),(2258,16864778488452),(2259,32939020485),(2260,34425090708),(2261,28507738309),(2262,2208537054542600690842),(2263,20217229233679),(2264,6903811391202546714),(2265,16383207118025),(2266,8706511870202504),(2267,3735749041336172175),(2268,605635974511324186832409),(2269,57750661),(2270,8883536732972180),(2271,9024613790093509),(2272,67224280),(2273,16313948932740),(2274,67224217),(2275,15145710468758),(2276,22347263265284),(2278,34011454148),(2280,66437839),(2281,29175936695),(2282,16384415342282),(2283,34410428079),(2284,1196810279327674068981914),(2285,17626202222800),(2288,60907683),(2290,31452649643),(2292,31998186697),(2293,17622441763019),(2294,9023172426686639),(2295,8388132652801695),(2296,34426180325),(2297,3500820990655270020),(2298,13764332950150),(2299,2292234984105475128),(2300,4041639283470139961),(2301,39220169225),(2302,8881057728362565),(2303,2309849960703845282948),(2304,14327544116451372),(2305,4620075390449327758),(2306,52784793),(2307,29045396104),(2308,156459),(2310,2310319755110411801),(2312,67224269),(2313,2310249386641485844),(2315,34418833615),(2316,10488935200347663),(2317,2292234983696790041),(2319,4403832713893959722),(2320,4257602202076471341),(2321,17072536498296),(2322,15417622195808),(2323,17281662946454),(2324,47772279),(2325,6147422235541944380),(2326,14595962014384),(2327,7332601490144943),(2328,6795940444041697372),(2329,34019284100),(2330,3176526907431739439),(2331,27422297957380),(2332,14250881662618),(2333,605636407631978352910398),(2334,26883464841),(2335,20218436406790),(2336,3501596766979822724),(2337,17411578094746),(2338,59087513),(2339,2069500231590309035551),(2340,67207870),(2341,185097),(2342,1895107531062381572),(2343,57753236),(2344,66403988),(2345,25953123987),(2347,5588936221332890646),(2348,49888915),(2349,83609),(2350,15969947823752),(2352,605636407174237379394619),(2353,17618139177119),(2354,53821076),(2355,185125),(2357,27694538374),(2358,6849983638758520891),(2359,17623244955823),(2360,8354456611145864),(2361,17625668769968),(2363,6777925770114269721),(2364,127681),(2365,55915144),(2366,8671741968485551),(2367,14871377054856),(2369,55932564),(2370,9024616474710704),(2371,9023448244117647),(2372,1211106722651470253088911),(2374,3735817413582200452),(2375,12393708110518857),(2376,12393708110520397),(2377,67224277),(2378,6836921314120841),(2379,16448964613799),(2380,11978432910473),(2381,15418168782906),(2382,7516303142908893722),(2383,32123738283),(2384,34426178245),(2385,4439684908055109270),(2386,23395376773),(2387,31326309001),(2388,31455796395),(2389,12393711870980176),(2390,12393708111568457),(2391,31328406153),(2392,31058927306),(2393,34022468292),(2395,6886012574018337839),(2397,22343495977988),(2398,25028546304044),(2399,31998188233),(2400,7015974850063),(2401,7508316108960388),(2403,8917963847602824),(2404,14389802781321),(2405,10316525698324524),(2406,20079520533001),(2407,16103487917711),(2408,4617465059608910379),(2410,605636534014242895994942),(2411,32941099674),(2412,3733948076152335),(2413,29574908570),(2415,14177456166025),(2418,16245767640260),(2419,4620463863532455074),(2421,109215),(2422,53561994),(2423,93843),(2424,7634450140687),(2425,16386965476016),(2426,12528191062582),(2427,14504770435850317),(2428,185157),(2429,13449243308357151),(2430,1895107531615799812),(2431,1804118820292660228),(2432,16387099433670),(2434,50691247),(2435,2032878054890896442522),(2436,31730014915),(2437,12428548212038212),(2439,104084),(2440,16383207119502),(2443,4403828865601927213),(2444,6849983639568040508),(2447,46750356),(2448,53565093),(2449,33470905520),(2450,6777925770117415449),(2452,52769415),(2454,33612203679),(2455,34426188475),(2456,34022437505),(2458,17273598334602),(2459,59063956),(2460,45170329),(2461,12673878489058825),(2462,12805221734031),(2464,8178604278111396),(2465,27694540431),(2466,16386830994574),(2467,53577388),(2468,4618591518413066812),(2469,15418977703961),(2470,18973426985476),(2473,15420593617996),(2474,66403993),(2475,27694538377),(2477,30256766657),(2480,39219120644),(2481,15418966450752),(2482,33881653881),(2483,16808968735),(2484,2256065247200976952),(2486,4548369567645762094),(2488,11829587775361039),(2491,8246431608559242),(2492,2001853407806115343),(2493,25549422234),(2494,4367839246761165986),(2500,8808967501069978),(2501,4620001234596689965),(2502,49901215),(2503,25146769049),(2506,59089049),(2507,65352342),(2508,65355417),(2512,127713)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33112,get4 s33112 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33112 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a9ee61879d8d816c46e7635e3f9a49ed5621c7067a78d7a1aa9e3e5f657ff47c9de11aad88661186aa5ff46776638675645d4c2547814e563572b63c80da645467719d8b16883a5267e6a3567ad9fae43ad0ea5ca5faf949a3567ada38a817a05919ddfae19d9a5f65190d919dda5e19d9735640c1e243658eb549814e57058db63a99021e798d981bdfa257f46771c286767a7605f0b69fdd43ad0ea566605b53280121e794c57f7d4a603694957f1c37a7634b83115845e1188b817ebd4d67c79fa303695c97d8d52e7635f071a494bd7bbc44e6669e9b3bea0455cbccf23c84f473a08f023d1572b5ca972d7a3c3fa7d18f6e99a8d7d220c8827f3a6ee65c5e6b018a3112e5cb967a65e5b1b1a24d78fc6ba1b198113a8cf023c1988d15ccea215ca1e16abcfd6662447325a9aae11c491335989116a2c6ee91c817a83a56eb1509a891d9c766781469f1a796ea5d75db70ca853e0e74b837b98b827224ed73a185f63b55d9f0dd8ded741ddd27a3847a7605cff2c98d428e6a57e8d38f6d73ac33e0e65ccf3519f45727ccce0248c3a120834a87e8d6d705cebe7885c0b82ea00d1dfcfd225e877d6fedcae41f5bc32fd83212a5c5f62a55ba3914a40a56f5b6701ea1a52a5cb022a543b730e83b5177d00a17759673f599654eacbd25bc4fb73ed93a96c6cb026c6554328fa3ed4adc792550432701483252b1c0564ad483f01e883d192c96a19249232b189216d1db721565b3f0a3a3b12a5cfba2a550c70169fdd287ca1e431584b11aa6f14aecfc64ae52ab29692a935ed84a35e5b1b3eea345410c1024105aeb2f7a05d047cae204755db25095d94bac30a4ba5abb52aa6ce51e5aaf2888ea28ad5a9f23d9a8f12694215e3cd665e3919915ac56a8885a6f2d28ea69515a3b21b9a6d550cb9a2ef9a39197c65e0e98c9a5505a871e487966475a7f79e9dba1239c6d69de526004423708d835e17a5a6f250a285699e3c21b084ea8635a5f1c2868e7a75907829a339626da5e6268fa66414f5f3f1926d2c7ca2a4e14083959878e8338e5a2c78f5e020a4e5698ce9a8319f8289d55c7359978e95b49eb35989ea5715a5f6269909687ccae6878ef1695e5523235a4f24b81a520cca3a2508831691c75679a4a7f29fa309690e0c697359333a68e9634c56eb1a886a65ba56db1a896d909bca2232b993209b5a3b1b087968f781a557dc7de25095f5687ce9a661c53e66152073f18ae63c382c64818a0628a8ee5686ccaa29e9225612c6a21a497bd5b7d84a5b75a0b5848fbe581584b3e98fb261056df6128fbe61156db1c6869a5b796d95e8c32a5e8a19e162546795b946649746ff1bfa6f526fe45626f59d33a786f2088a059670de9e1ca9e7d66cd536143950966bdc5e82f9d95668c8c22358ae916ede5a75c85ba79a42970a5817201247a73c987a627c473f1cf844d661ccae0caa681343ce9234359732b78ae2194596f2ad8ade3d9596732c8546942464f09f8f0a1af864d514c9628e6a54251754331b69431513d4525138049652e1ca818594732ba10564ecd2e9be593325d80f632d59236558e3d647c93a069590f25da5e557bcb1257b585704b93c551bcfb23f0946d049c0b62828aea24781252d9daea2d958533908f61613ddba11f9c6d601d89a62c57f75fd8fc23ec98055fdd7fe3eb97f55a9d8566138faa61456972af86594ddd3765a9840a5a556a75a99d25630cf1615f8659020cd36350a5668318082880a38562fc46a8108609607c052606c09230ca499605dbc61029bb15f1dca60ff9c9d5dcc9fe2808c5d5dbddda11d9c4d5c5cf1619656af015a2295aacb722dd8d715a9d3761009cfd5a5ddce0ff9e1d38fe0ca38fa5a278c4e3f38f8402743500b1e4879624a81a535fcd7e4029696100841e73a56977418412733500b35f900a108a4415a4c11659edbca99a8f6957ec92a564d18a363935624b55433228bc9534c1169bb53df2bf93dd51dc05e2fd8ff5311cdf23118df91b0cd8e06986c1519cb3a94e5463322a1c9517cade958a1c9516c46a75854478cd9f7d04ac3e699e812a0b154432e3a24150fc53a1da54338e9822284892393e5c58a7cf82ae00b9541193c92a24b8d52052864e3e5541f94a8261243c69a24353d7597a1b14e0cb023c08fa617f8e8238ba1da55252472cb9f45484c282895a2ee07f51eb39391d7872938146dca0e7dca0c5443c96e89c50db6cf90da0b982da53550db56582de530491b138809e246906b048818540fcdae36e886140cc0ca41a88f93ffc07a4684eb7101845e222a4121464e3b8ea8b61278d6ae2788a3629096b5323c44e35f80c131edbfa6ff8f2e6fc4bd72f48cbe31c97c635b4b8b0258c3211a94d12e0d10e763499f11f848e7624987304a4e11fbda1e06947eb136a6791ebc4d299e473f1668f5687b434711b834519fc47614646136709b6626c9b45119c46e18443db11983d919ecc262f58ebe31c461f31584ea0da4613169834730e8345) (ReplayFast.packedGroup 6 0x6c99b2e24f88422139eb67b5805e0bc936e417906628d973a40b900646491964678c7631f91b22df8c2a30b8d1a45b91ce552824206681c50eddee278c9d3a10683b67b18dfa2fa8c629539eb60bc88a64198ede2d990062918af23498cae5738f4657543b72d489827b8806278c9d3a23b83b644f9eb6437a31144fdee278c9d3a1068bea35ac05e35a43b7106a54e36a9eb67b982f232f905246b83b6300c3827634ac70588c024619bfe2d49ee22b1880a0e29ed62f4844201d967e0519de20439c8a0dba0927634ac78039eb60e29ed62f4844201d967e0519de20438cca722808e44f8ac67b1513f2608dba44f88ee7b991c2309848e82351874618c015afcb2e2a996912b1e00e0ba9eb6015a5762b156bb7b89ed62f49e3201d810e05184367788cca5a39d8e49d8de95a3c45630c8c76464908d461de3201d9ee24f7918672253df043a5d94e8c8a656952ef0249bda17b51873ada0b27784f2b17ba1fa0ed4c036ff81623008f29431c2560354f2b74e9ee278c841a2fa805235ade0a88b4c037b89d3a300840e77881160fe968e7b98bea6ff8d6a2028f2a7b1967e01c807a7309eb63779ed643185e53cac80a1039de204583fa5a39ee62fa805224f8f2a722808e033900e407a01646484fa1799d8e0df9ed53cac1165a391ca12b8cf68d9899535adee22fa8d6a7b1967e01c807a7309eb6431913d3acd0568fd4d6b045968e35a9eb601e967d35ac2ea7b8893e2b19122379901e59f92ee01c9cc1300dd3a2fa9bfe3009ec60999186414906620f807a46b90064649ed659f9de235a880a1798dba7b94d6b3329ec62d4a23e2609eea36e88ee7cd9ee62be8f2a30985e67cc8c7235a8a461228eb249552ef0df9d8e79f809284d51877ad9ec66ff8bea0bc9066464913f3778dba7b59ee620a85e5300dd3a44f9eb624f9bfe0148266418906640691924618c023059ed67baa15e79f518701e9bfe8bda02a2028a62033808a02380927229d8e0df84ba807a4d544fdd3a2fa9bfe014a3922b143cb43a851a428909a42d9ff60f28b762df8c7543ac4560dc9d8d430c42a12b812209d504f42d8b831798a9f3679ee5203c81e1ea46770e3a50d0f1cc0e8bd42eb20b88227b5a1ea7ad426f20283920de9ed61819d8d058c26e2c581620a39b2a6cc82ea14c877a19d8a9e53c880e8b78e3e80183c601d8c126f48d4d203c53278c877a53c8b827b89b326ca8b1620383e20c2a1168e2828e8a6a68e4138d4e3c5a0c22ba8652385812e86e8c8a8f6504f0f7807a3269ed69a495852e0c41a74e80760f743c72c5828e6ca9b32801860e20383c63048d4e630a0c10f1dde278c845274e8e3e27c8f263538c0e7ad82f24149ff690c83c5203c4da137985625ba4051a7c10e72242eb0ba8b166ca9b3243a86762e0877a1a794f225b8b5e27f880e8ac9b3e4138d4e3268c1237da53e38f504f8b7959237c480f0a39b2a6cc90c28b78e3e1c4a006304880e3534b8319d90ea78c8b166ca9b322e090c26704b8319d90ea78c82ea2c5828e6ca9b327788b82143a2de38f94b6549a00630480da353a65e66c4b835398b8252c94fa80b80da66c46772c5a1160ba8676662904d43ac2ea1518676884904d0f1dc8a0f184f23339ee5413cb16949a1a28d58a7243a9eb52a7c16219d826d29bc3860e29e3d1a7c18a6459c8919dc2ea2c5a2128688a727eb42eb8e28b160a39b2a6cca3825e98a0629b82ae7ca9aaa825810e01ca2da051896e14f818661580b276d832a370844d09bc26e0589fda09b81623f9959609b81620baa73279fa33a388a65e1cb955217c96be5a696ba3a48b0670742eb09b81620a39e7e0ba821a81392ee89e9eb61a785f6636426f09b8161026cc4202683490bbc60a76342eb8fc96b617c983d09bd4d619d90da0baa06e8cea34209ba1aa9169eb678282ed1a7d82e44f982519dc77a0bac5320ba44c332093dd0bac5460ba8682436828e6ca9b3281384c26979f1e7e897365d797564e6975a2cb8f1684b99928c044c315187120ba42ef62798b21e798910bade9e0ba869e92398c50bac69e5cd416319d82b20a081628e097a62c5a38a8838a06297896e0ab9f1a7e4a35604380728b681466ff83fa0ba845213c84c21399ee678c9d8e67985ed0bac2ae01ca2da93580b276382ea7829bfe7ad8dde36e91f27b59ee6778a6922f6a0ed0bac3fa14f82ee78c416319d97fe6d697fe19d81620ba94a255485f279f42eb2a79595058c6765ff82820ac823a886a31e81384e6058817a05b84f21369d8e0699ee677882f630e8cce4e892fa57292f6554960600482ea2bfa032413a49e2cb9602461a0394e8c6765ff84524e89595621c3fa05157ff19d97fe7829f8d5ffc676621a0fa54c9f8e35e9e9e55d960665194a25ff83b214fa695651c282813994600495fe4e6a10e5805f8f621a0fa5655887621a07278c87765978b82778a05e7e3870237a9ee65dea059817dc8a8179f9181cc546621605f08b8476)) (q (ReplayFast.packedGroup 6 0x7788cca1158d1e47791e67fd9fd25c080062da41630589189066c46a960851a808a579042c41a2fa96f211b91de479a0167f4a47e0008b69041c382033409b7b89e3274e841a2fa80ce03f88966c99b2e01888d27ad805e0269ed62da8ede2d990524179066202a01640b900646493aa95e8d263479ee631c8b023328cc23319de268d891a48f924e722917a459860a62b9d8e06781c6029823a03e409b74e805e7b89e321068bea6c99b2e31883827638b6a3b78b66414906628ea0167fd90065bc9ee60429de21159702026800a0419e7d042c93e02f9b266cb81162469c8a11a80968d7809a0d08c3e20d912a45b85c216f9e9e4d69e61033c0fe6ff819a04281da7b188962389eb620880ce7b5954e4e2911e4748c7e79f89e6094858673040cf015837679f9d8e02480ce403901280591161ea8b722fb87227ba85a615f9e610ccc34a1159de1076c8da03f410b7b8819a78c810a0fea2de045834e6ff83b67b180fe2259b2a6cc9ee64028cbe07688de23183c67b58bd220b85e647091d2805915217ba6e27639c8a21987ae4f183310f1db2a6cc837676385ee11b8f2a80588f64269c8a14799c24f187e90edc11603f88d20769ee60d3ccee94f9c020fc84de7639e9e85e9e7e48e99c216a9545076deb62f99bfe03f88960769ed60bee6920bad54e09ce5f217941db32f80562f9878203f88960dd9e7e76382f617b8c3a11b906e41f90a646e902a445910234587aa1ec8d6e38a88262c09eea26f857e094a69a798410b7b881da0588df237e819a78c837609b9d8e0429de23ad84560ba9c89076dee20669bfe03f88962349eb62f981620769ed69a4827255341db78c9ee20769ee62349eb6015837679f9d8e024810a7788cca115826e0ba9c8a222a5b2478908a40391be0d342eb13c94e509bde32670876e53c410b0458cee94f83f2137a3ae67094f1041ccca2f9905241890668059ff644790060d0970246a87b234885b616c81060428b023c18aa9076c8d27ad8be622596f247791e6805911a17b954e76383767b5419b6ff80fe0669d3a014889623688e27b19eb62fd88223b787aa0fe8e3e448901e40d80ce722809267c9d8d066c0fe2259e327b89d3a2fa841a6ff80522da906640196f27b990564278d1e1468cca1149de2050a53d058c14203fc16203f8199055c38674e40ff03f844609b8062051810e59f9de20558da27b19c8a7b988f6333848e5089fc5055cdd203fc26e076844a0e39ed60dc9d8e30c8c120c09e320188b5282ca68e0519de203f810e1159c8a182809641e907e8059026440909a0ba9ec637d8cd641081561478d4e23b894667091ea63a8ba669942eb0e39ed69648d9e7ad9ee62f69f3282488ee80941db09b82ea7b180620768d020518e3e043811a4e394fa251a29253f41db09b82ea7b19d3a78c80620fe843e04c9de20f19ed62f782fa20283b67ad878e2708c0e46883ca0769d8d0f2c4560f241db0c180a67db81da0ab43cb2f78c3218191c2471a016415834a0009f090edcd6a78c42fb2f780627daa4667ad805e20782fa4db83b641989aa11691928fea22e31f939a56f43c710f9de20fea54e7ad82ee3659ee50edc52e0be42ef0be90528059ff654b8c010badd3a78c80622d482ee34082e90bbcb5210f82eb7788a9e3709ed62f782ea20288421799eb647190560be42eb1188dc27b589827da88ee7ad9f3222882f909bc26e11182ea0db8da23749ec67b99d8e01da0b20519de2527810e3339c8a23d94210badd3a0bb9ed62f782ea7b19bfe09b84466ca9b329a380220ed885a01e8c0e3b391a27c487f6336a1ca35343b720b8da27b98c2631d91d240680d615182e656142ef371826d0bacdd209bcb5209b8c1201d844a0c09e326ffa0b29a38146778828a0439c8a11782ee7b182ea7b58df620b8cd6353a58e47a8d8a54842eb78c807682c9de211281460439c8a11783763658cb213f82ea54842ef1179bfe3049b2a6cc8d9e3709ee67b582ee20282fe7ada32246887e280f42ff0158bda40da49617942ef80389827ada69223b8bda41391f67cc426f6ff826e0ea8cb22fe9e327b19d3a87a82ea3659eb67b982ee0fe8e3e34081163389bde01ca12e35342ef2fda59a5ee94f6414800a10f9ff60bf9de109bdbfe74e80523709ed62f7826e20283222f790664648b8109bdd3a2f79bfe78c80523679ee60f19eb69a485e647091c6474a016415901a0bc90360fe8e3e72299f217b9d8d066c1622b1819a0e19d3a7b8806259f9de210382ee0ed806259f9de21038bea09b91c641583190eddec614f938d0bbc06259f9de21038cca3779ed636e9ee6309806259f9de20de853e76381462f8869d066cac6058819a2d482ee0e38df90bbde32018a0b2778a2de0bb880a21396ba7b59c8a04083c90bbc06282c9de278c9ee22608676722838e2229ed642291be0dc82ed066dee278c9d3a1068ac605883b6202819a7b18b7e7ada54e37e4b7f2298edd066c80a1068bea) (ReplayFast.packedGroup 6 0x42785ee19f922e09184b26c29b127619e9212dc44613493c60af9eed12ccbea5bc40ff03f80be0ea42ff20a82fd111c4d26df40ff03f8df110ac80a208a1ea7aa43cb2299e19066deda74c8bea01481990f1c19607143b77b6841a74c40ff03f833e02f83950d3cc3a11484da23e907273e43430c29f8299a4333805909a1d7851d0bbc0c232382ee7b685ee11b8f2a41f8cba44083ee35d84da3de9cf90bbc41a74c8cbe3ca424f3468d6e3e9851505fc24e7324107872a09903fc09a04182ee732883e748805674c9cf632380fe70f9d16023817d0bbc09a04180c2093809a0308c8e03f82520bb9e26781808e01482560328eb240442ef0238052030841a79d9eda05fc75611d817e1474253717841a71f40ff1eb8aa603f424f75a841a76140ff3408cae1348866265a54a25b80fe153424771d9c8271f8bf65bc41db0bc9bae48b410b7899e2a78b8cbe3cb8d19041c3fa026810675a9cca7618266415909e1d78521041c3fa20f809a041810a73d9d2274c9d1670f805619f808e05fd0a240591f9042c3fa05f80527aa9e6e7868bea042417f0fe82f2418901a2fd805205f808e03281da0959e05076c2f2415909e2fd805219f819b88b875679e417f01483fa71b9c5e042c75688b41073268cae32283fa0268c8e04584d202c977a935817e033c96e0338cf203fa09a15340ff1ba876d033c30a95486f615c876e2f2854e51c87bd026c09a033810603f83866ff8896238838a7ad9ed60db8a6e2f680565539d8e79f911244791220248c3281e4107033809a03f81066ff9d3a2389eb62fd805e0e49ed66358251041dd3a03380fe0429d8e0419ec6024805222588e27ad8bf6208a5fd042dd3a01480ce02680fe0df9ed6094911e418a6c1041c1da033c10602680fe7b880ce7b5810a74e82ee0429d3a0db9d8e36e9ec679f809230ca67620b91c2474a016406872284d85a6730857a798410b2258156778840e3328bd234784b647940cf041809a0339d8e7b8838a74e8156778840e2fa838a74e9e7e04280529669062406824d055c4b233b8161041c09a03f9ee6041819a0e181567b58c266ff88962389eb69a48bda091954d094cbde22588da2389ec67ad805e203419b7b981567b58c2674e8bde04180fe22588da2389ec67ad805e207a5f9055c09a37181077b9809a03f9ee204182520669de21038155066c3860fe9ee232f9b2a6cc9d3a2fa81162ca827612b84a67229d8e0669eb60bec05e3fd425304183fa7b99ee202680fe2259bfe0be8332778838a7b58bd2094838a7b588d20db9ec6763882e83b43337b88cbe02680fe225836e76383327b58bd2094819b6ca9b3206643330e280990bedbfe04183fa7b99ee232f809a03f88966ca9b3274e8bea1039de20be9d8e0cc9ed6094819b234819a7b19a9e72243337b99ee2041840e77880522fa83fa0cc8ff6722433302680fe6cc9b2a06684ae4d58dde972419b12b811606642fb7b8810674e840e77881162fa83fa7b9809a03f88966ca9b3212980ce7b5819a094dbfe0be9eb5066c8de09d41077b8809a0419ed606682520bbc3866ff42530669ee603f88964ea91e644690b6477a0160269b2a6cc954e7ad8252763a67666e84fa7b18452527849672288be233842a7a793c699e42530db8099066dee603f88964ea91e67f491de7fda0160269d3a0c99bfe0669de20de9f61066c0fe22593aa4799fd274e83266ff90b6477a0160c2819a76386062da84fa0bc880a0169c8a7ad8116730809e1e3a0328b8419b74e83266ff837a026416310ba3c9041c09a0e29ee20268106042c3926ff410774e9ee62fa80fe225a59a41990065bc40cf0df809b03f889678c80ce026810a7b1810605882527b5819a0fe837276382ee2389eb50bbcc322f6881e31d91c2471a016445860a1ea9c8a000918a0cc419b0429ec60949ed6058810602680ce03f9e3222588e27ad83722f6881e763819a30c9de231d90ea09cd1c2471a016445834a00087a9058c1060429ec602680fe74e82527b581620fe8e3e700918a23899567639c8a7ad84522079ae9058dd3a0949ed60429ec602680fe2258161094c09a36581070429ec602680ce03f900a04182520e38df5094dee62259b2a6cc9d3a38f88e27ad805e2fd82527b5826f20782721ea425323988ca6f293c6338830a65580622fe8382141809e0a88c8a83c4107042810637d838e03341070429ec602680fe2259d3a0419ed6058c8e24ee9eb5041dd3a78c9ee60589c8a041a5e2763416378c9ee602680ce03f88e20589eb60bb9de1058c43e65584da09b410b076809b0588dfa058809a03380fe7b89ed62f49e3201a9b2a6cc88d637a810a0fea2de0459c02462a53e33b9d8e72283f22e2828e8ff8f1a0c09e7e279819f30686c1042cbd278c88960dc9d8e30c810a778819b10da53e137826d058c0ce0e38099042ccca115a402423409b042809a37e410b7b89e3203f9d3a1068bea2258106763810a7b9819a7228162))) (q (q (ReplayFast.packedGroup 6 0x652854d060c002060809a37c85b625f896e0699e0637a8c067898302322838e0dd81066f19e2a75a8c3a0bd80928039e1a2f9878232f807682c9d9672784820d2906e46e918237f85c27cd83fa2c2814639e810e78b84fe3ae9801170cfa616fcf9e56645b737a8c060c08c8a153968a04145b302189d61f4418337c818225881a60008dea25e877a0c08c06322810632b85731538099111c122111452f6259891148c52263c8fa663b45233ef8fb263d451b62898a63e8989d145e6ca4e5960912dc73a69144b33bd89fe31743b73b09e750d3c5863fc433332b854d060c182000809a37a8c064f79a860c08c8a041807682c8df220f8cae32c93de05f875604284fe0cc896e1de97d25f397ca5f797e25768b0a5f5433332b877a9b642ef6c79af626c99bd094dff654b424743d97e1066ce8e4bf4183000837637a417f71b9e763ad9db9042d76e118845e72040ff7749eca3ad9c79033e0328cb400302680fe0009bc60338df20fe810a7899e2a73d8bea6a89aa632381162348266786805e018811637a8382060817d042c0623408c8d033cdf203f80026f19e2678a8cbe73d810a0339c5e37a883e0e09e1a0bb9d69042cbea22588d23479fd678640cf03f80026f1809e02680c20189e2678a9cf62fa8cbe8049e1a0bc9066401810a3468f2600080fe6f1809a018809e323a012786878273d9e262fa9e2a32f8dea033884e2ff9d6a8b68cae72ba12a37f8e79000cdf20268002091809a00088d222580fe323811606683fa2ab825267a9d2e6e79d222f9826611483320d383821339d2a73e8c263de9d163b08bd50d3dc3e1148cbe7328c3a14684f90cccc8e0458aae0fe99ea0cc4253234841a6fc9eaa0178bf60d3817e0e08de905fc2523fd817d0d3cc8e0458aae0fe841a6c283330998062060c4da06041db2fd805e1eaa5f21814183027896225d8182886a2d9066c09a0668001071c46e91f400303f800274c83b66fd81c672081da37a424f3b09e79076c83e0e09eae76282f211a852d071c0fe0009bf6027809a323811601883b674c830a37a883e2139eae8b68cae01782f208ea38a79e877a41790561d5902e427851611481da2ed804a80c81960719cbd076c3f62a9854d000c09a03f8c8e00080c234080626e7841a6fc400302680fe0fe800274b9b9e0769c3e11d833274a8bd20939d150ccc382732984a1d59d15076c0fe0009b9e74b8cbe026813a0fe8c8e37a80ce2139cca8b68c3a11ba38a74589821d588ee1458d7244090ad000c3fa02680fe00081da37a42eb3098c3a760424f3098ec21d590b9076c83e07682ea0939c7e7aa82ef13e90d60bc424f11b8c3a20f8bea09382f29609c750badd7a71182f211d9056427875e14541db20f83826f99b820bc8476415909e14587566f5400300083fa0268c8e37a80ce20f9d867aa846e0bc9e7641587566ee418793382f1000cbea0fe809a03f8c8e37a883e03382ea061845213681da30e824e0bc8b6a7a2800248b9ffe91f424f32f9052419905646b9006427824d076dd7a0769d750bacb2e2c882aa32b8501061c83e04e83fa32381160c282ea0bc8186419900612c42eb6f99d7a94c884e027846e8b692a280ca49d061cbea32f83fa0bc88aa4149066415a01646b90064278d1a3c98f2e0ba9a2668a81850bacc3a11b8346145a03a35b418704e8c8e045830a6eaa532213809e0a0a2da06182ae90b9eee32b9aee51aa031033cdea0fe811631284d211180b25de818632b8c9a03340ff03f8df1099cb2a09d42470ed819b05080c103fc0fe22588d20669cf67899e2a7868bea0919e2220a82e9091c19a02680fe23088d678a889673d9e2632f82660919c5e2fa80520bb8ff675a42ef02680fe23088d6066889673d9e2678a8cbe09982460d38c4a2259cf67899e2a32f82660fe9aa26a98c8e045813e5af82761339cfa3de83320bb434f1e4991d0cccbfe78b8f2e58442ef09d830a0d08aea0d59f6d091c3fa7898cbe6a89aa63238116091834e75a42672faa596099419b02680fe23588c2234889606680c20ed82ee0cc9d2e7489c3e32f8be611d84b67328c3a17b851b41b907e80591ba440909a3458d6e3e9851d12dc8d602699ea0308aae323811609d84ce73e8f7a1ce8776568433302680c2106825211d84b6761833217b44b702688d2030841a7aa88d60268bf611d80c21069b0a0148aae323811609d84ce73e873a14790a27f483210bbc0c20ed8aae24f8c8e04582ee67a9d2e0918cbe732834f0d382750bbc0c20ed8aae3238116014841a6c29b0e6c19eaa2fd824676185ee0bb906e44587aa204882609d85ee41d90fe11b814a0308116136834e73e8cba21e8d561ce83f28a1860e45286d61b4820e1719171091c7ae96784460a6a045066c09a03f889623488c223582460fe8199091c3fa323811609199ee67a9d2e7488cbe2f98d1e477900680590ae17b867e48b9cca70f84b674742470fe8c8e04580524f2905241990568059006) (ReplayFast.packedGroup 6 0x71c9d7611f9dc50d8dcd6732847e70f412f000809a04b8362151838a37984420db8532129436300085460d8449f01ca4a10d3c34e7ae436304b8b2e3da8f122a98f626348002026853e14ca10a9a380221ce8de61298e5e14f80c2008a68e14c8b2e0d8852e12d4363203849e16d87060d88e4d127c49e1219dd9129c0229a38b2e3da8aa68428f1263487b220398521298e9a31787fe26547b3138852f043852d1cee3e251844a73d88e566a184e212986d74ef93ae3ec939d194dece774848e71e46077458f5a79d45eb64082ad16dddc6747840e7a444a7181985104bc002151812e01d80021108146043967e026836e14c84a504bc00214c812d03fc0fe761457374a840e774432f8d5832d04bc002151812d14be37605144b716f9c7d04bc09a00085b612d8e1a008a68e030812e15c852e09184e217a8a7a6d5979e0da45eb09184e28ce837a379a16617a832e2998e628318ef514bc5b637980c20438996051896a01c806201e83cb64d832f06083ca7b29bf27aa882a14b98960cb8fa663843cb0ef8d120f245bf70f840e71344b714f8001129c4e2091449762595b1122dbb66fd848e6e0424709193625fe8fb260243cb194832d0b4c3ca0b49d8a11e9dd90f2ddc67a5848275d42d3125848a758412f026800216d8de610b967e018807a04b85364d5992612d8e1a3f9a2ae63981ab24e81aa260412f16d8de659f807a018807210b85be11484ae12a84a604b9eca74b9bf27aa9c7e0f29d8504bc18215380c23428d120b48ab604b992a731818226088ee0cb865271d9eae5089d79194c52e1e798990b4c6522608a7a217a4ba0b4465324e8a260b4c2d286690d9181e0c631787f61ff898116fc5b6379816210b8e1a59f8062153807a16f83a217acba20da9ca28b2898227fa68916fc42e649967e0188e1a8ab854e0e88ed221945b7151833113ccab60ab44e31389d8a758848e71144e3138899e1209c81138ddda1269c4d0efdd221039dc90d3ddce1039d2503fdcca1039d61000c34e02b80fe02683be00043cb20a9ae90efc5b637e897a2c48f6a16d9e228628f160efa38a20443bf0ef88350d3c0ae2c59f9a0d380990efc4528e29e262f48c8e73d84d6138a5268d59d6a7179e1a30c80966ba805e0d2882a41b9bc6415a29a0fe9f090d3c77a041c5be4f38fba3eb961102bc0ae02680020418d8e0698d8221687a902bc77a026800203f81060f29a9202b432f62598dd02bc19a0d386d601d9e267888bd237e8eae6a89aa621680ae2ca896205087b213c8c560dc8d92339a0f61f840af1b59e267888bd237e8eae6a89aa617a8a7a25a83be13ca15a93589221ce89960a080ae2ae832e46d43bf3ab9e222028c7e474901a6d58c560dc836a6f19e068ce9ca202283be84d9ca517ade267888bd237e8eae944a00e7179e1a13c8372170d6ae6f144f37179d6a91a845f0259f9d0f2ccae041434f323834e1359d6a1389c5e02584de1149e2673d8bea33b8eae2168d8a36381a66149f9e788877636381a636284de0458cee3258daa32a8bca78783ca11781420fc445f0a39f8215b86510f2c18287a83c90d3ccae1709b56181410703f8002026834e209810617a845e75a9e267888bd221e9d967818ec21dba14e13c9c5d21ec826137a491117c37211741072168d8e0698d8a3268106145482736381a6362885a15398d23d88aa62cb81068f88c1a37e8c8e13784d613881165a4839e04e81420b588250d3c77a02680020d3854d216c3020c28c8d20dcc8e33b9a5503fc002026883603f484f1019db920dcb2e3da8f0e3d8834e20d819f0c0819d20dc34e36381a63628b2e3da8ce63d88c8e0c28e4d209c98203d90d9204cf6230683022cb8f6a3c3832a9a3a29a0418f4e5df434f3d88b2e3da8ce62a99a56634834d203d7f65f947fb3c89832387859116ccc1e16c47e38ff828243647bf54f953a3e895311ece6ae856977e0a0a3591eacd8a641475f52a8fbe528452f14b879e60140ff1de80fd1cee15a93582821fe93ea8c847232d38aa103fc0fe9d086d202647038959f911b5c43694f42d789582d51b4c75e19dd35e56745c3171a10618140ff03f809a170881a14545eb19d8c8d170e42215344b7145809905fc17e7138456711445f67d876d03fc77a03f417f117945903fc5ea026854e2c5a116000a6421b48dfa25b86d6153a38a2c5a11699086d24f780fe1c083a503fc4ea03f817e12d8ec263285c263346d7026854e949a38a000870201d854e2c58b461b58ada2b98e6d1c0c32a8a646d71538b460e98c5649d8d9205f9f725c887562799b0a6c78f2e63246d316d854d16fd5a216f959d1a7c70233b8efa87d45eb000809a323811617a851633b8b462c5a38227da6b61dd8892137a6ee4f1999919dc4de1dd46070e68c569a045eb1538b16845a38a16d85c779a83a916dcdaa5e9452383d90d9146d20e17a40039398001060c52214640031de8dea37c809a000818225e89620698c060c08c8a)) (q (ReplayFast.packedGroup 6 0x2b811e00084b601a8cae37d84bf112810e8b4449702b84960e944b705f84fe09144a7047a1ae125ccae04740af00680020e1811e0e28eea1618496374853209180ae6e2a6c68d4875d125c11e006838a86b411f04784961de4493304830234a91e9047c002006854e125811e11ec0762a442d32cb9f11047c17e13f880d006c11e0b4800204785163508d4611e80c2008a68e0068eee1108b2e7c4873a0e6447b91980620e542d332b8399064cc8a47a41277dba005047c49611e810e0008dd2371853214f854604982d202b811e2d584929b196063e99601049c10e40282461b58d4234a8d36919a0c626581929528b2e51782823d981263178e41125c47a04380023748532151880e0b4811e153849391980723fc447b14c8546138880e1388f5e091444367a9aa20ff800d033c136033410b04299ad0f2cc4a316927a0eee07e17143b747686da94b432f73d9bc678697ba786882a78842b71539572125424f841927a0da419f11ba04217b417f05fa469060ca6629ea009055d59a5688faa56541530b794b504bddba79d840e74540af75f9dce1209ebd026c0b241a400302b8546026800202b824e36b8dba984812e055830631584be0de8152067854d055c12e02b824e36e8dae0268182055854e0e1819f6398cb5055c09a000814203080ae093815603f8dae0d88c320f28dba0d3818204b880a2ca88961538eae29e8c6e474915214c832e03da07e5e790da2838a1a0a09f7236488ee2d58951060c12e202800202b824e36ea6120558dae0268142030813604fa0628198f626348f123c381820c08386161857e0678e4e3278c223148c4e203903e1468a061c181b6741804a02284420ad83b60ee9eba2f48c75110dd727589d761cc83b25a943b70ad83ba99d83b631f43bb47091d2805901a88785ba16aa13672d42b76ed847a6f84183000812e2ca80ae0938dba8188ade23a87ba3c38f12819880a984815636b809a05080c203f82b60609b561c185b662d86064ae85aa1cc93c10cbca7a3ab834e32d832e90380b6935418305080c203f836230c83ca31d91d245491c2805834e3c4a612225880e0e886063b081829ab88ee517895251b9401060c0fe12d81820258706167a21d0adcdae0d8880a11484ca13186c212d85b60c39aea7449cd618992ad04bc00202b824e36ea6120558dae0268142030813614c812e0c1836e315837a0d38362124882e12581538188f125148d9104bc0ae14c80020938dba36b812e0e1933a0c0831298480ae055813604f8b2a026854e09184963ba8c1a16195f20ad857e1f488ea2b78ae219691b6146870674181527a8882a0ee4153054844104bc0ae0938156026800205080c236b836236e834e14ca61204d813e2ca85721538246125882e207849204b88c63baa34a4ed8c16271979e8b284a66398b2a060892e1c4870636482822ee875915cc0ae0938dba0008b2a8188f626348ade23a93b60ab44a7927a531093c002093897632c8de5093c09a000814203081362ca889602b84a6379896223088d2069853215c83060db837a124824e5af83ee6499f5a2e4828e50b875a153424f0d8812e0f2882a553911e4748c7631f8c26093457302b853200084a637988c225885722ca87e20c081a62ca809a1ff854e0628eea204c28296b47e33d898d296b457302b853200084a6379896206988c2026814203088129ab87e215c830a1ff457312d836203f84e202585711f8c09a05080c25af87e212d809603f481312983a115cc3ca15c47ff04d81422ca809a153824613883ee6499f5a2e4828e50b875b3bd875a2869a611f8c09a05080c2818a0665af8f12181836203f84e23b083ca7e747b32d390d91d6ca0e3bd44a70268cae15380ae0008dde4ce4493650993e099852d121dd321039dd90efc0b2935412f0ef9ea9000c002151812d117c1527a9844320b9be5060c486129415320788226fb412f06080020db809a0608002110807604b81560548532051810e09186761d6984e75c41830008546060432f03f83620f284b6124845d060c09a000812e0548dae055853e14c80c238681820de8c560da854e8b29b56299832d15ce6da3ab9f9d0f2cbd22f79d2d0d8c5727b2418314f80c205580fe36e834e0088e1a9a385320548dae153818209183ca01881467db8eea04384b60d8847e6719dd622983be8598c1681f91a246d43cb091854e030834e124810e2658146249807201e8cb60f2449303f84b6540836211f8bde6ed882e60741536348f622cba5ae05444871219c4611e9c4d121c4921219d61054c546054452f6e79bf21039bb5054cb2e3da8ce63d8853e9a380220548c56393415314f85320558b2e3da8ce66348dae36e852e03080fe0d380229a38aa63d884b602587b22038e56396a0c661496768d08c2254990da0d282b241e9026054810277588a677247b303f84b602595020d8847e1248c322f79dd616d87061c3859e8c7a21e41f919231da676202a29a6ed44a7) (ReplayFast.packedGroup 6 0x2643bf12e83bd226cbc64ad48932ae9205222ca0e698487b5ea8f95216c17a069a335000c00278c48373e68001209c94e56148133a0978d203d72e2ba47ff3639a891f8c2e252c47c72d095cd1efcd6685fa56d1eed4aa0b9959d1ead53a05e95e5020cf023e8a2fe02047772a580111d6c79e2bf87591dcc86e1f7894245b913222b476f28e912d1d7e196523475b1f792091cec86e25088991a3c68e5b18fba5b2468f3eb8fa65b045e338b8b0255285e2936451b1a385191ccc1fa00446d31b496c112dc2da5a740330519f120438a127e4401700580366a540176a584b6005803202787011b5cb3e8dc46d358c80da5a846538959f19171c4ce13482cd170d10a56645bb3c2a36116adfca3d2451b146973e6084573568844b11294c1146d2de146453f92c9445146cbce5be45173a1a1f113bce2e00444eb6e18011139d68639d44e31a99f050a5c23278d82960b144cb6ae94a512fd4fa47f94b112cc49252b449f2e88ba63c844930b694e1122c97a4d4847b3669009112c6be55844432cf8e9282b93650f2c2da53743bb28f8e2e2c089bd0d4dfca0cb43332c59f1a2818b610cbcb0268d42b72c5a2462d8424f52981ab0b694d9066c93624c89fe2ad8b61049cb325f7410b7f79479020cb0238b8a3e490401b7048011000c19a049854e042853e006800206680820df8e666398dd236884ba0efa6028ac8d4d066c002042801a02084ba0664127151810b0068082000810a049877a153819b02ca2ae043849e9194127042801a02080b232b824e32b808200083aa049926e8ce8cae0ea801a02080b2042800233582d28ab8b2a204410b020801a0c1800213b84e60d6810a0e083721db8062043819a919854d066c1aa37da4663a588da0668d32051410b006835a04282b6153801a0c1800234d8d2a5a291e90adc2b632b83a90adc08200684ee0008376049cdf601d84bd042c01a02084e61dd408300681260de832e02083320ad877a9b6810a65580010ccc3320cbc01a049837a0ad8082000832e1de847a203432f0008d36049801a0dc83063158d9e125a1ca3518d420e580620cb42b7006812602980820e0824f09383720f285c66d58369091cb8e16a41270498352091854615342470d485460008dd2006837e63983ba049808209182b66558ece122865220a85190eec35236880010d4c08200099560d4810a04987bd0d4c1260ccc4ca0068c560008cd60c18d9e1259905049cf5e020801a0009956049837e368836e151880e122865215c9a7e2f780523b08332308980d0ccc0023508d469a38d2a34d801a0c191e9049c00202099563d7801a049810a5b841273508d469a38c563658125020c532020432f351a466030811a0448eee11090b10b4cc121128d4d020c2d202085150b4c01a0d680820c180020cb837234d8d4235180c20cc876e5a2a1ba87289a201883963bb82d10cccd460308d360c184ea1339a863bb844287280620b4432f00685c20008d46350835a9a3812712483a9020c5c2006830600080820dc8e66639877a0499a8637d88da06a8a2a831a68a2609f927ce90d906ae3420ee41273ba83560c18d9e12597968d0a07e6a54083006835a0d585c21de83320008df6236801a0c180826a18eae06a86d26a99aa278884e27868c0e01e91a20498d4d06ac01a0c180020fe8d3e1128d3264c813a12c86d280a832d020cdf66a18d363508d2a02085ba86f89fe29e87c606a43331de801a0d683520c1800236784ea125833219d86d25b79e161a69a09170c5c232b80ad181d5b64f695cd170c01a0df877916ece4265b45ab2e88d4d15cdd3270f848e735451b7ab9c761239dc9138c5c271744cb1de854d0cbdc5e6f1808e0cb447b65581090b4cd420b4443f10f8395076c82a7a8401b07680020068da21de41db00081da11284c9076c4e2000801a3678d963688cd6462851a0768302304806a11e854e0669a422a08a7a8b6447b000801a3688d9636784e2462851a11e81db0309d024dd810e018a46605186d222588e275a9cf6786881e076451b000801a3688d960e944e3000801a36884e215c851a0914573138801a000854e13283023358d9e12587a9138c4e2000801a3658da286b880e146d95605f44e313280020068d9e1258d8a1248001132c0020068d963688399131d4124fe8fa250244b32998e463b944a70b190d9125c7921e59a4d0cccd363358495047cb2a5ea401b0cc877a047801a00084a63048ce20c284c6153819a83184b1131c4a60068002350a64112cc4b264144b700aa3e9129c332047839910ecb2e65f4333000801a064cce2055c532058411f006811e0008d426f299568eb8331047c01a000811e370900a3388bfa10e8d4e0c2819102bc15602b8fae3f09605047c11e006800239287710fac6da1b983e9125ce42475411f32b811e000854e3518d420068397045a139047c396371800102bd60e3ec95fd006c01a04783861de80ad047c0ae677811d02bc01a12584a6)))) (q (q (q (ReplayFast.packedGroup 6 0x28d8e9203086b2930893e7f0925e3c289da2628b3653f94f61fc8a9a52c864f083827e7d4864d2a6c0c27f0926246c871a12fa67251f8f8293c877a5428fd6298d78254349df277915527cd196277e06a27749db12f89da27c8a99276c9da51f8a9e0a0a08a1c694ea17e8f821de876a3f586822984a9f93c95092a6c9da51f49f30b794b1277d7ae89449db27694fe4a69296078a0f601880be1db94fa037a32d276c9da0ac880a12f8a362bc80c2078a4f254289f23a0822250c8cd253b86e65c9893e277938d27cc80a83d81e2018a4f2542929a4a589da12f8af203094ea1b28e9215180de1dea32e3f594fa4e3950e1e78e524e949df21f826a09889fe591892d276e67252c491b0b784bf2768682277950624694f28008b1603092964a684be0a08c69277d506246881a53c49db27795062c594b20a082ae06e950624694f280089f2544950a43c89d9277d50624694f280080c20ac881a12f491b5418b162469f9a542499f92c885a0b3491b24685fe26789de5e182da0a395062768b1627c80c25b59fda0ab918e5dd49df267891a54189da2c589f20b69b1a5b5924e0a0916663f82ad267c91a17f950627c89da4e08726550491b54189f226789de875a6ce4ca828e2768b1627c96160ab891a6d149df267828e54189f25948a76820a6ce5d981de5b5a2ea8c7499f54189f22768e2e030899e5908a9a29d976627795d65e193a6877a181277cb16277a1265b349df27789f12a6d50627c965258f89df1a48666277499f26795052a5c6e26d1a4a12a2c2822a0e10e5434a63550950d16ec6be16e9fa928bcfc63509a91278cafa96a49df27c939a276c012590880a139499f9b389f1265c41e1019dd2254ddde3af9db922ce2de100841e77f483b20e884628b48879c58886756841273c4887102842277f473f0b8928919cc41270e45431b9a60914fd92635f452b04893567d68ae911cc57e254433b622988e61c97c261898763a895c5020daae61e96ea11c833a020a0fa536447327784720ce96ea57f44730ce8472020a0fa582899614f44735ba82de0ce808283e94a6583a1763c098aa50f801254d86821b6957a09f85421de8142573946657881e283da0e6591a61e5a0433b277808283e98aa050833a2aa854283f8a9e85d873e44d953a574961256e852a55f433b050808283e8ade0ce814202098aa83e943e1a086da11ca1762be86720b794ca53194e252d852a52f4673524949652094ae522852b2538a9911ccafa292801238b852a3c08e828948b324cc92564978c8226d881e4e8433b050808283e8ade020a0fa050943e1b698aa150877a2d586821cf86722669c0e298813211c82de53294e252d928a3c0920e0c7833a5334473298899a525927e520948a52b920e3c1831e526833b0ce9a6e11c467300486720b7853a538467319c94811cfe40a020d87a02046ab2a5a04d020d6ea020453f52a930e4c5a07514ad5d625c95bd020c0822c881fa04e85030ca8879020c9de020850251588b214a8885140c0821cf899e276852a14098126109836611966a1aa853b90d9541140c52a27689e214f8a82140991a6209faa14e916914ac52a2a2450317e8a821408f02894a1b614ed26231890d214e85160ca9ce9140ca8217ea44a642971e55281ba48790ca145833e14e832a1408399276c6e250f453f04e88aa4d3853d267c082554808258080821cf899e17e960653586ca0049542581499f05089d9020c8aa020899e04e930a14f499f02088b31cfa44514fc53e221c99e14e8886662408314e80822a2876a1de86e2221c33a0ca88866ada25a8b9467344d94ae22c8a9a52240831c68b7e0fe89960b7867200494e217e8e2e90680812dfc73e52a966e27894ae15097ae2be8f0249581422be88b3894925e32080125258e2e45888a64cc473f04ea4b6050873e2c89a3e961473f14e81e21da877a0ca873e22c43f77a683f51cfc32a1cf85023cf4b736de9b5226c99c92dace2e4cc489f039889d2d9c0de7c94b571e4879606993e65a04b4316681ae16346ab1aa86b21ae97b12a0c6aa2a086b25ef4b333a08e2e3b2a2512c2d72a5d74adf7e894d52a5c1e67038a952b1d87e5c680da61b4aab5d680da63b4aa352a89965804a9f26594a92a5daf27db4a933cd9c212a0c6c61aa4a6f28f914d299c0da59549e73a08f9e90949db5ad962e036969926fd75a63b80da644499f04ea0d22898a12281a0d61b89b7204c8721265c2de53746730b794b9020ce822938afa0208e2e233933e19c9b369b48cbe2298be690090f9233ce823c08f9e38ba46255241ef07b8e6a2338b1e852495315e9c0a276492765588e9248c536991491b1a081ba43c48cf07b8e6a89fa10283648bf0c3900122bc1ba8de453f1bb853d22ac30e2e783022f08e7a163433b2e4833a34f9999221cba62eca68236f9999112c4e211248832218881228c06e804422712582251d6c9421d6451717e85150eecf9e0ee44bb2f485e5026c4d2) (ReplayFast.packedGroup 6 0x98a1d2a7c0269834a9b0098f1d2a5c02683c47c300987c129fc0268a2455b009855907fc02607f4a6b0098f7d298c0264834a47009a2d50a8c0260a849f30099f7d270c02632449b7009a32d25ac0268724967009a031257c0267db49270099f81246c0267e149070098bc9012c026012489b1179be9205cb022da47a3100a43d125de461259e0d1e5c796753840a77c4797108841273947931009b951e3c082534474b74d9d561079d09194dfe250b453f020853e030450318c8769122c13604f847b0098651116ce9e1c1444f35180c1050c14203043ef0ec866277841a71138d7e03041473c599cd04cc1320304047009830a8f9404320d9e9d00dc02684381e292d828a0a1941d009c0360099a524bf403700d80261e39a6a2d48a6100de5d6009c1a6009896e5e98026069803625b847900dc0264d480362ef85022e6891a39e81a61e3896e4028db63698966011895e01080124b292d61e7874a7904047069802625b900a369891a01180424c540472e680264d481a62598bbe140891a39e878e7b09ed27ac881e50688a67b7404314084ee4c2403700d8042009403700d891a241940d00dc14600d85025099405010c48a90840370098bbe1408b9a2468e7a069878e1e58036011896e4028d8e0108b0e12293522499eea7808d4a36880c21009e55010c1a6009896e4028d8e2ef85022e6891a39e8bb601093f202080c23fa83ee3539eea78084127c0404700d8026011881a14087a250e40370098bbe1408b9a2468e7a06987962ed8792225803625b804602080c235395fa3449dfa7b784021519e4d011c5023e1940500dc02614081a625b900a35480360118fea50193f650593ee4da915a4e9404700d81a6009896e2258bbe1408b9a2468e7a1e38bb67bd9efe2299f0235380824394037883802724685020698796051946a4bf89b6009940e50193f64fc8e2e25c93ee8afa3d24a88fee3548459009c0264a892fe2268e89009c91a4c589b64b592fe2918a4a27c8502246814651a81a61e5896a402a3d224f8b5a465a06a27092fe140891a051946a00980460108036513881625c9429270c6a2894496b291814624685023548fee13b845b26d92fe140891a051946a2ef8b9a39e81a61e39ef61169efe3ed896a5ed445b1e38502246814651a8bbe2e68e7a7bd84524bf89f22299f0265589c2780845a4cc9321291c5024c249b7140930a26d92a205181420308a4614392c5291c1a6258900a9848d96368814624685023fb946a2ef8b9a39e9e4a78449f32468af22be9449270c502246814651a8bbe2e68e7a2708a7e79549c31408fed125cebe79341472468082009804205181a62d2896226d8b2a125900a98493e629a8d9a27c495f4c5891b24692c62a589c22918b5214081a64c280da4b5895e0b6a72a4a14a972a59291270c91a4b189c22a5c1a62c689064b1a6aa4a182e68e892fd2a2c8861618f61291cf9a0698b2e90b891a1409689241c02601080820514753241874a1d49e75241de261d09e0d23cca46947450314081a644392fd140c50223c418f06380c123cc8f24b1450314089052a0c4227434a7f3748da240248f302088f29a38b2a29ac1a61e387927d08da298048f302080260108146246a0021408bb62ef8b2a23c8f229968a63681929123cc8f21b8876923cc8f21b7876927cc2829319335246c78e06980828e6a68d140c91a14089b70698962363900922cc8b28b79db21049e51140c1a62d298fa009804205189b62c581e214049b7010802605180824b1891a26d89c33a292fd1d3c74e20d49b700980462f1885a8c7491b0698b4a63e80260108baa9cc88f2661814523cc1a6258932d030c0c254447e32cb879a26e89b606e8e220ab89c287141f70a0a47206981f512fcfc632840c3030801212f87e20b7a5d652c47e31f8947d1ffca4a68347e3030801269a878e0798a6a2c89296545a0f60ab821e4869f6d030c8f21f887fe0a380c253ca1b21a0891a84c950e276d39a1d09541246e73254247ff1ff950a1f888f253b80c253c9ad2497a01a6c68a891f8c0c253c87e212f47ff1ff88f29cc94b123cc4be03094f20b9947d1ffc0c253c82e212f40c327694f61ffa40a03047ff1ff891a51f47ff030a0fa52c40c31ff919681a94ea23c828e12f80c227c82de84f8a8251f49f352c88f227c950e1fbc7ee2a549f323c9aee1ff919681a94ea0309e5a298963a4d1853627c9649298d4ea03087fe465a06a796919e46c84be5e094e64d195091ffc8f212f8a620b787fe04f81364a5929a92094b11ffc4be0308a620b7973a24f88f228d92964a694b253ea0d292986e20b38f7228994fe8ac87fe059a51a0fb8d59298c9da53d947e23ca33253e947e03084be28d8f7229f94fd193cf0a3a4864d23cd4ee53a8e9212f8a362bc898a2cd80c27f086b2498926a93091b22a6894653e82ba52c88f227694f612fa4f26598a6254248f399c947d0aed046083827e0ae88f24494a9b12f8af2)) (q (ReplayFast.packedGroup 6 0x568801a99b833270481ba1a090f2004401b25e801a20681aa837959a1df959e13281ea076814107ad5a215c8539076c4ca20681aa568a0de566877e041959e3c094c238ba29e55189aa0a3855e69283d2547997a1b38f1a22b90f106ac71a837877e0418142132897a12481da58293023c081aa99b82b60cca20e704976601c814a1a095b60048a3226281d62168b9a54d8d1e57887be1f783b2110957a1bd955506ae0de07681aa13241db12484ca1df814225e81da07a82da537938200641eb19b83c9076c4923a084ca2968b3e1c6a0de1df81060508b0e25ea66e0ad83328839c125d981ba01c82c21a0801226290f24c395ba076866255f86f682581d6556953a2e6820a579a17246641db1a081ba00490f256e930e26282c201c823a00582823a08a5a17f871a04181da1bda09655681ea082876244181d684786532e695e5076d5ba55f86523c2a1b6318889a11781d9124c71a837877e0418142132897a583961217f866e124a66e70481ba0048e2e62ba4267faa4524929fda1bc449312484cb050a48a837877e206892e25e94ae52a94a619b84ca99b9c1206e83ba004492f922948d194c8c619487d124ac00e24a84021049abd24adaa21019b0902ec0ba012412f04b892a734842276f492b1028412746491f191972d1bcc0121d68f8a560469f1bca0a1188c6226769a0210799e9188c62210584226af46236c2841a6a8440f50d800e6c2840e67a43d32d1811609989f65d9419b31e819a2a49c29066cf323ce9c2505dc3d2048819a05d896e2d18b161a7a53211186220f48b4625b81760488b1610b869f32882762828d090f4c3d227f896e88d43d325b892e2ad8b6225b89362478f9a29d8a5e24b8ab689b8d527e583d2066869d06fc1be583469f2d4824e04282da17f869d247c96e386892d1a3d61a598868e299469f00494e229b94dd0f4c17625b8fd28ed83d227f8d861a78d1a1e9419b25b82b699b8172390417725b8d8e05d819922ec1f2075804905dcd8e29a8b1605d896e13681220c28c8a326834222e891e24aa2b23128e0a65c48bb2c58ae238e417725b8d8e12b8a6a22e84d205d812237ba3da334839e3f48ce225ba72a2a7a2e2303a57e30a4a9f0a38b160c28a9e0e54a6b05d8b1629a4e4307581f20114a6b0c2813a29a81d60114e1b2ada42d22ecd8e22ea641382c56e2414d733048d710f4c93624c89fe8f5410333381020f44dff04380b2012426f015826d0a8c2a21964df73878f2136bc012561879e5624dab55895a21ae951d365cb4e6534d93216870120cd5c225295a5209c826565475b2c09c19130dae61d691463cb84c1186ca422bf88321e79a3a092861a26e4cef251a5ed193ce92083925e193926106dc1b601247e71f98011116ca2a1169f191cbcafa3a09c1e1cba1d10fcccee0fc4bbf3648bbe78e84027794bbf1078bbd364de92771840678542d70fc829a0b54d830a686fa921456b15a822a1c14d7f37b8df232b8fed35ccc0637b4d6b31789052cccb323db4d5b20d9b29355dade1009a9909bcbda09b482b2f6882a60649133a489112f9d2624348be51f6c6e2122464f45c87da1934bc70a0a1b28c7a49e1c1816e25943fb0fe8bc5353c3fa59e4bab0fea3052e5c3fa2ea40330fe803114ac3fa2e540c30fe8529020c08203042470fe8245352c3fa8ba4d470fe8e190fac3fa0fa43970fe83950edc3fa0ed48830fe8881099c3fa09943430fe834134fdcce0304d3398f80c1349d9860304d2368780c1347c3fa66c4d1b0fe9591342c3fa57e412b0fe8129340c3fa4b84ce70fe9925335c3fa67547eb0fe87e91ebc3fa1eb4cd30fe9bdd332c3fa8ff4cc70fea669330c3fa8424cb70fea679328c3fa4d540230fe8021327dc0603049cf27380c1325c3fa7ec48730fe8871324c3fa3404c8f38280c1188c6220304a6b29a80c131bc3fa94f4c6b0fe9189219c3fa2194c5b0fe91c9312c3fa7f34c3f0fe9f5910dc436030413b04e80c110bc42e030432b0ca80c10f9c3fa0f94c2f35280c130ac3fa35343f30fe83f109dc3fa09d43d70f580c1308d7a20304c1b3a0823f250879e2bf898a1db9f5e44c913a8479fea08f9b41287cb160ab8ae629da4b628782692a2c082030a4a28e396922368a89300c06201c9bf20929cb92ffc55a9284bfb20d9de12fac5825c54be71a6a4ad2f8c08299c40cf04f80cd2f5cb5a3bc4bcf0038bce10083fe67a4bcf6a8840a6764bcb7a381160694bc701c82a64209f112f0de763af9ec92efc41276644971258bbe104a62e7059e052efddae7648ebe7684bb71049bb1094e0160944bab04582663864b9f20d9ee11aac2aa85a45bb09f85b9034d92e034402700986a92e6c02694642970098295033c026033434300983411c8c0261c8470300987010b5c0260b5465f009865d224c026224488b00988892e0c02664e4b7f00992112dac02647a4b5b009a0c52d5c0265074b4b009a1b92ccc0263934b1b009a2552aac0264ba4a1f) (ReplayFast.packedGroup 6 0x896942e3f8871e67f877a2868dc63bd485b302808230a8cda338a4f25c8899a2c8998e0ea80760ab8ace67f482b0c183a51c7c9f6283a33d0f4cb2e17a43ab02088122068f560f483aa09188e623899520f483aa20485462068f5602082463f88bae2e98dbe302a25a04f934226d43d32048fe22068c0a3d585460208bce3bb8e7a1c78e1223983fa87b43ab1518082204881a3d58bce3bb83aa30280820f48c2a2c8a0050f4c1fa0f443ab15180822048dbe2068bce3bb8abe2b983fa0ea83d33028d2e0f485890eac112020988601883a9206cfd615180822f38eee204876a18dc082166858e0aa82a60fea00618d8df5204c54606947ff5bd80111f2e4b603343c30f094e1176c5da2a847a792c8b9a27c479f4ec94dd1e5d42e0b28ef11b4c1e216646733318ae902eca1228289a602e45b71b485b516fdc4216f842219c434f0d387961048422738479777b840a752477f6e584126e9467319c9c411dcddf67b6840a7544763339828e1a34747156a66d12dc0ea12d43e732893c60f943631e583611c7c52a83843e73288cc26e383e51bcc03a00798851b4c6d2104840a74f46d37368422779453f020887214f46a35ea89de63f42bb1ab8b363a49fc25c982ba49a469f3ec89e91a3c2ae01c8c91194c74620d461b22f8a9908fca5608f455f22f8bd514ecfaa1ff44e73e889e1132c05620a44b70788a1d124cb02233444b22080810face1e24743070c18dfd0f7c3ea02043b70ed80810f4c30e38589050f2cb3a1dc43333a09ba10b2ca1a222424f29ca0aa3d8a1863c38b49036c10a3eb80da8e2a742093410b05d80da07a810a0f280da0428b1684581ea7ed80da69d80da04282da0368b16845801a26aa37e9d0810a07a94ca536879e17f9e81042cb1607aa38a0068b527e6810905dcb167e681750adc6a61a894b5093c1ea093417703681ea8e2824e3e980da2c5a11607aa38a0068b523a0810a17f82da53294c64b39a75036c01a3e68fde0cc83d200f82ca0f78f0203683d648c866e49291b21328e822d4a1d6042938213aa649036c2ca05d8fde0cc8f9a2d4844a03695e23f78b523e6833211280da54d8b523e6833211280da1a983de3c095c60ad444b0f4803e52d86a287584910f7c2ca05d8fde3f483d200f83323e6801a883828e2c58b520ab80720f7844a5d896ee5d388125d0444b03696090b2c3d28758b523e6833212d80da3f4803e537803e12484b60b283322d48f9a036844a0f4803e1a684e607ea035139c69e5c142cb12d83d20a38b1684482c9132e1d6093444b0f4803e875844a00f849112dc3d287584b5053d5e2536814e54d44b73f7803e093444b1a0a0a25b643d300f83d21c6844a124cfd22d48f9a0cc8fde09380da537a20e12484e617f87424e69629124c3323f48fde3e68b52093a20e03684e6537954200443d31c6a72a378803e858870a5c243bb2ae96950ccc01a617803e00683ba0048fd23f783d25d1974a58985fe4e0954219b86a21a697120cc8c9e5bf43d300683ba0048fd23f78f9a2d483d2132849212d86a60b6939a1999671132c6a612d82da55085f659944931a98b52157849212dc2da1b444930b2939a06e866e34c43d30068fde12d43bb5e284e50cccb521a382da5b942b7883803e2c582b68e29f9a09342b73f795b500fc03e2c59f9a88395b60ad803e97581ea3e6905a06aa20e004a66e06e8e2e62b8a3e3209fea488924a6ce8f8a0b298667f698290b2d0f20ee871e27942b700f81ea3f4a20e56e403f97581ea3f48f9a99b807206e8b167e6a20e006803e004930e8fe95d258296121568afe6d08e821a08e5224f894207586520ad403f5fc81ea41681aa99b81ba2c59f9a00682ca00f8132043855a0ad868225b8dca37883d25738d121d442cb5fc801a99b81ba2c59f9a0b2a72a0ad83320528682124817222e930243c9319124c3d257394a618695e10f4d0f257595da57a42cb07aa66e01c801a375896e3728de20b281a60c287022aa809a9ab839d0b2e66e01c9a7907ae52600481ea0a08b168688a060b2868299b81ba88383d212495ba43c95bd124c01a88383d241681aa99b80722c5a1a22819f9235281ea56982820b2868228c81ba56f8fae11389ce3d88efe388a3166b143d307a801a99b80722c5a1a22819f923528a32865905a06a83d252585fe12495d211387a63d895d655a8e223eb9f4d124cb160a0a1a228182ca1a0a66e06e90f257543d307a8b168688a067e4814a883a196006a66e01ca5261f2a42e41681aa06e9b421e79156450a06a68e949a17f83d25798fba7a043d307a801a99b80722c5a1a22819f92352a42e41681aa1e995ea6b4956d07ac01a8838b167e6a42e9498b168688a067e4814a004a66e06e95b657395f657841ab2c59f9a883801a562959a5618a5206a959e3f4a1928e8a526523958e5688c1a00441ab99b92be15686822c59f9a56681ba0a081aa076dfbe00441ab43c95a1006c77e25ea0de06a881a567959a))) (q (q (ReplayFast.packedGroup 6 0x97780a20b8947a6d694827f6948a08c9f9249f8106782850a07a949a2e6813a04a83ed07ac2e2028947a08c9f1a1a09f920529b5a5209fda5228f02041869e1ef94960ec8141028c0a207aa21a8c7983a1a08012276a7324c081e297781f704380ea09881ef027804907ac0a20b89a8253681ea85d89da00440a30b8871a2d4810607b873e52e8e924d9925e498a01a46c81f67c78f021c681069cb81d283d80a203a80ce012a6a648c813107dca4a17d9b3a55287e507bcafa3c08282886a31e60e86820048a369cc81e2814a4ca2ad89da086871a2d495564c095ce243893e251860657880ee1fca45e15a8b9907ac4e20ad86a68558c9e6748e2219b872e53641c31a0818f267951d041cf9a070810602b81ea3ec8fa658088369979576198818d07ac1c204186763d780ad041cf9a94981063e68b6e00480da07081ee567801a56281063e6896e25f958e5618dae1308f76359951e08081f607a94c107dc012567873a07d9561080ca3a2628b0684783ca4558f8d07dc20e0819546674948d07bc0da070801a56292be0418f9a3f2a18a093937a24f896e5618e220048dae5638a3a89741070708f9a0418b12036875e07081063e680da006a18a566958a5618e82480801207b896e08f958d07bcf9a5e941c33e6998d00dc2d2080931e00d93060708fa29989311070c0364c1820207081ee00441c300d93064c7820207d82d22cd8782263878a2bc8a3607092b209f8f0a45e9176455925e26e9fc206ea0864a941c30ce92c208082d228d80364c1931e07d898e1e181c24c4a2c61a192a500dc33a4b0931e07d82d22cd898e1e28faa0ff80122bc803610592b2151a0fd105c27e3c2917e97d40370b4931e3ea8a4a08081f626387864a9a2c600d93110ffd31e3a082d23ea8a4a08081f62cd898e1e1a1764a9820e449926a69c9fc24ac433b07d82e20b4420307d82d20b7928107dc2d207d92c20ce84164ac931e07d92c20b482024c48fbe0ff92da4a387861e2a21a8c7a71e593868205292a6244929d105c4164a0931e07d92c24a385d29cc9305105c1f610592c1080c1f64b082d20cea6aa4a341f74a381f64c182026789311080c2024ac928e4c782d283e92a626387863e88be24a08a4e1b542034a382d283e92a60ff92da2cd927226387866bb87ee1f6a0d24c792824c492d20808e922938fa245b8ced07dc52a0b4a0fa4a982822cd927226387864a793d659781f64a08bfe00492aa4c4921e5e0452b0b48a4a4c78faa14a43ff4c782d20ff9306292928e0a0898e1e18faa154929e05ea31e88292824a986d647b92b1154c3fe4c18e820b48faa292928e0a092721e0852a4b084164a0a21a8c792e6059896617492b21bda12e4a9931217d933e15445d30a09ad2497a01a9aa93126c68553813801114ac2d2263878683e92a62f8928208286d614a92b21fb93110ffd28e0a092720ff92c291c929e4c785524a09fee8c781de0738b99154c2d283e92a62638786293820a678931214acb363a486c63e8925289344170b982d10ffd28e0b4a7320cec2e64a042d34c792fa0b480da4b042d322d92f9021cb62436407f32c807e021899a8c8830226989f604d88d2227804901fc32a0b4807e0cea64224a433b28289f60ce407f28289f601f833b0e28386217407f180857a1618302268833a6bd9b1e6a89ad61e08bee380807e0e38552270837664f9b1632e9a266fe85ed01fc6020ce9ade1619b1e283938601f82d20c08ad62b48ac22828ab227d885e2149afe1a583723678ebe00c998224ea64213f814d0cec6020b480be01f83022b58ad22b08a0a2ac89f632c885e21486960dc8d9e00c893a990800e13f8402355874264599750ccc13201242d325d8a0a27d88560e38851092da126858ae9091c3320b4824609287926e643330cc833a09297c50ced8160ff9bb50ccdc960929b9d0b4c4161029c99091dc921009c8d02fc54643b8082351998e3f5852a0918fea3728fe23668dbe1518f9a1c78cfe1da868218d82d27c3877a01d8cde2bb82aa6218d4a24ca37a00e8c3617484fe0e980be2069e66222a0fe7dd8a3200483320ce95b658287c657f43332b7888220c88721db833120cd56a575883214e488b004885a1ad8ade914888221c95a65758902549488357a881657948731db894656e84e656f485b54d955658395fe5788d0e573481b2a8a4460048ade20583c11ded98e3f5871e151876a18d82d23368082351881a0ab857a196877918dc0823bb8bce18d481b22f8ada2b3895e01d86351dec082351998e3728dbe3f585461c782ae01c9886046877a0e683a60b49f0e8c8a0523369a9650b88522828a160fe477b02082ae06e885a6638d463f582463fa8fe23e6871e33f836a83e881a7c3a0521de485b66385461da80823518fea3f88fd63e6871e22f8cfe1b786ee20680767c3895e0aba05206e877b2a8a5369118f061ff45d3174836a1b785751c7d34a302808214a8c2a3378cda21680720a982aa) (ReplayFast.packedGroup 6 0x530a31e0438bc50a8d5a23c282da1ac8e92495893e7f08b360ae864e56342936a081c300c8b2e7c595963f182de53082820ab81c26a442472cb958a5658a4a0b6868e6218d4604682463dc88f2563a29256142472cb95964af919681a82465588f160a885827d142470b695a24afa5f68a594c21a08bfd077c4ea01c959629282da4af8cfe1138d4256286f23528af60708d9a37285de09141c32cb844e350868e01c8d4a1bc8d3634a82da56592be0708e3e843833a15e90da2e98c8a5c58bfe7e4803a1c18a2628a86c293e41c356282da56892be14c8da2374951e1779efa56340f3052951e56395460a0959656882da343958a2caa4ca9ab80f2814803103cd51e1b18d663a48f9249a91a64978c8206e959629387322bc890a95689ba24f95861e69f2d00ec01e558828256592be6d6823256882da36a951e0b18f0a052803a2e6958e0c7958a050a4ca0ec83069ab87be14281fa8bc80120e98e7e2bc8cb2240958500ed5a208c959603c813e00c958a077a08603b8af6209853a566401f977803a00b82824af81fe0a081d60ab959e551801e5658b2a2c8958a0048a360a481c2563429392ca36e0a4417b00c90da03cd5960a0813e5628af601d82da293807204e80620ab8b2e5678d1205e954603c8247563894621b925905ec2820ab8b2e5679fda6d69562339951e0ec866a0918bfa3739dd503cd5a23c0959604f958a2bd82da2938e9205e80f2495417b1a086c60b3817a54740f30b695a25658826703801205a80f256641c35688e920b692be2518d0e07084e505ace9217e8e2e124933e229816913ac73206e8eae153959e38b98ae320922207880324369f225519fda6d695a236a90f1138cfd23d844c37219c7626c9c35122c0763524487252894e61a423f1dc823e104842273b445f3c58cc50ffc34e0d8882e04ad4920b995b1042c03e0068b5200c832e042812a53843cb14b877e108840a6ef433b2da8c290cbc5c20b6c10656842d368890d90adcd5a68484226db427f7619dd671fa14e7b241bf04581be153404375080421089ef1093c2e6028423f1218771083cc4a20342071538885080cdde3788ee907ae46604b41bf2cb8aa6353416b3a08af23ea816905dc0f60e8412b06f95d5031c2da00cd4ae031812a523808200c94aa05d866a07a948905dc12a52380c607a803252a812a523808205d8d1252580c6114927e080947a5978489080c03252a812a523808205d8d12525801a528948a081925e8069326388a146031853633f8f0204186be09f862e18a83ae15288b23f894a608082a6164420704a948e041820e031417704a948e04180c605d923e81a8206522820f7f08542521420705d820652680c604a948e48fa06a00c94aa3c0810617291ee521a04a51e4207031812a523817649391a6041803252a8206529853622d94a22928f725259ff22ca86a20044207031812a52386de248417700c94aa3c0810698c8f4a3d094a22c084e904ac10600c94aa0288129031c03252a94ae031948e028817652840c703188b652840c7031a4f2529808252b948200c94aa0a39fbe004820651e86ce43c881606e8d125ea8b2a525420703186e24f8420300c94aa3c081060cb81d9031d4ae93c94a63a0803252a80823c08106520948a1ae866a8a580c6497827a7efa01a0cb801100cd4ae00c820107ac6de982403300c947a0b881e900cc20652287ee523803207a4207041860e08194a207a8b125239fa63f695ee2818a89081c032080d34a52341f304c813a2df41eb041812b04294a100cc12a00c82823fc81f23978fc61f340330a08ff249f81f23978b2e2d3813204d810e224803104ac28207680a252a8b2e0a082ae06e94a604a8e2207a9486081925e3208201081d4a62cb82820ab80722d381066b4a0565228efe827803234f42032bc80a252a8b2e0a082ae06e8a4a26e89aa1f881ea521812a38881d649f8072041926249a91b24698ed65ce881e24f94926be94963dc949a2df87f22e6979907ac0a252a8b2e0a082ae06e812a3888af207589aa292927e156868201c82327f69b5a7e4948a520814a2e69ad2526925e1a78a8e320949652487e26be412b870904a45585f681a94866b49fda52240a30b880a251e828204a94a67ef80122768e2e1c9872d04ac2e2028947a2be8f022d4812a19b8666050948a5259fda7fc813a521801228d890e264894629e8caa52692267d2a02a2e38d2504ac2e2028947a0a0927e2be810604a94864d9a03a497926a3888c824699fbe0048a365ce81ea04fa4ca04d81ba22e870226e809e1e68cae48d845e52441eb028812a521936649a91a604182e251e82827ef80125ce8a363c0925e8068afa80e8e222d4949648c8f72264949a29e9f4a348412b02882e251e9b5a52082327e4927e977812a050813a5258b9a1a7949904acb52080a5de02882e251e9b5a5209fda52282327e48e9e49f812a14383b207a9d96003949a37895ae2e6813e77389925254203)) (q (ReplayFast.packedGroup 6 0x591815305f815200c41132ca876a1b981a600a808285d80ce9948262802818e7d0818a05381e208940273f88fea044a446078854602f81a600b8fe23fa8112911802a00982628c882220208076621811a122876a1b9826a27f968205382270898011098c57e16182b9044c54602f80820698076621811200b8fd63f8876a1a08fea3e69fbe0638e2215f85860ab8aee09882bb0b7837283d426394d85da2a8a4da3c1923e81a9ac60f08b09063c08206982460e3a0f6176832e98b402f3f58fe21518fea02f81a601d80823e6802e6218112063a44694d85da2a89fbe0d4418f078808215180be0698fe23f5802e00a802601d9886044848a1da87161a08fea1c68f9a0ab82622bb838e0dc80f613f8d5236382ba388818e1ad83aa0b6958255f8e824cca476344848661642db3e682da5849faa4978012320a3fa7ee42db3e6866a3c1a4da48fa06a6b182da34495d50eac9be2b1a44a2c2866a7069fca8b3418f06380110aecf9a0918012555960e57f957a53695e22628a360ae402f15180be00a81360ea80ce00b81e22d543ab15180be1da8fd63f88fea020a44617681aa0d9c08279d884e1d94353004a45206a85e10cbcaa213ba4450c7dbce0959e0d0b7db927dd42db7899eca71f82a362f9d85091c49608d89961e88bc106ce62e06c9e4d08de62e107840277e41b31049dad06ac03217ea5ea55440bf06c80be09181aa0ea830229f41ab06a8fe20a08b4e02f824606c85460208fd636f8d2e08d8bce420a5d622a858e1f6983108dc0be93281d604f81360c0870222e809e20a41ab02f813e04d8fea09188e606c854602083aa0c08c121da8fe23f58dbe36681aa9118aa20b682de0a3895e0a982a2164871608d8e0e3a98b810b7c8e633f8f9a0ab9fbe42081ba3bf87fd0a8c3560a842db2b28ace19682ae17685866b89b223af9b01054c15254c42cf18ca5068de429323a990e1f4428704d88b908bc0b28ab41b302081de0a181b20c381121518076012822e0a4835636f8d9a0a8d7320e9429307785460a1876a06c830e04480be01d804a0a485660d785d636f8d9a2018b810a4c5460a1876a0a0828e1c5428707780be239a5b506acd2e28389a626881aa01283662e04227089828610084c10a1dc6a71889b270c42277149c5a26c9c2d077c5460ea82861da854602081160778e1618c87d61fa935a14f9a5a089428b0208abe06c864209d975215d4287151808207783aa09186222ab81162ca813e09985825d48879091c54643b41df0ea81de33885466f2856e1da86320f7a2e508bcae62b38ada2af864234041e7079a225089c6f215d41ff2cb8bc9079c74a108841a78b41df15181a61408546069808214f8baa2ec97528b941c3095803106aca0a2688d69063d5b6573897257f417b2d187b105ac09e02984f60fc850503ccf9a997402b0c0830a069401f0b6801e2d4802a0068b167e685c100ac03e007c02a00e801d00ad2be436802a004a04e00981e60a282861f0402b436959600a81aa56680f20918d428cc8b2e5688e8228d8af226a898a5308b3e0b6956215c9faa5c98416497893e21a8c821f888e903cd59a0b695a256784ea3c082462ca81425ea956215c9faa19a835100ad59628d8af226290da53095a2551802a3a486ca0a8959e55884e60a380f207f959903cc4ea077401f007983a9cc8012566802a13aa4ca091401f55182da56892be05a817a08b80f21be95620079fc2364925e04ca01a2758012070959e8ca829103cc17a08b95a2551818e5658032293816a3a492be1c180f208982c22e682ce56781c212f80110b3c9a6568817a063959600c8a4e05a8e924af84e60b3958a209864a68695ae2d68c163078b410b3c1d693242272d392be1c09f922238a12089843a24f84e656740f3547959655182da56892be56380f234387020a4c136562422f4af82ce26787a603c418f4af86821b1818d07fe742436822e55195a253086ca9d095963a4898a0708af228d959e0a884e6558828e07881df56582ae2ad8b2a5628946209958e6bca2be8aba29106ac1aa9d09a8243641ab06a803905ac1de0a081da56682da05a829200a416b56681fe00c959a0b6810a56782da568959613a803a932954605a9589091c2de2d4958a56682da4af8026004824656784ea38b89728549585091d2be009801209180290b7d59606a832d009e11a69a8026859424756682de8ae9596292958a2bd824653095a23a082da84c95625c9a40a20942df56682da0a4c1fe042803b7f68039091e71e00e422f275801107fceae077c2da04290d900ac2920708b2e0b692be0b794c20a082ae01c81de08b802a00b82c62df8d9204280f1077cb2e0b794c20a082ae01c959a4af831e07f813604c810e07782450c7c2da04242df00c82da0b7810a5654293070959a28f95460b689aa26292be84c9cb2558a6aa53080ce17091360a841c32cb81c20a49a2255842930709f165658a362bc898a2cb92be183829255182a2) (ReplayFast.packedGroup 6 0xa384f206fc14e069864601083e20a381161888aae0798f62042811e00586aa2ba93ea2ca988601e818e171856e197418f7c7801238b9caa567404305381a604586222ab8f62042811e0058ce6328826630f86aa0e5859606f8632010a0f606c801e19b818d053c10a0478532053830a0458ce63288c3e0a381c601883962d0858e2ca804a18c89ee03790d9071c14e042811e00581be071908614c814e0458c3e328810a0ad81df1aa8599071c11e3d8810a83d81b1053c11e3d8810a0058205042c10a8be801a2c5810a845a5268d58d4600f84e22d1811e00581c614c81de8ab801207b834e25b814d07bc116324827601c82ee2dc8f3618441df2c58b4614c81de0d38b5e04589f609d41df00f801a35185328ab8b162d1896e36e879e16f8116324827601c995e6609996667996216899a9053c5be22199163ee814d071c01a069818a324410b04784b60058f9a04241ab0458275047c81204580261518aae188818a3248b2a099811e0a9a3ae02f411f204818a32485462ca86222ab8116165811e2ea80be2ec8289047c812062811e324418b01c8599058e21621f8189005c01606981aa32b8dee31b84d60e6401714c859a32b88be2d0a33a01c8fde3f886d2005811633981623288c3e59f828e2e482aa1e5401704b90da00581c20f2401722f815e0058b1e7e441b31ee960106ac2020698aae188811616680720a982aa33280be191858d063c736000417b2c69aa9057c06204381ed056ca028da4153234807a32440bb00686f1021cf6201dc54e22c402f0e58076009a4ca00b407704580620c280260a98076021847a02e90d902fcc4a19c40bb0068395021c37a0e58b2a0c291f212a863218f8d62325801a02f407701881160e5830a0098076021817a02e808a136870200b40bb0e3802601d80860a9839600683960c2802602e80bf284869612940bb2ca811609984de02e88c237b40bb4f18671021c2a60e58b2a23288da6f2995618c863e9c48085022caae1888265021d42e021407701881160e5830a11e802600bc01a436400b056800a057402700985461da80761b784de1b986ee00b80ba1a0a6420448082009a6422ca802e0e383ae02f85463e68fea94d808a3f88dee19a8f06911893e23483527ef89d209e8a3218b90e285191a6497a556588411303787c9022cfea3f58aa101dc5461da80ba01d808a009863a020858600b82ae2ca8395022c082339802501dc0260208ce605480820098ca200b80ba0dc806a0e385461da80be00a86321b8863e18e92460cd9fbe16481d6045878e31b82aa0128cba1d8808a03987961f481126b286aa6c880761079acd054c02e020802603787ca0e540bb00985461da80be1e38cf633c80ba020402f00980be151802e04580821888aae077815201c8c9209982aa0a9844a2ba8cf21e3a609054c02e077858902ec6222ab81de02cc6aa162407768c9b4a6da9ac26b69b620bd81c630e87822fb8e3100bc54600980be02080b2301802e3288da601d8ce63249ff22ca8dd60a4402f151876a1b786ee00984da00b80be00a8082045878e01d8c9202e8bb22caa0f63fa803205485da6e282a622e99b60834153020802683d85461da86e61bb86de0458cc601d8c922ca8fea00c80be3f38f6e911858606a9b8a5b4841e58740b300b85460e9402f0dd808200985461da84ce32887d6045878e3398c3e2ec863a00b89f627e942e10e82aa0b38ee2164402f0208026151876a1338ce61b6878e2e88bb21f5802e2838a1a3aa83e63b682aa164402f02085461da80261e384ce339863a7ef83b61b886da2198ba20da8b6600b807602f8c922ca88d20ab85864918ef202c81133fa832d02cdaca2e599a66569b4e6d782fe6dd402f02f854637b402715180be00a808206980763fa876a00982821bb86ea597815202c81128c787020b18d46046802e18783765e4a5d68c8a4ba2608ded044c08215180be02c848a06940b305485461da802602f81a601d802a04da4ca1c08be20a1965e02c802f151808200b818e00c81121008456761418f0c7803100bc18e00b8031063c08210784060d990ce00c4153009828202f8546069802a0208152457817f122809e0334153009854602f81a60dc801602080be15181a60e3876a009965e0a0807600a81521c082c605f81362818a26063841e1049c4a757849a76a8db22149fbe8c8418f151876a009965e05f80be020818e1009c5611a9d65063c02615180be00a876a59781a60209da675b847e7198153122809e0a1a4c9044ddbe0959bbd00bc546020802e0958bb66f1402f15180820d984127644027020854602f81a6009a0fe3fa8fe23f5802e044876a1b7828e3e6a05283da0e68cc8ab60e396465a0824621641130a3857e0eea05100bc28e069802a0cd9ff20cb802e15f9442246402f08d81b1009cfd63f885461da8fea02f81a601d802a020802e1b9802604d8112176a5de012835e06383a63758da6054818a02da239063c546))))) (q (q (q (ReplayFast.packedGroup 6 0x14494c255890a21ab91be0d1405f00b805a0699e2600a805201784d21369d867a48736018819e6fc4063027815e0e5806292c80ce67e895a8b6405f74b802e01480667aa805e04381a67899b0a6c48cb630f8b968ab829a7f699a22198d4a0e59d86300811e6fc406f04882be4f183f5016c05a06f4067234807a352405b14c802e02780529358de225b8b9d014c02e0149bf279d809e74b806672e8876016808e02980ba2fc83227b78bf67aa884a957806e8b889c6011821609a40bb0149bf200b9d2e72e805a417902e5ac815e0f19cb9029c08e74b806672e805a00b80526fc809e7ae9eca2f78c269b0905e419859a40b919231d880a2079eaa01b8c161f4a2e201189aa08e8196072408f74b806672e805a21d802e0149bf27ae8062057819602f9eca2f78c269b0905e419859a40b919231d880a207a2da7aa823a30587d226a81c9019de760149bf20239eca02e905202f80526fc806600b809e35483820119d8606581ae79785a60e49e260d1906e0299ffa5c340bb0239eca0149bf280583827619e7600b80ba1609e5e119839278940bf0e481a502ec8be2d0815d023c02e0149bf27ae9d2e3548c622f78c2602990664648c7231d8bc20239edd029c0660279d2e0c683220179eaa04398860788e42231a47a069a36614ca6ad023c80a20793b67aa405374b80a60149eba7b28bde4854053029808e7899d2e0df9d86014842e775405301482524148315029deba0239e2602980ba6c4802e12b9b0a3358d520488ca2885829a0308c5a2e4837e761809274b80523ff9eaa2fd882279d825603440bb74b837e7618052775818a02ac48223e907a4068259029c0be74b408f354850a37b808e00b850a06980a676184461eb9fda21940a7023802e142810e0699d2e7ae80526c29b124bb819e208842a7aa88de09d84da02d408f020850a1d4801d00bdd2e71f810a78981a611d802e6fc80520299eba23d800a19f90a24269fd246b96aa966400b7899c7e045818a7ae88f60238476354811e0329d86403901a40891ae42a800a35d851e0ac86a67a484ce4e48ca220040a771f810a00b9bf274b805202381a602a823a032901241580a60549bc27aa40ab00b818e6fc40a70c982f27b2883e7aa402f0429e2671f80ba0299d8630e80aa96080620698116621801a00b8b9d02add2e02e80a676180aa71f80e26d9814d02ec0aa018810a069811671f9e2600a9d2e01280ba7b2818605580f9061cbde202897621085e60e581867aa415700a806274b81a6045804a065823a2599cba016a6c2016a46e41740bb37583822e79ee27619e7602e875661240ab04281a6789802a71f9d2e3548dee07180aa033815502adc7e0429e267ae8d5274b802a0698dee071a6224e48df202980aa7618c3a960937200b41c7045839695381c6029a5e276141c77aa8bf601780620128196055823a259976a72e41570188cb203e414f51d9ea9042dc7e0429bf2055842e775937e42291be0de814d055c10a6fc9c7e071837a7ae9d866a78cba333815677541c70429bf271f9d2e0e49eca0de8bde76181ce35188a207141cf71f9d8674b88d2071c2fa7aa41bf6fc810b74b8d5206f8de2376810906fcb9e12d818f00c818b0959e7505ac01a2e74163025849a4ff414f13e9d85047c09211b9031042deda02fdeba7b2882e3098bde31d91d240690c679d40b71cd9e91010ceee2f383f900eda121029b29008cc3209c8c75005c11e005810a01080be14c80220538ce5008c04202f8de20d38dda0d880222ca813e04d8db614c810a047801606285be058814e02d887e88ea3d2288816a1c1818e00e416b16da21a05aa47a20b83c9063c2821c182ae06381ce0a5418f91e83fe0f240b7047810a01080be36d8dda378853206285be9aba4d60d383620f2882e00780b6063823e06f951a359958106fc016047810a01080be3768de2008818a16f85329aba4d602d834e0d883ca20b83be0639ab200d8db608f8c2619881be56c953257f87b635783b20048e2677741bf06285be02f85320108de236d802204d81622ca82e68498031063d5de56395aa7f9818d062c04202f8de20d38dda0d88db608f80220478532042801605288f67a195e254a958e123814e55b8662254402301080be3788db6042811e00886f2062967e352823e0d385be17788f6577958e0b894ce8c7818f0b9949905ad522559868a561414f4918fed02fc042042811e00581fe3fb4043010814e06981161888aae00a8f6206f81c606383ea01883962ca81de05a895e02f41df05381a60e58b2a018804204586222ab802a042811e0a383e26688df231a82d60b441bf010814e06981161888aae1378df206f828e18f8632668859601c988506fc1163318c4a077418f05381a604586222ab81e63d8810a047801607183ea06f8baa31283f22ec86aa37a8df220f9f66063a71a92c8575071c14e00a810a0478596156990106fc28e053802a042811e06f8ab6071855a17a41c7) (ReplayFast.packedGroup 6 0x6088e2234801a37e8fee0e9884668ba009005c0260028182307830201f8aca2b588e223188d2237801a0e2836e0e1801600a803e36d854e77082ae012c02607881b2070819900fc0265dc802e379402b3d88a4636d9771005c00a237a5ad002c02601f8aca2b588e223488de0058c16384802a14c803e06a89c6002a34e29e8e7900ac016384801a00a81a60458cc6022834201386c23218ded00fc8e200588de00f89ca0ab403f04d802623880168d38cb2237807a01f8ad62b2853206a83622028c16384800a39e8eae31f91d245488d2227834e006889601280f602a8bba60c9b7243680b62218eda36d883a0b0803e25540b7009874e13140ab22e82ad012c89e7d588620e8804a22e822a7de407f23888c6234807a237942e02a8a0a269899a01f840e0c28116005804a8d380e693f407f266807e80240ab23188de2ba802615840a700981b1027cb2a814409b009851a1c28bbd025c0260f44093814a0f603a8091020c08256f4093037895d023c2e600c408302380da020408f0099585020c12a56c82e209394c69aa95b901bc2e69aa803101ad36617c820a2f94067977a31e07881f5018c13a0cc405f3a185f688686823ee8e2e5c795429b481ba251a4ca575405b3a18775015c5aa4d9404f0098f161538fee000404725781b500fc5be0d388f608f401f009801d00ec026436400300f800200e804e74e403b00e9f89000c00200e9e51003c00e0118ae9013c41a001403b1078a81009c026663400b050801a3508a2e069813604f800a0d3804e36e8dde258888608f836200e865207a403b06985320498ec207a400b35081420698a2e006893e00e8362002823e36d80ae221403b3768cb24ce400b354814235081a6002893e0058e7214c8a2e0068b262258f263188de63d49cfe00e8bd232f8d168a984b900ecc62225800600e83ca09b805a2318055016c40e365852100ec1a69ab837a04b85be23d803a5fb97ea5f485fe05d965900ec48e1269d65002c93e35081420058e7204f81a614c880a4cea34a36d8dda8e6823e0d8882e20783ca002803a015ddea1029d4500ec4221049cdd003c03a003405304d813e364404f3508de206940472b385ae092403f38f8ce20c28116648803e011835a0d5833a30288ba1664047011a4de338830a10f89860ce404737083960e7403f30b8e3e6f288e623688ca6488d3a34b8e3e0c2996a937828e2a5402322d802100bc96a3fb400b0018cbe0dea6ae16f9a9e03f4007001800a00188b60074023007800b03684b600f84b1001cb9e009801e1d480067b68db62e74007001802e0db8006008802e3549d9d001dd860139e260149bf206780b60018022761804e78980526fc819e1c6804600b8d526c29b120029dd6727848a0419ee22ca871a0c08dee35c8cae32280da3fb896a33e8b31002c12213687ea328827610e8dee32b8df22c58fed001c0526fc9d8601380227ae804671f9a9e0588cce001800a7754053761804e008802e354838e37b404f0149bf20089eba00b838a7b2882e0139c7e6a781622dd8006606404f00b80526fc838a7b284ca7aa8c1e79d9b0a6c48ffe4308256775803202a81e20139cb9011c32a00b40230089bf279d825683d8031008c056789802e008871a0e39eca0119c7e0dc82a1011cd5200b8022020806a0c0815e043848a011a57e96fa6861bb8479011c1128b6402300b832a00b8302016806a008817e8b64023015802e0e39eca0179d860169e260119dd61188cce20288427aa8bda008968e2258489017c37200b405b015804600b805a0dc9d85016dc7e7899dd61188cce00b8d526c19b0e0cf8c3a8d7809613f906e41d907e0e39ffa42f91924409eca0409f3279d8d6e18388fe19e9ede161857e72e9e5e18585a606886261c385560ac8b7a381805a824827e2948ec24949fa9011c02e10d83ae00b8056789838e7b28c260dc9e76761805e71f80467b7867a470a0160f684667a49e5e18c87e9011c02e01a83ae0e39eca79d8372761805e71f8122027804611b8c261619cba15f9e5e888843216993d296f906e41f84da23b9ffa4409e9248a8d760f3872a1af96f9017c46e309802e0c49b066c3860a025906e41d907e7fe9192440867a7b7858672e857e79785a606883ce1558b7a2e18e062e285e66a38d6e3b08ec61f785ba016916e4248425016c242084405700b80569908de205a4057775802e0149bf20e2836e79d82ea761825602484820d2907a406803203280d693d8056202a00a7aa40530e1802f01681a6014802e6c29b1201780620199d8601b813a0c1406f026891608ba4b21f5806e0aaa221019c05a017806200b802a78980667a48752789846e020802e069805224f9b0a6c486566fc809e591a6ae245806e23588a25f38b162cb8b220aa9eaa20d97da5f897d672e89b226b8ca694840671a087361959bf2057a4b25914063017805a0699e2600a802e11484d213683d67619e921cd86566fc815e92c9e261cd8082)) (q (ReplayFast.packedGroup 5 0x308403f00b8fa63ef800b0089605001c02e026803e00780060b9824e00c931a019400708c9f92052801e9c686826d6828200b808a01180221d3963655d953258186660138cb60ec850e01e83ee1ef8dce577800634495ca2ca800a7d0404f00795766d6953258196361d382320139e369c686827e4806e48fa06a95b95de05c807501bc01e19981425728b065819b5a54c823278da71a1a09f92977813a8798b9a02095c6577403f00f80a600c82e601b40a700f802e12d80a6554409b00b9fda00f809a029c24e557409b7f6806f008955100bc0ae00b9fda026955900bc02e537806e8c3409b02b96124c3802e026953a02a84b68c7821a58080a6574869e57992e6059896602c80ee0a78b9902cc0aa02b961200b84b658080a6574828e813801228d8af204180828fe894e23ca61624340a702aa33202b409b593809a02940af584930e00b957e3c280ae00c84b6580a30e60ea21a8c780122bc8a3602c955a00a890e114816e1ea80ce25195d102cc0ae00c84b600ba30e4c3806502bc23a02ac022029409b1be8745022c022580a6ce53582827f686fe55d960635e86664e681d9021c2e2538407f6d6803901bc4b6031404700895fe011806e582824e583406f01195fe01b8a8501ec6620ec850e76540779778061009c02615a404f0098459012c02602b4047009959900fc026551402f009959d00ac0261c1401b0098709005c026005800a2b98ae22b68abe0068d9602490d9005c3020c3800a2b98ae22b38ada02c400b01f88e2234807a237801a0028302307801600a802e25a892600f838a0e1804a013858615f8e6a8d3889e2188a2604d8045013cef205685b1012c0262b28ad63fb854e3799dc27dc983201287f900fc0262b28ad635f9f7260c803e3fb808500fccae157402f00688de23488e201f800a307802a00588c601e802e3148d8a313803e311802691383022b28ad604d8722298809a1c4843a62e8fee15f861900fc0263138c529138d8a23483022b5807a0e18db640fa00a11c81364ce8722298849e1c498b900bc00a322801a23488e201f8c1e005830237b8de60db83863fea00a33a8e7200988de1278fee0b289d61868c5e1fda34d00ac0262b28ad6045834209d845e14c8d8a35f40170028c1e0c0807e2b28ad623780160458cc60d082763c68c8a0d686c25dc4017009800a0608c1e0c0807e23888d2006801600f8dfa37b802a315802d00fc026322896a00b807500ac026005800a) (ReplayFast.packedGroup 4 0x7ea92664259262434903a46c925e32092f63a080062cb823a29685fe93b803a31882820ab81ba07e81d6004801a01f805255495ca08285162bf825e13289b9006c0062cb82820ab81d601c80224bd8bfe002801e55d869200a953208c9f920528b9a0c1815e57783a20e98d660ca850a128400b008801e581808e00294e29aa8005002c02258182e20074007001800a08e8025002c01e001802e013801a00c829e00284b6554802e00796064d9925e8068f0200f80464bd80369cba33208795ca48c8061006c032002801e001801a015803e011a0f607481e27cf83865c24057007800600b804f028808500fc00612d94d6007a6ce00b403700f801d002c00a0019a82009c02200e400b0078046022801e00ba6ce001824e538400700780060a0802e00f800a0b9824e00c802602795d5009e73260e8012886821a8c7931a167828201185f6914971e016805e4b381ba56095ea02080ee59380262e6400b00f80060a0802e00280227ef936649890d21a6801226289da011a73200c85f20828a4211085ce310804e0118b024bc9366497a01a00d866e1d6805638d8e2a3418cae8a09e71013c0121a689da011a73200c806a4d9854a4978c829cc80322908b02))) (q (q (ReplayFast.packedGroup 3 0xa39fda025400f0028c660014003002828e0018b2e00680220008f56003868e005801e23a8ca20098d820254027001801a3198009007c00600680023d5800a0a38b2e0ab858601c8f163788aae1888cc9003c006006800a0a38b2e2fa82ad000c01e008800a0a380062cb82ae006858601c8f162a980029198192046800d007c006002802203c8049006c00a0a380062cb82ae01c8f1683092463508dce324804215e9715004cb2e34f400b00280463d78005002c00a00780062cb82e20b98032024a6aa4a2400b00892f60018b2e002809200c400b0028106007802255d8692) (ReplayFast.packedGroup 1 0x8800200280060048016001800204c800a0a3800e2cb8c8e0509716990842e0ab8072051a10e00e817a07ca6ae1494017001800a)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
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
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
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
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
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
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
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
  have Z1052:=zu 20 0 [21,4,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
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
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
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
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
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
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h8 h16 h70 h72 h78 h84 h90 h92 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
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
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33112 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 0 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1097,(zp true [31,59] [16] 1 0 (by decide)),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1198,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),Z1198,Z1198⟩,⟨Z2017,(zp true [41,47,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2742,(zp false [17,23,51] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨Z512,(m.conC 9 (by decide)),Z512,Z512⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.2.1.1.1.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [20,57,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1619,(zp true [14,26,38] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [53,57,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u70 Z1133 70),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1876,(zp true [26,47,61] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 38 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u120 Z1242 120),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2050,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2050,Z2050⟩,⟨(R u120 Z2774 120),(zp false [17,30,63] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z568,(zb 61 1 (by decide)),Z568,Z568⟩,⟨Z1509,(zp true [11,21,37] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2973,(zp false [23,33,57] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R Z957 u20 20),(zp true [11,37] [32] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1637 16),(zp true [14,35,61] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [30,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1161,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨bk109.1.1.2.2.1,(zp true [28,47,61] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2654 u20 20) u56 56),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R Z348 u72 72),(zb 44 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1343 90),(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2097 u72 72),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 Z2817 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨bk107.2.2.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u84 Z1025 84),(zp true [21,28] [32] 0 1 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,28,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 62 0 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z150,(zb 24 4 (by decide)),Z150,Z150⟩,⟨Z1182,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1182,Z1182⟩,⟨(R u70 Z1973 70),(zp true [31,47,61] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk49.2.2.1.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨Z474,(zb 51 0 (by decide)),Z474,Z474⟩,⟨Z1377,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1377,Z1377⟩,⟨Z2179,(zp false [9,53] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨(R u120 Z2878 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z767,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),Z767,Z767⟩,⟨Z1589,(zp true [11,59,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.1.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3070,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨Z1063,(zp true [26,31] [16] 1 0 (by decide)),Z1063,Z1063⟩,⟨Z1775,(zp true [22,28,59] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zu 63 0 [59,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 3 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Z1104,Z1104⟩,⟨Z1841,(zp true [26,28,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 33 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2022,(zp true [47,59,61] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2754,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z533,(zb 57 0 (by decide)),Z533,Z533⟩,⟨Z1467,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1467,Z1467⟩,⟨bk107.1.2.2.1.1,(zp false [17,63] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z883,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨(R Z1623 u127 127),(zp true [14,28,37] [] 0 0 (by decide)),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk109.2.2.1.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1148,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z1148,Z1148⟩,⟨Z1884,(zp true [28,31,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.1.2.1,(zp false [6,20,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z321 u8 8),(zb 39 4 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1276 u26 26),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2070 u56 56),(zp false [3,53] [46] 0 1 (by decide)),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2787,(zp false [17,53,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z579,(zb 61 5 (by decide)),Z579,Z579⟩,⟨(R Z1515 u94 94),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u90 Z2982 90),(zp false [23,53,63] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u84 Z967 84),(zp true [11,59] [32] 0 1 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1642 16),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2435,(zp false [33,63] [40] 1 0 (by decide)),Z2435,Z2435⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 21 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1165,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z1165,Z1165⟩,⟨Z1939,(zp true [31,35,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u84 Z2664 84),(zp false [9,17,23] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z352,(m.conC 4 (by decide)),Z352,Z352⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [6,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2839 u127 127),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1576,(zp true [11,35,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.1.1.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z1034 84),(zp true [21,47] [32] 0 1 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 26 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1186,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z1186,Z1186⟩,⟨(R u70 Z1982 70),(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2705,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2705,Z2705⟩⟩,⟨⟨(R u90 Z488 90),(zb 51 4 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Z1397,Z1397⟩,⟨Z2203,(zp false [17,20] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R u120 Z2882 120),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1594,(zp true [14,21,47] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3076,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨Z1068,(zp true [26,61] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1781,(zp true [22,31,38] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R u120 (zu 63 1 [61,55,47] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 6 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1113,(zp true [35,47] [32] 0 1 (by decide)),Z1113,Z1113⟩,⟨Z1850,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1850,Z1850⟩,⟨Z2575,(zp false [3,53,57] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2038,(zp false [20] [40,46] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2759,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 59 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1471,(zp true [11,14,35] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2946,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1627,(zp true [14,28,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 17 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1152,(zp true [47,61] [32] 0 1 (by decide)),Z1152,Z1152⟩,⟨Z1888,(zp true [28,35,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2628,(zp false [6,23,33] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z340,(zb 41 3 (by decide)),Z340,Z340⟩,⟨(R u90 Z1283 90),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2078 120),(zp false [6,17] [40] 1 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2804,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zb 62 2 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1521,(zp true [11,22,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,33] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2986,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z971 84),(zp true [14,26] [32] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1647,(zp true [14,59,61] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨(R Z2483 u80 80),(zp false [53,54] [46] 0 1 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1172,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z1172,Z1172⟩,⟨Z1949,(zp true [31,37,61] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u84 Z2669 84),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 47 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1361,(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u120 Z2870 120),(zp false [20,23,51] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1581,(zp true [11,37,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(zp true [22,31] [32] 0 1 (by decide)),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1745,(zp true [21,59,61] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 0 [62,61,47] (by decide))⟩⟩,⟨⟨⟨Z176,(zb 28 4 (by decide)),Z176,Z176⟩,⟨Z1190,(R (R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1190,Z1190⟩,⟨(R u70 Z1988 70),(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 53 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1408 u92 92),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u120 Z2886 120),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1601,(zp true [14,22,31] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3090,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3090,Z3090⟩⟩,⟨⟨Z1083,(zp true [28,47] [16] 1 0 (by decide)),Z1083,Z1083⟩,⟨bk43.1.1.2.2.1.2,(zp true [22,31,61] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(R u120 (zu 63 1 [59,55,31] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 10 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1125,(zp true [37,41] [32] 0 1 (by decide)),Z1125,Z1125⟩,⟨Z1859,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,9,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 37 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2046,(zp false [3,20] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2764 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 59 5 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1503,(zp true [11,14,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨Z2242,(zp false [18,53] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z2960,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(zp true [11,26] [32] 0 1 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1632,(zp true [14,31,41] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨Z2382,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2382,Z2382⟩,(zu 61 0 [63,57,29] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 18 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1157,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z1157,Z1157⟩,⟨bk45.1.1.2.2.2.2,(zp true [28,37,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z344,(zb 42 1 (by decide)),Z344,Z344⟩,⟨Z1293,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1293,Z1293⟩,⟨Z2086,(zp false [6,20] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R Z2810 u56 56),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [11,28,37] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u90 Z2991 90),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u84 Z1018 84),(zp true [14,61] [16] 1 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [21,26,59] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1178,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨(R Z1965 u6 6),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 48 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1368,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1368,Z1368⟩,⟨Z2175,(zp false [9,20] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨(R u120 Z2874 120),(zp false [20,23,63] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z724,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1585,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨bk109.1.2.2.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3054,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3054,Z3054⟩⟩,⟨⟨Z1044,(zp true [22,47] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1756,(zp true [22,26,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(zb 29 2 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1194,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z1194,Z1194⟩,⟨Z2003,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),Z2003,Z2003⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 54 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(zp false [17,30] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u120 Z2890 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1609,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1609,Z1609⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3102 u92 92),(zp false [30,53,63] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1093,(zp true [31,37] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,41,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1099,(zp true [31,59] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨bk107.1.2.1.1.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 31 0 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1199,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z1199,Z1199⟩,⟨Z2018,(zp true [41,47,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2743,(zp false [17,23,53] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 56 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk49.2.2.2.2.1,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1620 u127 127),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [54,57,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u70 Z1137 70),(zp true [41,47] [32] 0 1 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1878,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1878,Z1878⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 38 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2051,(zp false [3,39] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2775 120),(zp false [17,33,53] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z571 16),(m.conC 7 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1510,(zp true [11,21,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2975,(zp false [23,51,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R Z958 u20 20),(zp true [11,41] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1638,(zp true [14,37,59] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1162,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z1162,Z1162⟩,⟨bk109.1.1.2.1.2,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2659 120),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z349 u72 72),(zb 44 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1353 90),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2102,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2102,Z2102⟩,⟨(R u120 Z2819 120),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(zp true [11,31,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z1027 84),(zp true [21,31] [32] 0 1 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z156,(zb 24 5 (by decide)),Z156,Z156⟩,⟨Z1183,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1183,Z1183⟩,⟨(R u70 Z1976 70),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk49.2.2.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 51 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1378,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1378,Z1378⟩,⟨Z2195,(zp false [9,53] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R u120 Z2879 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1590,Z1590⟩,⟨bk109.2.1.1.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3072,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3072,Z3072⟩⟩,⟨⟨Z1064,(zp true [26,31] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1778,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1778,Z1778⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R u120 (zu 63 1 [61,59,55] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1106,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z1106,Z1106⟩,⟨Z1843,(zp true [26,28,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 33 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2026,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),Z2026,Z2026⟩,⟨(R Z2755 u56 56),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 57 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1468,(zp true [11,14,21] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,63] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1624 u127 127),(zp true [14,28,38] [] 0 0 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,bk109.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1149,(zp true [47,59] [32] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z1885,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z323 u8 8),(zb 41 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1278 u26 26),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2072 u8 8) u56 56),(zp false [3,54] [46] 0 1 (by decide)),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2801,(zp false [17,53,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z582 16),(zb 62 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1516 u94 94),(zp true [11,22,37] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2983,(zp false [23,57,63] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z968 84),(zp true [11,61] [32] 0 1 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1643,(zp true [14,41,47] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨(R u16 Z2455 16),(zp false [39,53] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 22 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1166,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z1166,Z1166⟩,⟨Z1943,(zp true [31,35,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2665 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z406,(zb 47 0 (by decide)),Z406,Z406⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [6,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u120 Z2867 120),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1578,(zp true [11,35,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.2.1.1,(zp false [23,24] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(zp true [21,59] [32] 0 1 (by decide)),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(zb 27 0 (by decide)),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1187,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z1187,Z1187⟩,⟨(R u70 Z1984 70),(zp true [35,41,47] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 51 5 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1399,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1399,Z1399⟩,⟨Z2204,(zp false [17,20] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R u120 Z2883 120),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z776,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),Z776,Z776⟩,⟨Z1596,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1596,Z1596⟩,⟨bk109.1.2.2.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3077,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨Z1070,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Z1070,Z1070⟩,⟨Z1782,(zp true [22,31,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(R u120 (zu 63 1 [61,55,31] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1120 u6 6),(zp true [35,61] [32] 0 1 (by decide)),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1852,(zp true [26,35,47] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 34 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u84 Z1228 84),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2041,(zp false [23] [40,46] 0 1 (by decide)),Z2041,Z2041⟩,⟨(R Z2760 u56 56),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 59 2 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1477,(zp true [11,14,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2949,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z908 u26 26),(zp true [11,14] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1628 16),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk109.2.1.2.1.2,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1153,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z1153,Z1153⟩,⟨Z1889,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1889,Z1889⟩,⟨Z2636,(zp false [6,23,53] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z341,(zb 41 4 (by decide)),Z341,Z341⟩,⟨(R u90 Z1284 90),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2080,(zp false [6,17] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨Z2807,(zp false [18,20,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z613 u80 80),(zb 62 3 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1523,(zp true [11,26,37] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u90 Z2987 90),(zp false [24,30,53] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u84 Z972 84),(zp true [14,28] [32] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1660,(zp true [21,22,26] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨(R Z2484 u80 80),(zp false [53,57] [40] 1 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1175,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),Z1175,Z1175⟩,⟨Z1955,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),Z1955,Z1955⟩,⟨(R u84 Z2670 84),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 47 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1362,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u120 Z2871 120),(zp false [20,23,53] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1582,(zp true [11,38,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(zp true [22,37] [32] 0 1 (by decide)),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1748,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1748,Z1748⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 28 5 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1191,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z1191,Z1191⟩,⟨(R u70 Z1989 70),(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z498 78),(zb 53 2 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1409 u92 92),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u120 Z2887 120),(zp false [20,30,53] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1603,(zp true [14,22,37] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk109.2.1.2.1.1,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3099,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1089,(zp true [28,47] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 63 1 [59,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u70 Z1127 70),(zp true [37,47] [32] 0 1 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1862,(zp true [26,41,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 37 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u120 Z1236 120),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2047,(zp false [3,20] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R u120 Z2771 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1505,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z1505,Z1505⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2963,(zp false [23,30,33] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(zp true [11,28] [32] 0 1 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u16 Z1633 16),(zp true [14,31,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [30,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 61 0 [63,53,29] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 18 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1158,(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),Z1158,Z1158⟩,⟨bk45.1.1.2.2.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R (R Z2651 u20 20) u56 56),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z345,(zb 42 2 (by decide)),Z345,Z345⟩,⟨Z1306,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1306,Z1306⟩,⟨(R u120 Z2087 120),(zp false [6,23] [40] 1 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2811 u56 56),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11] [16,32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1541 u26 26),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u90 Z2992 90),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u84 Z1019 84),(zp true [14,61] [32] 0 1 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [54,57] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 62 0 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1179,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1967 u6 6),(zp true [31,41,61] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u84 Z2674 84),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z455,(zb 48 2 (by decide)),Z455,Z455⟩,⟨Z1369,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),Z1369,Z1369⟩,⟨Z2176,(zp false [9,20] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R u120 Z2875 120),(zp false [20,24,53] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,(zp true [11,47,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.2.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3061,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z1052,(zp true [22,61] [16] 1 0 (by decide)),Z1052,Z1052⟩,⟨Z1768,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 0 [61,59,47] (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(zb 29 3 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1195,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z1195,Z1195⟩,⟨Z2006,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z503 78),(zb 54 2 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),Z1420,Z1420⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,33] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u120 Z2891 120),(zp false [20,53,54] [] 0 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1610,(zp true [14,26,28] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk45.2.2.1.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3103 u92 92),(zp false [33,57,63] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z1094,(zp true [31,41] [32] 0 1 (by decide)),Z1094,Z1094⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 11 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1100,(zp true [31,61] [16] 1 0 (by decide)),Z1100,Z1100⟩,⟨Z1837,(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,33,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 31 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1201,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72),Z1201,Z1201⟩,⟨Z2020,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z2020,Z2020⟩,⟨Z2744,(zp false [17,23,57] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 56 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2916,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1621 u127 127),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk109.2.2.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 15 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1140 70),(zp true [41,61] [32] 0 1 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1879,Z1879⟩,⟨bk113.2.1.2.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z300,(zb 38 2 (by decide)),Z300,Z300⟩,⟨Z1254,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1254,Z1254⟩,⟨Z2054,(zp false [3,39] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2776 120),(zp false [17,39,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z576 16),(zb 61 2 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1513 u94 94),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u90 Z2976 90),(zp false [23,51,63] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z959 u20 20),(zp true [11,47] [16] 1 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1639 16),(zp true [14,37,61] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [33,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 20 2 (by decide)),Z88,Z88⟩,⟨Z1163,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,59,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z350 u72 72),(zb 44 2 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,30] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u120 Z2820 120),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1574,(zp true [11,31,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.1.2.2.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk43.2.2.2.1.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z1028 84),(zp true [21,41] [32] 0 1 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [21,37,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u49 Z2505 49),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(zb 26 0 (by decide)),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1184,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z1184,Z1184⟩,⟨(R u70 Z1979 70),(zp true [31,59,61] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z483 u26 26),(zb 51 2 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1383,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1383,Z1383⟩,⟨Z2201,(zp false [9,63] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u120 Z2880 120),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3073,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨Z1065,(zp true [26,37] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1779,(zp true [22,31,35] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(zp false [3,23,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zu 63 1 [61,59,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 3 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1108,(zp true [35,37] [32] 0 1 (by decide)),Z1108,Z1108⟩,⟨Z1847,(zp true [26,28,61] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 33 2 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2032,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z2032,Z2032⟩,⟨(R Z2756 u56 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(m.conC 2 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1469,(zp true [11,14,22] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72) u127 127),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1625,(zp true [14,28,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk109.2.1.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1150,(zp true [47,61] [16] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1886,(zp true [28,35,37] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,20,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z324 u8 8),(zb 41 1 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1279 u26 26),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2076,(zp false [3,57] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2802,(zp false [17,53,63] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z584 16),(m.conC 6 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1517 u94 94),(zp true [11,22,38] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.2.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2984,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z969 84),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1644 16),(zp true [14,47,61] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2456,(zp false [51,53] [46] 0 1 (by decide)),Z2456,Z2456⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 23 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1167,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨Z1944,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1944,Z1944⟩,⟨(R u120 (R u84 Z2667 84) 120),(zp false [9,20,23] [] 0 0 (by decide)),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 47 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u120 Z2868 120),(zp false [20,23,30] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1579,(zp true [11,37,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(zp true [21,61] [32] 0 1 (by decide)),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1731,(zp true [21,47,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(zb 27 3 (by decide)),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1188,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),Z1188,Z1188⟩,⟨(R u70 Z1985 70),(zp true [35,47,59] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z492 78),(zb 52 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1404,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1404,Z1404⟩,⟨Z2205,(zp false [17,23] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R u120 Z2884 120),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1599,(zp true [14,22,26] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3079,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3079,Z3079⟩⟩,⟨⟨Z1072,(zp true [28,31] [32] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1784,(zp true [22,31,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 63 1 [61,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1122,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z1122,Z1122⟩,⟨Z1853,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 35 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1229,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1229,Z1229⟩,⟨Z2043,(zp false [3,6] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2762 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(m.conC 8 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1489,(zp true [11,14,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2952,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(zp true [11,21] [32] 0 1 (by decide)),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1630,(zp true [14,31,35] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 61 0 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1154,(zp true [59,61] [32] 0 1 (by decide)),Z1154,Z1154⟩,⟨Z1890,(zp true [28,37,38] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2642,(zp false [6,23,57] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z342,(zb 41 5 (by decide)),Z342,Z342⟩,⟨(R u90 Z1286 90),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u120 Z2081 120),(zp false [6,18] [46] 0 1 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2808 u56 56),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zb 62 4 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1528,(zp true [11,26,47] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk107.2.1.2.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u90 Z2988 90),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z988,(zp true [14,37] [32] 0 1 (by decide)),Z988,Z988⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [21,22,31] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2485 u80 80),(zp false [53,57] [46] 0 1 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 23 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1176,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),Z1176,Z1176⟩,⟨Z1960,(zp true [31,38,59] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨(R u120 Z2671 120),(zp false [9,23,30] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 10 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1365,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1365,Z1365⟩,⟨Z2155,(zp false [6,63] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R u120 Z2872 120),(zp false [20,23,54] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1583,(zp true [11,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(zp false [23,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u127 127),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(zp true [22,41] [32] 0 1 (by decide)),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1754,(zp true [22,26,28] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 0 [62,59,47] (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(zb 29 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1192,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z1192,Z1192⟩,⟨Z1990,(zp true [37,47,59] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 Z499 90),(zb 53 4 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u120 Z2888 120),(zp false [20,33,53] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1604,(zp true [14,22,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u92 92),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1090,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z1090,Z1090⟩,⟨bk43.1.1.2.2.2.2,(zp true [22,35,38] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R u120 (zu 63 1 [55,47,31] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1128,(zp true [37,59] [32] 0 1 (by decide)),Z1128,Z1128⟩,⟨Z1867,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1867,Z1867⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 37 2 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u84 Z1238 84),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2048,(zp false [3,23] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2772 120),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z565,(m.conC 1 (by decide)),Z565,Z565⟩,⟨Z1506,(zp true [11,21,22] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z2968 u26 26),(zp false [23,30,53] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [11,31] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1634,(zp true [14,31,61] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [30,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 18 4 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1159,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨bk45.1.2.1.1.2.1,(zp true [28,41,47] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2652 u20 20),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z346,(zb 42 3 (by decide)),Z346,Z346⟩,⟨(R u90 Z1341 90),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2089 120),(zp false [6,23] [46] 0 1 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2812 u56 56),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z618,(zp true [47] [16,32] 0 1 (by decide)),Z618,Z618⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2993,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1021 84),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp true [21,28,31] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk49.1.1.1.2.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 24 2 (by decide)),Z139,Z139⟩,⟨Z1180,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1969 u6 6),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2681,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z459,(zb 48 4 (by decide)),Z459,Z459⟩,⟨Z1371,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z1371,Z1371⟩,⟨Z2177,(zp false [9,23] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u120 Z2876 120),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z750,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),Z750,Z750⟩,⟨Z1587,(zp true [11,47,61] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.1.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3065,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩,⟨⟨Z1057,(zp true [22,61] [32] 0 1 (by decide)),Z1057,Z1057⟩,⟨Z1769,(zp true [22,28,31] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 29 5 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1196,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z1196,Z1196⟩,⟨Z2012,(zp true [38,47,59] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2731,(zp false [17,23,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(m.conC 3 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1423,(R (R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1423,Z1423⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,39] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u120 Z2892 120),(zp false [20,53,57] [] 0 0 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1612,(zp true [14,26,31] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3104 u92 92),(zp false [39,54,63] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z1095,(zp true [31,47] [16] 1 0 (by decide)),Z1095,Z1095⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1102,(zp true [31,61] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z1840,(zp true [26,28,31] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 11 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1203,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u72 72),Z1203,Z1203⟩,⟨Z2021,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),Z2021,Z2021⟩,⟨Z2751,(zp false [17,23,63] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 56 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1466,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1622 u127 127),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 15 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z1143 u94 94),(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,(zp true [28,31,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 38 3 (by decide)),Z320,Z320⟩,⟨(R Z1275 u26 26),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,(zp false [3,51] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2785,(zp false [17,51,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z577 16),(zb 61 4 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1514 u94 94),(zp true [11,21,61] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u90 Z2979 90),(zp false [23,53,57] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z960 u20 20),(zp true [11,47] [32] 0 1 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1641 16),(zp true [14,38,61] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [33,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1164,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u84 Z2663 84),(zp false [9,17,20] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z351 u72 72),(zb 44 4 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [6,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R u120 Z2823 120),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1575,(zp true [11,35,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.1.2.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u84 Z1031 84),(zp true [21,47] [16] 1 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(zb 26 1 (by decide)),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1185,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z1185,Z1185⟩,⟨Z1980,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z1980,Z1980⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z486 78),(zb 51 3 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),Z1385,Z1385⟩,⟨Z2202,(zp false [17,18] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R u120 Z2881 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(zp true [14,21,28] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.2.1.1.1.2,(zp false [23,57] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3075,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z1067,(zp true [26,47] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1780,(zp true [22,31,37] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2522,(zp false [3,23,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1110,(zp true [35,38] [32] 0 1 (by decide)),Z1110,Z1110⟩,⟨Z1849,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1849,Z1849⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 33 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2035,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Z2035,Z2035⟩,⟨(R Z2757 u56 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 59 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1470,(zp true [11,14,28] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1626,(zp true [14,28,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1151,(zp true [47,61] [32] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1887,(zp true [28,35,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2626,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z325 u8 8),(zb 41 2 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u90 Z1281 90),(R (R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2077,(zp false [6,9] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2803,(zp false [18,20,23] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨Z589,(zb 62 1 (by decide)),Z589,Z589⟩,⟨Z1518,(zp true [11,22,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u90 Z2985 90),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u84 Z970 84),(zp true [14,21] [32] 0 1 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1645 16),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2482,(zp false [51,57] [46] 0 1 (by decide)),Z2482,Z2482⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1168,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z1168,Z1168⟩,⟨Z1946,(zp true [31,37,47] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨Z2668,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zb 47 2 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1360,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u120 Z2869 120),(zp false [20,23,39] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1580,(zp true [11,37,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z1038 84),(zp true [22,31] [16] 1 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1742,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zu 63 0 [62,61,59] (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 28 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1189,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),Z1189,Z1189⟩,⟨(R u70 Z1987 70),(zp true [35,47,61] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zb 53 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1407 u92 92),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,(zp false [17,23] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R u120 Z2885 120),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1600,(zp true [14,22,28] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3089,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z1082,(zp true [28,35] [32] 0 1 (by decide)),Z1082,Z1082⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,31,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R u120 (zu 63 1 [59,55,47] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u70 Z1124 70),(zp true [37,38] [32] 0 1 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1856,(zp true [26,37,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.2.1.1,(zp false [6,9,20] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 35 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u120 Z1231 120),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2044,(zp false [3,18] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2763 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 59 4 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1490,(zp true [11,14,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(zp false [18,51] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z922 84),(zp true [11,22] [32] 0 1 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u16 Z1631 16),(zp true [14,31,37] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zu 61 0 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1155,(R (zp true [59,62] [16] 1 0 (by decide)) u127 127),Z1155,Z1155⟩,⟨bk45.1.1.2.2.1,(zp true [28,37,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2649 u56 56),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z343,(zb 42 0 (by decide)),Z343,Z343⟩,⟨(R u90 Z1287 90),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u120 Z2083 120),(zp false [6,20] [40] 1 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2809 u56 56),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z615 u92 92),(zb 62 5 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1534,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1534,Z1534⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u90 Z2990 90),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u84 Z1016 84),(zp true [14,41] [32] 0 1 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1673 u92 92) u94 94),(zp true [21,22,59] [] 0 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2486 u80 80),(zp false [53,63] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 23 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1177,(R (R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1177,Z1177⟩,⟨Z1964,(zp true [31,38,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 (R u84 Z2672 84) 120),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 48 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1366,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1366,Z1366⟩,⟨Z2170,(zp false [6,63] [46] 0 1 (by decide)),Z2170,Z2170⟩,⟨(R u120 Z2873 120),(zp false [20,23,57] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1584,(zp true [11,41,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3052,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z1042,(zp true [22,47] [16] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z1755,(zp true [22,26,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨Z182,(zb 29 1 (by decide)),Z182,Z182⟩,⟨Z1193,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z1193,Z1193⟩,⟨Z1996,(zp true [37,47,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z501 90),(zb 53 5 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1411 u92 92),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u120 Z2889 120),(zp false [20,39,53] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1606,(zp true [14,22,61] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨Z2329,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z2329,Z2329⟩,⟨(R Z3101 u92 92),(zp false [30,33,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z1091,(zp true [31,35] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1807,(zp true [22,38,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u70 Z1131 70),(zp true [37,61] [32] 0 1 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1875,(zp true [26,47,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 37 3 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2049,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u120 Z2773 120),(zp false [17,30,53] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z567,(zb 61 0 (by decide)),Z567,Z567⟩,⟨Z1507,(zp true [11,21,28] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z2972 u26 26),(zp false [23,30,57] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z936,(zp true [11,35] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1636,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [30,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 18 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1160,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(zp true [28,47,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2653 u20 20) u56 56),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z347 u72 72),(zb 42 4 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1342 90),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2092 120),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2816 120),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [11,28,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2999,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1022 84),(zp true [21,26] [32] 0 1 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1678,(zp true [21,28,47] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk49.1.1.2.1.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 62 0 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 24 3 (by decide)),Z141,Z141⟩,⟨Z1181,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z1970,(zp true [31,47,59] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z463,(zb 48 5 (by decide)),Z463,Z463⟩,⟨Z1374,(R (R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1374,Z1374⟩,⟨Z2178,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2178,Z2178⟩,⟨(R u120 Z2877 120),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z764,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),Z764,Z764⟩,⟨Z1588,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1588,Z1588⟩,⟨bk109.1.2.2.1.2,(zp false [23,53] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3067,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z1058,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),Z1058,Z1058⟩,⟨Z1772,(zp true [22,28,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 63 0 [61,47,31] (by decide))⟩⟩,⟨⟨⟨Z194,(zb 30 3 (by decide)),Z194,Z194⟩,⟨Z1197,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z1197,Z1197⟩,⟨Z2015,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z2015,Z2015⟩,⟨Z2734,(zp false [17,23,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u90 Z505 90),(zb 54 5 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1432,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),Z1432,Z1432⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2893,(zp false [20,53,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1615,(zp true [14,26,37] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk45.2.1.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3105,(zp false [39,57,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1096,(zp true [31,47] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
