import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s37288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 8560136020396645777450) (lf 57349)) (node (lf 12416524425) (lf 1135017070347386952) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 7822347338732888768584) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 846766893925957644) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3359035) (lf 9003074060844199149628) (lf 1138699)) (node (lf 1974465) (lf 9371954882630858309662) (lf 1974465) (lf 1974465)) (node (lf 100948774286038799349235726) (lf 122606687879206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 1062937482520002574) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159251) (lf 3244399) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 109963377180726) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 140752455336016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177937) (lf 936839992696242214) (lf 16175177937) (lf 16175177937))) (node (node (lf 1581217) (lf 12483584058) (lf 1581217) (lf 1581217)) (node (lf 140200551833759) (lf 9371810780636921724982) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 7010591485112017682440) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 8707628904894762926116) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1204363) (lf 3326221) (lf 1153049059365027882) (lf 1204363)) (node (lf 12550758539) (lf 1080987068958376032) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 9371900865823608832078) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 1044928579017981964) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797121270128132100) (lf 3260741) (lf 1153035866970128452) (lf 9887797121270128132100)) (node (lf 1089973376418857106) (lf 9298023796645367906344) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412365) (lf 950373881590972452) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574823) (lf 7010591488410552565774) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101165137297544) (lf 3375485) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 6124958618387998687240) (lf 2023647) (lf 2023647)) (node (lf 1675407238955417700) (lf 855781796473192498) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 88255274378863047984037892) (lf 16107724912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 9372080996614564446262) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 7231979435594699227144) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050138345532) (lf 1153024869706203172) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8707709980683172020280) (lf 4630814725)) (node (lf 15906218155) (lf 100066161770526) (lf 15906218155) (lf 15906218155)) (node (lf 13758980235) (lf 950362884595482632) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1071960072789655564) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739465) (lf 3375445) (lf 1006739465) (lf 1006739465)) (node (lf 135802505322675) (lf 131952938975276) (lf 135802505322675) (lf 135802505322675)) (node (lf 7583965257) (lf 1062965521945559082) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 1153035863346249742) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805797013) (lf 13087522846) (lf 10805797013) (lf 10805797013)) (node (lf 16980123837) (lf 113263388508236) (lf 16980123837) (lf 16980123837)) (node (lf 614427) (lf 1044923083607834632) (lf 614427) (lf 614427)) (node (lf 2023667) (lf 936853186835775550) (lf 2023667) (lf 2023667))) (node (node (lf 12282306727) (lf 1080963977066709046) (lf 12282306727) (lf 12282306727)) (node (lf 46734412128261) (lf 9298113878533520130106) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1153055654153191432) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 8560054953404329705510) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355835527) (lf 3424553) (lf 1153025970828460092) (lf 13355835527)) (node (lf 1958079) (lf 8264979101420431556638) (lf 1958079) (lf 1958079)) (node (lf 114912724082885) (lf 116012436029452) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1062977062656868364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 151738241949700) (lf 3539297) (lf 151738241949700) (lf 151738241949700)) (node (lf 12953526455) (lf 9371846803936382615596) (lf 12953526455) (lf 12953526455)) (node (lf 1728595) (lf 140751649865788) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 8560136008302017871892) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399822) (lf 878304193193394216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405471) (lf 138553498501216) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 7010510420318724866056) (lf 2056347) (lf 2056347)) (node (lf 17248985273) (lf 140753461575790) (lf 17248985273) (lf 17248985273))) (node (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 9298086860234290741312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 90170691190796) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 8707800042780114944038) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 1153024870108856362) (lf 155655)) (node (lf 8560118005452542083208) (lf 1135019269370642508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 9371873840927309676616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1044925280483049484) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3277117) (lf 7674728344649111994430) (lf 5033517067)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 116011094507580) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590605) (lf 6936714440123032567822) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805764245) (lf 3408241) (lf 10805764245) (lf 10805764245)) (node (lf 103916399648923) (lf 123157516910646) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 87970057125896) (lf 729111) (lf 729111)) (node (lf 17248952529) (lf 140748629737510) (lf 17248952529) (lf 17248952529))) (node (node (lf 303139) (lf 13423108168) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 9298077847537477845046) (lf 35738356260921) (lf 35738356260921)) (node (lf 778319) (lf 8707691939896383438856) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 6936804524210208047140) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3375377) (lf 1153055656434892842) (lf 1597587)) (node (lf 33538124898341) (lf 1144052854756982908) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044949476249747652) (lf 9298239990318203011150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145191) (lf 846774590507466764) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 3408201) (lf 1153055658179723332) (lf 5301854223)) (node (lf 31339772796967) (lf 8265069178910537269288) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465225) (lf 140752454975524) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573222) (lf 7674692289463813898254) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080595987) (lf 3506557) (lf 2080595987) (lf 2080595987)) (node (lf 68723570860077) (lf 116561118134336) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023575) (lf 7674485120582419595272) (lf 2023575) (lf 2023575)) (node (lf 16980549875) (lf 855785095008075832) (lf 16980549875) (lf 16980549875))) (node (node (lf 125905692598437) (lf 17046986878) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728417) (lf 8265006138411358617658) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153045214564941984) (lf 7674728314962298044424) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180221) (lf 7674728330355460833316) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 1153025970560024632) (lf 11074183301)) (node (lf 15906218149) (lf 112160789856286) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 936823495659749384) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1044939574134423564) (lf 7315742763) (lf 7315742763))) (node (node (lf 149538950201356) (lf 3359063) (lf 149538950201356) (lf 149538950201356)) (node (lf 135802505322663) (lf 7527091331768779194412) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178595533) (lf 140752455024682) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943823) (lf 8781713106670514438158) (lf 16040943823) (lf 16040943823))) (node (node (lf 14832378005) (lf 878304192522305566) (lf 14832378005) (lf 14832378005)) (node (lf 35738356244535) (lf 138552156323916) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 6272631650169745866760) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 140750240350270) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503646887) (lf 1144021519950659638) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 9371954898024021098554) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 765690004797243404) (lf 1892547) (lf 1892547)) (node (lf 14093884496544365527102) (lf 8560118003799113007142) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3260715) (lf 8781532987974186729532) (lf 1122313)) (node (lf 12819193999) (lf 7822284265248361283614) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323589) (lf 17181696012) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 140753326931980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1745045) (lf 3309923) (lf 1745045) (lf 1745045)) (node (lf 12953526441) (lf 8855355984270085161004) (lf 12953526441) (lf 12953526441)) (node (lf 1990867) (lf 950373883335802942) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 747687708834709540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014166282391) (lf 13087637548) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117047) (lf 139654889193596) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 1153012773199069192) (lf 6510321741) (lf 6510321741)) (node (lf 140753999134904) (lf 7010510435711887654948) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11342766245) (lf 954870336271843392) (lf 11342766245) (lf 11342766245)) (node (lf 13893181639) (lf 9298113881832055013440) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 103364830920716) (lf 7852564517) (lf 7852564517)) (node (lf 17249067249) (lf 8781695105466144456742) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1153025969620500522) (lf 1138821)) (node (lf 10994736873683535806474) (lf 1008919577168183374) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 9298239987019668127816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 846767993437601804) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3440961) (lf 8707800055974254477374) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 112161460944936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 116012436684880) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167116) (lf 1153011674090078222) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12416458903) (lf 3539313) (lf 12416458903) (lf 12416458903)) (node (lf 105015911276715) (lf 105565599039546) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 846751500762972168) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 855777398426681386) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 13826023502) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 9298086854736732602422) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827023) (lf 7010609499510527197192) (lf 1827023) (lf 1827023)) (node (lf 9372081034555501134010) (lf 1153022670682914852) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 1153024870645727282) (lf 1409359877)) (node (lf 59927477723179) (lf 9297915704756752678942) (lf 59927477723179) (lf 59927477723179)) (node (lf 1044949476249731208) (lf 9372081013107238862932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145189) (lf 936849882931986444) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480971) (lf 3457357) (lf 8781713142954398154832) (lf 10671480971)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 950357389318963242) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182222) (lf 1153024868229808142) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269907) (lf 3408255) (lf 1269907) (lf 1269907)) (node (lf 1423205656064114732) (lf 139650862661696) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510288969) (lf 7674512142180183867400) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 1071957877122252856) (lf 16980549845) (lf 16980549845))) (node (node (lf 1026913085091496068) (lf 878304194132918326) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602264933595545760) (lf 7600959380553625829434) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 8781587002582412951560) (lf 942181) (lf 942181)) (node (lf 141304224653501) (lf 8781587017975575740452) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8560226100085774745656) (lf 1105927)) (node (lf 1400999) (lf 131951999451166) (lf 1400999) (lf 1400999)) (node (lf 59928820162573) (lf 140746615939080) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 936856480001851404) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 7600896322462261133356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579145) (lf 950373882933149752) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 936836693356052500) (lf 17114718415) (lf 17114718415))) (node (node (lf 120957017735316) (lf 918841536971112478) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823350956087) (lf 131955220676686) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 7231862342004387381256) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 1044949473497514064) (lf 16577781943) (lf 16577781943))) (node (node (lf 1384489) (lf 918841538850160698) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 9298059838636526469184) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1062927584632881164) (lf 1990851) (lf 1990851)) (node (lf 141304358985967) (lf 7674692302657953431590) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11342520455) (lf 3195187) (lf 8781587031169715273788) (lf 11342520455)) (node (lf 16040386703) (lf 9371810767442782191646) (lf 16040386703) (lf 16040386703)) (node (lf 990906280989769924) (lf 950362884998135822) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016382146554406048989228) (lf 747685508603494414) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2080563219) (lf 3309929) (lf 2080563219) (lf 2080563219)) (node (lf 34638710399027) (lf 9298086849239174463532) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632900) (lf 1004417079266902084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 855774099891798052) (lf 16175194345) (lf 16175194345))) (node (node (lf 8191210140627843104910) (lf 900827139401121836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 8264979114614571089974) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 7674611221371986198536) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 8781397866791225835556) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160359) (lf 1135014321366990912) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 9371954901322555981888) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 127554087092236) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 6936777505910978658346) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8560226092389193351210) (lf 1138823)) (node (lf 11611234443) (lf 1135023665269669972) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 9298167931624653324364) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 828755793682972684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3547567) (lf 1153051259730493502) (lf 5167489035)) (node (lf 133603213598867) (lf 139649252048936) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125265038) (lf 1004393987374891044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 7674611224670521081870) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416360585) (lf 3252619) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 116560715481146) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728711) (lf 1062924286097981448) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 1062942981286101034) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 9371900852629469298742) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 8707709954294892953608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329235005) (lf 8560136017098110894116) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 7010609525898806263864) (lf 2483134469)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 1004392885984198664) (lf 5302214667) (lf 5302214667)) (node (lf 16175145161) (lf 882808885621522444) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124955783) (lf 3440975) (lf 1153051262549065832) (lf 113810124955783)) (node (lf 101717107957927) (lf 112161729380396) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 950363986388828202) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735783) (lf 1153029266276384782) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579275) (lf 3539327) (lf 10671579275) (lf 10671579275)) (node (lf 12685107373) (lf 123158724870216) (lf 12685107373) (lf 12685107373)) (node (lf 680011) (lf 828750301493657608) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 936852087324147772) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192706764834) (lf 927841589735833654) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630403) (lf 7600977394952135344186) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8781695088973470040072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 1153049058962374692) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 7231979464182001549372) (lf 9597689991)) (node (lf 1564839) (lf 7084369466302363254814) (lf 1564839) (lf 1564839)) (node (lf 100344237589254090412032012) (lf 116009885581324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1062963868517138444) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 7600959372857044434988) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080978823360118984) (lf 1062965523153518652) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946257) (lf 7231862348601457147924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120958896832660) (lf 1134996726899245086) (lf 120958896832660) (lf 120958896832660)) (node (lf 69823216705567) (lf 131955623329876) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 1153011673687425032) (lf 2056403) (lf 2056403)) (node (lf 17249001705) (lf 140751448309840) (lf 17249001705) (lf 17249001705))) (node (node (lf 31338833174537) (lf 1080971125435793466) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 9298077853035035983936) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 738671705165299724) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 1153024869840420902) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13490004101) (lf 3424567) (lf 8781695117560772362300) (lf 13490004101)) (node (lf 1581229) (lf 8265069173412979130398) (lf 1581229) (lf 1581229)) (node (lf 1062970472298815684) (lf 140752454795278) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057873069) (lf 855771899660582926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302679) (lf 3309933) (lf 1302679) (lf 1302679)) (node (lf 67624059232299) (lf 9298239971626505338924) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704470204565) (lf 1062965524495695952) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 1071946882005975076) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329823) (lf 1144008874291871788) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 7822284278442500816950) (lf 17114325179) (lf 17114325179)) (node (lf 1843421) (lf 6936777487219280986120) (lf 1843421) (lf 1843421)) (node (lf 8523833459) (lf 6936741473815424745508) (lf 8523833459) (lf 8523833459))) (node (node (lf 15637749925) (lf 1144021520621748288) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453701) (lf 7600977402648716738632) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 17181179916) (lf 15906676901) (lf 15906676901)) (node (lf 17248952513) (lf 8707691958588081111082) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 8707709972986590625834) (lf 155653)) (node (lf 15637881001) (lf 927853686511222860) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745221) (lf 8265069196502723313736) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 855774093314916364) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3391803) (lf 1153051259596275772) (lf 1006739467)) (node (lf 12953428137) (lf 9372080983420424912926) (lf 12953428137) (lf 12953428137)) (node (lf 100949364644900102929465358) (lf 116009886548010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 1071944681774759950) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559979) (lf 112162400469046) (lf 105016045559979) (lf 105016045559979)) (node (lf 729171) (lf 140753058463827) (lf 729171) (lf 729171)) (node (lf 141303419314385) (lf 1044926383753330726) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1843361) (lf 13087752250) (lf 1843361) (lf 1843361)) (node (lf 17114325151) (lf 7822320307239519846454) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 7231952413996934955016) (lf 1810637) (lf 1810637)) (node (lf 16980599019) (lf 8781415881189735350308) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335435) (lf 3211535) (lf 8781713122063677227050) (lf 1335435)) (node (lf 15772115115) (lf 1144037463741677664) (lf 15772115115) (lf 15772115115)) (node (lf 114912455598217) (lf 8855446074954330406990) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040680) (lf 1062942977795899404) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 3293509) (lf 1153049061109858372) (lf 1171471)) (node (lf 8929061901273685835922) (lf 9371810772940340330536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 1004417077119418404) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 7674674275065304383502) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101165808402568) (lf 3391869) (lf 101165808402568) (lf 101165808402568)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 1826967) (lf 6789041405042750504968) (lf 1826967) (lf 1826967)) (node (lf 1675403390463279188) (lf 936846589766008882) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10773348921001831055364) (lf 16912769148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557171361) (lf 7379562422871689527354) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 7674701293364533772296) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088509751603462204) (lf 7674701308757696561188) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 1153024871048380472) (lf 10000343173)) (node (lf 130303739125925) (lf 102265185058846) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 1004406080123928584) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1098981670956531724) (lf 1925227) (lf 1925227))) (node (node (lf 5435940877) (lf 3391829) (lf 5435940877) (lf 5435940877)) (node (lf 100617327796375) (lf 138550008840236) (lf 100617327796375) (lf 100617327796375)) (node (lf 7584096337) (lf 1071972721200316458) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 8707908115977032499214) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684894363) (lf 819744752982736926) (lf 12684894363) (lf 12684894363)) (node (lf 16980091053) (lf 116561923440716) (lf 16980091053) (lf 16980091053)) (node (lf 1007643) (lf 1062937482117349384) (lf 1007643) (lf 1007643)) (node (lf 2089207) (lf 1044939577892864062) (lf 2089207) (lf 2089207))) (node (node (lf 11342766215) (lf 1080971125167358006) (lf 11342766215) (lf 11342766215)) (node (lf 97926681079912863791333380) (lf 9371900854828492554298) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 87970459795468) (lf 1876131) (lf 1876131)) (node (lf 2089087) (lf 1153014974235623462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 7674728343549600366652) (lf 11208417415)) (node (lf 1958031) (lf 9297996769550045495326) (lf 1958031) (lf 1958031)) (node (lf 130306155323595) (lf 129756532932620) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1071984262045827084) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 3162467) (lf 1220755) (lf 1220755)) (node (lf 12416639145) (lf 7600977387255553949740) (lf 12416639145) (lf 12416639145)) (node (lf 696403) (lf 140752455172156) (lf 696403) (lf 696403)) (node (lf 1657386792662171728) (lf 8707709960891962720276) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777367054) (lf 1135014319756378152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117051) (lf 139653010145376) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443580601) (lf 6272640672762163413028) (lf 16443580601) (lf 16443580601))) (node (node (lf 57727112224777) (lf 927848738507571264) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9371873836529263165504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 91270202834956) (lf 7315693637) (lf 7315693637)) (node (lf 17249067261) (lf 8781587019075087368230) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 7674701312056231444522) (lf 548883)) (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 8855392028460266979400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1062939679260966924) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3350935) (lf 8560172060188781084734) (lf 10403045515)) (node (lf 63225878437907) (lf 102265856147496) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405666967755) (lf 122608164274236) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 7674584203072756809742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659209) (lf 3457393) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393267) (lf 131953610063926) (lf 138001394393267) (lf 138001394393267)) (node (lf 680007) (lf 738665108095467528) (lf 680007) (lf 680007)) (node (lf 9445818464107210014928) (lf 801734202898137130) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 319523) (lf 13691543628) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 7822347328837284118582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1040479) (lf 8781478916191355863048) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 7674674287159932289060) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7674692309255023198258) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1144052856904466556) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 9372081009808703979598) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 140749434142732) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789794827) (lf 3424585) (lf 8707908152260916215888) (lf 43432789794827)) (node (lf 31339772796951) (lf 9298167911833444024360) (lf 31339772796951) (lf 31339772796951)) (node (lf 62128917192783) (lf 950352991003951142) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 8560136005003482988558) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080595979) (lf 3539325) (lf 2080595979) (lf 2080595979)) (node (lf 68723839311917) (lf 123158187999296) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108007568218308758) (lf 1152999579059339272) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16443662549) (lf 936849888300892216) (lf 16443662549) (lf 16443662549))) (node (node (lf 774711505958748292) (lf 17046683715) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953526433) (lf 8855301948771138011194) (lf 12953526433) (lf 12953526433)) (node (lf 9445746397716005126304) (lf 1153029265873731592) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224719085) (lf 1153029267752779812) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 7674728341350577111096) (lf 13221666949)) (node (lf 15906349229) (lf 113260301500446) (lf 15906349229) (lf 15906349229)) (node (lf 42336231399437) (lf 1004417075240370184) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1062953972912341004) (lf 7449960491) (lf 7449960491))) (node (node (lf 149538950201352) (lf 3424599) (lf 149538950201352) (lf 149538950201352)) (node (lf 7010591510958326464662) (lf 7600878308063751618604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573321) (lf 950363986925699122) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 1153051256509267982) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14832607393) (lf 864780749256523806) (lf 14832607393) (lf 14832607393)) (node (lf 35738356244511) (lf 139651667968076) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 936856485370658884) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503515783) (lf 864793393975787578) (lf 15503515783) (lf 15503515783)) (node (lf 125907840344261) (lf 7600959383852160712768) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 846754799297871884) (lf 1990891) (lf 1990891)) (node (lf 14093884494345342271550) (lf 8707691956389057855526) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4899020805) (lf 3309867) (lf 1153029269363392572) (lf 4899020805)) (node (lf 16040419471) (lf 8265006123018195828766) (lf 16040419471) (lf 16040419471)) (node (lf 130306960662733) (lf 87970460360718) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930605) (lf 140753461166092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295408773) (lf 3178857) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 9371864818334892130348) (lf 1581241) (lf 1581241)) (node (lf 1728659) (lf 1004417078864248894) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 765702107344224292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282383) (lf 819749701120606252) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 7084387493895012302902) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 6789167505832317108232) (lf 8389402717) (lf 8389402717)) (node (lf 135256306679992) (lf 7674593222366639472676) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12416524455) (lf 1008913531800387648) (lf 12416524455) (lf 12416524455)) (node (lf 15503794375) (lf 9371900858127027437632) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 104464342564876) (lf 6778560549) (lf 6778560549)) (node (lf 17249067233) (lf 1153049059096592422) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 7674728333653995716650) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1135020366734786638) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 8265069198701746569292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 936839987327189004) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3473729) (lf 8781587032269226901566) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 116559507521576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 122609506451536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 6936723447322287325198) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416376969) (lf 3178869) (lf 12416376969) (lf 12416376969)) (node (lf 102816351084699) (lf 109963645616186) (lf 102816351084699) (lf 102816351084699)) (node (lf 581655) (lf 855758700151930888) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 882798996190953514) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 14228414548) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 9371873831031705026614) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 7231970428395444469768) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 7010609514903689986084) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 8707718984583891894322) (lf 2483101701)) (node (lf 59926403964941) (lf 94568603549726) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 9298240000213807661152) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1062950674377408524) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 3539277) (lf 1153051260938453072) (lf 113810124955787)) (node (lf 34638307680295) (lf 102266124582956) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 950360687853895722) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 7674701296663068655630) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 106115557187757) (lf 112163608428616) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 738678308946083848) (lf 761931) (lf 761931)) (node (lf 16443547861) (lf 140749837697080) (lf 16443547861) (lf 16443547861))) (node (node (lf 1026915284114751620) (lf 864791194952532022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 7822320309438543102010) (lf 565315) (lf 565315)) (node (lf 876647) (lf 9002947931467330224136) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 1153035864822644772) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 8707800052675719594040) (lf 1006706695)) (node (lf 1564843) (lf 138549069316126) (lf 1564843) (lf 1564843)) (node (lf 51132458639373) (lf 140752454746120) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 1062957271447273484) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8855274919476792344620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353741) (lf 140752455139384) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 1062937482922655764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 990895282853200020) (lf 954870333990141982) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823350956063) (lf 138552290541646) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 7674584199774221926408) (lf 2056415) (lf 2056415)) (node (lf 17249001717) (lf 1062963872007028816) (lf 17249001717) (lf 17249001717))) (node (node (lf 31338833174565) (lf 954865386523361338) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 9371846814931498893376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 1071934784021839884) (lf 1990819) (lf 1990819)) (node (lf 141304358985919) (lf 8560136018197622521894) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13490004103) (lf 3227955) (lf 9002947960054632546364) (lf 13490004103)) (node (lf 16040583311) (lf 7822320294045380313118) (lf 16040583311) (lf 16040583311)) (node (lf 1062963875027697860) (lf 1004406080526581774) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824868412175078228012) (lf 801728704132038670) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080563207) (lf 3342697) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399019) (lf 9371873825534146887724) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762089264516544363790356) (lf 1062965523690389572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952559) (lf 936838893184614436) (lf 17248952559) (lf 17248952559))) (node (node (lf 8191210140627843072142) (lf 918841537910636588) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911309471) (lf 9297996782744185028662) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 8560054936911655288840) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 1153012775078117412) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104447402121) (lf 1144019866924613667) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 9298239982621621616704) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 129753110380556) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 8707664936990316838954) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8707800044979138199594) (lf 1204359)) (node (lf 15772000427) (lf 1135023667417153620) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 9371954907919625748556) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 846770192460890124) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 3178821) (lf 1153052359242137662) (lf 3020005381)) (node (lf 837769598262853778) (lf 7084387486198430908456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092016033906830) (lf 950352990869733412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007367613317292) (lf 1153014972625010702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416458889) (lf 3449251) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 123157785346106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023635) (lf 140746615259144) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 1098971778305130538) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 55528088969221) (lf 15033172035) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953575609) (lf 9298167919530025418806) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 8781496930589865377800) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 8707709969688055742500) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 7231970454783723536440) (lf 4630618117)) (node (lf 59927477723149) (lf 7527046288075924013086) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291179273090748661770) (lf 1004393985495842824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145129) (lf 936852081955274764) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892706439) (lf 3457359) (lf 1153055660595642472) (lf 13892706439)) (node (lf 101717107957911) (lf 113261241024556) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965261) (lf 950367284923760682) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 8560226076996030562318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550660251) (lf 878294296917508126) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021037) (lf 131954818023496) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007699) (lf 846764700003172360) (lf 1007699) (lf 1007699)) (node (lf 8523800691) (lf 1044938478381236284) (lf 8523800691) (lf 8523800691))) (node (node (lf 10847144904496058220550) (lf 954863187500105782) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 8265060181606887161914) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1153049057083326472) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 8781713118765142343716) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 7674701321951836094524) (lf 11208302727)) (node (lf 1368207) (lf 9297978755151535980574) (lf 1368207) (lf 1368207)) (node (lf 100344827885064449117683724) (lf 116011093688332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 1071971067906097164) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331240) (lf 7822320301741961707564) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1080987069898670284) (lf 1062972120223285308) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913489) (lf 6936741465019331723284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 138552693194836) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 6272640657369000624136) (lf 1728667) (lf 1728667)) (node (lf 17249001657) (lf 1062977066146562152) (lf 17249001657) (lf 17249001657))) (node (node (lf 57728185999399) (lf 1135009371618508858) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 7822347334334842257472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 846758097832804364) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099733975230) (lf 7674701309857208188966) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111941) (lf 3506487) (lf 9003056046445689634876) (lf 110512261111941)) (node (lf 1974445) (lf 9298113863140357341214) (lf 1974445) (lf 1974445)) (node (lf 1695823) (lf 950352989795991572) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 882793497424855054) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 34638576115755) (lf 9372080991117006307372) (lf 34638576115755) (lf 34638576115755)) (node (lf 1098999269653364932) (lf 140751447679056) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175177961) (lf 140748495519780) (lf 16175177961) (lf 16175177961))) (node (node (lf 15100813471) (lf 1144021519279570988) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866527) (lf 8265006136212335362102) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045)) (node (lf 8523833451) (lf 7010528450110397169700) (lf 8523833451) (lf 8523833451))) (node (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 7822338331533634011208) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 765702099425329164) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 7010609518202224869418) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 8781496949281563050026) (lf 548869)) (node (lf 15637749897) (lf 1008918477656555596) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 882795691481792524) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3178813) (lf 1153052359107919932) (lf 2885787659)) (node (lf 16174653609) (lf 94569274638376) (lf 16174653609) (lf 16174653609)) (node (lf 100949364644900102929432590) (lf 116010826072120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 140748226936846) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282224791) (lf 3342703) (lf 12282224791) (lf 12282224791)) (node (lf 138001528627387) (lf 113261912113206) (lf 138001528627387) (lf 138001528627387)) (node (lf 729159) (lf 140753058463839) (lf 729159) (lf 729159)) (node (lf 17248952553) (lf 1062940782262845478) (lf 17248952553) (lf 17248952553))) (node (node (lf 15101075617) (lf 12886237248) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751548574) (lf 9298059833138968330294) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2072797) (lf 7674674271766769500168) (lf 2072797) (lf 2072797)) (node (lf 16980598971) (lf 1153014974101405732) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3244303) (lf 1153051258388316202) (lf 1597579)) (node (lf 8633913990596238000266) (lf 1135039058432458864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 9298167932724164952142) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1071950177184858124) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080497675) (lf 3342661) (lf 1153051260133146692) (lf 2080497675)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 5436465229) (lf 1044957720103157796) (lf 5436465229) (lf 5436465229)) (node (lf 69826438324303) (lf 7010609502809062080526) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101165808386184) (lf 3416479) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738222026797) (lf 112163071557696) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 6936615357632695353352) (lf 2023623) (lf 2023623)) (node (lf 13724936101522781798484) (lf 1062947379332612146) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773348923200854310916) (lf 16913031292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559201) (lf 7600923351756606799930) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564942032) (lf 8560145008904202862600) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224768245) (lf 8560145024297365651492) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 7674701319752812838968) (lf 11074084997)) (node (lf 130304812884139) (lf 105563719991326) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893197963) (lf 936823494854443016) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 140750105313292) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940873) (lf 3473749) (lf 5435940873) (lf 5435940873)) (node (lf 135801968418983) (lf 139649520484396) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912858317001) (lf 1098994318964588586) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 8781695092272004923406) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12684845205) (lf 878301993499017246) (lf 12684845205) (lf 12684845205)) (node (lf 1135012671898730668) (lf 123158993305676) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 104576584825608356753915930) (lf 140748226887688) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023655) (lf 1062953976402378814) (lf 2023655) (lf 2023655))) (node (node (lf 127005875314855) (lf 1135007172595253302) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 8855446063959214129210) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 738668406630367244) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902529118) (lf 6936804525309719674918) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 8560172059089269456956) (lf 13356032135)) (node (lf 11476983951) (lf 9371783745845017919518) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871749) (lf 129757338238988) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 140753058463756) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14295408787) (lf 3195235) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 7822338316140471222316) (lf 12416639145) (lf 12416639145)) (node (lf 1745107) (lf 950367286265937982) (lf 1745107) (lf 1745107)) (node (lf 1657386792662138960) (lf 1153024868632461332) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86441664369572064459407374) (lf 11543085091) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 138554572243056) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (node (lf 17248886969) (lf 6789149506826970382372) (lf 17248886969) (lf 17248886969))) (node (node (lf 57728185999369) (lf 954868679756480547) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 93469226123276) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002353) (lf 1153035864956862502) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8560145027595900534826) (lf 77978150488493595035746308)) (node (lf 10994520700901422022666) (lf 954876381639639118) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754491495030974873608) (lf 9298113886230101524552) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257863) (lf 1071946878649925644) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3375425) (lf 1153029269497610302) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 105564391079976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858300559) (lf 116011228725310) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307497500845) (lf 8707601871202370748430) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12416376981) (lf 3482023) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 138550679928886) (lf 103916399583387) (lf 103916399583387)) (node (lf 679959) (lf 747672307484426248) (lf 679959) (lf 679959)) (node (lf 1990771) (lf 828755800662409258) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 13691805772) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 8265069186607118663734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 9002839845076273135624) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 8560118002699601379364) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3457297) (lf 8560136024794692288562) (lf 1089541)) (node (lf 59926403964965) (lf 92369580261406) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 9298239993616737894484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257833) (lf 855785088431357964) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789794823) (lf 3342667) (lf 8781695128555888640080) (lf 43432789794823)) (node (lf 34638441930791) (lf 9371954888128416448552) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223439) (lf 1044957720237375526) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573198) (lf 8707709957593427836942) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3959676955) (lf 3359103) (lf 3959676955) (lf 3959676955)) (node (lf 1423172670715281452) (lf 131954281152576) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288981) (lf 6789068426640514777096) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1044936279357980728) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1026915284316102818) (lf 17047249022) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17248559289) (lf 9298023806540972556346) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877)) (node (lf 141304224719037) (lf 8560226089090658467876) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 8707746009480191049784) (lf 13221798021)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 1044957718224109576) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 1071961172301299724) (lf 7181262891) (lf 7181262891))) (node (node (lf 149538950184968) (lf 3473751) (lf 149538950184968) (lf 149538950184968)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595529) (lf 140751649783858) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718439) (lf 1153055654555844622) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607381) (lf 878307491057238046) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956091) (lf 116562057658446) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 6936714436824497684488) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1062957274937262148) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005875298439) (lf 878307492936286266) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 7822320312737077985344) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 855761998686830604) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 1153022670817132582) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4899282953) (lf 3326251) (lf 8560226102284798001212) (lf 4899282953)) (node (lf 12819161231) (lf 8855301933377975222302) (lf 12819161231) (lf 12819161231)) (node (lf 130306960629957) (lf 122606285078542) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 140753863868428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408773) (lf 3211625) (lf 14295408773) (lf 14295408773)) (node (lf 1515689) (lf 7822347323339725979692) (lf 1515689) (lf 1515689)) (node (lf 1744981) (lf 1098994320306765886) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 828752502127525924) (lf 16175194349) (lf 16175194349))) (node (node (lf 8191075032088930599054) (lf 878301994438541356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 7527109351664846848054) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 6936741458422261956616) (lf 6241820749) (lf 6241820749)) (node (lf 140753999036600) (lf 8560036937906308562980) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11342766217) (lf 1080971125838446656) (lf 11342766217) (lf 11342766217)) (node (lf 13490512007) (lf 8855446067257749012544) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 107762877497356) (lf 15906709733) (lf 15906709733)) (node (lf 17249067201) (lf 8781713119864653971494) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 8560172049193664806954) (lf 1335429)) (node (lf 10994736881380117200906) (lf 1135020368882270286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614661) (lf 8855365009061525962828) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 140748628738060) (lf 16577781927) (lf 16577781927))) (node (node (lf 909820593553129611) (lf 3506497) (lf 1153035866567475262) (lf 909820593553129611)) (node (lf 102816619585683) (lf 123156577386536) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 127558315409512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 7674593210272011567118) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805747849) (lf 3195253) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109995) (lf 112162668904506) (lf 138001260109995) (lf 138001260109995)) (node (lf 974871) (lf 882780298318807048) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 936842191719497770) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 175926223011896) (lf 8855392018564662329398) (lf 175926223011896) (lf 175926223011896)) (node (lf 1826975) (lf 7674692286165279014920) (lf 1826975) (lf 1826975)) (node (lf 68727732084797) (lf 7231970443788607258660) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 1153025970157371442) (lf 4630585349)) (node (lf 33538124849165) (lf 6715389548831227346974) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9372081019704308629600) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 140749836845068) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892706443) (lf 3359055) (lf 1153052360450097232) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 105564659515436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 950362886877184042) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090831) (lf 1153025967741452302) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1532059) (lf 3473791) (lf 1532059) (lf 1532059)) (node (lf 12953559227) (lf 113263120072776) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 747685508200841224) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 855787294031331388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 878307492667850806) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 9298059835337991585850) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1153035862943596552) (lf 942183) (lf 942183)) (node (lf 139104127525053) (lf 8707908128071660404772) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1153035866164822072) (lf 2617319431)) (node (lf 1400975) (lf 139648580960286) (lf 1400975) (lf 1400975)) (node (lf 59928551661581) (lf 116009482878988) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 140750642249740) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9371783753541599313964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353737) (lf 950373883201585212) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 6272631656766815633428) (lf 1974385) (lf 1974385))) (node (node (lf 120958896832666) (lf 1008913529518686238) (lf 120958896832666) (lf 120958896832666)) (node (lf 34638576148511) (lf 139651802185806) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (node (lf 16577896681) (lf 1071971071261786192) (lf 16577896681) (lf 16577896681))) (node (node (lf 22542605918217) (lf 954870335869190202) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 140747017928716) (lf 1597603) (lf 1597603)) (node (lf 141304358887615) (lf 8707709970787567370278) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110512261111943) (lf 3277107) (lf 1153035866433257532) (lf 110512261111943)) (node (lf 1071961176328683662) (lf 9298059819944828796958) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1062970472298815690) (lf 1004417075643023374) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091627) (lf 828750301896310798) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691241495) (lf 3178861) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 9371900847131911159852) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974726248130400632852) (lf 140751649931332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194321) (lf 1044925284241702948) (lf 16175194321) (lf 16175194321))) (node (node (lf 8191210140077751713934) (lf 1080971124496269356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866551) (lf 9371783759039157452854) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 1153014972222357512) (lf 15101305037) (lf 15101305037)) (node (lf 8389615731) (lf 6567806592340562624548) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416524453) (lf 1144019869408149568) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 9372026958916594040896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 130852622024716) (lf 16443613413) (lf 16443613413)) (node (lf 141304224555201) (lf 1153019372550635562) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 8781587021274110623786) (lf 1335431)) (node (lf 102815948431499) (lf 1144030864524427348) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 8855392031758801862734) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454227529) (lf 855777391849848844) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5167489029) (lf 3195205) (lf 8560226106682844512324) (lf 5167489029)) (node (lf 1089973376620322978) (lf 9371783751342576058408) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1712209) (lf 950362886474530852) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1153019370671587342) (lf 1957999) (lf 1957999))) (node (node (lf 87970997764232) (lf 3187075) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227824150619963546) (lf 131953878499386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728663) (lf 720654014831771656) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 140748898172970) (lf 2007157) (lf 2007157))) (node (node (lf 10773096719422698307588) (lf 15033983072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953575585) (lf 9371954895824997842998) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457348696) (lf 9002857859474782650376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347516) (lf 8781496945983028166692) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 7674692312553558081592) (lf 2483200005)) (node (lf 11611234469) (lf 9297933719155262193694) (lf 11611234469) (lf 11611234469)) (node (lf 13893214411) (lf 950352988990685192) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 1044938474622779404) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892837519) (lf 3490127) (lf 1153052362329145452) (lf 13892837519)) (node (lf 135802102669491) (lf 116559775957036) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 950373881993625642) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 8707800029585975410702) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 878296495940796446) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 138551887888456) (lf 16980091067) (lf 16980091067)) (node (lf 679963) (lf 855771899257929736) (lf 679963) (lf 679963)) (node (lf 8523800679) (lf 1062952876890751036) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811120682653817520134) (lf 954870335600754742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7822347331036307374138) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8781713103371979554824) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 1153051257985663012) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 8560145037491505184828) (lf 13355786375)) (node (lf 1958055) (lf 9371765731446508404766) (lf 1958055) (lf 1958055)) (node (lf 100344827939109294114947084) (lf 122608163454988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 1098992666072973324) (lf 16846250155) (lf 16846250155))) (node (node (lf 151734014066692) (lf 3490145) (lf 151734014066692) (lf 151734014066692)) (node (lf 171527639580712) (lf 8855337969871575646252) (lf 171527639580712) (lf 171527639580712)) (node (lf 1080987069898670280) (lf 1071972722408276028) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 1153014973027663892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960965571011592206) (lf 1144021518340046878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 139652204838996) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 6789149491433807593480) (lf 2056395) (lf 2056395)) (node (lf 16577798329) (lf 1071986464424575084) (lf 16577798329) (lf 16577798329))) (node (node (lf 57727112241161) (lf 1135014320964337722) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 8265069192104676802624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 882786895388639244) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099197104318) (lf 8560145025396877279270) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490266249) (lf 3178809) (lf 1153049060572987452) (lf 13490266249)) (node (lf 1581225) (lf 8855446048566051340318) (lf 1581225) (lf 1581225)) (node (lf 61028331806735) (lf 950363984912433172) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 936836692953399310) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1499287) (lf 3162479) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990909030104334484) (lf 140751650029648) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347153) (lf 765703206855852070) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12953329823) (lf 12215148598) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 8855301946572114755638) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1153019370268934152) (lf 16980353237) (lf 16980353237)) (node (lf 8523833403) (lf 7674611236765148987428) (lf 8523833403) (lf 8523833403))) (node (node (lf 128105521160357) (lf 927851487487967304) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 8265060189303468556360) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 801730896981164044) (lf 16443547813) (lf 16443547813)) (node (lf 9482770506746634698944) (lf 7231970447087142141994) (lf 9482770506746634698944) (lf 9482770506746634698944)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 9002857878166480322602) (lf 90119)) (node (lf 128105521160329) (lf 1080976073842098252) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 9298086864632337252424) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 936838887815544844) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3244349) (lf 1153055657642852412) (lf 2885804043)) (node (lf 131954281644200) (lf 7084324435803647606824) (lf 131954281644200) (lf 131954281644200)) (node (lf 100949364644899552838074382) (lf 122607895838776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 6272631653468280750094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 116560447045686) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 140753327775852) (lf 974937) (lf 974937)) (node (lf 16175145169) (lf 1071947981517602854) (lf 16175145169) (lf 16175145169))) (node (node (lf 15101075617) (lf 13087801408) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 6936777502612443775012) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1153052357899960362) (lf 1335443)) (node (lf 1417261) (lf 1135039060579942512) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 9371954909019137376334) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 140748897206284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080497671) (lf 3375433) (lf 1153052359644790852) (lf 2080497671)) (node (lf 34638441930803) (lf 7600977385056530694184) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412361) (lf 1062972118612672548) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 7231970431693979353102) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 113262583201856) (lf 68723839311931) (lf 68723839311931)) (node (lf 1630359) (lf 7010402333927667777544) (lf 1630359) (lf 1630359)) (node (lf 1675407238955302996) (lf 140749435043890) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 95119098552453) (lf 17046683683) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559293) (lf 7822284280641524072506) (lf 17248559293) (lf 17248559293)) (node (lf 1013431976714698912) (lf 1153025967338799112) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224768237) (lf 8707718976887310499876) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221568645) (lf 3522847) (lf 8707718987882426777656) (lf 13221568645)) (node (lf 12684992677) (lf 109961766567966) (lf 12684992677) (lf 12684992677)) (node (lf 8634004080183119200394) (lf 950373879711924232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 936853181466918924) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435924489) (lf 3490133) (lf 5435924489) (lf 5435924489)) (node (lf 105015642742935) (lf 6863008545114027376684) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573325) (lf 140751649718314) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 1153049057485979662) (lf 17114718443) (lf 17114718443))) (node (node (lf 12684894357) (lf 837759151492251678) (lf 12684894357) (lf 12684894357)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 6125057697579801018376) (lf 1827037) (lf 1827037)) (node (lf 2023607) (lf 1071961175657136190) (lf 2023607) (lf 2023607))) (node (node (lf 12282290311) (lf 1135014320695902262) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 9298167921729048674362) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 747675606019325964) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902398014) (lf 7674674288259443916838) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 8707746011679214305340) (lf 7305658333200028598407)) (node (lf 16040419495) (lf 7600923336363444011038) (lf 16040419495) (lf 16040419495)) (node (lf 121510062301381) (lf 17181597708) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722662957) (lf 1071986461069115404) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1220741) (lf 3228003) (lf 1220741) (lf 1220741)) (node (lf 1515703) (lf 8265060173910305767468) (lf 1515703) (lf 1515703)) (node (lf 1728707) (lf 936853181668393022) (lf 1728707) (lf 1728707)) (node (lf 1657386792527921232) (lf 1153051256911921172) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88521357615255) (lf 11544059948) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691372703) (lf 139654083887216) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 8781397851398063046664) (lf 6510321749) (lf 6510321749)) (node (lf 140753999134952) (lf 6936723459416915230756) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10920724715757726105608) (lf 954868685058244672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5302198343) (lf 8855392024062220468288) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 101165807632396) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002305) (lf 8707908129171172032550) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 8707718980185845383210) (lf 1106053)) (node (lf 10994736881380184383522) (lf 954876383787122766) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527523827993837576) (lf 8855446071655795523656) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 140748494503948) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3408193) (lf 8560226103384309628990) (lf 13624270987)) (node (lf 11289920815357227327522) (lf 109962437656616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967751) (lf 122608298491966) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127393965) (lf 8781388847497343172622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10805764233) (lf 3506545) (lf 10805764233) (lf 10805764233)) (node (lf 138001394393259) (lf 139650191573046) (lf 138001394393259) (lf 138001394393259)) (node (lf 778263) (lf 828737101985054728) (lf 778263) (lf 778263)) (node (lf 8255348851) (lf 846770199171924010) (lf 8255348851) (lf 8255348851))) (node (node (lf 417827) (lf 13825761358) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 8855364996966898057270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 1153022668803866632) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 8707691955289546227748) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3490065) (lf 8707709977384637136946) (lf 872488965)) (node (lf 33538124898317) (lf 7084306415907579953182) (lf 33538124898317) (lf 33538124898317)) (node (lf 1044949476249747592) (lf 9372026969911710318676) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608430249) (lf 882806686598234124) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067773902854) (lf 3391821) (lf 1153049061915164752) (lf 9961593097067773902854)) (node (lf 31339772698647) (lf 9372080988917983051816) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965263) (lf 140752454991910) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541540430) (lf 8781496933888400261134) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302683) (lf 3383707) (lf 1302683) (lf 1302683)) (node (lf 1423205656265465914) (lf 138551351017536) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 5973385289) (lf 6936642379230459625480) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 1062950677867495480) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412490009117514285188) (lf 837769597188259894) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559265) (lf 9371810782835944980538) (lf 17248559265) (lf 17248559265)) (node (lf 876645) (lf 8707800026287440527368) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 8707800041680603316260) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 882795696851320965) (lf 3260709) (lf 1153029269094957112) (lf 882795696851320965)) (node (lf 1062952877763674276) (lf 123155906297886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 140751649439752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 140750239547404) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 7084387488397454164012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556937) (lf 140752455090226) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 765699907515662356) (lf 16040911055) (lf 16040911055))) (node (node (lf 103364831690900) (lf 900827138461597726) (lf 103364831690900) (lf 103364831690900)) (node (lf 35738356211743) (lf 123159127523406) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 7010501413119470108680) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 140750643003460) (lf 17114783927) (lf 17114783927))) (node (node (lf 8486322021408760414342) (lf 900827140340645946) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 8855337980866691924032) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 936826793187459084) (lf 1925283) (lf 1925283)) (node (lf 141304358985975) (lf 7231970444888118886438) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9740205152082650513412) (lf 3162419) (lf 8707800054874742849596) (lf 9740205152082650513412)) (node (lf 16040583335) (lf 9298023791147809767454) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898132676) (lf 950352989393338382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 738678309348737038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8855364991469339918380) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 950373883738456132) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 846766900637040676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140627843104918) (lf 900814494413422636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 7822257256844736544822) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 7231889363602151653384) (lf 8389369941) (lf 8389369941)) (node (lf 140753864818872) (lf 8707610890496253411364) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 15637749927) (lf 1135012670153392192) (lf 15637749927) (lf 15637749927)) (node (lf 15503843527) (lf 9298167925027583557696) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 114359947362316) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 1153051258119880742) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1153029268155433002) (lf 1597573)) (node (lf 12550774955) (lf 1080980471888609364) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147973) (lf 8855446073854818779212) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 801734195516096524) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020005387) (lf 3522881) (lf 1153049060707205182) (lf 3020005387)) (node (lf 133603213631667) (lf 138549740404776) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 17181179999) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368015970476) (lf 6936741461720796839950) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12416458901) (lf 3277173) (lf 12416458901) (lf 12416458901)) (node (lf 7010609527555859234970) (lf 113262180548666) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 103367511432038938879508502) (lf 936823494652559368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1044928582776586282) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 15033172003) (lf 1466531) (lf 1466531)) (node (lf 12953575613) (lf 9298113876334496874550) (lf 12953575613) (lf 12953575613)) (node (lf 1843297) (lf 8560136001704948105224) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 7674692301558441803812) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1153035865762168882) (lf 1409392645)) (node (lf 59927477723173) (lf 6862963501421172195358) (lf 59927477723173) (lf 59927477723173)) (node (lf 7181279307) (lf 116012436152400) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 855787287454646284) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 3408207) (lf 1153055658985029712) (lf 10671480967)) (node (lf 105015777091763) (lf 109962706092076) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 1004406082405629994) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 7674728318260832927758) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472891) (lf 116561655005256) (lf 139101174472891) (lf 139101174472891)) (node (lf 761883) (lf 765699906710355976) (lf 761883) (lf 761883)) (node (lf 1135041812513980628) (lf 882808891795603516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10846928731713944436742) (lf 918841538581725238) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1614019) (lf 9371846811632964010042) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 8707908112678497615880) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 8781695104366632828964) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 1153051259327840312) (lf 2617368583)) (node (lf 1958059) (lf 6863008537417445982238) (lf 1958059) (lf 1958059)) (node (lf 100344827939109294114947140) (lf 122606552645644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1044949469739221004) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 1008921229322191048) (lf 1004417078730031164) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 6936714443421567451156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120958896783508) (lf 1080971123556745246) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705591) (lf 123159530176596) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 8781388844198808289288) (lf 1728715) (lf 1728715)) (node (lf 16577896633) (lf 1098992669026058320) (lf 16577896633) (lf 16577896633))) (node (node (lf 57727112241189) (lf 1008913531397734458) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 8855355995265201438784) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 87970862497804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 8781496947082539794470) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11342520453) (lf 3359031) (lf 8707908141265799938108) (lf 11342520453)) (node (lf 1417385) (lf 8265060166213724373022) (lf 1417385) (lf 1417385)) (node (lf 1062970472097464516) (lf 140751649488910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 846764700405825550) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237139) (lf 3244397) (lf 1237139) (lf 1237139)) (node (lf 33539064422427) (lf 8855446056262632734764) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330671253) (lf 140752455237700) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 1062939682751217700) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1319071) (lf 1135014320024813612) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 7600923349557583544374) (lf 12819325087) (lf 12819325087)) (node (lf 16980386013) (lf 6789203534629336137736) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 6789167521225479897124) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342749833) (lf 1144019866924638272) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 9372081002112122585152) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 134151156957196) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 7010591503803715354666) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1153035865225297962) (lf 1597575)) (node (lf 129205167038635) (lf 1144030866671910996) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147913) (lf 9298113889528636407886) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 936842186350477324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167751181) (lf 3227973) (lf 8707800059272789360708) (lf 5167751181)) (node (lf 1089971177395601554) (lf 8265006128515753967656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523156041) (lf 1004406082002976804) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 6936804512115580141582) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101165808402580) (lf 3219847) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224218816401005428890) (lf 138550948364346) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827015) (lf 6051171642093026263048) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 846774597218435122) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10773348923201055662114) (lf 16107462768) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17248559295) (lf 9298239977124063477814) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 1153024867827154952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675216444) (lf 9002857874867945439268) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 8560136028093227171896) (lf 4630683653)) (node (lf 12684992683) (lf 9371720695450234617886) (lf 12684992683) (lf 12684992683)) (node (lf 15772262603) (lf 1004403881100640264) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 1062952873400696844) (lf 15638012073) (lf 15638012073))) (node (node (lf 927828394254614662) (lf 3539279) (lf 1153055660864077932) (lf 927828394254614662)) (node (lf 105015642841255) (lf 123156845821996) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223433) (lf 1044951123436044330) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 8781587005880947834894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 10940039198) (lf 12550627467) (lf 12550627467)) (node (lf 12953559213) (lf 139651399532616) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 936836692550746120) (lf 1007691) (lf 1007691)) (node (lf 8523800631) (lf 140750106132540) (lf 8523800631) (lf 8523800631))) (node (node (lf 10847144912192639614982) (lf 1008913531129298998) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 9371873833230728282170) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1153051256106614792) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 6936741474914936373286) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 8707718990081450033212) (lf 10134610055)) (node (lf 1564815) (lf 7084387480700872769566) (lf 1564815) (lf 1564815)) (node (lf 100344827939109294114897932) (lf 116011630624780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 140751447654412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 3514795) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 9298059827641410191404) (lf 12953526455) (lf 12953526455)) (node (lf 1080987069898653896) (lf 1071979319478042684) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 7231970434992514236436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399830) (lf 11275624488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 131956428636256) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 6936723444023752441864) (lf 1663131) (lf 1663131)) (node (lf 17248985321) (lf 140753327358060) (lf 17248985321) (lf 17248985321))) (node (node (lf 31338833158153) (lf 1144021520219095098) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 8855365002464456196160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 140747420631052) (lf 7047258181) (lf 7047258181)) (node (lf 9445881518900173848766) (lf 8560226090190170095654) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 900812293645844612) (lf 3277113) (lf 8781713131959281877052) (lf 900812293645844612)) (node (lf 1974441) (lf 9298167906335885885470) (lf 1974441) (lf 1974441)) (node (lf 100949364644900102929465414) (lf 122606553661476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 1044923084010487822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546515) (lf 3211631) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550600218) (lf 105565330604086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1098999269653364884) (lf 140751447777360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248952557) (lf 828753601639153702) (lf 17248952557) (lf 17248952557))) (node (node (lf 15100813471) (lf 13087719478) (lf 15100813471) (lf 15100813471)) (node (lf 17114325175) (lf 9298023804341949300790) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 6936804508817045258248) (lf 1810645) (lf 1810645)) (node (lf 17114833147) (lf 8560054952304818077732) (lf 17114833147) (lf 17114833147))) (node (node (lf 128104447385737) (lf 1135017068199903304) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 828752495148040204) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 7674692304856976687146) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p37288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac61578db305621a6a387c19103651a6e6d785fd224606440d9804d1a2e36a42398455157208cc8ad42b1855e36cc2fe8d63031644946989123227636140c882b11b2a1ecc1cb81ad068a07440fc82ef060236b46bd860501a20aa41468871100a215c0dc42b18562094c6b8822f1a2d0e7e37f8db48563358c1578db31b6a17f40c5912303221bfc3d586930c86193c32a8db11ae2181c12f8d29010e0844432880510ae447c0e881ac855f358c8928d31224644ec6c2871d22a235ec41a82a5055a368c1588d95055e36b40fc91371b5213bc57286fb1b6a0e7c1434403a2aa206a157d12322a235ec152913b1b0a0ab46d182b11b2a062c30281db055e1e4c3cb8daf1b6a17e437f86930c8619546b8825f1a52021c88f8857100a219410a832904210abe891913b1b0a076c30285dd224a34c448a862707ee457439389131002215415742b183221a6a157d123227636142ee91251a62076c30289150c4e0fdc8ae8727122e2024450862305620abc156871d18923114623915f22ca36a41d9803f08060fec1e385171196203c45c893322ae1c3c55e866d1b5d45961db804d0bfe0f7a387c8fd11c61b5430285dd031631242fc86950c86193c32a85b91b6235c4387911f0f8e1ac421a8480a2bf4494698844922be36a41d9803f078d457e8928c47076e01342ff916307c1457627684ef1b5243e61db804d0bfe0f8248ad1230bba4494698819111da201448a872709de36a402690f8a2b7094c6b848359ac6062c8928d3122b607440fc8dad0bba181441a84ed09de36a41db804d0bfe0f841fb862722ba23aa41acd6322b607e46d686050bba074438e91251a62311c8af8da9076e01342ff88350c4e0fdc1f083df22c715ec27f4835831623ac4768801100a215441a90ff0002458a8afd15b03f236b430285dd03a2062c8928d31007e457c36a862311d623b4400880510aa20d487f91638012037a8afd1251a6200fc8ad81f91b5a181489181d1031645741d985dd113623ac48983c70c461c9c22486690f2645928add1251a62448c89d8d85226e36a41d985e7007e13bc8ad8dad0c0a076c8af87270f26458c42a8801113623ac1e3862308921b5433491658d2e36ba8b1cd8503b618148b0c18b0371457e0ed86050316244c8aec80110aa06e28add12322b306442f981ac95cb345c6d48c471b5e11cc22a823b15ca455e2bf8500a2ab2474431515183164494698912322763614068871105520a4443788011226454489b8da90bce13bc3915151a24644ec6c282a903161c448928d3101a20a44438880510ae07440fc8dad0c0a06e2892d123032201248928daf0bf206ca8a1c857123e21c2892cd170cc60124891913b032245446b881b30356450c2df85f30bfe17f40f4823b1b5211cc6ca8455224a36146b18d7b05522c0c8a9c7470ed5454611991438cc601248918191036617fc23ccda908aa2ae4239c4790a9611ca891c1910492091c11e8daf1b2a345c6b89143224636a42ff82770361453e87b8156a29b19cc8a5c0a111f2207e469881ea29315fc27f514790c620048905145903a227e48c889ea247345c01d82491b5e11542f183b3048e365411e8d7122860214324818d044e064413b81b10b7e17f46d987970ce623d447b8801100e218c44f8213078e0bbc17a84ef1af6448c6985143810a19240c682270322004c016804d009236a469883b30bc61154050881b103a20044038863113e084c1e382ef05ea13bc6bd8db322831c54150513b83ea064489b8da9227606b489ec0491a62345c0168013076606442df85d90be617e42fe8dad1b5e36cc22a84ef078e226c44f8801100e2154471881d227a35c489fc0850466028289ec25704aa09446d88d291ac619143018057031616e40df8711054a0a7c6bd513b83ea44e60c881aaa26f064402685ff035d44d647b913392322132898c5e5007a0692897c65f01260892896c715060e0a82895c3071b2944a62fe91278e2a0a8400981b2a24b0c1c891c0d50541448640d80a08d370c0414d829d002616fc0d945738ae6169a34bc6970b7a1a6a88fc18d00ae06ea88ec829223724bc41e51198a2e210448d88caa22b445488c8bff094a301288cc4bb095e2fe288bc197026204d41505115898212d42548c14a227015430281baa2231394295510f8b1e1fdc2d4510d825e05b2874c59121d1442e0c58189031a3d8a884c4170a55441e32c86d2a20b0c7c881c78f0f1a175a880c13702ea04e401550ff8c0a06f287ec3b709f217ec1f150fb832243e62ff81b28cb3196432b8562a1ef04c4099802aa1eb235c879c925118543c649288d6a1df111424d48bd8b2614ac3e785629023204445e450f8a2a143c3e350ed8b220fa421e84c509290cee3c2821706760c72875c58f099643a61f48498a1cf1e2c3ee50e58b1e133c2ba85a4a1c71e143df50e1887a11ba86fc78b0e320a8286ec5850686056286dc2e7024543663e38319908a237c49b430d861a024411243178632158418b413781fe04dc0ba50d78cf61a242eb50d58cfa1a2c2eb50d3827605ba868c1772191433e1a790c6a19b1b6c36c9076a197161c29685670b394326097816ea18f03d40af44598ad212e422c50c5809206ca861c18d05e6083a860c0d5053d35460c481a09a2b354401c80331a293546702802f1aa1) (ReplayFast.packedGroup 6 0x8dc27c84f71b661efc3cb8ac2a31f06ac6a9818901ae0a9414c8d951b5e08dc6228849123a218c15c8d63056e368c42a91a31ae2085c8bd51098b6606fa028c1ab1aa60624025802b00a244240df85f10c0a36b2622c1ab1aa6461c14c8d950356354c11b85e5065d0f1e1d98455078d0a668bd82ef231e0c1c6b882991a2e06ac6a9803923810a668bd80dfa32e345a06bd17b0356354c06f8daf01ae08dc1168c4481af06ac6a980d7236a36cc2f4917b05de345c01c8299238a365214cc1ab1aa6345c01c80df1b5e035c8da8db30bd245ec17781890f2e0a6241bd1551091037e8bd8837026a037a8ddd0c3237a08328dac1970e2a0a7a41bc0d7100f065c38c829e81bf45ec0d58d53188e312c06f844922ba36a468b85eb0082201c8cb88369147234c45151978356354c1158235188920de0d58d53031202848cb881c900f02140418d7104aa34a206fd17b05de037c113824b04820c746b88d17106e06ac6a9803910ce2464426839f100d45fe89588489077212448e8863106f06ac6a9818904c245ac107439f835645e46a9432f8312069214cc1a5109a2464443833081bf035c0cb829f0b7e172c1cf869481af45ec0d58d5301ae46ac6ca83072369035e0d58d5301aa34c401e917b0532035c067802900260bbc0c48c471896471c6ca832f1b5e46ec6d985f510761e4c3c28331110e24644268837034a037c2f584ed22fd20ee0d58d53007a062439b876309da36b406f85e1107606944698850a37706ac6a9803d031217a48dd432f81aa06ac8e38d951a6245ec1778d53031244c44268919110e0cbc6d987970661471e0d58d5301aa34c401e917b05de463c8e2c3071ae247060d58d5303120694424891d10c6083c106864b237b021c6d882631a5146de0f581ce91f7192404288fb058545ee8de82b91ac60a948db81970356354c0c491c1228236cc2f4917b237f461c0d2517b8356354c0c48849123a21548bd91bea38346f415c8d63057a0aec15291b7002600a406780d51a6247041978db2a387463c0d251c18356354c01e81890bd20694424884f123a240c42a883901be13b42778da9221217c48df51098356354c0c48c4718960f8488491bf9b5a18140eb81b8a37b46dc0cb81ab1aa6062414e829b0e2a033c06a8db31a6217a401e91bb834a213c481883901b946e63028626a36f06ac6a98197235a46d66b891b38456345a8d8cb11235f0d6452251ad844e06ac6a98c47189644bc8d58d9507420d142c28d17047236bc32a87a9061a158a8d5c1ab1aa646a611a8d16a34f09546d88d290c0e469602b81bea3470bcc107820d0b66001c0df51a18c16175a8cfc3ed0055467604280a0a3370ecc27783c4a333219c8cbc919109a06928cac189033d464e4338919109a067a8c8c34b06922902861c64b2185463e0d58d530bd236cc0d58d530bc246363b18daca31706ac6a98189033a46260d58d53230f00e468b518590c62154107820d0b66001c0dd517f9b5245741f14807a2f636b2161c0850356354c6d1818905860844106864905e636bc1258d94858721240d58d5300720624433880710e60b0c6b181a5033a17a42f081d31b6645f46d6517b8eca36d2161c8490356354c01c8da322f636b48bf82c31af5460e2f78640a303442432046798dd21902161c60f032606ac6a98189188e312c0d2819d0bb217942f485eb03a236bc6d98da90e2a0edc2eb86790c821d5488482c300c6073a8bfd17b1b5a21240d58d530072062417d81a50b6217a41478db3054e45f63b18d84a2f721240d58d53007245e60c485e1034945de03281cea2eb012c87e48ef923223ba09fc64f0d2504f609f813d005545ce1af8316a2e30214324821090032154400887d05b545be2c087baa2db219c624911ea2d7192c6d847ff8ffe0032401c803001945a62fc8692a2cf062c15681b9036e181c02b8db104d634a28afc3b30bce13bc1e350c5832243128aec46d08ca158a437c91d10dd1f062ae8474836306442f981b08f731ee42a687c0a2b706440d8515780c214aa8a8c3b707c5451e032852a922f240c48b48099142202448b8722a27b17f40d6c191035944ee8a38210a2530644894512d81aa450247dc80110c60842406c80d11f544ae48e8854a24f064402685ff036144966d6875f1b69448e22480a09893201c42c4c45a25635c2572c649041d245634888358ca2194c2b14805829a158a0e6c5d7005607342eb802b0ea2041c16941b3832217f438a81b300260a7a197c7611b690cb642b82af923e21920d5c2af03d2448c89b8da9032206b489e81aa856309446b842afa24a34c4891913b1b0a06446b1818b055e36cc2fe82b11b460ab41968d95035a06cc0e881f90022004c0268dad1a2e181419781b910ae201443288710e4e35c441a912d1af520d6068828c8e4f021410a86430c9619246d88daf0dda196e3d98692865f36a468b82ef228235ec17d8d71044a195432d827f1b5e11cc6d884550dae2d1a196c2b11b460abc6d985fd2246064419682ef05e2449c6bd432da246358c1588da30e4e35c489d8d8507120ab41578db30bfa062c68b825704aa36c4694860700ae06fc42a8801110a0cb4197823b0f2636bc407cdb50caa1bfc3494727a24644ec6c282b11b460e246b1818b05e6345c042822f065a083434dd1551109)) (q (ReplayFast.packedGroup 6 0x146d182511ac60acc0d58d5303120a3400181a48373062417d822d15c9067e6da819f0ebe36b20cfc8ed033636bc36b81ab1aa61d8431181e11b09066e0028da300a235ec0d58d53031246242fa819b1b5a067c6ca824b0f66203c6b882fb0372358c12d8d29010e08544338919109a36d415881e10ec23612158c1ab1aa6083e0c481a2837300146d180511af6066c6d691890356354c0c482b303ae083c0dc419f800a368c0288d7b0356354c0c4819f045235c412a82511a52358c02b82b303ae43fc107d17f0345066e8c481ab1aa6066c6ca91a9033f01446bd81ab1aa600146d182f103120694424891d10aa218c10783091ae2358c12a82b3234a34a20cdc6fb0bea46240028da300a235ec0d58d530312092c3d986930caa35c417d8d170456466439340df837e001c10a40058356354c1298d712366001448c88670561001606f80511af606ac6a9884d11ce066c12c82611ac636c40e981d70c96181c6c28dad062a062438880050349066e43980511af606ac6a981890b6217942f48daf1b66066c69880d105260bbc17a8d950f66092c1cb8344833706ac6a985e91b6617ac6d480df033616bc0c4804b21fa112468b80852275037e0cf81ab1aa6094c6b880df1b5e08b415f40df858636541298d710356354c0c480df05de097c1308d291b62021c325860722da0852161c2531ae206ac6a98229057d037e06f82bf84a635c40d591b51aa5037e1298d7100a235ec0d58d530312089c12f8261072e34a46d8864b0c0e447c42a8857123a247c42488e501be36cc2f487110346001600285b88533091406fc7b30689035e1568607053101460d58d531a2e00e402880df0312035c1778311232e35c441d819c81af0afc06b8d70857f094c06f40d781be014406b8d9523562a1a06bc1ab1aa6345c02880df0586065c6238c4b01ae035414d82a1057e1c640a681451ac6158c8978d71045646d206bc1ab1aa6345c0c48d311b6a2b3c6d782392262212448e885510c6035a8b8c0910ac52b3e161918e950f06ac6a9825904be469c6b142b184c245ac0d58d530312097c8c3405181be01446c281ab1aa6074c0cfc2591ac5037e0cf80df05610c2612884f71ae10ac615882c3150e0c240288d85156a2ac416c8a8486132a1c0cf8da3058601446c281ab1aa6312c55a8a850712074c6ca8d6306160c2407e874704b605d412e8a330fc20d4c5624a87833e0bbc0d58d53031207445438d71159e358c8bd9184959f07445438d71033e0bbc0d58d53031207bc6d685e104ba36c43259193041d035e0d58d530312035c8b88d70833f067c158cd3f075e36d20cfc19f1b2a46ac0288d851b460e241618acf05e635c415881d1150f462c424891d10aa035a158c0511b0a0b0c8d583890356354c5438acf03a60bcc1588d62833f0b0c0cf8daf1b6a463e1d387b106890e7e3a1876a8627062443e887f123a240c42a884f037206dc2d680010345067e0cf81ab1aa617940288d850312074c6b1825b1a520c4c1288d710c92021c1088867123221348df43138356354c11682b0833f0c4c0d58d530bca368c0288d850312067c424891d10aa218c06b8d710c920e7c1568d6304b6461e6228d28873f06ac6a981890422001c04381b71a52096c6b140d780a2035c6c243138356354c2f280511b0a06241168d7101ae215448e8849230e068a161c39f044e01446c281ab1aa6062416183131ae144b60cb912c8587089c0288d850356354c161918f1ac50b0e0d58d531b2a089c0c4825b04b234a46d1808705e60834431891d0586345a47dc64b18890e7e8dd8d63073e35c412c88faa3770e7c6b8822700a236140d58d53231f074c8c791b584be469e69491a380ae06248d181bb0b5a16cc0cf88371889468e0c4885510ae247448f884910ca067c2d78c44a31f06ac6a981d3044e06246d182ad11f636548c7917b923a21248c548fb844e06ac6a98189049636bc47d8d16a2cf017c295488992062222622c087042111e641c8903109d0f8e31f876a873f089c0288d850356354c0c48313848236bc68b85e500720694424891d10aa035a14cc18903a606e206bc1ab1aa609441298d631b46074c8b340518532035c15c8d63056e368c8bd82a500a2037c1898d710356354c0c4839f1092247442a8257234d0e7e0d58d531a6200f41cf43138356354c698803d1b2a0624114918f123a21248e140518532365406b82b91ac60adc6d182a50356354c0c480510626089c1208d711a2e463c48e82c28627014414c8d9522f606ac6a98c47189611e46d483131ae208a46258c4722f60a6402884791b520c4c6b880d70572358c15b8da31b2a0a940d58d530312463c48e884923120e7e622839f0bd236b418ac7631b650c4e02585f7076e0c4c18a865522ba1a641f190fd0d2a15f437f87ba88f30a646ca80d70572358c15b8da3054a06ac6a981890bd6010423c8d7104523114424891d231f215443191a2988b06ac1978d5289ef06ac6a98229031246ea23cc0d70572358c8bd82a501be06ac6a980410bd6062412b82551b6234a43038057037e215448e88490349014614c8d9501ae0ae46b182b71b4645ec14a82bd05760a940cb81ab1aa606246d78237188a212448e885510c6468c68b8d71062a463c23c82a5076e13dc110805089ef36540d58d531b5e) (q (ReplayFast.packedGroup 6 0x160434287b6a41b1d143148766a417164c3f187430fb513fe39884fea41322341c9426584ca0b4a903c6a30dc943fe3f790fea40b16043de5203899a43a215fc58d057d0ac61c782b110c94806434888ea3ff0d6486cc58b21b147f62ca8105027605d28f2c43d0ac50b362c3856b0ee64792165c2cb0a520b3286cd0d902bd47ee0748572a3cf164c3f391e69aa716546a951f9864e0e3a8fbc6691e89037e1ba80dea3eb057c1588392a3e70a641c851f1a1ee0542441c925110521de49788769b6715fc6d951ef8d8e47b2464c92f1192145a8f6c7490e9a175a41ec34f107a46da8f5c2890569452627291489897150c6d8483d907a0c9c62548979132225a8f4c9351177243445d51e78efe1f6a8e4c58d06b647228f2c7c7224a16728f1c7f50aee16a28eec58f02f647726b1d1031ac50d9e09783668b3314c425e8598a3c313a42b14d6386e20c6c18e82971ac5477e3078640a3bb04141be90c8a3b71e043dd51d98e8e1da28ebc7731b61134e2ba84d30b49475631885d70cea1e0c3db50d38b2a434a8e4c7732392431a8cbc531097e166a869c36121a513fe2be84fe91bb223444a892f11be20f446e919702bd211e44c8846a3a71d1c8e8c371059d473e2b087ba90f3246c43c51cd8e8a1d042eb51bf8af246fa8e5c38f0efa04b44468727925e1c9a8e4c3191b61471e2c28785067a1eea15fc2bf02bd248e49289230f4147164468895125e237c41e88dd02be14dc2ce4d299a5243f214cc299125943462ca80f906ee43428e1c59503730ddc0dc436f8b260dbc8645187a30e20f28e0c7890f0e175a8b5c4e90f0e1c6a422c84522d60e421bdc5930f160dec3f0516389ca458a8dfc4e509fd46f62c18156a3770f2427d51b781ea21928dac88d072146ce2f68692a35b139427d51ab91be2372374c64f0dd200128d4c0d50535469e2c983830d821f7a8d2c78b0efe0d12300c6310c0119e630485ed0cf1466634e86e4a32f14242ce519386fe0a3a8c6c72b0e66462e36386cd0bad462636087d88d671fa43a185930e521cbc3bf86b28d731ddc193879e8d671f6435986b90bad46162c59184a30f24bc46a47278b161c9a1b3c59506ce04140b751858b3a23544978727907a24b43934acf8b162b3a8bec1830af2054a8bdc38f22ef23748b5c8df11290b0e2c781830585450e31c876c90c7163c431513b8ee6432c6d8912591aa4426497892ca1ff160434287bca1fb162c39f83510f8d43c646a90ca9b6703a40a94db18b161cfc1ad87c69ac7088c2eb4d5386e604148694863830a218a698c5370f3d34a64968c4b925e22341c74c4786a61634567c56b051a20ec4918507124a235c2ce4a878e7e0d4441d48e781ce038c01548c38b1e0b0a454c58f0af216a243ac3e9085d21c630a879e90d3249449148658b1a0d2c096815e90c715e43fd85a890b3104c42ac8c3124a22a2426c4e30a5a13d487a90ca9077162c3b9828d0f8e203e491892512611c9e0af85150f8d196e1bc87da8cb31e2c3a185930fda0d8c3ed461781f2047a30ad0f1124518063a185930c52175c3c486b30fb115ce07e811e89ef02a4065431589ca1ccc32c85d686231ca439785d68613237c42242c38aee1fc42d442bf871e0ac641e8299925e2232147c0fd0e9e0b3a146c7730f3d06e607c90d2834b163c2b941a1808206820d1c57f09f9067e2bd83c909f9066e30b86150a55037e3c5874f0fb5018e0c9861722ed002e4378848800b17b434a4003800a368c0288d7b0356354c0c4819b1b6617a4388800b05de0bec6b8819504aa094412b8d291ac636c402b82b30c0e06fc42a8857123a247c42488710522000c0d281a303a646b46c2400b80a235ec0cd8db30e2206ac6a985e9000a368c0c48c47189606e46b880df1ac6064c12e825b033e36c46948087042a219c48c887311ce0a3c14982a5054e002c6c285b90c02180c8db8dad00ca018c3ae852a81bf06e46b880511af6066c6d987110356354c0028da303120acc14788751206216c434828d1a52098c6d8864b0c0e037a146c08700ae442410a41b980a235ec0cd8db30e2206ac6a980051b46062412a825104ae34a46b18db10566015c303828f228606fa0cdc1ab1aa606e40cd85e1224906e60028da300a235ec0d58d530312190c2d9819f1ac60acc1468db104ae098c0dc8d711a5236bc17d8057010e17d437681bf10ae247c432820d09ee089c32d8d94851b01446bd80051b46190c32586451ae236bc12085f5051a0bbc1788d950f661a4c1408298851b06ac6a98189033e358c2d980511af600146d182b30c9635c412a8d2900ae06fc42b891f10e216dc147419f84a209748b58d70833700146d180511af6066c0cf82b3054e358c6c2825d1b62180c8c6419f800a368c0288d7b0356354c0c4819f1b62095c12e82631ae2358c69482fb0c0a015c0438dad042a219c48c8859036e074c8be419f8b6a00146d180511af606ac6a981890c0e358c128825b1ae234a417d8087042a219c48c8873051d066e0cd8daf0372067c6d841b9800a368c0288d7b0356354c0c4825704ba098c6b88d631a5206e4159805710ce31240df419f833636bc0028da300a235ec0d58d53033e247c425886510e206e46b88db5051a0bbc1788d950f5a0e9c11f8344851b06ac6a9828d0472345a146c0511af6) (ReplayFast.packedGroup 6 0x4b161aa812d24ad495607d9254a5871a8c960c4850906144c95fc54102b94af61f484daa4fb49f409046c78d9a1b1c18852bb8c9e1a5295cc52509354a3e3bf87e5251d21661df856d10b213ca928d0f324a213ca05cc0b922194ade2bc8154a50f133494352b589aa4972959c12f255f04141be816e91730f9c05492af11714ac6082910ca55f22ac20852ad9156102a93ec5270a5210b493e876aa557157423b41c5838a1d4430c52a98c7e18d41ef529b826a0cf43c2929aa4b704b492d52a78152240a952c38325471e2c3ed52a189064a7e45d8842a53b48b42b1529b8f7a1eec2b185f50ca61a5294cc04708e54a5e21f85d6a52b14fc3e252938a861f1a948c2210639312e88d9109118f312c463528f8e9e0dfc3ed528d88861ad424948558826215427848b9908222e44814ae595ca158a93cc35b24f236c2945c6630dc54a261de8472a50f0fa424a520da41a48b43dd527d8e3a49f2942c44108e14a0e1f38480a503011c1ee527f8bea1daa93ec3bd09e149ee21f8562921b041c4865279926e0c240b152778fee169293ac7f10b4949ce3618496a1eb43d427847a98f52158a938d1250b3949be279926da1e6235c2ce48c591622312935c4f321e6235c2cd48119022243a8f8c57923e103fe07f802aa4d31dcc3e352678cd21b8a889c63f222610b2932c3bf1e99498e30d876aa4c317ec1ef525f887a124a92ec5790b4d496e3be835521b149262a08480a48317846a851c5826a0cf40a9400d801a233a8cbc5f107bd463e0e082d2a1f7013487d5131886a11fa889c5250ed544062318562988b18fc2184ae5888200aa497c71d0f352496021804709f9247e083891d80ba14aa48dc3d523592436080802a920b1e4c92043158e560c52481c589249113ee27284fa8b0f161c8e248dd8b0e237247ec595220118063f48600909b159c42648f38b0e465a0d0c5eb034123a60c58c44878f178c1e348e58496463a46fc1dd222523360c68ae48b43062489841618b1a05820dbc18b036d0a462c385a0831f063c1484293831e0a4a0ddc18b037506fe0c581be84230634108420d831a0832109c18d042508560c6821487870ecc1e143c587660f12240c589090113d627184f489e3138c278459f8b0e167a3e3c58b0f8d05962c6816482bb16340ae41638b1a058a3e4c58b0f911f162c587c48f9b162c3e644878b12121a242c589090911fe2c4847e89071624241419d83120672417c8df105d232e48f88cc9007247c401489d923e2272425c91f109522c648688b0905b243441648ad923622b2430c91b10c122be49288ca911724944574545925e1512440c92f110110ee445843a91c7222c48248d3911623ca452c88b1149209e4698826902f234c40b487f920621fa41cc903107116e648e85b88fff24743ff48d1923a23f22dcc8e30b71233e47485b8919b23942dc4545919e1512465c8d10a89145e4668516915b232c28b443b915a10ea8ffc77d025a47fa92cc605037b062c0de45998b0e166292bc0f502bf16340af459b8b0e166a8ddc57b2375482e097817701f205ba3e5c58b0f95433e2c690ce8ae70b9c2b951a9832e46a20d1c4e50345478e2c791e2a2bf00fc8af48fb831a23ea886c595221945060cb9140a1cf164c87350ef8b2243ba86fc19721bd0f6e1db83da87c30edc1f0471b89d21c6a186c1950619036627580d8835f06440d741cf8326073a2d5c58f0b5516a62c785a88b4f163c2d345a58b1e1692280c4e50a0113f627284fc888f0eec22343dd876e0f721efc3b707bd12562c8849487eb0ee41fa4225832a089224bc591092d124e2c884928933164424c449b8b22126a3f0c5930fc11f662c987d88fbb164c3ee4d7b80a235ea150c19705410a8e0cb82a2853f065c14f429b832e0a6a14ec197053943060cb90c0a1b703f486d41738b2a05ca864c595219105b62ca816c82df16540b741718b2a05c23edc5930fb51f7e2c987dea3fb0dcc8fe436782f20d9a8b5c77f24151d263a4916aa25f065489741378b2a04da92ac02b11ce03dc08e5253808e11c28eac7690ede48343a091d4a4a3036c0a841758b2a05d2927c3eb0a5549362c18150a49712dc33490b2a49305742a08480a48f10f423a52458c721d9a33ac67523d9490e2c883e90a5549063e187730ffa1e7c31c923f8e3a1daa32dc5930e86196a91ec883107d48ee20f852aa473163c2ba84cf0b4d226644c892889a7163c26952378be6190291ac7430fd248c2919c0fd024148c62c9865b8f16196a2cec5870b391b863b387b70c36198c370522f85320e4a916c7830f02175a915c54f245315843df5227912222ae48d88aaa3131a0433a85d692331f943bf8918925b24bc2c5892d0f8d24662c9918890e72464439522585ae1da2911c7ef0efe164c3a19188a4431df42c583570e7e1f1a8c2d185243f142428390d8a43b1d1c173876c89e7138c27944fb89f646ec1e78694a43701b406651f58b1a47d290cc8ab123620aa90bc2d90725431e3b6860d0a55359e3a1876890170efc20440df8b261f8c06f400d801a234c40548c78b1a0d6c863489991be231a418c8991061355e6dc8d5703ae359a45ac92f116906e62c7817f037148563b3916b0c0113fe27284fea37713948dd419f89ca067a909c8e1112e0e52485c90d121548462948768a41f)))) (q (q (ReplayFast.packedGroup 6 0x50faa20c05b00552a761a98a9ca87f181c0dd543d8daa506aa1dc67f0bad50e602b8605037550de46a93518a5a4d428c3d18702c550d60dd86252867234c42f543180b202faa17c039033950b641b8210a85750ac0f081df1b4950ae7d281e51a9d50a60198d50a84f1794a1291350ce14f6e30185e127b6509601c8d50a847108c8b2542187ce129c240541f867a4fa2a0ec0bd23f9506e3278690a83315f439891aca82f1aec1f7849287ab15ec21e84c90d060f54237529d8b024a72a0ac4250be2011c1f052b583064ad2462c52f1189504e2f685f50ecd034e29884a70b35022e069808b005550462988290a81f12ac351940d0f8a141c288859b259a11faa06c935126e22ec8d5847f0a0a166a7e4c0e90afe05427b6c0470be210941ef4d6581d213f26aacd651f1a3db40ec8d549acb3f240e981df1ac93f266c381d51f913fc648588da9eeb15f42c091509c5317dc2fd87b89c2f160434487bc9a83350478181d51de937f66fe8e291fe208d470b4e29845208ac7144dfd9eea3e1c1178dfca817502c7c28e27046a4022a05d40b045e08a4707540ba3c63e82a04d4091f2e08ac71d5409845e08a470353ff9ffe387c11a8f7c9f0303541514e239c463e0470d822d1c013e0611993fe9c4738fc7cd822b2005382e705822f046a3e02705ce230452382a8cac1d72329501e119906ea80b007400f91ec9bbb00f402080391bb9417617a9010a01b403417d82f12001403682e82f52019500e41888e0a6e314b49b851e39c8a08ac8044187830e478aa00cde5045237829ffc2391ef14ff60fb9138a7f717e40d653df82f24f7a9bfc4830fbb14cc2cd474d8fba1f7c3a691c08c7b18f49bf53f98ad2166a9fbc569096e166a9fac0490a014fce024804d09f94fc62bf91aca7df479c2ce53ed8ad615a45a453eba7d62ae63358ab8a7d72d249dac66d15854e6e9cd88d6908315fc9da4539908622ec420858d01520f9c456853909014fa609a8154a7cf14fc23f53e5a1aa1ef29f1c54d0a9e0c729f0c44500554f7e097815482b347b43ef414f829e153c0ac53dd8eee1e7a8f7c7db23de1f729edc62527b3234c42953d78efa24b29eac13b02e14f4e293842ca69f4d3c92b53d18bc235449e7d17f03754f3639f82cca4db159c9365327a64e0f0a9e5c5810d1e1ef29e4c49109b54f1e21a8482a78b085c18b53c38f0a0c6a9e0c55d0fb9040e35187ca81ff040c07f538986d605ca199c33327114efe33487770f414ef605e8170a777172c34a53b986da1f7a9dbc13102a54ed609a833502a523162b683bf11894ece3c487e0a76344cc40e53af8cde1e829d3d3af274e2c3a9d7d3ad16420d5452a53ad86ae0d6c52153a7a74e2bf29d5c049275317f438753a786b229029d2c04b22a14e8e29a859ca7431834305852aa73b4e7424a539f8ace13d242cc4b310b14e761398492a737222c22e53998e7e24b6496859aa72f2e5c53d835b18614e561df84f2a727226414653918e2e43029c7c71521814e36043820ca71714dc29a90d8a7130d7c9c3c21706394e1610b831ea70702a4758421f843e175a9c0c32302a54dfe1f484cd085d4df6261859ea6f701f41719306a6f30f4407681a2a6ef455410853758d0a43829b9c80f0f8d4d4e170874726a524b649688d4a6e3461c9a8536f8b021a14237536d8c7210a29b5c2970e6d4da617091d8a6cf21a43cf408d811a00aa9b2c86d04214d8e31f84dea2d319548b45335a196479e62588d4a1cf132424b47e7a182055a1b1d335068216143f3877f0f7a17d42c9813506c6439c18e91e70c9e065428d91ed26c30eec2b1535f8d821f7a9aec6c121cd4d6e03680caa6b30ef4238535785022b029aac8e11062032a9a9c7f922854d462b3859aa69f461c865534d826a055a9a5c36d22d54d2630d86e4a68f15342b08156a68b18248e053438a5205d29a0c7db0fbe359c99fc76d0f121e1c30485ef0bad4cf62c1843d08ed4cee8e087d8a673432c1aa887b825a235488d925690f321ec43c83091266231a99bc12d06b21df48c246378c5e18dc2eb53358fce1dfc2c283410f75359e3f68d66919f233c45183c2a66710f4998c26309254cbe008932d8b06453a890c7ff22414afe05492bf09054cae111831ca653160c2b14ab98cd22ae2993c8a510a54c9631d876ea6471b2c36285d6a64317dc1ef4139827202cc0b6531f87ea14aa92dc0f524b54c760549282918b13c4462845ea6371ddc2a25319877a11da98bd11b116a4b26964815ca62b1fac6b35313888211da988d1ab0b394c3e07d807ea61b20c4495530b8f161f82984c0db02414c1e07e8122a60b0fa424953038a7e1172980d1ab0b3d4bfe03880fb25a519d63408674a5fb1d0438d52fb8a52047a97cc55f08e94bde0548160a5eb0f9c89852f38c760bb43b652f18ace14b425883bf24d549b693684f4a5df0f842fb8474a3ab1fbc8ea52ed816202dc01552eb814649ce264843d24e54a9e1f392a6a5d34aac3df50e189924382973c3750fc14b963f487430ed94b8e0e18066a5c31f8c3bf92df8e861f628e2c58523894b7614b871aa5b7149c09052d98e7e49a231ac6350bad4666051919909354b5e33483bf213d4b5621e849aa5a70bb409052d18bfe4542967c52902454b3645d88daa59703e409152c98a261202963c4a12261) (q (ReplayFast.packedGroup 6 0x247c473556581fa0b4aab1c2410d2d463e8c780e30382558616982cb0e960a828c7c0fd25f6463a968c04d25a1557e024915aaabb17d4a48555b813e032243cc13529710ad643c835b0569556609882a2aaaf0124a97555581aa0a82aa9c5c30b9e1a52aa8c1330449553e211892507bd55361f69110a77716fc9dd445f8caa089219fc341067e1a5a22dc45b0a66117aa66d4cd124d552eaa385f70ac61e3c34851978842465aaa4c1350f160c72aa3c5f70ca61a42aa2c8a310a2083aaa1c5c50d2155063cb90b8aa7f02a4240553d84921a5a080c2cb05a60404150553b838e0b4aa9cc2f1163554de3a787deaa6b17d42fb8500aa6716fc2e58690a637163498d553187da10baa97c5f90e1d54b62fe915aaa570fc424d55298afe158aa93c59107d24442a92c0bb0055548e05194d5899a5352a90c36d26bd547e1b683b08ceb19d43de54dd8cde027c22e49c3899a53724e0c9c1138600aa95ec42d257a10c2a8ec5f72749546e02d807ea1eb12c41df90f50b3554662ae9517892e126c1f484dea767506c9d98690aa2b19bc3ce55138652417a5bac4b927f1299609a833902a929761a7834b16e9295e52b8a5d14c948069008390aa233ca42d19044aa1f10d4054815d253e1202a86d20107294e161a181350f0a4e12a85c12d069647d2a80d5011e5d4c0e29a9302aa130394076802aaa0f04d41b8833aaa0b19a43ce5503864e0c945615501a0ae168c82954ff947e02a457954fd86f21e2c9c3c13506724e1a819c13302a93fce7f9900f20660bd482f4ff3a9fa400c1788ff2a9fb0bec179902ea9f70ee4273852aa9f319b437154f784ba09643f052619aca4984a6b54f5838e539a827d04f20ae115471a54f384a6094416940d981ee0362a78c0fb00cd53be2a6856102a153b60998445012953ae0cb819305a153a628d84e905420b42a73c3ed00cd53961a9834d148529761a58a5ca9c717c48a854e1a03e40dc17a9074a9bf138c2b688aea9bb1b0c98254db8d461f2c8f493c6a63704b498d50ef86fe1d3c07e82e3231d251605a90ee9287250c4a2802a92b325644ad802aa9b303ec039811ca9af03a48a453d586ee4f52a6ac6c321d1531626585a6a72b15b49ca4a5d86920d3452e54278472509a9dfc571277d21662978858a4f303d493c54918caa5242a3cc19328f1297e1a88a5ea32b17848ca443b876a10eaa0fc593298913e62fd84f8a1fb1dcc87e53fd8b0a507a942c04527f906862c19284831306240d043c780760f1a935c52d0ace49aa869c0f921a549d60c188a88aef15dc93a53e78d464f9c3e454d38ee60d4c8c254d1908a05829f0c499092e0fc49f04153825e05dc0a954cf8b3212f446d94cd92161b9a869c17d21a5532e25383e708fd532688d858d0eee2194096850d0a89185e0bb8616a98f017420c83f4a98b139c1dc94c38e8614aaa60c77d281d52fe19393be93fb13b44fe54bd8b0605524bbcdb912ee28243368a26a9771eec2b08154a97316140aa4db99b7219a433789749b73281c33589729acb15fc6b24d579b72355c0ee81e31ee152de17587430fda1db244cc8990f3952d63c885629acf0bac6b354b38efa1dcc4ee54b1876e0eec23b4fe98b22527a7dbc1f7035d36e66dc8fe903aa3edaa57c5230ac524b62b3892ca95b0edc1dc842ca8134f4c09153ffa8124ffaa55c35929531f1ca53c51502bd52960cc8e23046e382a462c4b51189528e3c287bca943164c27383b9292b1d3ca4a549f8b0a0eec27392f7826a1e142b14a0386b24bda4fec3b7283226524fdc49d26da4dbc4fd84a1096227f24fdca03094e27ea9b7c3b707764dbaa4ec5330905526e1db83bb0b021a1423b536d876e0ee49b65499825a4dc2a4bc4e707721d1ca4ac0fd0a55524e175811ea6e34dc40af549184821a5299fc693065219ac80152e38fd24b7a933d41b0d2219443ec51258976499a656c1c106e20b4a27cc4f907c1329e39891c68c6b18b431a4ca58c12195c2eb47a38fd61d0c98a87df267e1f6a3cec79d0a6a1e8a647c66b0dc51af689292208d6f1af435b85d698cb07041684c57994e317462b823718c9322e6478c8a9933065c0ca831e91bf19842eb418b8316237a626c51f0a464b8a61dd17f041d002e0058292987330ec64c8ca503ba30e261dccad1876075c6264cad83aa078c656548fa7b2188aa2ec195044a17340154c8fa8ba323a664ccc9045631a2134c269063d52368bf81b6a8d317cca34548b828e0482a34c1ff008a06ba0f9c1f328d1329e6538239046a336a23cc0dd08f250baa44c5c50d29329e64f823b194d521e29085930b1e52163fe87050ed5520e1028707050d52062c9858f0dfe1ff2a3fc6fb050d320663f8c8103a6321aa3ec5550aa64e1aa3dc4350ee6503aa3cc5c9039600aaa3bc60f039d51d62c98595139a27e41ac894ca8e702a46365471a89a29c2a37c35916d551b6433860700ae31240df546b8e2203440c754698c1e519e02d81cea8cb192410853778c964ddaa31c6450ce15186021807ea4b71cfc92d545fa2fe510aa2ec389190d516e2b59336a8b317a4388872094af0d4c1a8834d14ad515e29893eea8ab086404a54538ace4cdaa28c3591545297e1ad835714bd513e02a943ea89b0d545d7544b855a4582a24c0870421511e02a81bca88b192c108544380ae) (ReplayFast.packedGroup 6 0x5a363c290fead1727d41ea8be28d9713ac274829e8d8b1b14365831081bf2d9406f8b0aa2c70c548b156898f9614449f3567dacfa2da2b43c6c125c55a1638e884cad0746acada56818b06055c8b183230e3a311ab3fc221012959f63c2833d21fd59ee87682632c3959e621e952aacef1cfc86c4905920a450a980d301126d24be3b5866b125d59d62fd846eace702a493c56718f1e1ad4aa6566f8c621dbab36c8b5223602a4924c16302c2144c924554d8b2210f4264954d24bd45de261917705211a9e2b38b42815702ac353800ca7a74f4c0904da78182369a890c0c9019600bc890566ba70e2ad2b34c0fb02412b9607e874f29d6164c1bf828f05a60a840e384e915c9599e2208094accb160c346847508ee0f2c26e56638d1e093a9b0c4e726c159862b587a0acbf130c1484c1189863042b2ec9a907aa2d52b2dd0f70ac559665f484bf2caf35941e48bd0979f12fc2618bceacab130c5f95653895a2f6ab28c47708e610f426e564f9f0a3ef41198e0eac9b03f41718c64ac9715ac146564985c632b206cc29501b155c62c186630d0e1e8455a8323269a55c2996c3232659591e0e08aa0ac8b10f424b56438d1e1efaacdc1352b355906ada95f7170958fe5be8ab516d62dfcb1ec3290cd658ee3bb856b2b6a18543d048a190722282b1cc43d2a9a126a8b3c7770cd6459aabdc67b0f5655eab1bc4c3095a2e3a0e1c1c329e158d605180a924e62e42b19c32b072958c61918156ac5f27bc5e883d5094e2f82964c0a321cf10f487343d589ca164421e84c9282e0f528f2c59123c914fe25680a9116a446c2a1853f259158b621e89c28cef164421e84c9282e4384341867723c14b0e05492c2ac5741d43cb90b2aa4b02d4a9256298b0658a2914c5830d1e48a48de56298abe11da98cc58301b64c6493556238a4a019a9acc58301b64d6427952bfac464afab13c89d11d94afe25692beac4b02a4960528b887a1314b0e84750d3a4a2ab11c513090958869298156ac3f01b4208561d887a1314982561b8b0a58663429617887a132423a47dd9086446c45d88d50fba1202b0ac591282e4782affc55d08ea13442b0855d2bfe055aac3d2cd090555ae25685690b36235488d88b52ad50f561ea9586a51b132421e94170b220fa494691e10d060f2c87051e18bae440c8f056138a6e166ab08c74f06d21f7aab5c43501524b229bfc843223622ec46a937ea55b55ac23840d3894e4ab40694dad9b5a3eb40ea8fdeac1f0dfca7b82d2ac1b1dfcaba560b87de14aa18cc31902c95826025842aac0f03a40925291827a4a4401556058bee4542b01c13519315136a37944d170114061168f0e81db44e489380ed0a014b9e3a792e6ac03514c5ac55ff88ee57f602584f8abf70c941c855f991ba0e42afbc4bd052157d646a9410abe70c9459055f191c6217a54ec34b153957be1f3941111aa4b1e45a92c6a6234c4444a55ed869657ae1a98b20abd3012489c55e7a1ae1efaaf2c0f5069e058a16ac19703260b5252ec35314b9578e7f886e4976f0d2c1a98bb6abc3446c43255df814643b2aeec197032a0c5a907c0492a591f963f2877f241d576e2a687daabb317dc2fa91acabaf22fc423815cabab17dc34955d38b8a1a4a186c6550619494e2c1855f24a643daae8c55f02a9573e2e78692ab9b449c23b516786521e82030c06122cd48f691e82feab9700cc10752efa5de11c28fac34f01ea47d288ed11d02c157262e0802aab8f1e2cad955c5912e0e422d8c83301b90a4e14985b1065d280e0968a02a5eb0cac1c849258bd60cba422c3d7124a4fcc027415f908a057a24fc49f25e9570e8c59574ab8307043a7837f05a556fe1e48d64aa9b14642b1419f8792067c0d0954ca4030c9c3bb92010f3d56f605494d0ab77131c2d355b98246047c16981c728c14ab695688d8aa9b4de4aa695088cc3175c33b843f04461982adbc68708e956d62b5859cab671b04aba48118dca204424255b1891e14aaad7c6d12ae956b61a982cca60719bc04f9303275d56ae1a5834f15f956a6a7e8286ab4f0f9cac4546f86b651baad2c69d06f21f82ac0c4352b01117621a845cab471b043688c22ab4315fc07481568c7b01f431e524f8ea2493aac4c0a9086a5622acfc4e90e9614aaacec9250241566e19c8156ab331d3c1ba930aab2f17dc1ed558f8b0a563aac8c0fd2b2156561b89386ab2703f403e959185c60482ac7c135067a055aac6c32307194ebe2b8832b275d562e19e90e2ab13058c94f9580888f197c2235587a206158aac2c0a70ffd142e05484350ae21634096834b0eee0584285883f0a1a22baac1c69d261556062528480a63b12d421a931c990b32142b142bb857614aa9aec37926b9467e1dc919eaaff0cac562551586565452abec829019555ee8f69230aaf3027c73455778bee17b421455758e9e0dfc3f055738e9e0dfc9af550f905a032a22ec4bb013e19b422e511da23a0322285c58d086a02a4252950f02ba142c457883eaae30ca4588556f8ee61ddc5d742bf81ea0afaa6fc43529bd55b61a9834f1739248e4478543124519d63bf87e50cea2462ab5c55f02ad55a60998562975355a45d48353179155a61a5835917e15536486954caacf155c24d55438b76550aa5ac5d10b9a0eeca5a444587761114473491f8266156c07e94eb29f6))) (q (ReplayFast.packedGroup 6 0x5ad4341c7690c62143e9b591d089f303640c081350b0613e428789e713ea241413d8682920b04d42c190cb184210f4b388a1c8d0704d42c188e1112e2e4c50a9671099210f497a897912f658543188683120928561a78b0e93eb2f8c21e967113e9279e09a858309ca59743b891e516a92416361870a8a1f143c482827b2d7124162b595bf2d61143e2b58b8101ea5abc5e995bf2d6d13e606c8181026a160c3b984f92cba241413d83530ee6143c86595b50a12141c29887c7126e24e4184889702c6028c943450f86a61dcc46a929922364424625852d0f92143c912869d02c60cac05190e715952416b5d843d2ce2279a27cc7732cba5a2a06cc18101b20f54b3e82e70e8e03f4a758181026a160cb5a890514360d4c50a84f902424bac47090cb183e4a34618867689f3160c09a80db01ce4cb427c8639251a1dacb428c1ea65b19dc60f884d0e3a4cb227cc4f907c218c43b54a15a9f6164450a52eb912e04d42c1815725130c8c1c84c31a82a011c1f085fb0ed5286e4f8928917c124160c096b5120a432c5f48a19895a0d4c148859f0a12141c9c54905ad6a0b9c3a388d5120a238441888d721e6235407e94eb030227c45f4852d0ace02a425689bb068e0b4cb2381c7019601a4036812117a2239c268844126b11c9e1a9872687ab04d42c183d514322fdc6188ba10ace432c07a834f11aa5b3488d8c2b25d6058a50cd26d272e23548658a191436307c94689c518194e5e88d910918962dfcb1a8353259305840b185430a1d49b60ad89ff11aa432c5cb93972d3127fe6258b7f120b12b41a9966c87ab04d42c18d652b7e0edcb3e890507aa312c46a8c07138a27fa603cc07138b12fca0843d5938a0f545c84905920a0d4c4dd88d521c35b3429a80a9095a49e4a088b84937712b4b36490596fe2f44b178c4b2be9036609a85830ad626ec07e874705ce53acb5a890501b2438429690cb11ae43cc93680db09e655c45aa526d85ce03f43a381350b060dc41678157061655345aa50e1943e4a2461040d9a1c226ec48296b505ce1d1c2b580d901b649b41a98773253256d428485070a621f1c49b89390612225c0b180a304f64a1eb65843d250d4a6613d92c881b30b9c3a380fd026a036409092992da94b261a9877311aa238488d9109112e143c3e496cb02c61a7496450e1830226ec48296b505ce1d1c07e94eb0ad604d42c194172196235c434967521c22cc2b3ad0cb11ae43cc296856b0302160c06d84f3164e55c61de843d099211c2870c77301fa0b9c090813501b21d1c2c196d500f2011cab890e12d91505e4f48bdb2513164421e84c92ce2505c8f086310d0659d43b54905ad6a0b9c3a3856b120a5b44b6980db16ba49b629690cb24da235c38e90f30ed613cc38186f725115b4e17380fd0ad6048403496d2adab1d1c1b882d300b60b3ca75945709a218e49b6876b00564dac1e581a0ada712b405493550b3d5b462b596cf86a65b36256859f2cda235294cc58302ae0c8c623871d0ed61c0c37b9298920b0604b5a8b31030215ac23d96c311ae21a487982e70e8e2ca4296890501b649b4279871d077a4cb63b587030dee11ca482c77305ce1d1c07e94eb0ad6165c09096cd09a24db4482807300f24cb2b66c47b0ad65b262c1837128ae0b4c007804703920fd4ab884770aae154429556b585ce1d1c07e8d6501d256fc1eb812128af0dc465682d3038e01fa4ddc181026a160cb5a87710aba1e3cb2e96c913ea26ec50e96b90d0e5afc23a849d2631287609a8583143a287ca2b8c20937715ac2c18353137644ec9f78c4b24f214c444688d50146167c24e95b7250f5b2c94392f515b55b2e97a8aec93770d4c4dd852d21964e8cad688d50a2a446c88481630f92028c34e90e704f64bd456549bb826a160c4de89bb28ae2e2a4fac9e717c627e44fa945789925b2a4f3c56b2d765b3489d89e713d24a34a2b56cd899226cc4da96cbac2a1a0c23a56c983025ad43b8965d0aba160cb5b968b0ad65ae4b58868709a211d2b5fc135067246f2b45d6b704f65afab2ec1350b06359407495bf076e5b04b4596812cb95a2e09a85832d925a2c2b593ef0a622c8ab64c9b307aa2ddab60c56b2d825a04b58cb3f2d622c3ab60cb312ce62bfab5ac1812d6a5b02b5dd6bb17b55b1e1a783912cda2232b62cbeb18962de2b61d0cb2ca6167ab60c27b0b0604d4aa696b72d725af4b5f95ad0a5a2d32b5fc7732d7a56b42969673160d5af61a985150a0e1cfc2c392f515612e4e5c98af3069e4bd2b5dd13b16ed515e5bc945717995ae65878ac516ba03d41a7832b0a5a161c1c856b796622bfc89d8b28ad6b160c09a954d01d20604b5a96b6aa9b1b0caa656b7964e5a045aa56b58ad65ad4256859ead6b535c38e80e9026a160cb1888d710d223542b5853f0f3d5ace367849a93ff27fc50083d4ad6303d4b57c4ad015214c447983e711aa1f7445a8902ad5b23cc2568c08ad570de498556a98956323a9b3c54326ce223ab53d11b22121f243e58543294d4896623871d06a60b349d18739244a0e3ab52c7152d4717f439b53a386a6223444a8587221246ac9d1850ead43187ca67569f87de2512b4ec06d0c3e36eab4dc35b2d3302a425692792cda14d4b4bc8d50b3d329e3f98ca6ad2b18ac3b65693a756555c3df56918bea1cdab47c7730f41) (q (ReplayFast.packedGroup 6 0x43663a592dc9c2f1194aa34cad8a5e4e5264cc56d24a11f9e88b87e6985f03148cc4c2d8b0a4a6a614c56b29a514e62548538983f12a495348558a5e2152608c571297d302e3ed878704ba0402602c4c3097e3012603d5d508e12f3e3a187ed2a412e7e2b588f297334ae43ef43d58a6212fc05483d4972b15ac9ee4b938e2a1cda5c5c66b163928760529584942b1fcc398936893ff2e5cb0d8b8a93eb12b425f8bb0862b04b4884911b0efa52aa06cc0d9062a164ca4f833d026a1e1464c85830fc6471c70b957b0f79184e84984f9a1221b5c847437586f245aa18ac0d9067a1e140c0831521fe285218ac3150c2604d406c8785067a32642c190ff05aa27fc2c891e5293e13a436786c90622579a18ac0d903020c541ba874705ce1644a4f84f8862b184c34e813501b21e1419e8c990302160c87f82d506ea1644a4f8a1d062a2fac5fa90cb0986236c48586e30d9e1b2433183110f7d0c5618a88d5219627d45bc85370a6a2df607a9676862b442418a96c50f921f2c26185430a2a4dc250ec583026a1e148f2833d068e1b2c18d4905895a26eca1b461381b20cf43c28181120a43fc3098a158e8e0b9c07e9507195a0a1a309c2d5067a1e1487f81350b06184c4ffc9ff219628544f18c211716307439f80f527164df250ac34f06a62e624ffc8d513fe2c146258b5493ff23544dd834f06a62c3a309c59123ca184cb1c49e3815212b4b6682910a6e14cc2828161253e54fa482c0d9067a1e140c081350b060dd42c891e52c72527c28d861305ce13e2309c6cb04d309a418d437585aa0cf43c290ff06ea1d1c173861311aa432cb618be717d62f6cb2985370a661a8c14886838a122e52309c61313c613e607e81350f0a0cf464c8371063a13e41694613916a446c07e81350f0a0cf464c84ad13760d1c18e82d30c264b0c4fc84f88c2703f41a382d3026a0cf43c2831d193227b427cc221038e239cac7437586ea432c5f58bdb2d362de21bac8d5062a0dd45f18c4b16ed0dd626188b522364b0c598431597ea312c5be42d581d213fa133c5370b3d0366133890501b1099e06c84f9062a1a0c4ff869d0e86160c09a85930f164d8450a80fd06ea0b9c16a82d30c26099c18e814722c62e4c2618a1d26fa0a4486585370a6614245ca8c1e972730a461685670a1d28564ff869d0e861e2c50a84c317264df414890cb0a6e14cc28489e7172b02a4aeb84829727130c34e8743143b235445a8b53015252742874a15973e30a407a834f015212b428781630a664a824ffc7432d55279e60395bf183d1a0e18a818101b213e409a85830d062f84368878b23ca13945f485670e864b9c5bf80f513cd1a0eb2a87430f1602a44ff869d0a1e1a0c299958693ff1d0c98583470d0626ec46a49e78f16164c985834713cd0c5606c878b062a4b9c36880d90f160c5497384f90e860dd407e82e705a61a742b5850f026a099c18e833916a215ac261937d11b6242c6478aba93cf479428c963924be028c24e8a1c862b036418a89058e861b3636896aa862b03643c584f90e8615ac482850f0b060de43f0869d13ce0d3c18a937d11c2225c97a94fd15750c561a780f50f161d0c2b5850f026a164c9b094fd0d9a2bbc18a92f5183a14b42c349e78ad658dc5c7859f11b6242ca7e8c8f159524162b580d9030213e43a1878b0a1e24144ff92e6920b060406c84f90e8624144f38583026a164c3c5856b01ea2854368961d2c722f3c0518a1da30e167a4f3c78b0ad6143cad289e6942b03643c5818109f21d0c2b5850f068e1f844ffc69d0da2279e2b58bdf098653f42cf8ab511b6242c647490581b21e2c0c084f90e8615ac28781350b062ddc5be89b323ca13945bc96ab0ad6130c2cf88db1216160c09a878b23ca13a421e859326c21a749918c8f156a5afc34693188a1f02a425696cd0b3e0d1c46a87e1223622d434e92be89f348d406c4315a9ae263c18a40d98302036427c8b690302036427c85970ffa143c0c08b31120a279c2b589ff11c2225cb5c8b0f069e0e4c16c8277153127fe865937d185d279e2b581350b061394a6b80e92b7e1c74b5f957f13ce4df44798b3a93cf235c4708869112e1e7c5c9877123c924162b58a152d9913e62cb87fd09f224144f3850f13fe2c3450dcc4b11aa432c5ad49ff826a160c27295bf13fe47943b883531436287407a873f21b214dc2cf88f3182128765cf8b850a62590250dc8d518962c324ffcb9123ce301a4f3c58317e62f84b2a868311aa236c625890b16fe03f43a382e7243a1da42f78371195a0b4c0e4928b0c811a0e86586832b7e2fa2482c5970ffa143c4f3813513fe0d4c3b989050a5a432c89d95ad11aa145488d910902c61f24051869d160a10f4b3c849b07725af44be96bf042e53b447349058ee615ac4828a1b26fa23cc5ca8c0b2bbe49e250dc8d518962c1a482c56b183a24145c549ff81d25a024f3c9e72d6d27d65f396c509865a5a4f3c56b2b7e2f3c2cf88d518962bfa4bcd5c511c1241626187dd98965a5a27cc5970ffa13e428789ff24da2354adf868306a64382341d65528222f4227cc4f90b2e1ff4287d21d05ce1d1c3b485ef01fa5ad428744f98ad65b3c09a87732d6e03a4adf96c087ab0f9c3ee40d989f203640c083d52d6a03f43a382e70d06487227cc4f901fa03643a382e7243a) (ReplayFast.packedGroup 6 0x3e40bf8172920705ec86448838f161f6241dc02f0bb611543f2c40507851b861a891f321f91b1e1a491f88d671fac2d4464d8e861fa49794647a4264df2286c507107510e63518e82876b04b41a5816084e70d4c4fb427180ca09cc0c080d9138a432c1da850d266e496c2b5843905aa2de45e680fd0e8e0b9c1384439a196596421c450d97a656fc5f543b5974656fc5d342ff8efe1f8c36892de84e7019417f874301b209cc07e82e704e2528417380fd0da243bc1bf95750a1a0a3c3c383b5024201fc00982a084e7235488d827303024b1457f450d817659e2237c0fd08771d1c48142ff91aa09cc0c08315166109ce06c8181162109c6876961d04e209cc16940898b061a3c1a187be80cb036403284ad097e130c237850d0c8e112486586b3011224bc4f34089869604b42c6856b0eee0c9cada88dd0a12140cafd8865107e220c45782ff0112193421d46b38a1a432c06c8065095a12fc261846f0c8e04b435989e705aa308460e8c0124b61fbc31c921d13fd1ace86584ad0ad630a4b5695bf1841191e25689f52b7e432c5de450d80ca12b425f84c308de14341a588d52236219407792c50892191c470889701b2165c5d787e524462d42286c0d900ca12b458b446f830203645d28bcb17be56fc31c965321e2446c9628b7705ce4b9452e40658a1a019423786b30d8e1b82497c2d5141e28342408c1c8dc348949a8834b0b060a44284886522362234afd89e70efe0b543f18aed0d1e0d0c3de46c788de1acc1a580650a1a036422488d511c2236c88d889712164b1443280ef0c8e507c2cb85830fca45ac911837f0efe1f8c96f869d0e8626e45c786c70dc1240e17394ea8fcb507c3a1858314262e441bf82e7059e0b4c1da81c702420e4419191bd268e453c92995b300f21372323c12d0696235488d8161014a238444b88d710d257ec32346b380ca0604593453fa382570a240c6b30fc911be06c8065162d0ed62c180e70282035486f8ae480cb0ed4032834b230d01968c3850d01b20d1c8b5806526a2167c4e2856b176a56fc5e040658a1a0d1c8b583b5069e1d0c2c980d90b06235494c91e70d3a1f842ac855d0ac211bc5b989dd13b60192237c58301b214341da874311aa479c1a392990d3a1f8429f88d710d211bc240852d0ac215742ac87e921e6164c2cb856b120656ac07e82e729d652849278bb123821dacb32871d15662e2c3cd49038fd20d1c2c184dd26b256ac07e8a19117912062b0855d0ab20d3c1a387430b2627544e98b6f00cb03f417382d3117a066c03291c107ea18cc1e5927f08ed11be94395aa876b461c2868181068e45ac1da8439a6a2167c4e2856b2cae2fa21dac50d068e45ac4818355025a02a43a1818101b2160c22488d511ae238488d88b52532479c87988691062057434e87e901de142428987e1283e12042ac855d0ac214cc1da8439117a24bc4f28b9f07d62eac17394eb059e2ec48e0876b079644b42fa8121083a11ba5d5c55d0b2e26ccb1f966523812e7e1a383550302165c26e935915fe28663a1859305ce0b4c090805b03360fd24f2c12d02ba03cc07889e517d244845f3492fa50e2bfa481c18101b2240c9a88ba705aa56fc5d68b9f1745240e06c818113962734054850d0e86165c2c188d511ae446c45a966d0a7e4a648f390f310d20d1c34e87e90fc61f845d58bad0ab215742b0856b143256fc5d3852d17622efc45e83e507d6240c8e080f52cca2dac55a82e7125d2efe088810f021249f25d8c6330c56470250cc7431746307c07780f5117a2dac17382d30392071c1fa450d8302036428689e314324d445d88bb718420b54adf8c2b173e30225dbc12d0efa487c1484bb1977a56fc4e28bb09433143446a8a19175f0c545aa4647825a22042b58777064e53243d082ff0c8e10ee21d936494bb0c545f14a1981b2143458b49f7a212446c96449e393c60d641a58be293c72e941a98bbe8a1b060406c850d05aa27dc9a889e3178628645d349f78302235488d966d13ee280c1a58b3093ef2354b3692990a1a060406c8a5d0e8e0b9c4fb8bb72bd62ebc3518baa976f1fbc8a149f791aa03640c0966d176e29741738747068e03f416981c1251514360c080d90a1a4d444fb89e393c60d641a5835517d64a1c5c049f78a1a4d440c080d913ee278c9438bc306a62e9a4fbc18101b229744f149f382c6058428496128a1b02a40c080d90892235446b88e1223659b44348831068e4a6c09692c514060d2c0ae8b8117ee27cc4fb80ef0a1a03c4079874705ce15ac98d82cf05a610e40e08aa3251a2fd4890d16722414a36946935b17a54a6e46a966d068e060406c8a5d01fa1d1c17382cf250e4a6c950d21d0ed217bc5c9529b81b2060446a966d14ba0b9c3a3834701fa0b4c16788e1106202a42cb87fd03824a2c9468bb6a53322d488d9624a5172354b3680a925154a3631c876b225a048403480caa5172384418928b26b62a72945c8e110624d6c54d4bb7976e2e8a943c2e70e8e0d1c07e82d3059e3594a6b95bf01d20f5c39582a10242006c0e0807e94bb2974a378baea4db210c9bf92519176141424246838b3e0a442998682a44b15ac2cf51e78152446c45a966d068e1f7c34e92c0a3a30d4c8ccc4ad230f59b48b1c8d513c5439e2b5916692371ccc48d4a5794ba295a870c52d273d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c241a383771636488449c88972b1a053a21dc43b257a06942d48b68887706940bb925d093a49d42bc80f9221a028c90583470fee230c4d189a516ca10ec59e848316a61a8c1f38485117624d43e487cb0efa1cfc58f8d531619120e0bb857901f2443409780b90166551a21dd239298a2d245a984350d463334241873f11762c3449a8d530f921df458f41a582ee15e488792bd24ea056c4c489a90876264ca6b8761034926260bb80f9221a262430b80e301ce1e4c2bc92bd241604bc0aa92ed195b04bc2ca84e717160c14a5a498982ee49d407c85950eb653ecaa6443b90c605dc92e80f9221a028c9058347025e26144cf843b12fa4b644c4893901b6225c08f917d05ae56324c4c49d0e7e4b64498893521e622ec656898f199a1a8c4c5848524720f9c4c44cad898e132c4c58cad131121160bb80f9017a44320d2c0e9030615e40d2811f0c2e21149cf5295a52a532a3dbc57d09ca13fc39894190f6e012c8ae932097334f045cc55878c7e10baac2c4a9250555ee2c09638a5cf0db417592e6aae303e4a69825f2415553ea6b8761034955362bc812f01f2534c05880b72a8f239c0a8482f905e2252aa0d25502454ba62c0868f25d129962c18a64aa7f160cae8847693cf16144f3408b81f2022aa90d3e327d1541e295841f0245536e3a195db0d6536b60cb819305951f962ef87e4800f181c325800691d344ac8aa911f0b6623a20ccc1991ed607746d641998332078c6d654d382ee4432a64c1bb2866188a6b8d013080a35c268ac0351a2952fe2f68690a95705bc38554a18b22160cb1c549d870602f43f0855d0ac2126c2938174a5431d1c17392a0a9331b2c86087190ac55256a0f89f8817303ec05c5171a25e19548b88224a8ff294c1938a42a8ef4ec4050545f807251263248085014250de2018210a84f03d4a85541789d20a8222bc25f0935102622b86d70811504607e95b8a807016ca3045398882239a0b2c53902c94fe62b894dca28b4514050539f927e25049cf53bd8b26525248ec0fb12394e8e2dd95d2a73f060c07d91f0a73717a4ae550cda736433483686d720dd4e6e83890790dba41fa9cbd0431f42074c7ec5395aa8242ea9c5c1df03b23d9a9c4c1f922b1215625a83bf10a91ad635a9304a6ff1bbc0b741f183e251da9b3d6270c4d4d96088852aa3cf07d48f35361848e4a129acc5e5047250929a1d3431f5e178c7d453438bd6179484f53418d4612bc3b99125120e44c645a9109226214443e2532d85c21d1c167531981fa0b3a988c5752b754c3e2dd860f0e6e1daa979d68312514bae30a93f8a5cf1fb49a0492f827624ba96ed31107214b2607e964d26f601c415085c709d21c64295856309120fd2918c7430fd648c293dd27b0bad24be1bb833a811705fc045892e8b531fc42bc817b0b5105be300878725c5022e045816e8f470dfc3d1519385ce1cdc38a9192a5830bb41f152bf86fe45aa95ec7eb24e94ae61c1920aa54f2bb446a5293911a4e8c46e91090a0e4a4a1b9c37324154a6e0828902a53314c425e86e7121e46acafb528d86d6482a945c0fb00e6048a14cc29924414a1e8418fa1045a40225dbcbb7062a235293ed3430fc1034e29883e701a549b62f6876e919f0ecc467516da2da23a23efc7430fbd002e2d785b700160cba46fc4e709d2155c2ac88dea4a72ec43f0524f8be20f8290fc6492891484e21083daa3f3089c34a480989de20248cd48739e223cd417882fb1e1d0a4e433913310e60a4a8f4c5c50c81479e12381ac9e230bc417a8f10a2cf19241095135a26a0cba8a1d45f041d388e125947e9c170064008807e9bf7388c705823b046237ea890c6d928c5446602c920b017d43b62f4803d041d43262f0820e97a70aa45e9509b83a6083a003c1bb000e08427a3d0931e8e168c84d4ed9a33e00ac039842a9d070dac9de4e05823e4c3c09241a5a9ae35942fd80e90afe060c092954f0349377629b93669bb30df4905484181d2060442042b58e7e0ad2666c4a329b530ae15b829a9843034406e4c1da57a137a604cd9f080a41aa602c041109622740c4866d07853006221849a97eb1154a134be78d462bb2250c435094219a49cd859e97bf12e404f89e50193500c0644bd3a25621bca2385b5031d0dbe0be80f906dd022e091811f00b2010c0454bcd92fe25f497647b5832257248ad47a98f6a1ea25e5c0f902fa4e225e0c71505392efe09680f506aa05925d7c583087a1324adb4bab897212fc5994ba78bbe062c1e1889d10ad2e96425820e974712b4912465d8cba08925cfc0f52931148e092812301ce147429180fb2cb52e3e2568c0497171654097936096f31b2c6664b6f8e8e5922576c8b5221214ea572c18105be47ea52ec7450e82175c188966e94331afc3bf92e28b4b15e42d24a0f8caa194418e4a0d89fa1cda4ffc045036127de6ee89f71bb200fc70249f7806e00ec76c4171825e05c24fac19b263d27ce2c28785067a1ef24f3d3470f7927962b484b90b3d0a46483890f116a46ac2cf82910a66141423f49db8afa1dfc3db468389ca13a439b453d8e9e1f8229dc4850906144494a45158a2a1f1c4998937115a0c2429e81648a2b150c29d911902c9099e256929911aa099c341448782c6058428985150a82150c24391e90f99274e25689bb24da26e646a89f2925f) (ReplayFast.packedGroup 6 0x28ea51cc353090525be2bc94c5256a4af491c8aeb10c6470ca7f88c30d2e2bec3348e81050e097c12d82ed26f63d147828f2f055a2b3234fc4a30cd21dccb4786a32262248229dc43b1465121e07c94d289071a8c24341a5a57a49d4431884315c21fdc55a849d15ba120c2638ad90d46069451c8353090f14ec0548486834b230c0d28ade8907218c55a92750fee2b7442192bd15c2230c56f896f12e22b5c34b84d90cd2120c51c83531e8a0a1c130825f04b2094c0e88e811eba3c6478286a10d3e45b2906c0bd27a946ee131826102e145fe8bf818aa35f45fca1441658152059245cc4a9117145be9f993a893eb451c4fa5119a5b6124a781c58126e93be62b78ef893733c0c0f08ee887ab02a41ea89bb13713c6e3a286290ed93c5e3c0916f27753c4e15082ce9e1b0cdc1ae83b09dfb17bc73747e5806a1f925d8c74317621db277cc52f09e93bae9c58d5e9cdf1d0c3ef93450fb538a63a1816f0ed937de3a192e69beb012c1ee4df1a8321cc42be8e29241937b655880f5146521562b688549bd74fec89e87b881db44f40764de5aa062aca69bc64f0dda1a5240cd1191a6e08cc6f088191a6e08cc9b38dec9bc700c40374dd78c061894a6588ea903334dc11991191bc2206469b82331be2370e11393889a1323443554819a23234dc1198de1103210146f28d3704664d8468448199a6e37947378eeb0bc608cc3248663044e206489c9361035a37dc00780491a1216ec6eb919b113644ac8aa88d10316378c12c825d04b6073c6f58df51b864ac436b86030d52021c6fc8215074e0d348d74eeb9a6e08cc88c8de08c43228c310481583ba2052737cd370466446473780351bc208cc0fb8d089cdf39bc3028d3704663bf488c8e6f0c0a180c77c4e6f9dd634dc1198e6f1dfb07a46f14e6fa2323bf47758e6f04b63ba277ec1d11dfa34dc1199119223e378c0f48de09df33ba412e8ef89dfb178c42b95ad10bd3bae0e888151a6e08cc88c8d0903ee3782767c8f10c4d20563028405006a178c40a4de58cc64e7a310c8f10c4134deac68f0d27823c4c95c91191dd6198c113881903ea3c6c2f183f7227206b40078049008a37942dd85f31d9e34dc22a8f1709de466c44d886f1e3646ec0ee8efd039e0a9415c946b1e1546ee54891bb152556369e092b922323bac11382d72b1a44e40d680450be65022ac6d1191dd6198c40c91191dd64f040fb92b905ae444a8cdc03f23354f0688c8eeb26cf089c87d4bd381a22f4a95cd1191dd6089c95c90fb1e254ae688c8eeb27824ae40fa8d37077a04949b38de4a5734464775822725724e2478b52b9a2323bac11395e9278234dc88c8eeb044e44dc78984051d9e379422a9139227a3c6c2778b37166615ec95c5447844e50d60229138a783446477591df844e4a12450d15f007e13bc4505119845a08e46f24f5b987606ea7a6c25f22313c960eb860500ae50d2769c1ef23bd2a7654e8a2c9033089c89e93ab27520744016804d008a56dcac6938903d2206478c8ed31e9a4f047ad8f05031a02141d9860500aa01bc409912b0ffe511c06882a503663c9240cc2331e263c5c77e840510760154452881900dd56de0e882271be637b4684938903d2178c6f88de3080a181440ac05500de205440c95ad913a234c1e1866d0c494e7e9cf8de91bca08c46f955a59dd63bdc1188eeea73717a420281e32736213c429891711a61c842da86268a03569411b8500ab4b3c641148f3c800b1bec00254c98c0a5322ac6cd43046634da7dbc0451f6d4c860239320aa9b14943b34f0faa9a3bac11a8f0eaa9b08bc1158eeea6cf089c86285d90bf24d9aaa3c2272aae053aa6ec1f527f550cea198626a99744ac0c55367844e4e240178049227207440f4936704663d6c7a693c11e0a181431388ed113a027c1e153679e323c5c7898efd107610143029366a7eb07d43b753c19eb610147a6539fa73e3c641178f3ca73f08ec1198f0ea7334ea49f9873691432284070526181fa592292ec3532d4d492693083dc9087060c92e453b908e24e442188bb01521a8c29d48b7916e20fc92452b9809a4fd28c1c747243a460c3b452a785be1d3c169524d86a60c5419391b4a45f04b4193815ea21b03a4090416581ea1cfc1ad81649313203c3e4438ba57226241c580e301ce05dc07c910d135a26a4976517b886a53725e6d2a726a1262691784ad071603a407180e702ee03e4886917b0716038c073817701f24434905935111aa44241a392b306ee2f344c49221130526262b3852d0f862624976877d130148be1c580e301ce21140bb80f9221a26444c792eca42b0bb4091517b932a264c9764ccd8e8648524c4d2b325da2f349cc89a88f971d0c3f4816f0ecd0e2e946838a8b53159c2b58b5a871710ec2d4838b25722d8a1c5c5a902ee03e408e8069023e0b5c422910d0146482c1a3812f25722d5459884ad019620b444988db07164d441918db316b916a607c8177023e0b5c2b9884524160d1c1bb85a9164e2c1458b922f244116a690583770b521f2c58884ad02ee15cc57f85a9025e4884498893710d246ac9a88b2909fe535c6d98b2f0e3a0c8cb2547cb82ee16a44c4814f0f964fb40bb80f92416047c16b8347064612b48bd859e931304bc92647cb82ee04bc2c281508b5303e40bb811f05ae15cc21d920b1656)) (q (ReplayFast.packedGroup 6 0x256c2b5859b11aa442491a895d21fa0a044a6436f8a62597c46a88b522120dbc667895c86df1cfc8b141cf93220aac0548f210052005c00f802521ea12b421c89430b9a1724946836f12ae24ec0e78ccf12ba1b4c35182911e0e1b940ed8af31e620bac4a6450393220aac0548f21095a43d42cb894f09ba140c91a895c8a0714c40148017003e009421c89430e7e0a044a68351059a526c4ad4439802e17043a3949705ce03f486d8b6f06e250446438c93084e24ec64a915b03c231fa155c01f004a3c8405f899121ea31b4a4b82ab199e10e44e48c6d292e12b48c38e8504ce0d4c35189b50ff22c2a21cc2ab003e009479080bf18da525c4c884ad1cfa165c2e4843909ba0dbc0e78e71230e0d6c1a782ad13f20bac73a44399d0a12b43fc918706b60d3c4fc42ab803e009479080bf18da525c1db8e7b002e174401489431176507ca7d84390a2e4a34281894f1cfe101468e807f05da39d4155829f1ce522ee00f80251e4202fc63694970052005c4a190f501de333c28bc01f004a02fc63589910b12257439f8439251a253c1f385310a2e232445d88d5284214cc479443992ba26442e685c912ae1b4c21c522f8a624f32790d0d121e92f2e351873f0f89129e1db935113aa506491289dc890b05cc4ec8991090a23544e2448587ce12b445a8bcb090a508435184a70a66277c4e69295245d2f2e88488b5014602a44a489fb1c322f2c4ef89b11e42273294ad18511aa02a4b57827301de507c4ef5185895a0edc5d19184a51b13449b6522f93f625228c2d35113ba50644ea44a78d3a1a8c25389dea2c71a8c94a50f582e6260a790c35127cd3c4e2bd84fc995f085c1bc878b0ba200a46574f11a21243f26fdc7430fd24a92667c78b0b260eec2738135265132be14f8320944703d49b849a193421a8c4d64a2186924ad2204c4ab26a2236445588d71116159c29883e7086a0efc20495ee943f3ef4734822b2049285e0548ec092b314b487a492d932217342e486d50d461b4c26d90b4916f3cd47888f20894f1d0c3f693b882fb52946fd417382fa17440b98a1713220edc2e08d65094e0d0439b88b6894f05f44c88a1702e6129c49688b79ace4a3445b492d92b2060417582ef0052174415282a30ebe1d541d88347143e4b2c4964a1f854a07cc08594fb19a6333c1548cae92b30604175861712b21d7c1d88347125925666b388b7916e24b64ce9199128122de1aa835712b9129e00f802502fa4a3405f85cd296e17240b982810da60a9417784a704f209f411281cf04e920161dd84e7028a2012253c17d251a25040be8347296e05cc1db8d65142e04b4152925b143d05f60b98a17094e26441db89eb095a05f44a680f9292a1df439f83571aca27a4296892c8a07005c00f875d0c7618e403f812289074c04910417d93d612b41aa918682e7285c25382ef1322139c1dc8025003e05cc4f589b501fa4ef4a4b8e19292a51d44a680bf0efa51cc0be827113c10dbe03e863f295905ce140817282fb15a421a84ad0b1204b405488b72ad6140c4574173942e0bbc4c884e7077205cc51089bf095e4ef470c8f13144625541a3848282e70bac1778991002e00a4012801f12b23c4c58584af22c6250c1b7817d01f24b2c0b989c900d2028c3518aed2af9458e8c3826706b21a744e48f478fda1f7a789c2eb0ba200a407e87471e2525661a38991002e00a4012801f06ca2c2c257918706d6250a4a9c3b7002e00a4012801f12a650644ac4b8b84c21f6a50bc4a710c6261a253ca171e8e129c2c794970586271a50bcf47094e2e2c50b92bd0586496c5154f479716285c4c88327025a0d2cade440388065192253c4a713392e2e2538b8b13392ede16c838c971727ec17785cd0ba205fc46187910af22e2a50bc991094e25544328957003e009400b80290b1e525c4a18349070e0bbc2e685c910864af424e895d0da60e14500c6a31e8d21963fb9274894f0e2c4a0834b1322129c4d6941f01de219488d9162894f0d2c4c8838b14022edc99b84ab094e159c50b4a018eee15ac5008941069604b48c289ac9403507c077922f128127ee07c941e894f2644253849d13f64db45004a17876e285ca0c8a2689ab13549b644d38fee134a3e4c77d0d461f2250fca23143e4d3c4e4522f869648ba95ac12d269d469e3a187e9234d4a463a39290a56304d41c252918b1e53ea4ffc1ff13fd140628095a49c331d1c2ca810529f537fe2ac85530a551abe0e082868d5b37fc70c822d1c650326064859a8b671ab42d986aea35b15f48d65209906a46ca8dac23d1f6d46be0fd952c8d63192c3584df59bea05426f8d1ab244927f64fe8df0a1e356d428392689e0b1a8c8984bcd89561a8c5e64afb817a136257cc7310f752bce1a8853b24112bc61a7835315992bbe1618ac295d702f49394ae9ac064a42570c2df260d2b7e92e90f095bb1d3cb074ad98fd255ca56bc315236928e62578a3892df46bca27453ba21222d435184af2d1106960d29239257a15e4a62896f10c62ad456b8aeb15e62b5429d850b11862bea56bc1a510c62ad44b78579298a4ad491c853b1086127456b8ae914722b8a56bc843093a2b5c5698aef0a16230c57c4ad794722b4492688c315e125be95a8ac112de28f64318ab492df25bc4218579298a48e424e93fd1576470c51c8a3d2682) (q (ReplayFast.packedGroup 6 0x39548508451214925ee4bd90b3089e39a24bdc44d08aa397a4bbce311c6611347174975aca2137a2d7c5af04250cb60db832d119925ce325944f065a08424b8c7fd0ebe1efa3a5c74b2341258e99192e092c310146d7495d8dea4f224adc3532525256601a8ba692af17ac6024439808210e2148c5710521254e3f789fc87ab12a41ea41c380e2070a4a8c0fd254d1206a4d8480929f15a44ac492d89d624b2464c025119125261219168923701a468a40b982ee02e235ac7eb29b5110e22186b4888f179c8cd430d808a46ba122c2450619024e04984468d4b15ec48d40ab8d4a02aa0e6cdad0399247e2aa891e927b12bc961493b8a9a57fa15ac0f5056924b628e94e89193008c99748bb8a6257da458c3432451220e1a9946e90133fc49a846998e8a183c3b6462d8e8a18b43b645c982be0e4428491768b3f04b42b583272bf1145e8fa83930a6e2254281d1ab26f913560e482d2894f1e3486c44a18b0615fc8a84485810a451221cc5eb264e06221bdcf8d03ba3d921bac5e710110dbe6c781d51f210d860d691390b7a004411243339ea611547a543098bca50a2155c51d0ac50a46252917a84cb3d847ac86d91ebd073e1c186d1017a2e64a4e87cf24f905ce25582912d51058e85790b30dae42d2082c2ab02c6261c431810482c704140b1858f292d058e08281731322005c0148025003e058c4d888651382073c51c89c8839f48c40824163870e04147908173132203d41a78163257a0e140e789dd0aee127413284d309aa2744ad389ce84cb05cc4ef89910b9a17244ec86d31401073e4ef834f0b1e139c3c990fd126e0c242bc94b5024e495a0b1c105246204140b182c31349058e4d690fd126e0c241a780f5132202a40b14105820a267209dc09f1cb104160e781731322009400f8105017e04ec132833306de1a741b0826712910d8634e8991095a0d843a187e925460d1c4e9895112b64f1c9668ba286c31a744c884ad04ce25444ad895d0ee60d821b7c4ad06de256c4ee837b14560a044f88353230d0dbe1b78375129225741bdc7430fd2220a1bac37b0ad612b48cc922511ae222c1ba437b93a248d45054375a2f60a041ba834f06f626c456c89de86f748d42814375939a2ad4a7e89f886df15ac19984ad0ee60dbc8c3922524f20d4c46a88d7116a222c1ba827b263a45ec4b8896d26a62ad21bac4ad230e0d4c14089e086df17342e0895104f624f434c866f013e3742199c4ad015225444a4895b246a15a44ae8773066609ec49e917b0cde027c4588e69124e1fe49d7894c86c315a421a940d22621f1446a85070b350cce2e685c104f61a62132c13b003e009405f859702e626441db83b90fde099426b8639085a01a419980a912921c044f94333876e506419987ef18f2527a199c4ad13aa4d549a84265876e5064256936d04ca02a475b8c75293e27444ea83bf139d09963c983b712a225244a9894f077e33c4a4f413b932212b42cb8173076e0ee426d813b0f26099405489511292255c4a9837508124d444ae894f11b61a8c214890b2691099609d859709b6007c01280bf132212b40b985cd0b9231d41328ec10fc61b4c75f86a3293e277a132d49f13b104ee09d859709b6007c01280bf132212b40b985cd0b821a4413283330e861e2c1b08ebd06de255c50385690a1d0dbe256836f230e099c1a3958286df2544334895a86c312b4054895112ae256cb55869d05224492199c5c10b9a1a442cb84db003e009405f8991095a145c24287fd24963b0405489568277165c26d801f004a02fc4c884ad02e604ec1328659066602a44a8895712ba0dbc4ad43338b82173434884ad1d7a09e44bb42658b82173434889d113ba25244ec80a90cd23af209dc59709b6007c01280bf132212b40b987f30276285c4a4413b8fe6165c26d801f004a02fc4c884ad0cb204ec0548957125a257209dc4ad1d8104160e7899106f610e409d89fb09420a04199878502760d8419b831d06361744014829f0e8e04148fe82e104c90cce2568a2b1412289c21a85690d46503c14894f90ee20ccc56144a1839e10e41bd85950942527c4f844a1839e10e42ca949f039e27ec1bd8991095a165c5158a090ad2167c4708897090a38644e38351242e09fc4b1448594561ff44968a26887310e48d3817313be10e42ca8991292e26c414089cd230a0d444708897242e09fc4b04439932212b42cb8173076e0ee426d89d9090a129c4e788db0852242c30d89fb240e277a1bdc173132210e41bd89d113b20dbc4fd89de86f71e4c2e085cd08721a442cb84db132212b41bd8d531ea636e413c84a10ffa3d62250c13b195d0dee0bc837b087215ac4c889e113da0dbc25089f9013e1e2c1c1966a86f71e4c2e684390b2e136c4c884ad0b920e1c5d188d711b6222c434890b11764c0c1bd86d30ffa268485a437b8e860deca7e869d224a25d245dc793140e145c3a1837b29fa1a7464789728a2f281c3fe892d141510e61408987132205cc14084390ad612b46fd859f11aa386446b888b2212145c8bd8dfb0a0643f413d896c8a2f282c87e89b68a0709ec4bd4439939a461446a9109087238644d84439a1fa469c4ef436f8ad251ea0e7d0f5039e0364155cf211281073e7908991095a43d400b8029004a007c15580a90872250c0e7894f0a0614c41b7895726de) (ReplayFast.packedGroup 6 0x4bc0b68967017a041405888e68c1f1fdc99242938526273c67c45b58bca44d4338439b8be2484a153c42325010a4e22789c685071baca0d41bd8bd20cba005c00b0526084a0d9d14522bd00c60fe81b08013002464d84e909d6188c61e8031048e316465a81b303ea0a0c65981bd054216d415341bd8c4630f40048c9b00623164123855b0ab216d418e41b38012326c01882470ab6156427484eb037a06cc150829f056e0c720d9c009193600c41238cb5196215642ad831f037a09246608c590aae15248938cbb08ee115458a81b305e22c941cd8cb8836715242ab912708ee156c2ac8327169206cc3df41bd8012326c01882491982091c65a85590a9206f466287bf0f2e2a5c0048c9b006209246598623187a06440ec81e5195632fc30785f304ba237a0dec009193600c4123855b0a9206ce90781568063002464d87b1227a188c61e800919361ec49d58c7b006207440f481f503f232ac6598cbf00aa18144378cbb080a01bc409912b037a0a9415481b3196121be00490fb19351ec60048c9b0a3633143d8886f03ea07e43b5486f801257a464d47b18012326c2ad85490f6232cc4378cbf0be6479c0ab486f98f6002464d87b1196607d489b8cbb09de188c61e85190a3a186c202842d023a0eac62c84e515b6155c2a4809f17f611c423b8701050d1ec6311851d05ae0482311c00919364a140048c9b03ee1ec49078cc50ab2155c2728549048e092465a87bf19821e5c3118cc118b2155c2a48cbb08ee11545a447b18012326c2ad85490f62277c0048c9b0a363edca3485fd0ed51ec612381568c474b4487c842308e916b69e7919483e7011cb02400993fa00220c7c5e103ae1814312403d84c2126a004c009196621bc0c78c3d006632fc2f081e3007a214c46987b107ee101c65e8c59018207cc6378cc113f2188c30285ac93f31b5436b84dd0922330a4f1c6030c4d1ec665f8c3d0066078c01e8851102e1ec4637805300dd1ec665f8c3d0066078c01e884922561ec2437c765198d1be62f686f90c8107ce27283f7080a32ec2349596831f331c0f9818e807b00f4113800913c632ca0c7cc3d006600f411380091966063c43789e39aa217a42f08cc50ec632fa437ccbd109244ac3d880c518dd1ec6131825b1986513c65541f38b46320a0c7cc3d001207cc659403d801232cc663803d031e30f40f9c1e3140d063e01e81d1031e331c4f180091966152414387090236169a01ec009196607cc019803d141507ce66389e3001232cc3b28cbf03e60a1c10081eb187a27e465541f3831e1fdc663418f801232cc0c781eb1956080c65f8a01187a21bc2f4803303e645fc107418f998e063c0f987b0940f1d9465f4a0183e6063c6638009196608043d8ca8518b208e411a8cc10f6232d20f9c1f3197e078c61e89fd8012277c659418f998e21bc0048cb30eca32fc503818f198227f465e86dd1402078c4ef8c3c940317a450049fd831e3304663870918b208e40048cb313c6331c3b28cbf0ffa27f41768a849403523c500418f801232cc4f18cc70eca32fc37f87fd0d2e27f4224818f197600246598a0710de17a450b88a310a223c4876862718f610145044a17a2be1f94505cc7b1413046461e418f998e1bfc4fe8697031e281c43785e90bee11a43498cbd0c9e330c36d8623174a23b2503c6050c0632ac12e8cc294034d6462c49fd8ab2146c0eb94f7195527ee0ea914292b310144ac49e38012278c65949f9a2fe43224f1c3ab190521be4378cc493c3156c2a4815690df00244378cb293bf046c641486f8ec2331a0f9ccc700121d9465940098012277c641400983e632d40048cab04b232e41c4855b0ab20c7428e825b02ea31bc28c855704ba126c661851b29ee13a427582a7054607044378a2f14ce29c40f086a3197e331c3828a6c90df02a44f142a799720e2416b851b0a3a32c416782f1054e2daa0f9cc8310de30f44f08c7b007a002465582d704ba0e9466181f3197e17840f090c90c06214c46989f9036e330436b862283e707b412e81930ab61564272851d0c1e50540f9825b1c462b7465d88df04b217bc65c8175198a13bc5948a4d06a62d724fcc2d71393146c3b5486f98b2030463780090b5b096c65541b78f662722004c00909ca06dc2f585e1197632fca0a886f18b106de004825f03a606dc2d68cbb008231bc8a18cc304c200224f6c4e909d60c0415045ad98b2214c469800903a613942d689ed187a50542119281197e11a43028cc10c461b5c1308cc293db16d400449e1828e320a437cc3d0b6b030412f8c6e8b5b31640e98cbd0b6a011c2d645b5997a316442988d30aae13942a485b5197e181431383f725de0f722dac4e5282a16b60638c3c836f16b40db4009801216b62f485e1198a32fc3af8cc68013002442b884b036f426c0c7c03918b1002665c82ad03a61394004886f1092063c92c81bd197e16b484d8041006632eca0a8c3c831f074c272800100aa426c8648c3d0bd632fca0a8cba801332e415681d322c232e415681d30b6a2784658818f001206da4f0c51b05ae14740da82d30d95277e1d78cc693bb160c23a49d98c0e510c4e9d5f10d55274638484de939f115467749c98bea1a0a4e3c45119e5270625f84c317fd26de2729528934301f443a49918976130c5fe47d78a4a1f5c249497b92f6)))) (q (q (ReplayFast.packedGroup 6 0x426a1bac03f06e9247e08c891ea193321c9f04cb18e8e32c255cc5db157128ae0198a2a94db1154536471b8e821c6a464c24929b9110e00c88c8815b133422140ab815a02aa862c387050d162e2e3930e8a2b162c28a4dd783ba375a714c7e91c51426e64394aaa05b1d0c9294879868221e25e9c1d917a5403e2fe93989e4b17847924f179e2e1ee20ccc06903311ade2c8957a8cc3440c35b8660881f103c9138390a01b06640014ff984be49ca6f8cdf111293fa616c91f4997b0ee41dd8cbc82b305648f74f918696057a163d1e5058d3e3622094548a2f0d3c28b4f7789721f727b2c38514ae41827b0c37f2aea36b46f64ba1869e2e82798cded2d553cbe8f987c69e5b22d4ac04f218d7e4b8a78fd10324f53c668f2878f22064734b054f0d892a0412699c6691a6527ee2f489fa9e1720d43494ad785ce03f48e9480b86a62b5a258c4b110153c1e1818307059d37766ee8b0896e30d441a68b709dff08e46f44efd8aae11da77ac55b02e93bb69788b3e9da7130459c4eb78e8e4c6273fc47308ea0f2c94b4e7b8e8e498273cd2630dcd15d62ba824f08ee11d426790f8976f0954804429985322eda35ec6bd219513d69c984f49ce717b47694e718e8e03f417392a1059d38be39c91ea9c33187c2094893aa1e224a6fdc68d2875333617381050fd21d0c2c986390ec6180466684e90536006c07b931e90e321c4ada4ded8da204148c54ddd85b22a526dcc5092bc1298e531834914b5354e1a780f502bd34d62c9921d08de525c1bf8efd18fd34ce25b86e29a3b03ec0914d15a356279267cc4b5000533ce3a1941324cd331ea8b84da998b0b843f98f0c998715742af831a9983152c2ae87ba997f1dbc3a08736863304b43be835906310d961b2932c8a0f0c5446a965f0a12141c8ff4c7f85ce47624bcc97926f924d62a6855d08e114ee3f9836518fd040e256873f06a214ec08186a311aa24d4928965e997b126c0824cbb9be224a2576c4ab15d932e63a187e0996b130c6474cb383023cfa658c0fd05ce53ca4fac9f519623e6411d8e08996308dc11c8e3c93eb39847da823520ed0b260eb8d5c858f0b1c16489f48f930d643e4417f82fe03e408e4caf832a065c8b94cab9b3e3e840f1907c993b0c443dc4adb88a225da356cadb1ff21ab41158f8e99372a5454784b1152132563c2831e990f0ee41dd849302090cde19b94a2990717ac8a145898b12537a52ecf1b062229743b44c7fa6d203f42b9912d265931ee40c8f2e98eb03f48c7445b877e116a637c8191e3131b65628ab324b628ca2bec57d21f645bc8d64c6ba2b21dba62cc74705a530f63148310980f04b491e92c4980b0e9c1d28f5e97ff04d418e49b997fe26e477f4bff97fe3cb40e98ef497ff075c0ed8eec97fb34cc0eb8d3497f7030473c4ba789861b9a241c569090527f62e185d30e6d201e18b8807063922de2c0964290e722dc43989fd05e63c2a3edc7430fb516ae2bc85aa8f9b1a3c2c096508633124c24a869d01460c643e64ba58efe1f8c3de4b9981f205dc08e4b6b8f160c8257ac391111a2254579d109235643c2578caf115e63dec1198e0295e708e41168e1c95e3392c7d3822b201d2b6e356823304723dda56ac12d069623741c74acd8e861fa49224ac98b0a562a174c2e90c6a1dba55cc6d728c529b62f1803b078528fe2fc82491f6e11a412490f9226e07e42174a2b8bc2078c6a84a27845608bc64e4a178b765222506c08503aa08ac4b9471b8e521c6a505c58108e928262f981f90c81281e2c0847086670ccc6f7424d8bf209348624a019b2235b417d8d7882b31e1c3c4918b02b127f64398f1e93f3418481882fb2011277e25b92eb277d21be907886e8c47188c6af495186d22544b0849cf8c2a1e6a4a8c25d12a1271e009807e92db4644ad58a428c47188c7e9496b8bae07240804933a31a1d84a9b48dfa01a40b2460c34b069e2dca437d1270bfa2832409c04903611ec660386968f470b9c147462383c63d9a0d2c4eb282d05b67f48104811705b438e8aef0c461ec407e846f05ce4a4404587a3147e06941b88ad510262bbc2b78af5030647ea0d2c7b105ce03f43a382d30382060c0d24813869648020d2c1a507ee50423d8d2bd0c462b340b6871d15de55c451f834f01ea55fc1c88ddd02bd188e0c18813150a1ec431185728f6305b4421886503061c74ab887b110de1f0c5778793161628d451c8af11596131c34b91f7159121be38e8aef06a24b6449c889710de1e4c6f2839090df0d4457792d9126243cc0c181a50af204d443781508f63060c0d287c315de0e1c1c288ad156221bc3d88c4b118122b609a81830af20542437c0db01d23be455e481390ca0e1c0e8828682db05b41c38865050d1ec68e18a3281170df4045460f8cd2533460843fba94e49a20b6c16d07f64bfc17681830ae604944b5896d00ee47c20b6c2ed262a2b140b683fb14662bbc1a791c91896049c4468391064645f21fdc18302da0bb498a860f0f620a940d280db15de03a44218ac50b160d4496c873f102624c449990f31bda2af4271856f0a5e13cc1fd88ac90272b041a88aef25b224d4485849d0dce1b943518ab9098e2aea3d8cab10c470bb407e87470382498416880d521b61d1c176858f123e15e4964884282db0bb407c817f242a01c407c811f01f2) (q (ReplayFast.packedGroup 6 0x2db64748849031128ae1209563185a095c4a2845e91e300ec8a283c291933e8401d83f710da29b411c88a51042240405046ed9b3e391401d8309015e165c6708ce30dda23c412485f91a6e28ac380953d0d2a2ea42c28c2d0ca2194c41a87bb09b6050446491292a2e3b9412d904320623f645e98833184128ae1248b6c91e31bb46cf8e4500760c241fb90830bc6115453688a3114a23c44108a2b044e08cc80482511fb24e2483e81dd0c0a03043128eb10dae09ac8424b6d877a4e242184a2b818202847588085176d1bb66cf8e4506120fdc7d086ed2106031c83a850b12ab08ac804870b84aa1bd60608eb08a17240405785970a1641f4515884922aa0304758895d04aa4214a2290088a171c0405785970bda524480480c109b63ac4248850a8ddb3e846cf8455047210e40ea8fd90c43030426bc25b1d6107fe30481ff246d0c2618484d7264241ac1848e450c42135c380907512aa1bec83e89010dda02bc01d83ff0bbe030c25683c31d622fe44528255177220848048fa10456028226bc6210daa0c2472280af0b2e420c38590750e0e1bd426b907d210a19145dc8fa116da41ac0239248977307dc022807f00ba016424d854b0abe055408a815696db39145fa81e1154b410c41dc11b0232053a385c49d10761c2c06182631d6120ee057820512aa030c25f8eb11e7e2a9402c825b023601fc02293968c430c2472280af0b2e137c83a895513810c267228b6d0612420c6cf870115010c2636a8d9f015e165c06390750e0e1bd4842830908f6135a184c64520fa180c6cf862120d645947d08cab04720c2468488488c43180c2ed84050c4220ea5d4c14f049254f49d5858529752406042808312012dee0638d9e96db367c72280af0b2e137c540c0c720e92556228844f21064c848354901976e3ac2436c45108aa41d4413c42320d51aa612d8fd88a17096c8428a0d1fb112261358eb086fb0ab492c40afa4ea02ba1bbcfa106e708e472242b5891214aa057c0af06fa0dcc15a80af06fa0a04595837720c24d74584835116c50ad6057837d056a507435442b586fa02bc28586a9026a0ddc05e8217026e201a057c37d056a02ba411d0c907e90ad609a8ce119c64d741408a4f104e4184aee882301fa32c43a382e7243a525c15a48278daa0bbc12f826104a60964758908520123f64043864b0c0e085443688e301521aaa15ac31d218e18c488140af86fa142c10b94fd0d5204d413c82b520c257749f180af016a02ec12d8827104603f41738c58904f25544738156815f142c15a93870aba085c09a833b20c209e480494fd0d5211ec11382ef1d62545c043938d04ba21ac7ec882700ae02bc4118825ab4239c2411d56d17e20d6c5bd42b58a1609e410b90090d5211ec113813505de097c13082591d624214a8b8fd9010e4e34303864b0aba015c411886710da45b418f80af1892238c14481bf0d620ad416c8b2a8a1733846718c2d23050df62858b6d0a162a04412890106fa41841408ba916c60d3458d4ba984f62ea2480c8250a162a04140827b090e097c830890117532f5455a809f1c89209628591a71501208e325882510463124157943f042207445cec227050d2dc683590f11c892a062858a8116db05ec79f4a818d522114285490196e22f241a48b9c839f04bc0e746a989b641d43548c17094a308a354c4db20ea12ec8be450b8a162db493a8a4f0d522a045d4874718fe487407e82e720c2306413d825304b21bec80482d1210644a41168fa08d532cac3a187c30daa1b049af9085068e097c129825907223ac48048fd9111a015c043864b0c0e446c354890111fe312415781bf258a0852540cf65150229aa5b6c2810a152a061c2944d20c129f60968f9094ef08ac7224a61a4b62c2a2d9c25d1fb1142e93a85b31966142c6708ce30b0a29845d49061070a03f423794970e8e31fc90e82e70a561ca439793a1062248b43de88350266445cb2682d10c82071c20f88e7024129865358a6115020d34830838501fa1d1c53b8a7d19c212ec83a84df2486136a2d9d2750a16161497087430efe1ef43dd94130e5226646f6450b9966142c93a8a4e8a17461493a87c32306089c5b68bb917da2f14619850b06961ddc61195a320c2421496f837f0b661574585890111fe545c41e8c0718920abc13682d9000e3f625dccbb919e619a45e3812d0696354c8bd9060977345fc5f74b6d97aa2eec5b6812d20c2354c5dc5185a4ea2ea48309183044e30628c1c69715ce420a8bfc66919e733cc841517d89b6304c2579074a2f70dfc5cd4bb986fe2e1a5b6c34706960d3c5b695370da2098c9c18bb8a2ef15c4b474effa01208cc7224c19870a094c130825f04b20a9480490851d623f64a3688fa95cf2b9c61993b518312bde2ed94c895cf45dc57b866915cd1f262df85cb0d2516263be858912621f22777cf3d1dfe3bba8bbc66b0cde305a8b9d5d91e151a6634c918289ab1d4426a516f8ca64c125ebcbd70cd619b45ec4bd797e619bc5eb50059f3a39041159004a2d319bc7344b7d86b62df28b1d25b163d44e63348b24843f440c10f43ad875a0eac79f513595fe0d5c588513193fe367a87ac55d0129436600890d895db1a8c57650f188aa420a86cc44125dd425e84b908f0b463d0a10fc21f0639167e1a5859e8d3f15c434f509b8fd2) (ReplayFast.packedGroup 6 0x2ea25dbc75d02262ea691d85b28f8315343e04b8b8e862e2c96f4b7b8a9a4aaa55cc54f25f12a96970826122d52a067fc925f0a4a4d7a536c477198d28ae26e967909bd2826024814e93a735b46cc82331a2126462608990938327047758fc4938327040ea938b1f1127066a681d31afd25be2ff804d22b60a143874901873a1402436c86d120240fc0e98f9892ab255483284071b25255e04288f092ab0ffc2008d96920321b40ed81d71f112296af483ab029d188e452862291f33ab46e582391d1123d611c8e36914b22940eb81dd1a9922967cc8d9703aa3f4a436cfd31ece07847e24827a0de3e5c11c8e3a9043043c29546f981fe05d237ac89f088d1aa648682d08cf3013423b44d7817e135c8ab46218a3615643ec45b3923a01fa26bc05f017d001e8aa80068807180c3038fd287bf046c79e40af87ee0f7a040c60713a6513a017c02f09ae23246cf80af1c8a1be40578449010200bc26b82491192367c9c4907d04ba100c7ec44d7810200bc05784491f42135c0e885b31b3e09747ec81d720fa19e41fb842520d6188402085eb0786402445288211c8a182e115886c8b673e840ea85b289af3e840178081015e112426b8d9f0c4240247228039045621b440e91331aa206242f0906b20fa0814212867889af135c83a80c71c89135e7d0802f015e1124234906b1c8a17ac3109009045621b49d89428805f02bc2249083005e41f42ed8e4511ea1bd40e8860b1b3e1aa483a84730dba17fc89b91b52abe089c26b90088d5302043058d9f11ea011437a81d1015e420c017907d1c8a112413182571d624024041823328ca21ac40f913f0076209c35446f58102420c017907d1c8a09747ec860504ba3f641318eb104ae4024378c649046645b2305ce450dea098c040440392b241aa017d083010202bc37886091c8a23d4504860b0102095c8048233010a02bc224802f080523d60578e45210611247d082390c42517c804462184ae0202305cd9f03fe109423945a1808223d2040c0af089202042d088c91b3e182c83e86211fb239144ac906b0df311a45404621810216844648d9f0c423912305c0810b4209249c445a19f4216843058eb104aa478a305cfa10c1641f437c8fd903ae17848428e4511a300e48a146f99f42168412891e28c1716847d091e301023e8446882551d6239146708ce30182030c6cf90751e7e081421386f92906043c30583ab218d23de43693b1284916867d09085015e11242d080811f4202bc22482551d62391448080390142207447a906b08d2030c83a48f5a2662492468c081210a02bc224822704821686722900912020dde325943710d9020604085a1044e4a141bb90828e1701048a145a18102420c2d08efe8ddf101c6eb45a19b3e1c2c7224081a10a420c32280af0892168483e86030dae2ae447a88f722aa234444f86ef11f2367c4aa900911f651143558eb1010211ec7a6495583ee46d411e85fd0bfe421c835915f2bd23b9247cd085015e112455c88f9103e23d4895895503163f624aac0af089209448048e45010a00bc05046efa10a02bc2248ab911ea45548958fa10dde402447d8eb104b63f640eb800690db00e48ce46ef815e112455c88f722663e841288fd903ae4d6472245a1a10616848988e45015e112401786ef03f208f48ac45a1a10602bc2248fa11c8a00e42d086efa8924022201c403014116867d080af21061bbc6cf8e450072112412882551d62020c050881d22664d649cb81190b423b92377cfa10bca421443690090dde00cc2f2825b176d21b62f282510ddf3f640ea896e837700040dd46ed80b201fa0ffc42703fd1bae5108b0a8d5301fc02d8fd903b62a920ffc6ef03fd19c67f893f68a171bac95d44898e0e109c26f4309897227020c7c95710ad02be244906b031e17dc285886d091241ac2858f6d20fa0c242119075031e17dc1fb8e451f4202bc113822b1a6e402484282550db63ac41288f251fb102be244906b0a163db483e8309084641d40c781f30afe011c1db80af0bc2391401c89010ce220748998d5103c2075c8218fd90326016c87b811b02a919c625c80a08a171224835850b031e092487d450b831e3e847228d9f0ce2031c28590748ce33e844aa8d9e831f1224835830907ee1aa42118f6d031e07dc89344d7810a19247728671006e452a0c7d07d210641d436e8e451f42063c7ec80c309ad063e0eb818f27b24d62354d083091241ac72283090d52367c1fb80af0b2e1bb483a842120fa176c5158eb112ba421436b8dd71fb207a48934a2b81823912376cb7b1c891aa67d082391b3e0fdc057859716f641d4210907d19560304758895d210a1b5c9ed44898d521bb42449083119317e4436c2491f6d122635486ed06120fdc722886d091241d4213907d23be29b445188f90bc602bc2cb88f11572020c842895d1d6112262448233201209540618eb0891329b445188f90bc623c489080850106421424490088d53391418486ed1192420c7d080af0b2e338467186a90456402412a8eb1018641d4380841d1456136a354ce4506121bb4464908312023e842f583f7015e165c6708ce311e2113c83a8701083a109c26d907d145640245d4908517722eec0eb86a89777192ca168188977342142f58e4500762ede75888fb10ce44cc1974ba992ba09747588fd903ae))) (q (ReplayFast.packedGroup 6 0x116e5c2845b16c9203e44983908b132e2458e45158976027c1c8882f019913de25784f688ff531c41043f58ee64ebc23f43e3a742107c1fa424798ea50420bfc12d0b1105ee0c187eb10c605fc3fb8b2d02fe218c123817b07c64acc191834306722cbc5989135164a28a4490910925b22bfa23fd68f0ade2d0a1f1c17f10c61fdc596817f10c605ec2bc87f70b1e0f8c19e85a716622cbc24e920d08fd0f8e43187f1068905ee431817f0fee2cb43f5817b048e218c1a1817f165e05fc4318b3102fe218c89c886302fe092c19c91b1101d05ee3f888630fee05fc0bd8579048e169c1f182d70a291f1614386af06e22dbc165851d060e0c2c2b1848b091a09d228ac12502460d140a280fb01ce26144c39255088a02d4b3f43e385ae136409292cf050e0f8c31f91752811091e431817b02fe1fac28a93110af248e416b92cb020a0ce416b9607024a4c1c073824704961f14927847708822614aa047c5870a3c7ca1589028a2b218c0bf87f7165a1fc443187f702fe1fac2bc85a7093a4c442c7851516622cbc23fcab50cd60d1409a832308fe3bfc59386a323763d7228ac17f10c61fac3f88ab502f60b5c28a447f8ee619ac2948c8f120e242445a910910d21f14b4785110a6615bc23f8bda8a2b4c4491c812301de4c1cb038a5917ee2f445f48a6f17c22dfc786852f07ce02a439f851494b34c1c59886a1964e1dcc656890722123b945e580a914b116e635085b882f71fac0bd817f0fee297e4318b2c8d5b37b4738417baae205ea294c6a3164d05ee0c1817f10c605ec3b2852906720b9c356480f9e8a350c6f9825f101d27c6517945115351ab61c28f1f0d5a240e13b8a8c8d5b091c356416596522c4457f8b23164e14bc09681648d5b3d0c69e81e31de114a6431817b0fee0bb4143417b8a521ab40bd825f1a72379c0608e748d5b240c2d188630fee1ab419e8339026a3342481c17f10c61ab419c8ab50fee0cf42bc85a70a520c1409a858f12061a5c2318c849207094c63d46ad8a52218c51283848a53218c2bc817f0fee163c52f812f120614742948e2d067a0ce478b8e37093a05ec0b889031c660cf44f88339156a05ec2bc80b104aa1ab2719c3391d2e2ad2356c12f02a21ab40c8804901fd38b652f886302fe2cc494d817b226a3ca252fc86302fe297c19e8e2c94bf297c0a185a310c61fdc792833919a30a1c19c88630af205fc3fb858f1c661a5c6fa8cd1095e2c9a668ccd11b0a38c49048f0b018217e4751825b041138ce0bf886306722ad4719866b165d3c96431817f1c5b2cc48d895111b02031c7164f1f910651c45c04e33a0a636240638e3294bf3ca4431857914be169c0bf8b31093a0ce409a833d10c605fc3fb8ab50af2163c967812321b614747868e971e2f482493f8f0a9e1b29bc1ad8b7e9dff13948b94a5f90c605fc77f48839106297a77fca4516222cc41ac8f289d2f19aca804a5f94be2962491c66b25ea057c29b89229d030b9c919480f81823a020bfd571101e1fac1918a551d2e2c840c1817e9d2f04b46a98a25161d05fe0bf87eb101e1fdc2bc85a7093a0c8c19c8e972b762d5486d96c7161d3a5e5b38ac50cd61e4c5a58697013e37ca6fac1350af2163c263843d248e11c43d883b70b9e3a5a407d571144a203a656c6a3095e323a514c66922ed28960c190da901f203c19c813502fe1e4c3fb8579064628a45cb8cad298a4c4434b93eb144a37d43708eeb96022c0c9328b06995b0ce409a85790f26163c19185a30dc225fc558897d1d2e1a5c09d8b02972f1b845854a298ee62e5c5858a512ce62d42407d57102fe060c86d8a2906462e5c9888be7148629044078a4897cf49345f3480fa1fa203c6084be78dc22bf25cbcb970dc229025cbca390dc22c1234fca4b0d3e29225c4ca4314722c5a514c7f70306436c585957114252896a6b80e90ec20492509ca5124b62c72459c37916d505fe3f88579257a1fdc459817f2416121c07380e3195a284c51492ec94274af42bc920b195a05fc07180e70306121c9658843093a2894051834705ae0c8c1c6888d17ce4bb405e8a12944b05fc07180e7090e289497648b38fee4af45b28b690306436c1918eeb026a0ce45778b8508b7294c22d83911896223222dc45b2b8a22ca5c2c35106a6296a22dc843093a060c51c8b910996131c5c28fc917122e5c04f866d08b53bae0c190db14a6458c5b9c80b16e50e3e1c7888d062a312c5b94ee5895e2f9a74cc22706893a5e21e924708e21f249d187b10bee3c7c327851924bd04ee25d866d027539de2b88b4289eb15bc27a4e378af205ec2d34ded9c6e08b41158e669ba737b46e980c71d7d39c68118e2504723e0a71bcfbb046638326f6c0c50182396a377c5db0ddd33ce6798e1f018a3722679c0c1018e3a624aac95519e5375e74b822b1d11338e6718d109aa31494a094d098b0a04c42b14cf3a0da3654202906299c735b41158d4c99c3160c9564cb3825e4ac262cc3b907763c32619c013053530b62c292f6984352e49fe95509833160cb104c078c7618e403f47d789261f5c1f7933a944f00245138c5a97f31ca478b4bf58bea49b25f6cf991c7a08ac8004bd59f263fec1158e3697a73c3c6f44bbb977634ea5e4c5292c452f1e7ff94071c752f161fb84de977737a40608e7697730114a964ba98eaa) (q (ReplayFast.packedGroup 6 0x2bee26e90d895e71d14b4a4aef83a63562550c4c126b52a6e3c5813d06391a9e2b486a6950303a49bc94d921ed0a6e8d493b70535297682e903494b3157c2a78470947f39a43cb8e6c9453036453248e591ca28a229fc4d50a7d1a865218a410d4229524e3c01b138d284e5b38c4b1615258e4b18b5093fb578c2ce49ef95624fbc56241c38176070a4e4d20f177204924c7c2ed0f89070e1f881c2931301b470c495ba12a0bcc80f49338b3212f430f95e2875b0e841d642a99e663c9c1548f08926301143da49039a3638d40f28e6491cb12dc65d48a78a9e473a449c4a31e090a9e25282a690e30d2cafd482f89d63422408c2e71d6d1c6e3c0871a901f164478c46298c5233323fdd4b11cfd1fae1bf893285330d3414c4575811e15d23e2c7ef14b91e3e3a290c6890b08cc242458b8e8a162a388ca3f25a11bb631a876a8d7302f408292ec8d5b1e3c99546a986a618522d9c3530b651a8693892208d3f248457989288d33389c11c8f848c2b0e442d9c88d12b6446c88485370a6a52a22c4c71d0a5a14e2190c6b9064214a2046c195011a23f229cc56b10e114a62b592f327b90e061c0920a8a2b01dc02740c98ad2027c06444c793ca18544f284b911ae222c981445b89c615bc457440b8d82132454043e7874e3c72187c8191ebd0c1667a8d0708aa319a153c0a92cda20a4aad42879b56346c22a8dbe848f027c8b441b983ae35a20bdc74701fa0b9c16841658e8e03f41738e7b06e21a64169408f811e49d2089ca571e3d023e3f5808f2a9e210c0c1808f022615e43fd817b0b1e0c8c0b287f70fe206e426c8305048e2cc45928b2f148a2cb4514892122120f9a0dcc7f10fee05940c18843011e044c2bc87fb02f6163c191807900e65314213841d020a55c41a281b916622c9478f82872ade2cb4514852913110a1e5d68bf317d22f840bf8a6e82cb05ec421808f054e060c08985790ff6163c19e83390fee05942658287238629145928135061e2c8c59483bf0a5e32644988b3107cf475c57f430f867204d417387c4850f2ad45eb869717d22f445ec83bf013e394a0b2c7fb0672023c3fb884302f6136403e8286811f4af43fd87f1011e060c0748fc9026a0c3a047c45b02b61fc408985790ff605ec4218183099e131c1f3834508160514071808f02ca2cc2047c4c7099e163c047440b8fe21fec1f3830f861e0d121f3c7fb02261fdc3f8845b165a05ec19c8ab50a2a2cc442184c708160f9a28ac843099e060c417817a8817056c35043e79086131c08284cf093a060c2bc806913de2fa45e88be10a5e02a435183e710223b9430f88a7120e2a8420586e300ee01c41de866323e24c4c473445b8ff6044c222d57114890fd62b78e76871f53aca2086a884db0cf452941138fd6044a0dcc0fd08de15cc17390f704d9044eab881b90306210c089857902f6163c1918a55164204b41a58d532b7a2c3c5aa84cb048d0c866dc8920860b2bec24341b983721fec3fb83390306044c0bd806906462d9c52a8ac506422d2c28a8287069e01f4182432182261fdc0dc8a55067a0ce4421849d030605ec03483231bea48e45aa80a9101e0d3c182c82f161d0c0e9ec862682271fc4089423f843253b2089c23f0ff60d1413b9571022608fc0bd83230b1e15e40c194c5048e0c0c3e18a5714a60e3c5b982d9152d0c0e3e18a5717ce290c52082991459091e3a380fd08de15cc1738539088a0514a308c65034a0c8211fc1830af2044ca6293110fee55c4421817b064604d419c8fc90d2e0a9c11f808b08b62e5c33583f51242442487e8eea847f044c0bd81830af2531441741138ff61fdcab8884302f6163c1918105047e13640398427083a0c0c0898119021605141a2826d060a091c5f3869e84db1d1c237876b0a56239c8968557125a3adc136945482270c0c421817b0fee08fc26c84231aca1074213807300f20fdc08287fb0f8655c40c1858f0ae6295c1c2811325f61dac4fe818323e1044e089875b0ec214ac67681a518fa3394665871106e90c0e421817b0fee08fc26c807d0ff60ce4143423f8f861fdcab88303047d091e5098b0a847f060c91c87fb0af205ec2c78345061e010c0a280e901c6023c1c282470232239411f827728c2500c13a858918623bf448e45898a361d148834247a47209dc376408f8216046402181050e8e11bc123808f0a723e34015453980b624b448e408f808650c4376826d011e319449683218ac61c64aaa430f830648e42bc817b0b1e05442ad855f11ca09dc23b80470b661d6c702430594a6202c2c443039086060c09a8fc911260ce491c81050ff61fdc2bc817b0b1e0c8c045882f172e22b408c830f06060c141908287040a098412f80710a721ab4351898f2cce239a29cc7c908c65a444e485628643010c0c8943514b201c429c430f8fee041444987fb0f860ce4045817b030648e441783232ae2210c09a8fc9120622b408c85790b1e0c841439285040a07b4038830f15e2065411088e6861f4e8c3e484632d221dac28d8563220e0c3c13a4321830648e4417808b0ee604d408285790b1e0164a188011004608840478e0b23e20bb4a4c83210ab2240c52c8af11e2e1ce47974a59a1f654bc23b490386a60d445204893867204d40c192390fee55c40bd832315de116c417c74701fa15cc173804328ad) (ReplayFast.packedGroup 6 0xc84089941f0e861b4408493470fc10c861db81831aca04142c89497049f0b7c127416d830604142c89497076e005c1dd8029004a170400f858502da0bfc1b3832102260e145038f03296213143e6800d0e1e51742738bd5064a260a273c1050b220eec27384f2897b0d0c0064367820a0bfc0c18591292e12f42888343093a16141db8d650776139c2ea814106cd17560b6858502ae049c08985b9933a25fc4ca8a2312810d9e1b385628a2305b400b85cd005200942e0801f001a1c3ca2e8aa502260e1457887010d2913ce0a187a889e32f9c01f44bd98b2098c6434369870a1ff40898f4886cf1dfc4bf89951282267499a89ac868b0cac370432193d609c44a642df92fe26544a0899d1442260a133d33513a9093e4f5894d136a27a45cf89cc8117005c01485d50d72121a01fc24f02fa0036006808b007e2b144b389692ae228cc1338ab11bee2ad416f833d05aa2acc5108abc85bf00fcab88a3304ce2ac40068ac512ce25a46fb8ab5069e0c8c0458ac3068a15ac91a8979158100feab88a3305be099c01f83211566022c01f826705be0c841b38abd0ace1d0c3c5850f0d9a2aea1b3c57f01d24d34559432181160bbc1b38abd0afe05c4a6b8ac31bca1c742b5832086cf0d2c04592b515610b7e01f8ab50fda0604175951e84cf00fc3a18267156a19641b48f4705c21fb46054267807e43bc56c90c4838b04d406c94bc82e31dfc3f18af8815718bc0e240a58d3a099a01fcac5001b02940068abd15ca029401f800d157a1f0c558884118d9029655a80a50156003455e857f0116535c07482d50e3a2b0c6148c47024e4e02055c03f146602ac561800d05aa2af2055c0ab03022ad2055c08b001a2af42bf8c29024e535c074871d2c62311a052ca33007f04bc0068abd02ee3f22006d5711466022c2b393371566022c296856702e22ad42ce88d721e62b7c052800d0ee61dec3bc8ac3238a036c42684f30e3a0ecc2f391c70fde25943908ac10b72244a006c08b0a5a159c9f78ab102e22ad41a9808b0b664a24045852d0ace05c455a859d11aa44241a9800d0e3a0b9c4b387c70e722b7c34e8273014616cc0528393007e4a1486d403f826a32f455a837119161ab46468ef1007e2a140f080fd0ae6436c07380e31e8614ac26a9483123a541c411403f894e1bb2006c171156a0d4c045852d0ace167446a91090f8e1cec39e85110e4e04a409588d91156235c43490f304e62b7c05290e109e2036c01f91c515861e6c4b286450bc60ecc296800d0156232c02988ff0d561b6436b859b0822233a052c171156a022c29685670b3a235416f80a5097a0d9c56f933704e61a740518cbd0b0a1d1c173846f0ed6475455980a3197a022c09a80d9067a2b2450b85ed1ac512f60bb84bd14651a8e1b884d51ac512f6045852d0ace167446b90f30e3a438406d80a5266e563c55940a5811605c455a8ac305be14b43e18597014a0d9c1a982cd0e720b9ca428c7e86cf05dc51940a5958605dc38e8a33011614b42b3859d11ae43cc278877310d21e6c2f183b321c200fc0b88ab511aa0d4c56f827318520b3432280a5014e04a439e873b12ca003216fc1770f86022c296856713de28ca0b8c181097a2adc0b882df01fa047c94583670116159c4b3896911ce4cdc559833506ba0884a90459b8a5a159c4e7436782e20d9c51941719562022c296856727de28cc86981710b360a04569459b95621af404541718116166c5638507146a04bc1b581708b3721e456187730d46022c296856709864cd42cd8a3711aa04bc8848e8317962b4243cc6a3011616141a0933527be28da351c73f011614b42b3835709864f5a25ec08b0ace4d5c2cc88d522121a8c25e8ab324422ac225ec08b0ace4d5c2cc88d5221221e413e8a85097a475c8698a3a897b0cd49ab808b0ace166446a86a3116a2384418827d150a04d446c88ab223612f42968a3d146a24f449989890d3a0efc55f4a3da6ae022c351835f026a05c60b88e8301462f3456546a3947a1a8c43cc87915851a8e13e8a85011614b42b393570b3228f419a813511c220c446c88ab2d4224cc334869d0d462afe30f808b097a01b49ad841101460f94a5e889309362b8a51ec367147a28ca51dc08b0ace166446d890b11b222ac25e86d507ee14b42cb861f13122e9c1de83bf0cc628ec2c19650947b022c2b393371565022e55f808b147933362bc808f27d1022e0458abe99973b343cb8eca872b12ac6f8839495ab15ac1938ad499931c743cb8e788a77060429d4cc5883214aa65fd287197e3ef41188f84997f08a411b9024997703a40a94c999b7607547f547518db61b647da8fe703aa36da180c7510b8e0b4c16883012aa932162d189d098fb0c945454c7b999232a263acc751b8a08ec7464c75846e08d46e84c6598ca08dc11a8df298cb378411d8ef6981f10fc23a4bf39e1e37e25e9cf0f28022f4a5f3c25704aa32f25eccefb1ebe08e46fc40eb81d656725e0c93f128200aa449c54b2ba11b7e25188930d46241c36f429d9782476c14e4bd18ab2154c9d0922c932348b49f245358a6a2df229dccc50a750c261848991181e12d460b43658e8e0d940d2924292d736b44b54a81950236ca5d6cfcd1ad2077c7b94b979f6641540e98fe4939f19a44e793f6971332fc3b64b8580ea54c25b9c0711a39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd041d18399004609e43ed87df0cae1e1c80782e918d50cfe19f827906820c649f58c0486af32846518562855309f41b040438552010c25284ad182d0aa625784bb0986304a021cc2309723052013c0432c11008e0118027130909de09a8362804f009c1ab898104ee26a4ab8893f025a4cdc614856713460b544c9427785520d5c4c0802704ee167c4d14277a44609da1abc13506ae0d8c4d4435786ae003413d827686af009c0c389a32ae224fc1a985b325e90b861918af484ef09dc154d571127d09de1ae898105520c8c1ab832b001a009c17085cf032a06442e18a2904ed0aa618c835d13020d5c0139571127e0aa44d4835311ca0ce44c583679452003219cc56b06cd0aa609a856b032a065c1548b6b06720d1c00683679246142496e4363832a065c459435daae2009c49f834b06ae15ac19380df92f2037a1abc9a305c30b84ab88aa5004e26a418c8507127d0b860c3898082e316143f184ff02e205141704187867a061a013c999257a009a154c78b2c05009e011802713090736380803e804f266401389a908de25f416189a321fa24e444b81cc84ef1a4401f41cd92fa485c97a895f02f309dc0064027935206540cb8999011e0d1c18b8023004e272c1ab8359136647744a54027832a065c0478347062e0d4c1a8834d128e47744d7402382f20e9c00b85cf004e05e41d080150046170c2e98397039a25f41d28193032e0aa20c3c7852c0505e61408319195e26040bc893f06ba0db44d485071332061c1ae828104f200342e781950322170c349890086bb05e449f8caf13020a0413c800d0b9e06540c885c3032e0d741b1835905e60bec4d48f8722d608b43498ff286c705e449f8caf13020a0418c8279001a173c2e1836313461a4c335951286c74d2c4d4850710c626621aec179127e32bc4c08281063206541ae89a3269626a41ac850713321fd4808417986d632bc4c08195032e05e4439435d84f200342e781950b861e4c99f431986ba0c64528435d81be2d7c0c1836316ca037c5af8a5f002e037c5af85790d660d741c3815b011e163c4cf903306ce2c741c283270ae61d1c5128c89123a239a1b3c0df199a2d7a1b1c0df11862d7a1aec0df16be0d741b188c316c90d8e1ae836306a6037c5af808f1e6a15e419393e916390d8e06f8b5f0d6a2d9a1aec0df03062d7a1a1d38700190c6606f843b16bd0b862c9877f0b0a13940b8873113b61edc41a834309f5037e18c8b2d2ae2294406f8b1d05c2167c5b242e186322cb4ab88a5105c22d9c06f8b1d05aa45ac5ac837f0dd50c6600b957114a20b845b3899f1bed0b8606f8b1d0efa04b41708b2d0e4e4cdc46a85690ace2d1c5ac95bf138a2cea170c0df163a298417080df163a2854b0042e181be2c74a2d8b6481bf037c1c3836316160b841dc40df965a0c645ac80df067a2d941b3835d16cd0c6659682d516ca15ac1b3831916cd0d9e2b585970b6647441a98b5125ea00345148b47097227943ee88d5161609cc92e837101461a741b340df8a5a2cb42cb80df16ca56d446a88e1112e0d745b38a1323a20d4c56f827316a24bd434e80a3001a0dc45148367aa324e1a1aec56706331e2c3a1831881bf005c596899f0f260d7406f87e3069e471c48287290e5e258a1aec785026a2d9c99a8b0b06e232c418e42e1933e2cb400b833505c20d743a3813509da03f429d818115c20b4c2b9804303da546c2c580db1ac62134319923e86c70d9c5b283b7165a0d8c8698b6714a2329c99a8b58876f005c4cf957114a20d3c1db8b6705aa2d644828b510fc64b8436291c6876f55c4528933505aa2d621b3c56b07762cb41b38b672ae21cfc1a88a51059a0edc99a853109722d6459d95bf168d0eee8698a510cb22d9c89d83b990822d621dbc3670fba2d9a1b3c78b2ae2294495e8b5f0e8615ac18cc6cd0a1e2d4216fd0dd0019099e89695550e321efa127c133297105b611a8f7e824b005c0478029029e039c87b412386720032082c279001a0e9c1d28bd8811719c46994025997e0ebc280401f87fe369200bc0170b9a17040b6802504f20034387801f0fe60d046108bf2803f17040128279002e05b438783b71aca0bac08285910b9a174400f87371ace048c0928b892422301c8d9808b2925049613c85cd0b821fe434983a709e1048e2e085d1076e359439b8d6704f2005c38782eb020a16442e6812502464b3c908876b0ff246cc045c4f1066a1e44402403d84be00f2012c025020a1644a4b83b71aca022c12792bd130e0d9c66782de849f26b41db8d65004a05b404581050b22525c127808f0af200a49f48127296625fc5be8940849f26744d2897f132a44ec4a04029811e4ada012c08b020a1644a4b816d27fa230c1db941905fe044c4d680170052009400f824f137e250c4de94531361093e00b8029004a007c5e0824f04ce275a127c0f50e7e04141dd83b9025a0c6424e85b882db05dc0c081050b22525c0c183b71aca05b41278367933a26944bf8995131a25044c39335098e0b7c4d68321a9fa0032127c5c1076e060c6b2816d020a1644a4b83bb0b9a160ca58847109921a4c127833905be261a127c16d0b9a17040c18583296204141dd83b708e21324349824f133a28a44a0424f8306160c08283bb076e11c424e8d650b22525c1908347049d0c860828591292e) (ReplayFast.packedGroup 6 0x291419e826d14aa539452184bd011e293cafd889523560b540b8426d897a252c04595b3067a022c3f182268117022c011862904da0b34a6b8d650bf61d0c398872b1e623a62166c26d0c5229140458a41011e293c52690cb11c2236c44b890b059a294c74c92f52c660d1c16c8a2d0e861934985869f86321a7465a42cd948a022c19e8a4312da57ea136c629148a29040478a4f14aa1cfc1a8869f149a14b42b382cd04da1a8234fca410c5229141a8808f149e0c8ca6b871d159e0b54529462994820d0452980df14aa18a40478a4f0ad60c8c19a94d714864eb438e869f27b918a60478a4f0682294c2b58a4d0a5a0cd435040df80461aca045ca41011e293c1918279148a12f40918a53148625b42b5808b149218a452a876711ae2384434889727ba1c740478a4f0e8615ac19186c705ae1da43f480de8ecf023c5278767149a56fc4e28a468ecf023c8658a4e8c53023c527856b064643f454389370e3a46aca6b8171a1962932045c279148a12f45298a41089205c404588d51e222952045c08f149e29242b480230646022c25e812314a6290c0b888d710d24f749df871d06321d0c3f487670d6a1da435f862882e3023c4f28a4e81172664524899d011e293c18c84b70cda022c97081710d3a293440486e281171d0c5298e9901161b34525408b811e293c25b96ab0d3a022c6478505258e241a4cec94b2d0d26665e7833e932b1e1419e8bfe833b00cc0ce46258bb618140ee862493271ea423b49918e7644424c7c61909e1263610c80948f6704bca5e47418e821d142e984f30f7d089e3a3921d05ce03f463f84bd0f66089c0a3812113fe53cc2734227844e12f2252d1a9225a31fa113c74705ce03f463f8573225a1abc168413f844e04fa11fc2270949003611f800c81db089c076498ba78a003213cc2790019261e1138bf8914b089c4524985844e3082374c2270dd1260e1138ae68f93089c3e4457d844e15f2285c2270a15087e10f800c8aeb15d400647a98f5200324c0c2271e1525fe9e5800c92fb089c8b8496b844e46ca3d8c2270f61117e113845e92d3089c90446af844e1aba4b3c2272bd125961139158800b089c0024963844e4aea4afc2271a6d2536974800c9297089c8d2494794ca003232ec2270cb9250e5d7800c9283089cb4940898112003249fd6bf001924f6acd800c916322c40064933844e555a497c2272775244e1139552921b4e140064905844e520a480d47d001923fe11393ea91fb089c9fd48e7844e4eaa472c227226d22de113912e8faf089c894433b86760032279c4f3001919fe33f800c8cfb19f40064249849200320d3c1a700191c3e113870e8497092c00642438486003211ec23d00190906120800c8437086c0064219843200320d6c227035906be11381ae850b0a14006427b84f60032343c68700191a5e1138696844b089c112468d8d1a0032345c68b001906a60d4800c8d27089c349421d843a0032393c8b700191a3e347800c8caf1f5c00643fd84fa0d821fcc3fd07f2033229fc657229113f62bf837f09fa45242fd87270e5614fa467d595001922ce497800c90f30cf41b887fd209121ce1928a7c85630d2c1584841acc60032413c3712a75208e01185d0901f023c402c0e9029d1fe639d876a8feb09e40c28c2086c309e489e83608fd7367c6ba822f1a351a8e2c287be86c30d0413c800d1bd64fec3518361075e4e7a351c27927f62b22003d12b000d005e00b86a28fbf005c54047db802e2f423ebc01713211f3600b896a8f97005ca92453f802e14fa3e3c017131d023600b808c871f005c1c747c5802e1f5a3dbc01718311d3600b874c8df3005c37c421f802e087a330c0170cc11ea600b8dfa8ef7005c4074779802e32723a5c01718791cf600b87c48e77005c8e64159802e0562393c0170fd51c6600b874a8ddb005c8c446eb802e2ec2362c0171cdd1af600b8e288d73005caa040ff802e03fa35ac0170f951ace00b8df682df005c0b746ab802e40b234cc01726fd1a5600b8ae88a47005c2914677802e3b620cfc017033d19d600b86768ce3005c8f04659802e19d232bc0172a1118de00b890c8c6b005c652462f802e18d2300c017253904f600b813c8baf005c31b45d5802e4c8a2e9c0172459174600b88e68623005c18845cf802e18022e6c01723d9170600b91c08b73005c8a7457b802e43da29dc0172205144600b88fc8a03005c88244fb802e435a279c01721a913c600b85d68057005c01544e7943e593c1168698894b170cae7446f9a16074c686436d86da209a1f3d06d0476395a1ddc01715350db61b682370476381a10bc21700190ee612b803e876f0fdc32043a98bea2e4a1d2c3232d1e439c59043a39cda39542778dde849b40a476e84ef202d091613c824504fa4fea122c24504f21f24b4883a7074619548d9876e848b09e419f857b048a54d4789869321f619541d14245867e15ec1d38279001a093412295d91dfe1a4c32a8c7a848b093412283a3874e0e9413c800d1bf23bec11583e686df2eb41b781d915dd0e867c182351c490e5e1cb822914ed0e5e7d0822f1c1d0dce1b98fa11c1e08ec7de4373872e0dcc8414397846e0e5a1ccc09129790e5e11a8e6886db3ebc11a8e5886d7319477743639e7208ec6f742a984f20aa21aec5cb03461cda174c0170752)) (q (ReplayFast.packedGroup 6 0x109c2e881a1168a12ec1998b9d049506d606982d7028e4c1c10280d305ae051c98380fd0c82500c18041518632186c045808f0c6617b459c965110b22d12069c08b011e55c452780c916560c8c0698b1b069604b40a882bf16110546045808f2ae2293c0698b1b025a0324595834b064603f43a382e702a22d8cade8b4f0da20dfcae083950fc10546045808f01a62c6cab88a4f01922cac191834b2395034e045808f01a603f43a382e701922cacab88a4f06e22044169830b02a20d4ca7b8b6282a3054404780d306e2204418582e701fa1d1c16980c929ee21e20a8c08b011e034c17380fd0e8e0dc416981b51cf62a5478380c91656048c1918101071a41247fb88910e121bfc12d8861208a411c75080c5045a079a069c08f01160324595833d16c255c45278b09069e054418c923501a50546045808f2ae2293c58480f501922cac1a7833d16c2048c1918922820b0cf4091892316c1034e5b1877301a50406045808f2ae2293c0648b2b06a60d2c5b195c71635034e045808f01922cac1918d2916c50326047808b05020d040808b608117034c082808b03822cbc2b580c911e627948658b23164a56fc59440c98192022c082812303822cbc2b5815116620c8c46a88d7189621a457f968f06e219bc59280d910320c1c40841c1867a03220a8c0c9246a0c6404581050e860324091833d165e5aac366869d02e62c9a082c3350191040613c834106460c6433583ad048a3012064c08b0192034c080810502a22ca40458b3105aa516c59741518ace022c08081051662034c99b80c8822317440a841058202034c064808b06461d0c08287e90fc60c645978111165214b44ef8b250b06022c594852d09c615ac19195b50a5258ec46a871d0cc6446c98d92c508662bfc23a847705ce03f424e83bd0ed649aca0a9308822315ac19194d70e3a4f742818928820b040406480d3020a1d0c096808b064634d457f8355258a4d3c41f911b165221a446a811106322464a6b8b2f0e3a2e52088c743004622ec5919199164e549c36881110dd61f62082c10101a6022c082916b05fe0d1c8cc8b26820b040406980c901162cbc0458d3515fe04142b58743011653bc3ec86d10a1e2c9a082c355011603a495a8b2882030a0419f83410646070408083ad048904063f68583020a0ba408041c18682034c0e08245074e0cfc2c1808b04e204020e0c3230759040613c8105061e037e9b388b708ed03260458b11059a022c58882790682034c58f80c916421dcc2b5866b074a24844948927221246ac4858599162636c457e80fd06ca32b458b40c98116037c58840a58d821af2045c0a501920b84045802306460404096859f14fa0e444058d5301de23745b48b0d0b52057e07484fc820303240808b1f014a0b840458323072216cc5b487430d9a46645a94101814a0c8c1c8889523560b8404595b50a621424865856b014a0c8c2cf8af50722057c447854310d21e7c38e94d716322d7459b8123159a0ce418c40a585c2089c4b682e705c2022c11395ed12da0d1c05286d10a7a1e1c3a3810103820e563c385590e8e1e8c07e93bd21be555492189c725b50296170822712da022caf68ad9063203241a58b1f0ad61d1c1a38323162e12ac91288d710d20e54052853d0a9a1dc42ae87870f121e7c3d087cd0e3a198c3348b1508ee17c43b5439581922c7c19182d70729029611382e101160d2c0528b16844f0b840458353069e03240918227161e2c343a192352d561b3418c869d02e62c12113c2e101160d4c0648387011e1d1c1138b6905ce03f478384a711ae21a4240871d290a1da2253d0cb244a2d748fd80d909722d2a240c0c916d2048c170808b06461e74a8a881901b22d2a136c27f0631089e0918387129605c617380fd15b9032619e82e1011603241a3916b2bd9032616a80c9067a0b84045838706460e4444688950b66446c8d590cb16322d7496287e3044e2c1a064c2d50b0a09b4b0c82e101160cf43c9817104da286419184a705c2022c1368a190d4e4cdc5ae852d169612f425c809f16ea1b0c06488e1014620c413f9203019a2a640368b3e84db488c13686a705c21e4c19e817101160c8c24084a78c2a2c82240c2e10f260cf40b8808b064604b4afc426d85c2022c240826d16ba47445a6426d85c21e4c19e8171064609b2240c02309010b860ad80d282e3022c1a9834b12da2c849478b1e81a755c4045c08f149e18a452280d30e3a535c526852d01161d1c173876b18fe05c41708e99094e03f4529856b00460c8c26392dd219629241a388db05a6242c2c5869f0ffa18c433040d3811603f4314817105c23a641738a45026a023c5278a530ad6008c2638a490b0614e452684e51aca56fc352910d077a291c3bd806901a6292a29cc08f149e022c314817105c23a6452983230a5a432c29c88db0ee6242c34f8a5485c318a452281230d422954a72808f149e05c41708a528d43048c04586a115b20c62350c08f149e18a4522808b0e9e290c07e817114a615ac01183230c8e25e4261937d05ae0d1c46b88d9051e0b4c43488ab034a07049ee8a2d0e3a535c526876b0a5a4ef430d83e52c3e27f4523869d0d551a7eae3869f2b3118a60b88a530116023c5278335148609e45728a4d0a5a58f4166c281063105c61a0817084db14b42b392dc82e3) (q (ReplayFast.packedGroup 6 0x5a344f991c716ae2d1433186810e3a1ca4153809f04961f9c5a788c50d7609a49018b388193219413d80a516c655c4527835300ba008c07e82e706462d843b9832b249a4bd458d80c9026a005c38e863122a50c8e2c287ef0e7a3c6c2de85cb04950c6e1a98c4b111a485a052c0a500ba008c3f4831b064649d45b0431b814a008c18d82d706660ce431d8ad91bb90ce618d82d725c90cce3f487430af249dc34c876c86372b640529571257a293c584883d246a2c6a146c32b064a2c7a052d1a7014905be32a91f882531504094816f013a0f0422c416f943a16c2052c02324460c6c0b78ad9066648d41468b1715aa0b5c052428d8046488c18d8ad9246a25b4146849d244a238444b8335a5ea09ea199d23512da46620b7c7e92446008c02e86c12d0e48d40b7854d0f0e51fc79f80a50c9a1ad408d8a2d10de32aa191c5850cb10c6e18d8a52851b3c842ae87e90d7e426c2498d5105190c6e91a8ad9163e2c3413d80f510e50c5629884b0861f2304531430b845623da183c0230ff10c062de835c85d313044c4426d83ea09b2083c107104d0b860ed837c824b060c09242d1897a2102167c0411249003605a800c859b15fc65d429786e2577429d831b0d5a0a5c27842c78af6055215fc1970e2a13c214ac57b0ac5081e1038bb6851b1f143a6426d914a09e210fd5dd043d092e37685d30f7909160c1880e845b075c6b04227832a17142e586550ff507ee37f803e83cf019c015417d88ea22dc0be41c191ca23f423941b79b3e37043cb8dbe836b01b467c41b38d1e11ca0afc64b010e08520a8c1fb288d053679c8def046a3bca0a5d01b1c3e1154809414785da1daa0a2c5c10fc1050e20283ff1b0904ae07385d1123a1ae2091c7172aa9047e2769690822345541094105807606ca080c5912b6103ce2359100816f04bc2438177016e02c408840f189760c6206ec5cd2d55034e04f921a81932234447911b221221a469883fa81171d0c985405d811e022c0648b2b2ae2293c069805d161237741a780f504da041408f405d80ba023c045957101a60b5c527832301fa1d1c90e91530e3a1eb45b080f101ba0c649728b6301e615cc0a58101051a1e74299856f0ae2198c5ab8b4501d656fcb0b8b3928ae2d3c58d8a0301524a7cac24101811e022c06982d700ba032407880dd06324b945b18101243a454c3d68b61165655c4527892112560c5444b8b1b25ea048a079c08f0116034c16b805d01e2037418c92e516c6040490e91530f5a2d8438e832301b603a45ab856f0a1a13d2078c0fd01a60b5ca4590da81bb1b5402e808b011e034c16b9153004603cc0a3814501ba4dec0398a95139217444dc825b04a243d40da40dd811e022c06480f3029a036c06982d701fa1d1c02e9153243a1eb436a87fd0b2603740788b5716c21c741918b3902563be4331889881e7022c04780d305ae03f43a3805d22a648743d680c90daa1ff42c980dd01e22d5c5b085730286052c079812b0bea0ea40db969110220b4448a8713058d04ae047808b1672130436a9651168a137c96b40f3811e032406982d700ba454c90e87ad0daa1ff406e9593232617d40798559036903ce045808f01a60b5c07e874700ba454c90e87ad01921b543fe859301ba03c40349571149e4ef492183e5083a2d3c23980a909ee2d14796882881e317ec61886831989037602e808f243a032406982d722a61eb43fe80fd0046057a02ec08f01160324595957101a60b5c52783230c3601745ab8d6501d20ef406e831902a203bc284851301ea04845848069084a07042078b3881bb022c04780c9165601745ab94d70eaa0b545b0872b01d215fcab880d305ae293c011863b0c72173c6ee8b6301fa493409080eb28ae2c6a02ec61b011e022c0648b2b2ae2034c16b8a4f09da017406d81e7063218ec31c8a951bba2ce407e8573020201b429781210286052c4ff941513ee037445c8b4f023e03c45a284b5077e027c2099219243503c60118f030cea3a6206ec08f011603245959571149e266c4cb832301e603c406e8833143a1ffc09594d083cf017406d84ed011e022c0648b2b2ae2034c16b8a4f1336265c191815101de03cc07a80f102422c244ff941513ee03744198a1d0ffe04aca6881c18e8e034c16b808b011e55c452780c916560d1c1a9834b059e2d8c58d829521be2b720a8c6d501a60b5c045808f2ae2293c0648b2b023e04141a7835306962c245b18b1b01fa5704ad4411f811e022c0648b2b2ae2293c1918123023d0416047808b01922cacab88a4f0646248c5b0833d023d0176047808b01922cacab880d3149e0c8c02e8b091bba0d3c07a863b06320414047808b01922cacab88a4f0646047e53e8b1a80bb022c04780d305ae03f43a3811f0c7618e454a8151028e039c9839411180e546c0d8805d05a232044f6852a82a3023c045811f0c762a5431c8b3900da1d1c07e84ed0c36034c16b80c90242505438287071c461da4239871d10aa2d1208fc08b011e03f4276861b01a60b5c18c8151023e04840a58069282a070459c8859168a594410280c91c45070606982d701fa04843a39593083e37fc0dac08b011e03f406982d72ae2293c0648b2b06462e740918add1636202c5b14151811e022c064831909da034c16b8023028e05349838069282a05440da937b00e6) (ReplayFast.packedGroup 6 0x8bc76b43879db608d476a437d8d2e0d84a05436b833e00ba1b3cbd51c3a08a47014365a00a0e8411782291c190d76a50951686b73b2411b8e8e86a33e9c725823520bd09ee36e86db04f5050e203814320950c2624e804321d20c221a2c4c316c10cce1f880bb0929067e13e83af074e09e4199819f06660a041d783a704f20d145e985bd130a1a5c2c194bd27d204cc22f434586660a041d783a704f20d1432a89850d250d161d783a717a609e21a0c1d322850cd678a8f3904523bca199c33506650cf682081db1fa90cd613e83af074e09e44b3814e86670ebc13c83a706d50c5618a8f8f03ae3f2a0f3c51d0a3213ac0f34313855a0c4c16d431583b607847b786d71ee10b1e72c822f20350a9e6eb824a833f067c0a742918f4e260213fc583058d067e2fc8049035d03365f680cd045e067a13dce6720fe08d47dd427189b244541b6424b9b9237141148dca833f08a4704416d8d2e194c66085f523f105761188e6881b32f4c4be836a81a702945ce40cd82da3882064cc7511f1029614080a4815b28b41ac8a98814b02b409a80a501922c942698b2b0b060174ab88a4501b20552056c0a5088a029458880c9164a134c59580cd165e15ac05693370fd22cc2064c0a5015a03243fb8b2a8193029422280a501a6032405194d5164627944708831097209ec13f809f24362a32064c0ad0fde279446a911b0ad202940ae8b11266e2efc064415d814a2cbc0cf8135014a034c4f288d91156235488d805d0a8210cc0ae89c30a2603d459195a115fe2ca44a7831505ce1c7430d9152833f279446b888b09724fe413d40d393ca235c44580a5164e0334597829104f503363f780ad814a02b493a8b2a815b0294ab88a45015a2cc49ae957316222bfc96283552236466446a8b2713ca102c59240ad814a55c452280ad165e15ac3b980cd01a60d6c57f9337162204d402e882481a70294597856b148a4cdc58881350f8601747a48271164a12e43ee882515fd0336052933716220d1c1b8919915fe2c9c3ee92790d86127425f80a321d22c8a056c0a500ba008c2c28659166255c4522895316524cd40568afe81932cc456c8afe815b0b9c19140a5815a0324052805d0046034c066819f12a61fbc13d8b5d2196238444b8871164204d41b891c70d5a1d2c90e419f819203342d9835301a60174011839305ae0c8a066d5710192029452a827b049629244f288e1112e0334a7295fb1485033613d80c92ae2092c52484b9013e27944708831019a01a45ef80a301a602b402e80230f0a0dc49fe958f17fe039c08480e30442067c01594f5148d092e069805d0d0a1fbc87f893b0f71067eab880c9138a2384418921b04fe28b2069d57101a6294c0528a550ee602b4064805d004603f4173819f026a09ec00b832b0c620a748a985891499067e52980a514aa0324a3f94e515e9034e06480a501a62da40cf8b4b098e09ea0cfc0a50192067c470883111aa22d488d80ad054e2cfc25f824b09922d541ea8c1f015257b4077935b16de2a62125c0c9014a0a9c59f84bf033e238444b88d500ba092c4a1832b25ea3ce406c95ec854f0294064819f11aa1344b16824b80ba2d5403284ad13763ce4af6832b06cd067e4f289c521962d2c59f95bf16b9034e05687470192008c8e8824b16a6164406989e5138a432c5a48b3d16b613440cf40d3819247441258b5311aa23841398831014609fc93994d504f62a5c5a48b3d1756034a125c0c90b660d4c19a412996a60c9c58b40ad8192029412580ad02520df45864129815a04a458280ad014a032458791d1068104a606480a5049602b45868b0f12860cac3548aeb148102b605280c9015a04a4ab882a70a6214b45ae8a4d166e474418d863909a22d344d08a92854f032412580ad0b521674470889711aa4424ab88129014a032412580ad054e0cf487e92f512860d92094c0a50192092c0569571068a2d745b48b4b14aa0d9429690cb06660d3c07a858711aa235c90b911b11162a64094863d1dd90d16ab880c904960d741a8834486fb0ccc13d40ad81920294125805d2ae202b41c38b0f167e29544e288d522360df48674387aae2032402e834506a22c34614837d824e56821a8c5b306a6496c62588d513ca271459e8b3316264bd41b343459482294c5238351245d02b6ab8834501920294125805d004656fc3ef80ad06ca0d7452091d116090d965878a5516aa0d3c8cc40ad8c7216441f484cd10ea02b4087899086bb03249f6957106ba2d247bb8a5286bb0d4406490fd126e24e48d588971746279490b8b410c7a2a421a2c29d0192029412583450a6214b459b8b5d160e2d6cab883510ee629348cc92792a462d32094c9ab134e46dc86795e5164204a41b38b4a868b092c06485a90b3a09ec12588e1112e032405282a706564bd419e8b0f0d520d06ab88a40867b0d441a7957114a90a9e1538339aae2294a199c4c706562d2c3708b02854f2c3450d8b68853b1ccca6b424b80ba008c3f7824b0b7616f43408778849709ec3f7805d0b0a008c153829d0e36092c2e287ef014a0e1c02e80232ae21f1c1c28a5720c257cc1928c7d14860c6c57e42a78fde01742c28135238e1ca43f38269992a094c9e140c9814a0174011886516c655c4527835304f6032458480f5068a21cc5b08b1b0b0a254c3f781350f0a)))) (q (q (ReplayFast.packedGroup 6 0x21412d805d0546074434d80d3047a400c02c804500fe108c833842720ee0fdc19e9445061a046443390810dea3b8a330c05d0c0e19721efc05d07bd197612d8fd485470a8c2e7c2550953017401f4081a89e217440b864b00aa01bc25484c101010ace1779140854701747568e3f0cea0a8c0608d988547017432e8707007e3e6c213820504a2271c2e7869b1faa241402b8607042e094c658905f054640bc15981bf10b621fc330904103a60b7232ec05d007e3e6c83b868103ae1972340c05d007e094402e8f9b20ee178471f80390d011a6e02e8699833e420a342c3f72bf91a068a18fd48ceb01747568e3f018641ba337d0410cc31d941b3465d84a23f522f7c5ef057d196602e8f3c8ae7008c278451b8a3615ca326c05d1f6641d4114901e8c8319ac226463d80ba3cea2d6c6dd08990bb602e86a285d70bac17680d28b2b01741b944c980ba00bc0ae837ba04a08ec713415d845e05721b6c22500221c3a164c05d0885076e0ed8d5506da0b246a5436d83c60dea184cd891b06115468742c39b7e429485c8e6905863fba155c1e5217105d62ca812f055605d213dc0490061081e2e385bf0ba61c9a0e0c27b06120704128825504ae094c1b6823d042e081c3b290b4840f132410387651d81081e2f287651cbe42547f28d0119fa00e402b860722860cbc0ea8849000644ac0df82a5056640dc619820689931d947d9427b84ae070412a827a86db07f41adc05d06d90c260e0825504ae09ec3b290b284f7113405284bb098212bc13d8309166643ac5a0427b889a12bc26084c32c8a2d3c59a876521c90706128825504ae113426485ad038208f429a827b0db6399c0618ec884f717848588fe11d7a39640eb88d08383094412a825706b613242d6805d089a43340e08535046a3964226805d04f50706226936702a2070421886310c7a1b6c64d8dbd03ba3fb231ecdaf1d7a030472c45ad80ba095c22690cd0dba16b411d856e8b5b095c36e82550dae3afc1288fe300ae181411e853503ae16b2264c05d04ae094412a84c90c7a3f7c8568ebb07ce08f47d68e57007217948a1900d02363d4231ec44d0db23b140618e62899309548558ec3018639821adc44d00ba0744101820103ea05e486689f50a6a08dc2f0835b1b5e132485884451d790d6e11b86db06b603146de463b985a25f231ac5f50c2918c643180288c5b2e845414629997e09e2312c62d0621185632a8692858f2f1c163823b0462387a2f1c1f927e9173e2df85c70c81172e0608ec08b63045c3b645a98bda18d22cecb1106522cba00fc01f1b464224202908e803f007c6d084072115007e200801e8b331cb439a84f08b17330c45b45898e0613720aad11702a9161e39591488aeb25dc2278adb20990b0e2ef82c28ae71464274898e83b735540f081da8adf396472b86d71cb515062a58583198d14f617391528a73080406945358a6a1b7436d8fba8a6b3ebc36b8fb08a671f7429b85348a5f17c48c045298b9a1f8226cc03b0bc611548a644ab8b0611da226c0a506310fce02e8e4486cf017484141fd83fa259218ac14701a50b0e2028605089a189a14dc97f0d1e2dea14cc6510f21099e803822b1c8509161938a8a845b32cc089818386ce2f52095c6d7062904768718266811f08b425540298af2060c04793e9023a04cc014411d8046047407d8124823b04ac173843b257a0e14089808f0af2060c14d802324ea1d6c29487610eca0bb48878319048a210c2c7811d01ce17440aa88930ab61584030852b25fa0fcc26c8d3d173a1ea42ba825717f6393472486d71c9500a60c1802882574af42bc8183221e0b0c011831924ea210c24e808f0b1e4fa40aa843b029e0494093855b02662dcc945812b0e8e1d6465981130a5e0a6429990970c3e2a2c516924d153114ce5988a4523922bfa14ccb23151e2c4c59f8b01064e0a62297cb3d0226425c30f8a968a53023c41d44d980360fc48cf84d88a273cd47a282371de1041e1b8899504421d1c17381070ba2563a287c7cb2a5600aa13fc27f01ce053a286c3792a9114263c2865c8a071c2437f836c89fb3a140618df889eb03140618d19046e342a271cfb3046a397a266c05d0e120dca06ec379026a1ab406e44c99ed608dc7f044c783ba3d8a25ec19328f219c225ccd0f045e35aa25ad057047638d2258c4b11f8207546b944b183c6075c6ad422d845a3f740ea8da4845b078c11644ab89563e92256c1dd1dd112ae7b481dd1a9d0d461a884ab047608dc70144ab91ea3e4a253cac911ce563a240cfb91ee607746ac40ed8afe03b20edc1db03ca351a22cc85f11a6215c44e84050fca19b4312444d91da227404f87e4871b07d41c644458066450a219c3271625107e02e8f3e8763067c1d8441d8ab624742bd42938526317c631844d18c1103e34d8330881701744f043fb91fa09221eac179224d0f0604a802a875f01740ab43ad822a0ea602e8154871b07e43b6437d87521eac19f867b04f20df4112838c872b08a462a437d867e04cc1be4367872a3dec11a836687530cfc0cf88a706fb0604a5e433f84f20df432a819f000a0a0434b833f2aba26141d5876e874f4d1c2c2958f02ae156c4be43a586be2ffa1bec05d06f90e8612582351d0d0e565ea822f06cd0e36a05827886fb067c13c828104fa0df21c3c3870456) (q (ReplayFast.packedGroup 6 0x174604488f80ba283a43ec05d2c0521e602e89e690e701749a3487180ba58aa437c05d2bb9219602e95a090c30174a70415380ba054a42cc05d18ad215602e8900908701749ff484180ba4f8a2dcc05d0b71140602e8500907b0174708483380ba3d9a413c05d193d209602e8c5c9033017462d480f80ba38f2405c05d1fa5202602e8e428fff017483947bb80ba1eea3fdc05d1c711fe602e8ea68fef017481d47f380ba41623f6c05d20d51fa602e8d928fcf01747fe47e380ba3cda3efc05d20c91f7602e8fce8f9b017483147bf80ba1efa3dcc05d0f711ef602e87bc8f8f017475447c580ba41a23d9c05d19b91eb602e90708f4701746cd47a180ba41e23cfc05d1c811e7602e90848f230174757477b80ba3f5a3b8c05d19bd1d9e02e8f868eab01747d0475180ba3e723a6c05d1ef11d2e02e8e008e7f01747ca473d80ba353239ac05d1bb51cce02e8ede8e5b017465b472b80ba40aa394c05d19ad1c9e02e8cd48e27017482d470780ba34ba381c05d1af11bfe02e8c408deb0174621414f80ba053a18ec05d06391bb602e8c708dd701746c846e180ba41b236ec05d1b2d1b1e02e907a8d8701746ce46c180ba3e7a35fc05d1fa11af602e8e3a8d77017468846b980ba37a235ac05d1f2d1ace02e8d948d57017477046a780ba3a4a352c05d1abd1a8e02e8d3a8d43017481e469f80ba31ca34dc05d1d551a6602e8e888d030174752467580ba372a18fc05d063d0c5e02e83168cdf01747ff466180ba3efa32ec05d2001196602e8e1a8c530174804462780ba401a221c05d1ad90ff602e8d248763017474f43a180ba35fa1cec05d20710df602e83b086d7017483a436180ba41f2154c05d1fb1060602e8d9e807f0174758402f80ba4182012c05d030209e40cf8025005e0ff419c402580ba060413c802506720daa012c05d007e067c4f3805d04f20cfc33d8443044a009201fc19f04f2165401f818104f20cfc1cc802505520ce658d832916c10aa602e836a807f029402e839d030209e41548183007e0dac1be87c92aaa54e46fe42a98756067c13c82a906720d1632a863512d61dba19cc19f07410aa602e8344830301740c0833905520d161be8360867301740c08339068a08b419f8628868b0ff40c043398fe606060cf8339030209e4226866b1ebe0cfc1cc862686732c7c19c805d025a06040cf844d068a141c5b48951161a0d5407a9371100a2d6a1ccc05d0732117a313c05d2a8e2f4a1b9c54114d90d8602e819f04f209f41b08372874301741b982788497017412582a7045e01741d044b5888255a2244c05d17fd0e9654e89f082270174089838503050e5602e8f38866b017419a42d180ba338c06282a6845b01740128aa500460b442c083a50c6212249ff803f0cf61a243d587a70e762f4c18a80a504590c5602e8009144e08bc1ca422d80ba034c25a812f026a050418a822d040a564225ac0d323ca137431f83148913113422c84af169e59ec7694459898611321d2c05d28160b42012c05d05a200941d2878500ba0df21d2c3a500ba067c90243a580ba0df402e83a4889f0174017440380fa0fac2eb842c87bf0174a05437b8266599a13fc05d04fd0d9e6ab875120190cf6408825902f50cb602e87b285c317840eb91b885870174b1491bc85570bcc156832c837718148998c4903764902136c27904da09441bd426d80ba09b415541dd9b7e42e40ee8fee855709e425a82c3120608ec1558dbe858709e4161823b1caa399468d8e1500aa11646fc82e1073a393a151ce55045e405a0ffd021045e39920abc05d1c2208cc7df41258072490201bc8eb0c4d000602e869900ba000483f812500ba055c71f80371faa000483f80c3018241bc79e8d99054608f40ff907704c20d9c08d833c86cf017482f900311d221f4186811b20810c3615682dc8547017400083b920fd055e02e800120fe034c0ab8d9903ee0ee20abc05d1c7e000483f80c1024b098c756404590ae212c0ce403780ba000412e907e8003017401b8d99000241bc0638e3e806f00dc09282a2806f0174000906f008a0a8c71f8037018e366479e823d0cc2046c12f90032082417c32580850422096c4338fd51892512a01bc05d1c7e000483780c31d59000602e82a3000208f401b8d99024b07dc1ef403780ba000471f825502ad000602e80450546400c00081f703f207a46cc90771faa100c092944f10be234c01b90670bbe10143134037a6ce0a8a000c05d0d36192c0698e3f010a0844433886b1892207c1868d990002448c02e86590d360d9c1868d990c960a8c0698e3f010a084443388ef0b460114a1189d10912419c1fb90770bbe278a000c05d008a000401b803b287e3b8c8338fd50846500a186c05d01a638fc0928fd504b6055e0608eac824b01740228973010a38fa022c05d1e7a01741868ead1c7e030c83780a5089e1a6c18682a3008a064434e8125005201cc515412580ba15ec09281150a82055a227c05d061a3ab46cc80c11c7d0c3602e830d1b32113c12d8fd503b219ba227c05d061a366483b81dd0cb90f7e34d80d2861b096c02e8e3f05460c340e8869b01a608f4801808520de011402c807f07ee336466d944510ce227c1ef833d20ee1094833803b089e0f0c2f38f3d2102043c5d4430d80ba38fc02e81d105461a6c069823d2006) (ReplayFast.packedGroup 6 0x10b4014466d8cda11323d7c7af089d0a562c2829486db26642fc865506d91f463c5813501e5134626880288f8b1f443fe46a38dae1e8c3bd88150f8918f6351863d080a1f8a4d6c743274d26ae37e87fc935332e43fe49a780aa269630281d727a1268e25d84af154d1bde3a187fc82df1bdc2f6816e933f1e8c3e284050f4124ae35287dd080a202a2cec431125600a2146c28d0b39267630a958f0449266e202802893331e142c289052b1d265e0048ce905e61c9a3bac24908e51c7e05287fc851f1f4c439828f01c6437a2cdc7750e3e166a4c8c7fd089d263e1f480288cd7490c01445b38cd616ca2bac95f22de00120a1c14320a114e682881d31fbd067e2ba819e804b009429c4113804a044a2cec0250b390da601283689107009444143a5804a0e924c5c025196526260128bd6914f009445346af804a1aba4c3c025290d261601294809303009454f40d3804a034a4bfc025170125f60128b7e92ef00945924971804a2f6a4b2c025164d25560128be292a700945334951804a2dda4a6c02517b9252e0128bea928700945f24941804a2f8249dc02517dd24e60128be8926f00945464919804a28ba47fc025154523b60128b10918f009459447fd804a1ff2462c02517ed230e0128a6a90e300945344863804a29ba3fac02514e11de60128a44870b00941c2474f804a2cc237cc02517e112b66a081e309591aa643890b681b3156c2aa8561026a0362323c25704a632e22dec8ff089907360e688428b670cac0004433886200a21c0c54b0aba1ef219fc07d00510bfe21e81c5a60a00a20b9c6b31b460bc46bd411d8cc61efa014c44d2ae200a45234107a71e0472014c029020e4af459c410780521d0c0838173069e466459a81c505fe1b3458942ff820e167c59e41c5820e05cc1a79199166a0bfc0144173960205cc014c029167d05ce0e292bd067e1d3c0838b390b3e2c4cacc869d06421b340b98b34867f4afc59e41c58702291a081c663095100a619f81030052230c59c4029889a00a4ab88a46805300a40e282d5067f10cc0818ccd067d10ce0128b3d167202943e187fd067e040c083841f065611344a38b33096e137c7ac433f8c622cf40838433004a02943e187fd0206107a191c327089d040e1918029804a041c0148102864705dc0838a4706460b54589924d16790c8e012810700522ce4523833f0d520c8c2198bb528a63032191c02505ae00a459c802306460c640e2c1c50a0e2eca0e2c02500522ce4a298b12830f14642ab939d19d105963d48b7a820f009459141039672040c08390cb11aa446c88490d10b662c0401281030f8602943fe8164820f04d44328b368207061c08385bd014a0c640c385851672071424382cd0166028c5c181031669071605285bd06322ce416a8a731706071429984b7168516f659c8585030e029418c90cb11aa191c24380b30b79191e32386b7830e041a323cb01219623546258a468b7b028c5768b348b6743f44638a748167121c05c81530166174217ec2fd051220420e2c1c51671162e323844c8a03187c260961e89cf168c0c044d3826a55620d8c91903610fee09786f8875704d4280437d804a2caa19fc353067d0d7e0128afe867f16cc1c9428181f6451a13cc191032a08b2138c55f075d067e825905308aa25da0c2c54d0ac20ea20aec0e701c600343e5952b0ba100960cf81850756057413c8bd910c6009409a88a5067d0616138828102ba09e4273818506f90d162de91e885030574138833f050209e41ef84d306890a0619f827102ba19ec3fa822c84e30a04012815d04f2067c1af81350d5a09c419b859484e30a0413c815d004a067c1af813507f6095c12a86ad118a1e144768271067e13ec35b8af309ba113c2718b8f063212bc2608c0287f71ab418e878509ce0cde5fa869284e300940ae8279066e1de42a5858115e6545c138427d84fa00021bec25306f909f61b086d70f3909b67348ecb018236fa0a3c73b028d05760ae827d07f505760cf827923be113c6e1936702ba09b202ec05d0b15081e02e8206925701744aa492980ba3382492c05d16e1073602e81cc82ab01740aa492380ba274a153c05d054d0d9602e83648c470174311438780ba0e1a281c05d0a050b1e02e82c691bf017446f411d80ba0472289c05d0a25099e02e82668537017414d43a780ba0e9a402c05d100909a602e82688a1b017428640dd80ba0372436c05d10d9033602e80cc81b3017406c414d80ba053241dc05d107506de02e81b681930174064435180ba0d4214bc05d052d09c602e827092430174671417d80ba05f20b6c05d02d9246602e8a088647017419141fb80ba07ea3fac05d0fe9241602e8940920701748de474180ba1d02480c05d20651fae02e87ea91fb017450043b980ba0ee21f3c05d07cd093e02e824e877701741dd436380ba0d8a1cbc05d072d005e02e8016838b01740e2489380ba224a32bc05d0cad0b3602e82cc91f301744e048f780ba552247ac05d13151ab602e86ac830701740c148ef80ba289a476c05d130d23ae02e898491d301745dd47b780ba1eda46ec05d2455087e02e821e91a301744a648c580ba32ba3bcc05d0ef1230602e93e8900f017440348bb80ba2e9245cc05d13f1229e02e8970914b0174a5e489980ba54fa34ac05d0d29225602e90cc9123))) (q (ReplayFast.packedGroup 6 0x604148418d82ae057c035800104720634254429184a20a420c6c251068906060ab8181099a063211cc7fb04721cfa0c6c157030201ac2ce87050b290606035818c82af01ac0ab8181031b1c0437d859c830306040af818d107a01ac3fd80d303a207e4407818b080a18142ef94328303057c0c68157061a370c0358387125601ac0368097013e0b6c3ef81810d361974131825f133e192ca278857055e085417788df12661f5c35588a10d8d0b6e035863d01a607d404b806d07ee1674202860503160a2c3fc87f710ae216c42f87e704c6097c157887f11c6267c3f9864b055a085444885a309ba11ec358834d05b50e1e06981d1013e0e1c3ee86a71016177c13187e50ef6228c3018ece870f034c0e88055070e1a6c13187a1289e217440b8de312661aaa1c3c05501a6074404f818b12b2217440b8de312661cca186c0c102bd055e0af818d00d6370c00081570b3a029418682918522034c12b8255068a1e7c33a880f107a1b5c0298396868b09540c080c1102a1a9a186c06b1b86055c0c6815f04aa11140c080c1013e1fe44ac86a685231fec145c0c104aa1fe20c0c0c104aa1a6a0abcdc300d60004145818d02ae057c40a818085171fec11987e6831b07a406941818cba08cc407415f8d76060422180851242248c03587e901a6027c0e881f903d207d436e86a5074218140af83fd04c6097c3d186eb0c960ab48b08857055e227410a82ef052223f20afc1811242034c0fc86dd03d21a94302806b0fd2177c0fa83a103a21aec04f8443010a063449183b30076447c02b885710b6200c43f815f0f46098418686ea82bf2274157818d00d61fa41d9864b02be232c177828b0e060a4649987d70e0e457c361418180d61fa435d803b04aa0ff40c0825704a21e8c35280d303a207e4641873c8303034c0e8806b0fd21b742ef83870d76095401d809f11d20944352834510ae22741e183f7030201ac2ce87010dba074412886a504aa0ff43f482570f46177c37a86ff190a11ac231829122861cf2148c5f912920a4431d43878d7601ac00082510d4a0e1c36e80d303a2095c12a86a307fa015c57b43878472370c39e434584aa50e41fe406b80d60d141c3892304aa23a417184e704f10e1e1a2806b07ae11f41c386bd07e6168c35c447d87ae0d14222c25511d20b8c13c85a307e50f5e06380c107ae0d1412a88e904f2168c01f43d7818e01ac0008233068a31bc16385a309910d16035834526ce12a21c3c00101a612a40f4815703f2127416880c704c6203c3cf88950ddd0d1605280d303a201ac000825104ae09541718279068a0e1c06080530f3e20f41cb86670dae203c0fc84450e950e5e32281d113b211ec26e863f15ee203a1c3c06b26ce03221a2c06b00021aec11c93670e790b8e16886bb01860ff2168c0c5018e19d213cc6b3044a1f1a0d7c4c106310206472804d0bfe07d40fc8f750f7e1e0c183406f8f3e08e43a8406b835e01bc05285f704f21a5c70b846908da0f241eb870f00522484035808085971d7c3b0820884f302943d780d3035e01bc27285f726ce08b413c895f125e47e43298835185a04bc88b8aa502261abc168825f05c60b2a168c92111d20a9c11280c1198e19642d18396835f01bc05285f704aa524423483c9005206bc226406f814a17dc03790f907c20f6c008802d009611a42368465010219544ce41af898206bc35942678eca113a0d7c22509821f1a040c029108608b449084070f6204fc066834506ca39cc0e881af0102092e330822b1079020604080c70cb106be3a68081106501be05285f707ee06bc234842129225814a8e92d1019a248401682670e96034c06081d10496096c419818b00aa217440b806e84cf524428582d10e6a5244066892103c647e432986970a160c0c12d883d0316215c1ef884b0f5643b41334303998e23a42d183de85a30d94066860312421a5c1fb838704560b4431387ab07bd0b460f185e1060643b213cc8250e5a08ac4134225818a030435e41af8fc659ec3f18279026604d422f8131014a0f342fb81af027e08b40c8919f0e2106be3f18279026204cc1e685f7044a165c1688191035e467cac342d184f204cc09a845f0aaa156c052844f079a08b4421823f0ffa15ec3a1806105a109e62fb80a508da113c148936704f218544c288ee84f308b412a827922ba1bfc40c80c10dd909e637a882501821a7a112c47d0bee02943f1846d089e0a441e68465044a185413c8b4e852315642a985610521089623e80a50fc6113c112936711de08b44c24225879a04cc0988225047e467cac380d2844b15542ad83cd08ca11b413c822514220a5223ec0a50fc6113c1e684b513321e9c112847d26ce08b223ec19504aa15ec394915d0e4e1ecc23e86ec8e531ca43b8847d0d3d08963d3867b079a11942368019003a26bc1168255044a04d412881e7295e539a4d7c3ed079a17dcac381ae93330f34232846d0bee1ec411f8615130a1ff4328874311de156c09981310af6467c0308711054e210c23e8364896b0294236844f079a11942fb858f01a609e43d8823f0c2a194425a857b11df4d9c477915c896b18fc5c2427981a6163c33d87a704f2266414a8c2d096a2e1422f81f90459266628c84e90bae10ba3f1c0a50bee257c34b91f929224b443298843260a15de2bb8042885b) (q (ReplayFast.packedGroup 6 0x7fe2aa83ae839b011c2c2924900e6073408a80e30046240401541cd8b0a011c9248073004616e20c0c00502f105be43982ec82db14d40eb8fe10dae3f8a0a3c2bd0575044e29c8fac816f161445d40819ae20ffc2038d6e80fb406480a84011ae5009e1ff840500050016002802700fa073425483df0f4e08b44978081132a062cac7808d86e24302040c585000a01f41168027039a12a448980b7108618c426f80d307be1eac552863f0a7a044a03ec0d30c6207d40fc8081119201ac03e80050afa4b6c04693d30052051c15181ff080a1faa0a3c19100fa02940138005010223240fc857d03ea4b6c046802127a6137c33d85f90f56051a046d2d121f211a421740818b0a01f40a78873014a001401382c70f7a477c2d180d303f207d49b393d312e901f60528005004e1614473807d030a24cc16387b923be168c069808103ea444c4ba407d8b0a241203dc4692c090086218807b005100162c280210aba157c1d789050b0a00842af83af04a2224c2ae80050f7a1efc0698115059500162c280210abe0ebc12a825104ae224c32f855d0aa2155c013807d0f56045404680f301a6001408b8208811b045404680031c0e384c6e78e5b1cba00cc4fd408d822a01ac046800281bf38c47238e071c260e24189408d846a0304745407d80420294013816d08c605f2010c02701be01f401087a702fa037c01085090f06095c12a8781032a18c406980a5198e13ec234969f08061372010c07d01be142401080110032094c3c2878310e606143c0877f032a0d4406985950f4a18bc0b78109011905be29e93a680fb037c052825704aa21cc0c2802711ce05bc0c0936700f906063dc85a301020dca0b7c0df126621ca06fc0df06da05ba0bec4e306d505be06f865511d6034c0ca858502de045403880770b7105be31880df0caa23ac2c2825504a2095c05280d3032a08ac3dd816f03020e9c11c811702821a24104835d02fa175c2c4416fa9ae029412a81950a4215542c882eb189a1dac1d792c10ba22bec0b7422b81be09543d5828b045631e40608c688457037c3d5865511d6034c0ca83a7022e189206fc0d30c62009c2c287bd0f7e037c42c850306b620bc11c825704a211dc11583a9075e045cafe811508420822115c477032a04cc16580470846143c26e40df8b0a009c0fc81f7094e02949b380df183a01f20c0c0270b0a0d6c32a83a711d605042b181810e4d089e85784052141088685c81839b7e1014852407d81a607e403e81f700d6091411580290476060a0d7c51d1de902ae0558f6b1f6607643b28f8a8157077c0ea8fe50eca3f1a03ec3e7215501ee035807b045608bc6b8407b80f61b8203ac0750dc101ee72b822f203101d67d682351cad009e0528027035e00a202ec32500d5009e24e802726ce0912013c24b093a1614116819504a601d40d084711252017406a807b004e19da03dc49d049601d4494822d01a6094c2c2847100ba03540d08195233e01ec62240758496127406980ab0d1208b412a8195079a119403a845f012201f428c851f07d6180203ec49d01a601f4ac3417d8b8e13a4300407584a2094c0ca81350f0a563c110826901aa1a5403a81e7189a30b2055c585045a089c0be8ab908e62b24ac785fb04ae09a49c782bf07d602aa145c06b1a3608d46ac42679a9608d4687424b893a02942bb80d3093a0fa412589a12aee15d2125c49d04ce092c254426784aa095c874424b81a607dc0fc8874848b034c0fb81f9086108e638484db04aa095ca8b422b9ca2345c72b82258862266a10ac4cb0051083e34b859483df1dac8a9939083d704d429d89b726d5063e49b8245152d063630686090931062e09a831e8307258484f401f803e10ca0c0cc61046a0d5a0afc56724dd055e1938a96813f0d241aa8918812f164c3e8406f8b065732035c06f02be025c0ab806b01821a62035c09f0306060404b806f02be01ac0ab891b05160304128825304ae17ac35383b10d021e4461d80d6813f060404b806f02be01ac069828b0182027c10181eb0d4e256434d41838302055c12888f904ce188a0c0c06f02be025c0ab80c1054d025e037815f00d6055c48d825504b6098c12f83650306034c0e880970456092c3f3944f0bd630ea04bc1d1012e442c48d873f0e9a20cc1d9864b00aa181ca278857055e200c10a80cf05de0bec3b3818111961c3415041818bce4504360406f80de19d412d815f02ae1d2c41e81d500aa01bc33a806b0ff617ac48d82630f3e181c7ad406f80d61fec0ab874b0bd601bc0c0815f1236034c0e8818b0052101440785ed1ce620f48a1879f04ae258c116813e8317034c0e8815f00d61fec0ab874b0bd601bc48d83f7031607bc41e95450786112437491430f3d062e06981d102be01ac3fd81570e9617ac48d820f00de057c0358157123606043fd874b01a6203c0c688090bea0894051884910a244ac451818b0fca20f4224825104ba47e43298302831b07442f5820f10a2228c3f284490d2e1e4c9cd406f82be055c254806f06b60954168406f82ae057c03784a901820954064406f831a01ac0ab8001047206040af863105220fdc3a584a90002034c0e881ef04ae095441e806f019201541cb818f289d0a460c0863102ae12a4035897504ae09542a0418d82ae12a40c6844500d6055c0af80010952) (ReplayFast.packedGroup 6 0x37bc2fb8085007201dc1978849109e4554444822f05e63d040aa81f31a7e030412f8e7c82ab05341ca8f1503620cd42548def010a3bcc7a885e100720cbc4249155109e2224117838f032e245c14295330afe0552142cf5909da06c47798f510bc21e4c1ee87ab04d23d5c16d87250e1a13c2117c2130662190c3c9869080ef06c40a684a91ea2029418c80e11922324c116846d072e01dc7ac87fd0e8608bc14287d322ba0de40a6839500ca0e3c0cb857a850b053478a83951e820eec11cc2f300c908be175891d005103860d88ef30bc2187c0a681b1066a3bcc78a84a91bde17dca12884f10720384224830a81c306c47798039015e0f4402584ed01c23b420f2c2eb005106c60a68f15072a06c41178dee836306c40fb814d1e2a09247a986491bde02141ca814f241e3d5c3cb84d9224e3d2a0d8c2491ea6053478a83951a7e08e479581b11ea208940f29127050a07a418c8f010dae01547aa82ab04cb09847a041b183f206c211cc239044a09ec0a742259ea234fc1128f4a829b05341b1844c829b37bc779814d00720954120825704a2029473e8f531eaa3c0418c85e504ca1b5c7a8876506823caa1b1c6d5047a00141b189491ea5104636b844c880b00e423c43ad814a0f9a1c7cf1505ea3c8a1c5c32700c90d7618b806483ff151c0ff42b584320dea150c32b085d09c62a5827084d30f2c0e6802880ef09a42d34071887a0662032c0650c622c6a032c45f1bb201943a382e701fa01c403b800f0032006c039838f22820a8429e85bf0b8e01fe05283b680ef0194038874701fa01a403b89e511c220c415a80e7022a247c03f83a9054e151c2268a430a5613dc4c78b16856b01dc4f288e11062236445580710e8e03f42058069089a290c54584f7162e164423e852a854f15241d6840a80ef01dc58a41c38a02113203bc74701fa008c03485970b0609fc08a83af0b72102c43987b70aaa01e4023849d0a5614c44e282c307ca23641ed88ab0822186c90e89ab0dfa56bc1e94071804601a4038833f00ee15ec0e18b15051f01dc038858304df0a9c13f41c3938a236445584bf0386219458c41c38a62253c1df871d0826186c29e411d923a14ac03f838680cb165c03281c308be03f417390db1d021d1c886814901b60b3408e826f25e2213438e876b0ed20d743fe828f15b909be07e82e7221a2c6208ec0e301ce036c3a382e701fa279446a802311da4afc08e8bc323a209cc92e8bbd01461a742c890c905220ad40ae411d814a0c644f288db12164bc4426871d0ed6186c18987db023a2e9a032c06503870e2c52140658046165c47681c30902101416680a515fa2c5422e87fd1d02019425280e701c610f40bd8811001a09bc287440585aa117c74080db162a101458c445f8b2e117c4764481890223b422e806516291206476848108ba045c2cb88ed03862bf469a828f2b5d12062cb88ed03863a0457e447d87ca263c298850088f7093c2e8815288c71b544c8445f83862bf222ec6310386436c57e444585d614aa166c28d00d5070e166828d0386111416a8b1e888b070c222838b163511165218b1b163e2c6455293351641070e58d82cd054a15ac011844d2ae2130c9be896d148614cc46a88d711b6466428b8b21223621a44858b1705ae0b643a190cf151600340e181270a8633242e889030f362c54221c66908991016426815f0e3a0ef420242cd88860b3458d8a43069e029418c89790a6e1722221cb1b07162c641528b1b0ace11344b68978886305dc196442f85b60f2a215c98f093110a62b4845c884f16141d740b98172208a212c02929c60f220ccc98f092902ae05581988287050c21942ab84620aaa095c69d0255108e27a806a883b155420e420f800a083a210c06909590cde002833681b3153c06c441b8c5a2312119c233289109de25c806a825304a44b241d7947e0fca0afc52d02bd06ee0eb81ba81bb09dc06e43bb90de0eea20cc00513050ce60028338882f00142de4207800a081a20ac0050c69101e00286148537001414d41b3800a06ca16fc00505bd101600288d0827f001409f4403800a2622200c3db14150ff6002896a87ef001445843ed800a243219dc00506750fae0028692851b001414643e9800a22ca1f3c0050d2d02260028088847f001411f43e1800a1f221eec0050cf90f6e002868e87af0014345407f87ee01fa1e9c3f709b90f461fb83da879f0fdc1f043cd87ee0f72014c42f00510f2e2148028879310ac01443c387a200a21d9c4c500510ec62108028874f108c014439d879200a21cbc3cd00510e1e20c802886e7105c014436d882a00a21aec63900510d5e1e78028869b0f2c014434587a600a2195c62b00510c4e3198028861b106c0144303884a00a217dc427005101ce039802880f301e401442eb87da00a216dc3eb00510b460118522859700144b442c7800a1d0215ec0050cad0096190837906560af4012839c857b0cac03542bb87de5aca157c5a110cd0a9e08a85b88547085c18f4227844e36d20dcc4811932078c0dc42918a32559a145c63f005109a626780288497393c6d38eb4848b091468980c31a4d091606280c71b9908ee7598e470182368a115c0050ba608aa104c209047307d4893422b89e61efa104c209009a4aa48934209832217fc968804d1eea001439887410ed5))))) (q (q (q (ReplayFast.packedGroup 6 0x99c13b80d303f2361c1428d8904ae0282005c3a1001636240268d6b00ae034c11b8d4b03f2095c6c380a18822362a02bc0a1009a35ac11c800b1b12343c02b814f10e611446c28d8f0e12168c040c6470ff9015e0268d6b047a352c02b8851103e343c01c8080814301346b58d0f047a352c01c805710a2207c050917508920202050c05710a2207c0268d6b047a352c687803900160c24040c0a1010609546914057809a35ac11e8d4b1a1e00e423e404d8016082c254800b009a360c1848056809b02040058d891a1e17f402680af2a5a25bc14581d103d20c646c38d5d0c0a1b5c3788d8b04c6348a040c00b1b120e84118844900ae360c026842e80af002c6c483a10462343c04282390076121489f83c7103613b48aa96a508be459a005c00b04920a1413b400b8bea002c6b58241014a101a005cd4b0bea08e41d082291a1e00e404280571aee0bd400580d11a5a02040cb860b08921a448ba86431b060abc1094197903a206c89991550b5e0cba040c6fb0e021a1c8ba83fe80af0e846a582291a1e02142fa81fb1b0e1bec1bb85c50cfe193c32886531b16020412c8d5d288a20dc02b408184160e840408d8080af0c6438a8085074208a461f8607288a219c4358c49103e182c25d8d8500ae134c4db839b0901015e0cb8239187e0e8415281eb037e019402b82f3094a348a1bbc6fb0742352c1148d0f010a082c2fa823908c21a446c5844906ed07ee6a583a10452343c01c85f50472178419783a11a9608a46878085041621244289155103e182c2248d8f03f61a443218210847308e400287931b1211e411e8d0f1ad6021432484d91b060826037820888f311e425444a784c2360223ccd891b1e352c0028d0f007211e436a87090de636146c584510c8a16d223cc4791b0e0c6436b82571b15129612f8d8087ff36146c38d8307fe10ca240c2cf1b050a16052828487570eac032447d88f245e46c344798ebe363a230c3a11a9635ac114860908c217bc6c682631a4609846c082f3271a219c89981bd0072343a230cd6b074235dc17a806504c20c5a22fc2f51aed08e63d58d8e80fb348c6b588fb1b15007e219807d0b3a007c040c489047101f6040807c85e30bc4227445d838222e2178c24b05e23a7471580c11af907060e0835c87d717dc1f5417382e609e411d844585e633ca1c0c4af09862e32185c4db00de1bda16fc5590f4e24540b2c55d0ab21ff43c382df07a6059414d42df8ab224d43e0804b0bee1ea41e793a106150b1e02184db00050a6e45e87fc82cb0db416d8164844f383c6ac80c71f65081e11384328383070452e41b3832e06544378065117206cc0e0c2f305e23fd20d9c197032a21bc0328a5d117103c618c80f1098628120d4c1c10951043630f84c1215d022675f8ebb0dae3af2037c06f07b6008c4ee81b315721f042ab8551087e0e041a0890306221d4c025868505b60434295406f80de16041ed8023011212ac1619313053622642ab8551087a1c242d183d304aa09440d3c1150ba22f2419a4181866a1742044c461000a0224037858107b6008c0c082df12060b2443c85a302621c2410d825504ae09440d3839707a60aec18841a78b72143c1e9836d074e53c20c0c005011201bc011868506da0e9c10c825504a253c42e8408980de0f6c00280230f720d040c083f701121c241e9825702b906061ed88dd0f72168c452408987ee0f6c1a084ab11ba2294044858100460db41a68109058e37fa037c58107b600141168181040e069c1a0867900de06a41e784aa80df0f6c11681a7068201ba0d3c22d07b6069c90791270585069e11685fd040e060400281a7079e0f6c14d87f10fde4cf41e94207845a001439883d5235904362c08023021a04241d48893083a0b420c0c445045a081c0c0920e840f08b42c083db0046081c044834100de1e0c0028023035218bc11582c7060e0b6c0868dfe888b0fdc11683db088a01341614445845a0014217c1792a59106619d82a306e24e3a1cac07907290de61bc806487d30c8403243bb92aa48844a8439580e600aa1c7c21700c90d8e27585570ab6263401543418a9615743df433581f61112122c3e900c908ee122823a86170b6c01442278982089a155c2ef05990a162fc840704850116022944e84cb0c64078822f89862d12112c609076d06c62268077098212ec26185ab095e06c4609898f11264cc427e41b18362107c03b89470b060cb46fc889309fa01944808471018e09546a28f1d00b20e1c17980bf273a3d220d8c5ab083e01dc052831909860ce409a88a507ce10647af4155931e4cca0a6c3b70c1a182492f40779eb2089403b8f2b0232053a03bc077109245540aa814d03620cd47798f1503a63c0412e8f5504b623ec73e407783623bcc03b8f4b029a0cd4167422582aa06c477980771a7e08940ef87651e550556052814d1e2a0e540aa834705e6038403289951082169c3fe41559e8205541308f5482ab06c477980771e96053419a818910923c5400382591e0103861a382f311ee019203bc0e110d6207c03b844903623bcc0a68f150c1637ba070c14d03620cd478a83951bde0214108820d0c960bcc1328f5480ef01dc7b68d3f029a06c47798f151bde030473e825b1e0228341318f5480ef06c47798f510bc2053419a8f15072a029418c80e10952) (ReplayFast.packedGroup 6 0x20402580a5063200cc1388011098212ec25784c306e60e5c2498c128023059c02582710c6202040238011001e02940bc803307aa000c055804501a21d9488c818e808b00cc023800307aa089c7f280452169063e03280bf1d0209e4544809f04760e14552815682cf012c4398631010217c402380a500660c8409a83432b1e24fc3fe886504be0f442158043058e172c72f40818c6200cc02380a5063202041cb84c10006012c0bc83d5061224fc0328271080221cc0b383108103012c0bc83d50066029418c830903fe09c4439804701020f0c4db84c1026a000c0328631062213fc05281679352097c0ab8278810318c402583d50066029418c8873008e059c1e884c10bee17ec00184a905da02041884167809605e41ea8033014a0c641848047002a0044007834506820b6c4c789a3058e0c4406880bf04f2059c2c283af154a08a4740898b0475059e3fe8321031d03460ff827110e6102c09785630b0a03440b34311808e00b401983d506210d06019804700510c461138fe5134e42ba184c04b008e40342608397060e263c1388492860f130c25784bb0c62304a17ac3db03990bc62e6861902890a0e25085b884ef0294a9942678e761072118c0a50d2108a61a383a5041714ec1a141458b9a05120fdc253095105d609e833a806718c4019407d81d215fc03e41699d2235640608e0e828f06dc0eb80c11995023e3278c0080a702944d44033811e00cc105836d014a095412b8147068a0e5c02982f0828f00cc12b825504a2029410c819504160db41d381e70176136c09b94f10af504de45289030212019c2e840bb8b22126c114854b1126069c1d7408f806608640ca820b07860e7412b80a509b601ee1148864806705e405d83d5047202944ae803304160ec41b683a700f60d5c13084db0046164436486cf0da2092c27884e50ffa0c442c3871b060e26540a391a880f70f5405d80a504c212a41ea823909b6122c03d895d04160e9c047951d10e616144ca817503f502ee1ea80ff01760f540528169026e097c11c807b02f2082c1d393a510e60d0c0fdce8100ca2a245168a9326722a5205dc3d50472029426d81690176123410583c30afe008c2bd81fa82d3082c1b683d50472029426d849b0abe152c0b4805329ae45d41d7416987aa03fe2fb84a880a7157c2a593a5075d00ce03d834700a600cc1ea823904160db40bc80a509b6113c07f89a91322156419081cf00ca027c9de8a8881ff02940bc807b068e014c1ea899500ca03fc09b83a5013e583454440ff868e014c1ea823904ea064c0b4405380660d1c1ea823900f605e405284db089e1b440294033846203fc1a383d5047201ec10583b1074e05e4052826304ba136c368803300a71ff44ca920b074900ce7c28d7520423a6c7e1803300a62692118c02307aa08e40b4c4a902d206be074951c82d317dc05284db02f20d1c03d820b06da0f54439834302d21a442c283af025e32e41d241698bee02941a383dd180226a409b8159074903fe1798065068e12242ac8995026a210442a83d504720294aa584a8811f17dc141407b84160ec41d383d504ee06e4311870900f6095c130823902d2023c26d82f30da201944ca87fc80f7082c1d883a707aa09dc118820b074e09dc1d883d503721c2403d825f011e188c12a816905e6019407f80e106761ff20b4c4b11a92131c7bf416790e60ebc2c289a881ff03fc10583a704ee0ec41ea807b04be023c61c81db06da156c09a93650e8e26b203dc20b07620e9c1ea827703721c2461c81db00f60db411894f102ce136c1cb8267120606542bd416785221d6c9b240ff84160ec41d383d504ee08c41ea820b07620e9c13b81b90e1204dc61c81db00f60db407f825704c206bc11c84db039e1ff43ad852b02ce109a09bc255017a08e426d40ff84160ec41d383d504ee06e43848c3903b60db407f8253070605a43fe875b045a14ac14884da81ff082c1d883a707aa09dc0dc870903b60db413a8137032a090410c82f509b60e5c01580ff00cd0bd624d81cf0ffa1d841a042f18936136a13bc20b06da094412e825b014a01ec13384db046f09c424d407b814a08dc03d820b06da096c12e825104ce136c449849a84cf0f5411cc469095108de03d820b07620f541d3823080f7082c1d883a707aa01ec08b81da80f70f540258251095203a403d42319a8210845fe415782ae24da117c06f0e6d08a62af81310a1d082e052863107aa0f4c5e28591087a11a423384a9032a05e410b825304aa095c10d82bb052259e496a85270a4a14bc0fd85610af6012c1ec804700ca4b6c10582bf0ec20bc2105c3f7135255320fdc15d075d07ae6338c4f018231da0f4ce651d8e03046dd41bf897608ba0b5c57b0781039600d80e50b7103461c187fc814305ac905407dacd216e202bc76f073e1ff2026c40d0a0a104a005c0a50742002c6c68d4b0bd2013418c80571b121e5c03e8d8b0c8a1b5c36c8d871b0a343c01c832f10a62034339844906120e6c8cb83b1009646fc5e2407d894e015c6c4800b1b1a0e843cb804d04ae098c6b58d2305e6103c90f40578742002c6c68d4b0bd201341208d6b1a1e00e4197884922aa015c691807d04c24e341798d8080af01341208d6b1a96002c6c685e91a1e00e4197884922aa021402682630422192c6c5404d8742)) (q (ReplayFast.packedGroup 6 0x3c61f9879d007e1d54154809b228503962d189aa818b0d7c1be874f0a661de205ac3d50ee902c62a4855708e10146055805080fb0194035805d06720ca40af893880f70bbca3f877880bf13a41958572809b160c33f8c0e808f0194437853b0911010e2608aa1105601b430f88ab009900663188011814a0c6402384c100220d340df4011814a011c00580110032010c0789151016a01ea00cc05f0066029418c8047098212bc261800b04aa097c00c801102f20f541ce822d0952385c33f82ff1552284428d807d05e21ff408981b914f202c47a6407d89420f54293851f05d60e1c2bd828303720b7c2b1405f818a029418c8047098612ec005825504be00cc1ea805f036226a41168b4480bf0314005825f0686011c12a80190022029403e81b30632130418180e50af6156c2aa814100be01843ae812081cb12840728109075d01f606280a50632011c26083030016095412f801107aa26a4116807c81cb019422e80d71206099206bc11701c655848d440c5814a0c6402384c106e60c0c26184af0016095400c817900660f542a685590aba1584249804315522294481822d02120a6c08b836e808f002c12f8011018a035c0238cb90ac21e240118145065621941e740478066002c12a825f018a05ec190806501ae030c00880a506320f5402380e50ac21e1c3e787a710e621949d98117045e015a072c7e11352149411682f5015e00a206bc0c50016095412f80a5063200cc2fb85f1008e0fa2062c0a501861ff4005825f04aa0f54019822d039a26540328011063201f402387ab29ae581203ec76529c6008c03e40c38016095412f801900660f547d9836b1fca42d484a901f2186219c8998c490376035c85790550ec642dc0de80391cbd002e00c8011014a00cc1ea8631001655c409e816d023a03140bd81150236008c06180e5282a0e149d38175212905ee0198076818b002c10b813502f6251c062886503e505ee08e816d006618c409e800b003202941ea8115023624fc7b680c2823b00cc09e800b002201dc08a811d042e03142fb84a11279047600595710c6204f4019817900ee0454087816d0022029403283a5030a094c1c280c505ea102c0ff87fd023a0b0443040e58be2505425080e529ae45040bd41858016043c09e80190022029418c8179006609d46748ceb21264254120811d0eb213e20b6c033027a002c008817900ee0454087859308161d0c08e413daae2002c31880190022029418c817900660f5426084bb095e130c2158303070e29e46098aa91422044c2c980730e8609fc1b1861908fd044e0528319098612bc4a684bb1826309c18d83811962487411687fc81ff3ecc7f28ec12346407a062c3d50951030e18c811302da0bd43fe8b96804b187c089400b87aa002c25480330186000c00580250be218c400c8011014a05e41ea81950436086410b825303ce08ec1fd84a1018a03fc2c981450a524e84084887281ff02ac1d240c5830a3d6429488a68187002c01285f10c62006400880a5063200cc26084bb095e130c21583731422304c25084751572110409b400b804a18c400c80a5063205e401983d501fe130425784c308562aa400580c3018e37140ea8dc6818734ac68f8d210eca074c691400b81860314237800b0eca346a07fc019048200cc1ea80031ba633cc04080ab010d00963188019014a05e401983d501fe09040128003201a374c6798081010f25cc04380851b9d009613a83470632130425d84af098610ac5548c13129a076c31181b9045a0b5c61287fd004a0e2a07fc6310032029418c817900660f541b380ff027a12bc2618aa8827b00cc052813d063105d627f87fc827b000c044c089018215ba07fc011006612642159645001a0fc41e680af0b8617ec29f40819d2a0304709405b823601da00cc0a5063205e4019825b04b20064260842b00b60194040813d28ce18c407f413d84b600cc0528319003213042158251032600440e3813d0c62010c1bd85d1050504f612d8033014a0c6400c84c1085612bc25d834d168103fe18c8095898612bc4a68381069208ea040c05b00ca096c01980a506320064260842b04b2064c00881790396072404080f90a21020618c84c3095e18c44a68a7907023774a13405b84b6094412c81930022210402d85bb0b8a072c09e831d0aba025202dc25904a200cc0528319003213040c9801102f2016c04080290be2082a040c4c103260f541758063027a03fc14b405b862e064c02d838728ce04f407e82c51bfe0c72023c8950c260bcc80d90190dae407200cc3d504a212a42fb825904b6064c00880a50066011c00c82270102019407b8172810305d4040422784a2096412d819300b6072c11d80450416019200cc3d5095217dc0c9803308da119433f80f7047601140328855062e03540c78019026a12f20c7c13d078103de08a8076812b064c1b18855027a19c404a84bd01ee066a068c93f00c9011e12d803304a20964023801107aa094425485f70326016c14140818bee45442728855108204f4aa540478476011403288411279004605283190066011c025801104b60964128823b010203440228167915a0192068c4c1072e10ac1834081808e00cc008825b04b208ec128804b014a0c6443982710686125c032804509820e5c02140458006111413c40118c62) (q (ReplayFast.packedGroup 6 0x39600b84491cbe3ecc80f860b010a00e40cb4091853209042c18169011a0394048821921820a642c1808d02d60594120816902ea025c12f8259002e11c40bc855101620dec2f685c704fe069a0b2c5ed0cfe1cec120809100de119414d85c70e2a05944c3876885371ea4304801881cb005c49a80e5004616a400c4299802e11cc1ea838f09510a5e12b8018829b1b540a642258daa0892146c6d50f89015e36a805685071b549b1427f8daa0eda13ac6d5178909be36a84da80cb1064032426785460192132c6d507d508fe1778338841f1b5410742398daa14ba117cad700c908b636a8406844f143403240dd81ba0192094c2ef0251088e14b8064843f0bbc187412385de048a10ec48900c9086e36a83e68433233c0324217932a0192105d20d00c904fe36a813e83e71b3403241eb91ea01920f3c6ad00c9077e177888283b71b5420141cb843e01920e4c65b00c9071e460806483771b541fe41a585de06920cdc6d51229064e36a88a6831f1b54165418ba38601920c2d6ab00c905ee36a94be82eb251c032416d911e01920b5c87d00c905a649e806482cb19c403241618daa550a0afd58f00c9051636a8e16827b1b54a9e413587da0192098c2ef1259049e35b806482430d0c032411da7fa0192089c2ef1f0104068e3806481e714ec03240f186760192072c78d00c903663c2806481af088c03240bf8f160192052c6d50da5025e18e806481230c7c032408d826a0192045c6d50ff9020e1b8806480fb0bbc1c2407b8b26530a035d39506c1007600e873b1239005e318801680cf020ca3b4063817e135c00e873a809f01b40ab403f8dae176c81390a712ae39aa015d08d0fda0bcc80b4017804600ac02e803f086213442c18033009e005c452889904fe23042ad855507b61a3433f82eb066a10b438c940506d1013e015805d007e00cc073804f04920b0a00bc02b00ba00fc019801705d603ec21680630956155c2a8843f0a560c4c39d40638056017400b803f00660bac216806308921a3433f873b05160cac8ad87a909d20cd40ff8c5319ee32a408b843903be334a031c03f006600ac02e82eb085a160c1d984d1007e00cc037830b0ffa0cac2c9833509d2155c4c940178056017401f80331aca0ecc26885830b7215ec08485d100de4c4c346867f002e26ac2c9816501e6146402f842c802f00fc01985830b721744989868d0882042407181170af6018c10e818f002e097c4034063807e00cc2c185b90ba24c4c220810901c60194120816b04be096c06b845c80bb160c0398079004609ba015c583007e00cc05283d3087a11dc346867f004600ac452827f001e099c05283d3004600ac13f800f114a04c43e5805c8057160c01f8033014a0f4c21e8477004619fc346802b0b9a018c08480230b22019c1f8852b09d217540ae4067804600342e84063814a0f4c2c1803f006610f423b83db004600ac346867f0b9a10c433185910632240c164893f10e6102c093813100ca019c08d810f051e208448e893102020fbc1db957500c601ac30f886d253201ec1be8fe9161101ae0ab8a95152e14c4b1d4067807e240c0988873127e02941e98583006610f423b802300561a3433f85cd00ce123c1f792db0fb21f843d4876118561d22033c6d1007e160c019843d08ee1a34011867f0b9a21cc96a825f0fc100ae0528583007e00cc1e9843d08ee00ac24883db1322028c21e815d08620f6c481893f024e019403d806706960d643a7406780ca058488d88d5138a2d84193837c8057160c01f8033014a0f4c21e8477048200ac2c1803f006602941e9843d08ee0f6c4d581b300ba045449f806508ba046c147867f0d1a0aec3d482bf076e1c5c3b5405d8b0600fc019843d08ee092412094ed00ba174402785b880bb0fc407d967904ba019a015c583007e00cc05283d3087a11dc1ed89ab0cfe1a342c8805d127e04d4120811501ce038c08494ed004607ac015867107e2066c033405d8b0600fc01980a507a610f423b83db135610c41c2803f014a0f4c21e8583006611dc15d868d02f20edc90e403f8c62029401f805d04a6095c035858301a6001409a808b075e1ff447385e280bb00fc8ef805d059901ae01f91df059901762c1803f026a0ebc02489330e1e160c09a83af0b7e17fc5bd8489011a062a01fc005007e01f4235805d257a01ac04888c080d7017403e92bd0b1e00fc18a80a507c2001414c80f300d6053c048c0e507bd01ae0a080d880bb00fc11c807d014a08fc00283df13560c5404b806501a60014ab8828f1aca43bc035805d06520ce4431897d267224e203ec4a9007f044c45b80f1000a00fc1298257032a034c052858301224af44d4856110e611dc06d83bd10ca0a3c03e40918b06044c45b80f1000a00fc1288253032a029406987fd0b4610ec08e847706a222940a793a70122012c31b82e505a504763a393a70a25044e002803f04a6095c052858301161ff42d188c081e300fc052865507fa1054235825304ae034c00280f100ca0e6404d80e500d608041cf40f19182022c072409b85de0a3201fc25104ae0954052803f0b2a101c2ec828d01a60744078403f8b2a088c128825704aa034c0e880a508d2101c2ec8113013604743ce803f0eaa450c154411d81a608d40b48201066d044e0e88e6b1c2a375472a870b1c1d) (ReplayFast.packedGroup 6 0x9d61258274806f0e3490740078bbe180c003803684fb426412f826c84f3493403141458bee051408681c484eb090c019827684d3263c121406380c609a413a9571154a01740308533017109a6134827484ef263c21642758c6201c2052c631014909a613480aa84df090c03b426980c6049c134957100c2065c05c4269a57e018a0bdc12d069605ea027c04f08990346068844c807f00fc22641afad3a1132021c0430899058e0b1844c802f005c0d7405780ae1132132c44d002e0a0a057c017015d092e00b82750899090e226801704dd08fe214844c8473005c1e64235802e0f42118c01704d1081e103844c845b005c21241cd802e0732114c59b0899083e00b820f08990896231844c843709f42264205802e105a0fcc239089904ae095844c83ef005c1d641e58dbe11320edccc9089906fe174844c837727f422641b9974e11320d9d6a10899068600b83f4827704ec226417f82fe11320cdc44d002e076a0cbc5070899064ea82844c831f183c226417d889a005c0cd417b8b9211320baca39089905c60c9844c82cb10242264161802e4b420acc01702f61132049c01701250556226801702c105160a2844c827b113400b813c829b005c13b413fa982113209cd4cf089904de892844c82533044226410d889a005ca1e40f9802e4e92072d37d0899037e617844c81af005c8ba40cd8cca1132064c017046102e600b8b4a816b005c60d40b1802e25da056c017168502ae00b8b02814b005c5c340a18946113204fc4b30899025625b844c812312ec226408b8dc61132044c61f089901d600b8a9080e3005c5a2406f8dca1132033c6e70899018e00b8b4880c3005c524405f802e113410d85b280bb113400b8631037d013613881c504c60662022c017168100962268017037d00860bb80f9027202e200fc5590ab6025a00ec08303d5005e3188021003e006412b801d003e00940d98021086200641ea8263056a0134254868d02f209740ac8017049606e411480ad0c22023409b4017803a007c01281b300420f54254868d02b205e4218844d009a005c02e84c1021a03940569094804b00841308018803f00742c1844d009a005c0388206803b1134010806f01161d0c00f804f06f20064037844d0042005c239867f0d1a02c4068804d004624a40d085d101ce00740308067050205e403184c122b640340ab401f80de11340458743003e008400b8019126a1f8200fc06f089a022c010804d002e0a341f4802507aa065c52c892900be007a012c26300de113404586d1051a005c012823b04ae05c404a8044804b1134037808b00461d0c02e883b04ba0a3c22684c1086201bc00b80252aca2a240ab809f0e25009622684c1009a005c0124067809a005c0f2404f8faa022a013c2630031008601080d3067e11340108017009a10cc1a6804f045a0954013835b08460322027c0270042005c0268433069a11340b284a9027e033436d8364804f005c010804d26ce10ca010c44d01a6013400b84c1004e07dc0d5802104aa095c142808880431134069802703ee1304026801726ce0082013c44d0982013400b8075089a130400b884301a6005c027802703da113430e84c103a2095412b80670d6a1afc3e3870b0f59019e0698017009e009c0f68201089a1304129825501a6074400b80df046a3a2c7c58f6b1f4650e415683891001013e22684c102ca013c12b844d009a005c3e680671129013e22684c102ca005c027835b00cf1954132404f802e3ea411a8e50809b013c048804d002e02ac254829708e5013622680a100ce013c00b804d0bda080c05a80190c1202941128174816b160c027801708e224a408b88928157013c00b83d504f624a2050c04f0123080c0694067809e1d9402780910bda098403340918c4211342c98583002e4b7c2ae8561031e006423840678eca06cc362404f80ce013c2c180170ebe535ca0a8071848624a402fc1151149013e06b8067089a005c027805f00c70b8c13c405f802e013403780d1016a160c13180a10b9e00642f681a10162090c49a91e500c5013e00b80d7009a01bc226806701a2013c189805f00e2098c05082ff003206840314071889a05542c1809100de01c405584af025102ae0aa80b5012201bc00b8003029a02ac0ab414d802e094412c8172809f11340aa809100de005c260804f000501c600b8071248e17b40a6415581ae05e2050c0a10659035e069820505560242033c44d0122035c03384c302aa08fc2274155816a05f422680d700ce130c25784c104b601741b78179002e0554554417d889a019c26084af0986035c048806f002e01c44a683231849019e05a8091002e0dac82a8fb303763b040be806703a63f94128825912b505f605a801702f9019e00b84491cbe00e4033942e8377005c05a8fb30892096c7f281d30376397ca178851103e182c12a901e8377095432640d7802e1692068c58f0b26022a048c091089902d600b81f901a602d2048c0d10122130400b80d702eb098c03840d781ae06ec06882270c12005c02680a481a306ec06b8091098205d4068808d002e160c00c81a1126a02c4238816b012e154412f8259034d090e00b855f08e106ee06b838e832f005c1ea824308e5035e04884c10516034a048c091032e005c06981f901ae06ec1ad419781a607e40b2c0171085)))) (q (q (ReplayFast.packedGroup 6 0xe44a6933712a501f600e85850f8600e403a802500861d1c07e80230c621df46ff8063008a19ac02582310c3605c433181e512c9011617384eb09d208ac159813104b22042021c74701fa18c416d832b243a1c7c002823104ea012c08a840a804b01f407e82e7004a15fc6b280eb053a02ba012c01d00fa1f0c318805d049600fc01c8071008a0efc3e6802521120bcc6589012804b007403a8071077e18c4125805d0f8600fc022807d0e8e03f46778cf10a5615b40bc80830112010c0da909d0146045448e8261004a0f8a041c63100ea05dc01c8981266e246203ec01d0f8618c403a805d049600fc0bb803900fa077c84a871f05aa01c41df8045211101d640280710c620df400e80910072065c030935111aa44243bc87c3007204bc24392af017a0eea038c6310072250c0cb806110e221144b84061803a15a421a813e807301840c58039023a218c318808d00c21f0c08e871f00e2007403080390c62047449d809500e900e600e84430f2601843e1808d0c62008c38f800700e200e47af838f029e05540a68bf501c60a7c1d540618c62018200cc01d00321dcc2b8844304fe046c3b7876d0e3a1ce49b9879a80c301843e1871f00ba05dc04680710f86031203ac53312f901c607e808305ce08bc63f921d03ce13542f740618f86049c12280610fe201ae00e837d012a0312031c3d70e5e0bb2030c08d01b20014080806502bd012e125866b048501161ea8235002617c42fb85fb10e612a417682570e3e058a01fc00503ee066c38f90b2807b00a4019842c807704ec00e403983ee066c7af4031849601da017c09104dd0076031802f00ba1e4c003863100620234058805f00e2489446a83e90e3e02e41a981750a665a9c139804501561a74051859101fa020c00e8c7f243a0a443c781e70bdd00c6018802f805e05dc030403181620c9c3bb834b025a18c40bd82790722354c05a888d014a0dfc44082fc805f00e403080b1006200bc2cf81c6806300c4038402f806201c43c9803100761c7c058803900be00bc1f4403b816200c420f8327036215342a5805f0486092c4c7803d024100e601880b10f26017403b824300721c7c20f8327041500e602e8077039e090a018d2bd006202e421d80b104f20182018c579038d00be058859f00c100b605f8647044d009613884968037023c5fa80c8803307dc123400785ae001c00d805f00320684318871f004a0fa4193950d0251009602f82d700e2162c19383e880330064a6b401b800e0064318871f0eb60df4a6b88c72ae21de4058809126a2236c48582e706be04dc99c869d0309004e0258238800f00640098025000e07dc2ca81f526ce07dc0a88221214a017c05890bf0c62259c076837d1dce231c1148374800f004c0038033003600e2003c01900ba42dc003836a803718c41258207023606c2003c019002600940038031048200bc2ee805d00363e147078fb3010a00cc9f88fab02f200e40168089077e2a4a01cc83b0c6209dc121401b8032004c01280070062090401785dd00ba00e472f8df90066395402082cf10a2228c00d83c5022e0e8a01cc019000e004c01280310482017401c81bd10a2228c01d901f003600640098025000e00c4120805d203e00cc80b8f1d005e17741e28117049900ee01c81bd10a2207c4278917109245543ca8019002600940038031048200bc2ee805d010a182c10682f702f208440ab85b7086e192c0f1808b0e46242422d8c510236325a017c05d21760d847dc8d031a0a3994810802f00ce1e543cc8039010a00cc48381bd214621244289155103e182c225854505ee0832018c06b217e3ef47af805d0d5200cc9f890a5059e21444518031022e3b9a018d0a509de111c044818304022a4a017c05d215d001e012801300320f54124823d00d64294812802f107609b412d826303ba3fbc00390bc805f20ec0c1402d91e2022403a4025802600643318641088601ac2d686a90066009411e81d7005a00ec11986290f2e40a2016d0a90f2e1fb2012c0190026198c25485cf04ae20ec0a3821a803718c412540138026110c32086630032080c00d85f304f6449c8ad823d229200b40eb80ad0466093200dc0130cc6110c32084a90b9e0e3c129848701620184193834b005d004e00c80130002006c01285cf1076051a012c1fd0479006e31880130032000485f87990c36006c09c8071013e092c354401b802600642649025217e186c25481d707aa09ec4ff9149010a429477381b709de0dd42238105018e231c2db889b031e0442009c44f0c36004c19380b10c620df404a89e511b6242c033401382b2194432a85ed029a0554011808d0756087414482b716f243040ff817d0af2055401185ed02b219541d5814d0ca2087415b829f002600c400d81f121820a245bc81f70406053c03f825f02361d749b28025061a014407f403784a209640e04019806e00fc0fb85f5021a032400c8300807f1d842278761006e035c0d1803f07725a9412b8261038100fe01b87610ec6035c0d180230eae06a42fe838d2d4a5a8c0b081ad0b8e08f41d581c102ae0d1c12f81af04fa07a4208803f214e115473541a98ec2083c00c8761041e1d8c318827e8347068c2bf83af011a0aac01983d50351035e01b811b029d00de3b087630eae00dc10780d70b6222a408c827f840e) (q (ReplayFast.packedGroup 6 0x5ba009c01d002a55c43188003149e15a407288db1216236445585310b0a001404880131aca29341df92f11f5239440df80db080a28b413883af019e1454024813307e22f02009c05101d2004a028c01d00060054ab88631149e15a407288d9115614c41de81bf145a073446d890b04e2012429392d2809300740488493092a1a7413581030115005600e80910006005401fc17700ed007e038871e802f120c00e4015800e294a001c01d004a000c00a8091002e04ec1ea8049047a007c00c834b043a07ac00681790aba035419987b4803f097c024819104c2038c8644017803a009400a8003012201441ea823d04e2005c1a5801904be098424b4019803a014c8444017803a09c4439816702be087412f897b009e125a00ac00303ee0922001c0030032005c00180190bee09c400f849703321254327810d015e08d41f780150b32452200fc051004e000a00cc4a900a20a5c001c025003a02440288003030e0d1c1a5801f04820a4a001c01d00be02440288019007e09040bc807d000633cc03f826104b210ac6e9808100da021a03fc01d004a001c048800302b605cc11d808d07d2085c1ae8353071205b40ac841b155e050c15c900c80fb0074012809100ee014401f824100d6098412e807d0696087408a887280fb007404880771d663e8c80590891fb62db40e9811b208901ae24b811504e1017e00e80250122014400c803f04821f3435a87c70cde0104053805f06961c4c12c86bf16da26940e981d10dc21a84158818d0eba17b4077807f0cd5017e00e80910cde1f3402882af271900fe00e8091007e015604b8000807f009400e8091268600fc7d48055069607ec8444055800e007404880510662221c899832f013a394201fc05100aa001c1988887110a44cc8aa82cf007d0156012834b03f600740488053a1221154723405183ee00ea00cc025003a024412f80a30b1a00641a5812d076a42246738713223a20fc229844b08aa22bc84882f90482402a00cc01d004a024412f80190f9a1ad4389834f00a21acc12d86bf03aa0154a46818880a3009400e809100ee097c389834f0d6a1f3405180690236032c35088311222014437081e1059e213c43f82dc80a30074048861b012e019a00cc007003a0094048807704be0cc444388852266455401f82cf21120d4c00c83890236412a00cc01d059e02446d4819d03a2096c00c403f803a02447d48e07003a024404c8455041a3ebc1208f7c80330074003808d01220fa407881eb00a22aba003c631004a00743c9800700a6110c00c800100be00fc048836b0d421b8438f82410492089c33786bd0d6a04a404281e1024a249c424890b22aa511409b403f804a00743c98443003200042f6810d0c36014c048803f031e00b438f4053804a0074221801900021e4c24e8053021a01ac30d818f01ba0892035c025003a1e4c00384430032000402980c90ca6043403a82430936028c24e805f04ea015c034871d01964c340c94053803a110c00c80010bda17d43c9800700ad006600e802500be110c3c98327000e0fa438f809102f201ac0298bf520ae42cc1c48f5f049600cc84c831304c2096413f8057003242e485e8bb902562a62035c01d004a02443c9832700be0fa438f800708861d140aa90b304960cac3b64053804a1e4c193805f07d21c7c1c78053008e098401f801d004a017c121800d0b22092c03a8793064e0fa438f80070886097c12c801b0522126c2ae8f5f02d6069a029c0250f260c9c02f83e90e3e008c079812104c2097c01f8075046e090a01fc01d012242d4012801d0122017c22190b31cbe02641248fb30482407c1b583270d3a192c109886722660b3c06190a0804b55c4318802500fa1e4c003803f0fea230c3a18052807f18c41be807d0f26001c01f802500a601ac3a1895480fb00fc318807d1276218c4a0806b803a02a421a806b025a02444f2931711a901f600e803f0c6201ac0128aa505aa1be43fa8955129604b4296956a80a70074035877700f900fe01f8aa5004618c436880ab0496025400680ad0162014c1f885d080a718c4055824b0da221cc1388b8b00a6097c24b40b18926155c03d40ad8046149c07d84930ba209c2055c095014b263c36887430c6202ac4398271014902ae4c789450b22008c0ae8557030100fe318806b004a1be43fa803912fe1d1c07e833d007e0694335403f803a18c401286f913ca238441888d9115615a40488531049600fc0bc88ff038606fc0d9845507f102965c5845700a5025e00e86bd08aa1f3204ac06b03ee066c04d800080fb01f44f2408984960a2c13a408393ca007203ec01d088602542b488d711b621a4485879b03b65982035c06b00fa4af41be406b80d607dc1f4807c80d701ac0e4807c80d700742cb8083011a1c7c035813b00e101ae2cb80830e3e1d0c0354083804a02dc3a7402f805e007203ec0250e9d01d6125826880e302fc1c78379012d01ae0f98242807300741aa887b13c900963e18631004a01d40bb806a804b009403a863100ba1f0c07e8747008601f438f921d18fe0a2c041866b009634040fc8d6500e200e44b2408386261a0a03ec01d0f8601d401280430e8e03f4011858505aa01c42b68039010616444c7959f1bfe01f403182bc80730074318807502ee00e40bf80611185020e318807502ee) (ReplayFast.packedGroup 6 0xd1c01682d702d2019408381ef0cc6186c0dc40078c62000400882a501ea019c0098007002a0064556809900d622340428877026a38bc00540198022001c0558a94802b019c00a888d01322ab40508aa8802b0174033966d1896309a003c013002a000c0034015800a092c19f808880272a94000401180022a940028007000600340048b088017001400081350006092c03a800d0b22008c00580e301ce174436583950f960a04a78400b82be0002004c001049601d40118585024e03f43a382e7009637fc275855700c60e5416880430089001e5a780a116c5001600280018c62000400480070042092c0018025007a023c05080a9117e00dc423809707d10026000824b000600cc0008047049601dc03688f311ae222c46a88b500e2023c04f9283012a0074051869d02ee00ac0058d64800f0004023863102ee00c2000c6310002004c014824300761c7c004823d027a0f5402a80a701c200640278007035610cc3b2825904be02bc0408dd303b2021a003c00100120f540178115000d002601d871f0026090c0148001001200541c3801101360fa4130899700f6043c00f4015801200ec38f8013048600a400080270022026c1f4826102e500260098243001200d400a92db079100560048007806a00bc011803b0e3e1d0c06880010026185c087833f00e601e420e83e9054e20841f288730b722b742b280070082039446a88e1112e00544dd803900a1005600d80990029010601e8021009a03d404840358076004c12180290eca016c219400980761c7c000802f006a00241f44035805e004c1218313022a10ca004c141029200d401d801304860a8438f80d10052000400481950482024c2e080ad0ac500260a48141095205f433184e1194230dc6778c61001201fc037807d011500d606d803b0026090c150871f0052000435a87cd009217ac02082cf05ae213c4288853122e228c46983c5006a1d7c18980230ffe1704029809d07d21c343958f61022500d616b8013048600a421980570dc21c740f082e1109a1afc0f68034809300ec009824300521a843b281190b3900ee02f80490002004c121803b0952026e12b801080bf01240098029000217dc08680c28093004c1218029000200ec7d9836b19fe33ec85080490cc6090472f901f00fe01bc03e809b110e022c02f409b8092053400982430052000401d8fb3214201042f59133113e06f41e2811f216d022e17c82f70a8a0b3c483884926ee022a024c0130486029201dc13d07aa0292017c013005d00060098001004900a622c8049007900960fb8024800307dc1028001013602342bc83a903ee00ec2d18028804b090c01d4013aae2004a003c007043e009200ec23f003902be0cf801c815b0a4c00e40ab86360092053c14b003902964bd801c814305d4012409f82ca007204ec00728b1026690b8024812f0ed40124095893e0072048d5890039023e98e801c810b542c012407f8132007203ec44b003901c621a801c80df114c00e406d8ad20072035c2d9004901a61a5802480cf0d3c012405f800e0cc2029c0070e4101460038b90809b001c5cd404981420072023c09f003900f60038c24806f001c61a4035800e2aaa019c00716a500b61c980248057001c53d4021800e29fa00dc007146100560038a5a802700ac001821500421c7c014800d0026263c24e803d004601a441d80730ba221cc00d8025003a001c051825f01960484414882d2236236c1da8014805700740128003042a008438f80290066004c4c78925060a00ac7af803d0046003408d8079209e0e2484c826104b2097c05d402b803a009401580290066249422a8f4f21461044853803d04c2046c8468389209d00ae00e8025005200cc4928e651bf239a42088e6b007a098408d8e4f071238d2014c01d03ee19b4abc4021803a009405281f70cda0004192802c803f042c0a7401380060bec00980211731004e0018215006a004a00ac9e514fd004e00e8003093a085417d83b1002a186c4c7832b0626007c143801302b2028c047401f80060854189832b093a0ec400a861b0182004e00e8025000e007c22a8067120e243c88d91ab13ca29fc1da95e50025007e75c825504be00ac0234015803e000c10a82fb0052186c024844f1a36319c0068023006e09c400a825504be389c1798e4e802b001c00e8003042a263c6ea849b01be00544878d1514fd00de227859101c6039c0c085d10f96048c01b8bc88093000c10a8035931e1c7c3ac832b0626008c2e086d10fc2097c24d829104e2224c084807a803f000c10a8029011a007c001821505f60ec40468865051600a44c78d1b1caa00d40248e69029a05540ac85ed0396097c0474049803a0e3c7138e55011a198c06688cd0952219c2f9889f078a204c43983a31726099a014c26501a5005600e8025000e000c10a849d0d3a01bc483890f24ba46ac4f286d11869004e5cd808d0445000e00e8013131e024400a83c901ee007400385910006004c4c7801507920f2c03c8073108a008c2bd82a70c363594318809104e221cc1d781c5052a159434e8a7f14f614b40dd4015803a00540b080910026263c02482310052051425485cf00ee095c0354049802617c407c804c802b004c074804c8027007400a9571000a18c40018a4f002608246b28a4d25e2253c06d871d0492))) (q (ReplayFast.packedGroup 2 0x54c12780590ba100160018631149d000e0008009024e55c4552800314aa0184525400380020014552863100050026000957108b22a940058a41002e2952003c631000e002c0cb8069007246640008005154a2d54587800380060034004400b800a000404188db1216238444b858501b2023410c81350242) (q (ReplayFast.packedGroup 1 0x14175800d00020b54116400580ba18c4125803f0009003612180b3149d002e01180030c62293c000858502ee11ea004c001004616140028177090e) (ReplayFast.packedGroup 0 0xe000400186310b0a008c004800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37288 : (runProg 6 (evenMask 217) (s37288,get4 s37288 0) p37288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h88 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7600,(R u1 Z3 1)⟩,⟨(R u88 Z1032 88),Z4616,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1850,Z5796,Z1850,Z1850⟩,⟨Z2575,(R Z6937 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3589,Z7792,Z194⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5306,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2018,(R Z6240 u16 16),Z2018,Z2018⟩,⟨Z2771,(R Z7064 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z554 107),Z3821,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1493,(R (R Z5589 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2206,(R Z6672 u64 64),Z2206,Z2206⟩,⟨(R u88 Z2882 88),(R Z7314 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R (R Z4426 u26 26) u90 90),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1617,Z5671,Z1617,Z1617⟩,⟨(R u109 Z2363 109),Z6840,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3137 109),Z7419,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R Z7626 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z1082 87),Z4696,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,Z5842,Z1875,Z1875⟩,⟨(R Z2649 u60 60),(R Z6966 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z272 u14 14),Z3637,(R Z7822 u64 64),(R Z272 u14 14)⟩,⟨(R Z1305 u90 90),Z5380,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2051,Z6326,Z2051,Z2051⟩,⟨Z2792,Z7129,Z2792,Z2792⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3873,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1518,(R (R Z5607 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2236 107),Z6734,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7345 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z906,(R (R Z4456 u26 26) u90 90),Z906,Z906⟩,⟨(R u88 Z1662 88),Z5707,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6856,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R Z7460 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7737,(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),(R (R Z5235 u26 26) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1925 109),Z5994,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z7006 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z354 8),Z3707,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1399,(R (R Z5439 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u8 Z2068 8),Z6434,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2822 87),(R Z7162 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4204 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1561 78),(R (R Z5625 u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2310 45),(R Z6774 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7371 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u87 Z967 87),Z4498,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1749,Z5741,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z6883 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3210,Z7496,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R Z7775 u64 64),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5263,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1970,(R Z6078 u70 70),Z1970,Z1970⟩,⟨Z2731,(R Z7027 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3764,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u124 Z1446 124),Z5480,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2102,(R Z6598 u64 64),Z2102,Z2102⟩,⟨(R Z2863 u24 24),Z7260,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z748 u16 16),Z4272,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1601,(R (R Z5645 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2327 109),Z6798,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3091 124),(R (R Z7396 u16 16) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1004,Z4560,Z1004,Z1004⟩,⟨Z1781,Z5772,Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,Z7553,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R Z7604 u64 64),(R u1 Z9 1)⟩,⟨Z1039,Z4644,Z1039,Z1039⟩,⟨Z1858,Z5801,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6941 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3602,Z7797,(R u1 Z213 1)⟩,⟨Z1254,(R (R Z5340 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2023,(R Z6258 u16 16),Z2023,Z2023⟩,⟨Z2777,Z7073,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z592 76),Z3827,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1498,(R (R Z5593 u26 26) u90 90),Z1498,Z1498⟩,⟨(R u43 Z2214 43),(R (R Z6715 u16 16) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2886 88),(R (R Z7319 u16 16) u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4434 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,Z5685,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6844,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),Z7444,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,(R Z7632 u64 64),(R u65 Z32 65)⟩,⟨Z1100,Z4730,Z1100,Z1100⟩,⟨(R Z1884 u108 108),Z5848,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2659 124),(R Z6983 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3653,(R Z7832 u64 64),(R u8 Z309 8)⟩,⟨Z1362,Z5398,Z1362,Z1362⟩,⟨(R u8 Z2056 8),(R Z6348 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2809 u23 23),Z7139,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z631 45),Z3878,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1528,(R (R Z5611 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u107 Z2240 107),Z6742,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2973 124),(R Z7354 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z922,(R (R Z4466 u26 26) u90 90),Z922,Z922⟩,⟨Z1667,Z5712,Z1667,Z1667⟩,⟨(R Z2484 u108 108),Z6863,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3193,Z7468,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z7747 u64 64),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),(R (R Z5239 u26 26) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,Z6007,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7011 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3716,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1404,Z5446,Z1404,Z1404⟩,⟨Z2078,(R Z6448 u64 64),Z2078,Z2078⟩,⟨(R u87 Z2829 87),Z7167,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 Z710 78),Z4212,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1573,(R (R Z5630 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z6780,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4512,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1768,Z5746,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6888 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3235 u64 64),Z7526,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3522,Z7779,Z141⟩,⟨(R u87 Z1188 87),Z5271,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1981,(R (R Z6100 u64 64) u70 70),Z1981,Z1981⟩,⟨Z2748,(R (R Z7033 u64 64) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3773,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u124 Z1457 124),Z5484,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6606,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R Z7293 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z756,(R (R Z4320 u26 26) u90 90),Z756,Z756⟩,⟨Z1605,(R (R Z5652 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2331 45),(R Z6805 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7403,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u88 Z1016 88),Z4568,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u107 Z1815 107),Z5777,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R (R Z6923 u16 16) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u124 Z3295 124),Z7558,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7611 u64 64),(R u65 Z20 65)⟩,⟨(R Z1065 u23 23),Z4654,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1862,Z5812,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z6950 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,Z7804,(R u65 Z237 65)⟩,⟨(R Z1278 u26 26),(R (R Z5344 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2032,(R Z6270 u16 16),Z2032,Z2032⟩,⟨Z2781,(R Z7081 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z597 76),Z3832,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1503,(R (R Z5598 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2222 43),(R Z6722 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7324 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4444 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5691,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6848,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3153,(R Z7452 u64 64),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R Z7704 u64 64),(R u1 Z37 1)⟩,⟨Z1104,Z5206,Z1104,Z1104⟩,⟨(R Z1889 u108 108),Z5862,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2665 124),(R Z6995 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3675,Z7837,(R u87 Z340 87)⟩,⟨Z1369,(R (R Z5431 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2060,Z6406,Z2060,Z2060⟩,⟨(R Z2813 u23 23),(R Z7144 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3882,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5616 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),Z6758,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2984 124),(R Z7359 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4472,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1674,Z5718,Z1674,Z1674⟩,⟨(R u49 Z2492 49),Z6871,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3199,Z7476,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7754,Z88⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5243 u26 26) u90 90),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1959,(R Z6027 u64 64),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z7016 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z5457,Z1410,Z1410⟩,⟨Z2087,Z6546,Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R Z7182 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4224,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1579,(R (R Z5634 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u109 Z2319 109),Z6786,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),(R Z7383 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z989,Z4524,Z989,Z989⟩,⟨Z1772,Z5759,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6897 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3239,Z7533,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3555,Z7784,(R u76 Z175 76)⟩,⟨(R u87 Z1193 87),Z5276,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1991 u70 70),Z6134,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2757,(R Z7054 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u43 Z525 43),Z3799,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1467,Z5492,Z1467,Z1467⟩,⟨Z2176,Z6632,Z2176,Z2176⟩,⟨(R u88 Z2873 88),(R Z7299 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z774,Z4336,Z774,Z774⟩,⟨(R u87 Z1609 87),Z5658,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2337 45),Z6812,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z7408,Z3105,Z3105⟩⟩,⟨⟨Z1024,Z4584,Z1024,Z1024⟩,⟨(R u107 Z1828 107),Z5782,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R (R Z6927 u16 16) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3302 124),Z7579,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7618,(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),Z4686,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1867,Z5830,Z1867,Z1867⟩,⟨Z2626,(R Z6961 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3620,(R Z7814 u64 64),(R u8 Z251 8)⟩,⟨Z1299,(R (R Z5351 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2047,Z6296,Z2047,Z2047⟩,⟨Z2785,Z7101,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z605 76),Z3854,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1514,(R (R Z5602 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2232 107),(R Z6727 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R Z7328 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R (R Z4450 u26 26) u90 90),Z883,Z883⟩,⟨Z1654,Z5697,Z1654,Z1654⟩,⟨(R Z2456 u64 64),Z6852,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3177,Z7456,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7733,(R u1 Z41 1)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R u45 Z1905 45),Z5972,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2671 124),(R Z7002 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z344,Z3683,(R Z7845 u64 64),Z344⟩,⟨Z1388,(R (R Z5435 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u8 Z2064 8),Z6418,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2818,(R Z7157 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z659 109),Z3886,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1553 78),(R (R Z5620 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2306 45),(R Z6769 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R Z7364 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z958 u23 23),Z4486,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5725,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6875,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3206,(R Z7482 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,Z7769,(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5248,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1965,(R Z6050 u70 70),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7023 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨Z1418,Z5474,Z1418,Z1418⟩,⟨(R Z2098 u72 72),Z6586,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2843,Z7195,Z2843,Z2843⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4246,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1588,(R (R Z5639 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R Z6792 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3083 124),(R (R Z7387 u16 16) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z997,Z4540,Z997,Z997⟩,⟨Z1776,Z5766,Z1776,Z1776⟩,⟨Z2522,(R Z6902 u70 70),Z2522,Z2522⟩,⟨Z3258,(R Z7538 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3575,Z7788,(R u76 Z182 76)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5293,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R Z1995 u70 70),(R Z6168 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2764,(R Z7060 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3816,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1475,Z5504,Z1475,Z1475⟩,⟨Z2201,Z6658,Z2201,Z2201⟩,⟨Z2878,(R Z7304 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z806 78),Z4366,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1613 87),Z5666,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6830,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 Z3117 45),Z7414,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u88 Z1028 88),Z4588,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1838,Z5789,Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3308 124),Z7593,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,Z7601,(R u1 Z5 1)⟩,⟨(R u88 Z1033 88),Z4624,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1851,Z5797,Z1851,Z1851⟩,⟨(R u49 Z2576 49),(R Z6938 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R Z7793 u64 64),(R u1 Z195 1)⟩,⟨(R u88 Z1238 88),Z5312,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2020,(R Z6242 u16 16),Z2020,Z2020⟩,⟨Z2772,(R Z7065 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z556 107),Z3823,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1494,(R (R Z5590 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u43 Z2210 43),(R Z6685 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2883,(R Z7315 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R (R Z4428 u26 26) u90 90),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u87 Z1618 87),Z5674,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6841,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3139 109),Z7420,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z7627,(R u65 Z29 65)⟩,⟨(R u87 Z1083 87),Z4708,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1876,Z5843,Z1876,Z1876⟩,⟨(R Z2650 u60 60),(R Z6967 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z300,Z3639,(R Z7826 u64 64),Z300⟩,⟨Z1306,Z5381,Z1306,Z1306⟩,⟨Z2052,Z6328,Z2052,Z2052⟩,⟨Z2795,Z7131,Z2795,Z2795⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3874,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1519,(R (R Z5608 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u107 Z2237 107),Z6738,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7347 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4462 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1663,Z5708,Z1663,Z1663⟩,⟨Z2481,Z6857,Z2481,Z2481⟩,⟨(R Z3184 u64 64),Z7462,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R Z7740 u64 64),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z5236 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z5996,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7007 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z357 8),Z3708,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1400,(R (R Z5441 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u8 Z2069 8),Z6438,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2823 87),Z7163,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z700 78),Z4206,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1565 78),(R (R Z5626 u26 26) u90 90),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2311 45),(R Z6775 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7372 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u87 Z968 87),Z4500,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1754,Z5742,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3211,(R Z7500 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z7776,(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5266,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1972,(R Z6086 u70 70),Z1972,Z1972⟩,⟨Z2734,(R Z7028 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3765,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u76 Z1447 76),Z5481,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6600 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7261,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4308,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1602,(R (R Z5646 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3093 124),Z7398,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1782,Z5773,Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R (R Z6918 u16 16) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3291 124),Z7554,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,Z7606,(R u1 Z16 1)⟩,⟨Z1042,Z4648,Z1042,Z1042⟩,⟨Z1859,Z5803,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z6942 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3613,Z7798,(R u65 Z231 65)⟩,⟨Z1273,(R (R Z5341 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2025,(R Z6260 u16 16),Z2025,Z2025⟩,⟨Z2778,Z7076,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z593 76),Z3829,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1499,(R (R Z5594 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u43 Z2216 43),(R Z6716 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2887,(R Z7321 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4438 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5687,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6845,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),Z7447,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,Z7699,(R u65 Z34 65)⟩,⟨Z1101,Z4732,Z1101,Z1101⟩,⟨(R Z1885 u108 108),Z5852,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2662 124),(R (R Z6991 u64 64) u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z315,Z3654,Z7833,Z315⟩,⟨Z1363,Z5410,Z1363,Z1363⟩,⟨Z2057,Z6350,Z2057,Z2057⟩,⟨(R Z2810 u23 23),Z7140,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u45 Z633 45),Z3879,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1534,(R (R Z5612 u26 26) u90 90),Z1534,Z1534⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6747 u64 64),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 Z2975 124),(R Z7356 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4467 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u88 Z1668 88),Z5713,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨Z2485,(R Z6868 u64 64),Z2485,Z2485⟩,⟨Z3195,(R Z7473 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7748,(R u65 Z70 65)⟩,⟨(R u88 Z1136 88),(R (R Z5240 u26 26) u90 90),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1950,Z6008,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z7012 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3719,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨Z2080,Z6502,Z2080,Z2080⟩,⟨Z2830,(R Z7169 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z713 78),Z4214,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1575,(R (R Z5631 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z6783,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R Z7377 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z981 87),Z4514,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1769,Z5754,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6892 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3236 u64 64),Z7527,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3524,(R Z7781 u64 64),(R u8 Z154 8)⟩,⟨(R u87 Z1190 87),Z5272,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1983,(R Z6105 u16 16),Z1983,Z1983⟩,⟨Z2749,(R (R Z7035 u64 64) u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z500 76),Z3793,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5487,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6608,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R Z7294 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z758,Z4322,Z758,Z758⟩,⟨(R u87 Z1606 87),Z5653,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2332 45),Z6808,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7405,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u88 Z1020 88),Z4572,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u107 Z1818 107),Z5778,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z6924 u16 16) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3296 124),(R Z7560 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7612,(R u65 Z21 65)⟩,⟨Z1067,Z4666,Z1067,Z1067⟩,⟨Z1863,Z5818,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6953 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,Z7805,(R u65 Z239 65)⟩,⟨(R Z1279 u26 26),(R (R Z5346 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,(R Z6272 u16 16),Z2043,Z2043⟩,⟨Z2782,Z7086,Z2782,Z2782⟩⟩,⟨⟨(R u76 Z599 76),Z3842,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1509,(R (R Z5599 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2223 43),(R Z6723 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R Z7325 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4446 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5692,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6849,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3158,Z7453,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z7708,(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5209 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1890,Z5864,Z1890,Z1890⟩,⟨(R u124 Z2668 124),(R Z6997 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z341,Z3679,(R Z7839 u64 64),Z341⟩,⟨Z1371,(R (R Z5432 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2061,Z6410,Z2061,Z2061⟩,⟨Z2815,Z7146,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3883,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1547,(R (R Z5617 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u45 Z2299 45),(R Z6764 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2986 124),(R (R Z7361 u16 16) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4474,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5719,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6872,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3202,(R Z7478 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z7755,(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5245 u26 26) u90 90),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1961,(R Z6028 u64 64),Z1961,Z1961⟩,⟨(R u113 Z2713 113),(R Z7018 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,Z5460,Z1411,Z1411⟩,⟨Z2089,(R Z6568 u64 64),Z2089,Z2089⟩,⟨Z2834,(R Z7184 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z720 78),Z4232,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1582,(R (R Z5636 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z6787,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3079 124),(R Z7384 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z991,Z4530,Z991,Z991⟩,⟨Z1773,Z5760,Z1773,Z1773⟩,⟨(R u113 Z2519 113),(R Z6898 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3241,Z7534,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3557,Z7785,(R u76 Z176 76)⟩,⟨(R u87 Z1194 87),Z5279,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1992 u70 70),Z6136,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2759,(R Z7057 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u43 Z530 43),Z3800,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1468,Z5493,Z1468,Z1468⟩,⟨Z2177,Z6638,Z2177,Z2177⟩,⟨(R u88 Z2875 88),(R Z7301 u16 16),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z775,Z4340,Z775,Z775⟩,⟨Z1610,Z5661,Z1610,Z1610⟩,⟨(R u109 Z2356 109),Z6813,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),(R Z7410 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1025,Z4585,Z1025,Z1025⟩,⟨(R u107 Z1830 107),Z5784,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3303 124),Z7584,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7619,(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),Z4688,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1869,Z5831,Z1869,Z1869⟩,⟨Z2628,(R Z6962 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z259 8),Z3632,(R Z7816 u64 64),(R u8 Z259 8)⟩,⟨(R Z1301 u90 90),Z5363,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2048,Z6298,Z2048,Z2048⟩,⟨Z2786,(R Z7106 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u76 Z608 76),Z3861,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1515,(R (R Z5603 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u107 Z2233 107),(R (R Z6730 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R Z7330 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z899,(R (R Z4451 u26 26) u90 90),Z899,Z899⟩,⟨(R u88 Z1656 88),Z5700,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R Z2457 u16 16),Z6853,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3179 u64 64),Z7457,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z7734,(R u1 Z42 1)⟩,⟨Z1115,Z5214,Z1115,Z1115⟩,⟨Z1913,Z5976,Z1913,Z1913⟩,⟨(R u124 Z2672 124),(R Z7003 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3684,(R Z7848 u64 64),(R u87 Z345 87)⟩,⟨Z1389,(R (R Z5436 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u8 Z2065 8),Z6422,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,Z7158,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z660 109),Z4192,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1554,(R (R Z5621 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u45 Z2307 45),(R Z6770 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3011 43),(R Z7365 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z959 u23 23),Z4490,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5727,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6877 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3207,Z7483,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,Z7770,(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5256,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1966,(R Z6066 u70 70),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7024 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,⟨(R (R Z1435 u26 26) u60 60),Z5475,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R Z2099 u72 72),Z6588,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2846,Z7218,Z2846,Z2846⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨Z1591,(R (R Z5641 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z6793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3085 124),(R Z7388 u16 16),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z998,Z4546,Z998,Z998⟩,⟨Z1778,Z5768,Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R Z6908 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3260,Z7540,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z183,Z3578,Z7789,Z183⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5301,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1996,Z6182,Z1996,Z1996⟩,⟨Z2768,(R Z7061 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3817,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1477,Z5508,Z1477,Z1477⟩,⟨(R Z2202 u108 108),(R Z6669 u64 64),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u88 Z2879 88),(R (R Z7306 u16 16) u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u78 Z807 78),Z4368,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1614,Z5667,Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3119 45),Z7415,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1029,Z4592,Z1029,Z1029⟩,⟨Z1840,Z5790,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z6933 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3309 124),Z7597,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,Z7602,(R u1 Z7 1)⟩,⟨(R u88 Z1034 88),Z4630,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1853,Z5798,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z6939 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3598,(R Z7795 u64 64),(R u1 Z200 1)⟩,⟨(R u88 Z1240 88),(R (R Z5314 u26 26) u90 90),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2021,(R Z6254 u16 16),Z2021,Z2021⟩,⟨Z2774,(R (R Z7067 u16 16) u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z557 107),Z3825,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1496,(R (R Z5591 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u43 Z2212 43),(R Z6687 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2884 88),(R Z7316 u16 16),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4430 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1621,Z5678,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6842,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3141 109),(R Z7422 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R Z7629 u64 64),(R u65 Z30 65)⟩,⟨Z1093,Z4714,Z1093,Z1093⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨Z2651,(R Z6968 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z302 8),Z3641,(R Z7829 u64 64),(R u8 Z302 8)⟩,⟨Z1360,Z5382,Z1360,Z1360⟩,⟨(R u8 Z2053 8),Z6332,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2801,Z7137,Z2801,Z2801⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3875,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1521,(R (R Z5609 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2238 107),Z6739,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u26 26),(R Z7349 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4464 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u88 Z1665 88),Z5710,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R Z2482 u108 108),Z6858,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3185,Z7463,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7742,(R u65 Z64 65)⟩,⟨Z1130,(R (R Z5237 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u109 Z1931 109),Z6005,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R Z7008 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3712,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1401,(R (R Z5442 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2076,Z6442,Z2076,Z2076⟩,⟨Z2827,Z7164,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z703 78),Z4208,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1567 u90 90),(R (R Z5627 u26 26) u90 90),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u45 Z2312 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7373 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z971,Z4506,Z971,Z971⟩,⟨Z1755,Z5743,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6886 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3232 u64 64),Z7522,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z7777,(R u65 Z130 65)⟩,⟨(R u87 Z1186 87),Z5267,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1975,(R Z6088 u70 70),Z1975,Z1975⟩,⟨Z2746,(R (R Z7030 u64 64) u70 70),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z492 78),Z3767,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1448 124),Z5482,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6602,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7264 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z750,(R (R Z4317 u26 26) u90 90),Z750,Z750⟩,⟨(R u87 Z1603 87),(R (R Z5648 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,⟨(R u124 Z3096 124),Z7401,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1009,Z4565,Z1009,Z1009⟩,⟨Z1784,Z5774,Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R (R Z6919 u16 16) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3292,(R Z7556 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z7607,(R u1 Z18 1)⟩,⟨(R Z1063 u23 23),Z4650,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1860,Z5805,Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R Z6943 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7802 u64 64),(R u65 Z232 65)⟩,⟨(R Z1275 u26 26),(R (R Z5342 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2026,(R Z6262 u16 16),Z2026,Z2026⟩,⟨Z2779,Z7078,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z594 76),Z3830,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1500,(R (R Z5596 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u43 Z2218 43),(R Z6717 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2893,(R Z7322 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4440 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5688,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6846,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),Z7448,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z7700,Z35⟩,⟨Z1102,(R (R Z5195 u26 26) u90 90),Z1102,Z1102⟩,⟨(R Z1887 u108 108),Z5858,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2663 124),(R Z6993 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z318,Z3670,Z7834,Z318⟩,⟨Z1365,Z5411,Z1365,Z1365⟩,⟨(R u8 Z2058 8),Z6384,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2811 u23 23),Z7141,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u45 Z634 45),Z3880,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5613 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2243 43),Z6754,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R Z7357 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4468 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u88 Z1669 88),Z5715,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3197,Z7474,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7750,(R u65 Z71 65)⟩,⟨Z1139,(R (R Z5241 u26 26) u90 90),Z1139,Z1139⟩,⟨Z1955,Z6012,Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R Z7013 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3721,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1408,Z5453,Z1408,Z1408⟩,⟨Z2081,(R Z6530 u64 64),Z2081,Z2081⟩,⟨(R u87 Z2831 87),(R Z7172 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z716 78),Z4216,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1576,(R (R Z5632 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z6784,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7379 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z982,Z4516,Z982,Z982⟩,⟨Z1770,Z5755,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6893 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R Z7530 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3525,Z7782,(R u8 Z160 8)⟩,⟨(R u87 Z1191 87),Z5273,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1986,(R Z6108 u16 16),Z1986,Z1986⟩,⟨Z2750,(R (R Z7036 u64 64) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z503 78),Z3794,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5488,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨Z2155,Z6622,Z2155,Z2155⟩,⟨(R u88 Z2870 88),(R Z7297 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z772,Z4324,Z772,Z772⟩,⟨(R u87 Z1607 87),Z5655,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),Z6809,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7406,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u88 Z1021 88),Z4576,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u107 Z1819 107),Z5779,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R (R Z6925 u16 16) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3297 124),Z7561,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7613,(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),Z4668,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1864,Z5819,Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3618,(R Z7807 u64 64),(R Z244 u70 70)⟩,⟨Z1292,(R (R Z5347 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2044,(R Z6276 u16 16),Z2044,Z2044⟩,⟨Z2783,Z7089,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z602 76),Z3843,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1510,(R (R Z5600 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2224 43),(R Z6724 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7326 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4448 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5694,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6850,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3165,Z7454,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R Z7711 u64 64),(R u1 Z39 1)⟩,⟨Z1112,Z5210,Z1112,Z1112⟩,⟨(R u45 Z1892 45),Z5868,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2669 124),(R (R Z7000 u64 64) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3680,(R Z7841 u64 64),(R u87 Z342 87)⟩,⟨Z1383,(R (R Z5433 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u8 Z2062 8),Z6414,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2816,(R Z7151 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3884,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1548 78),(R (R Z5618 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2300 45),(R Z6765 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R Z7362 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z936,Z4476,Z936,Z936⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5723,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6873 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3204,Z7479,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7758 u64 64),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5246 u26 26) u90 90),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1962,(R Z6042 u70 70),Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5463,Z1412,Z1412⟩,⟨Z2092,Z6578,Z2092,Z2092⟩,⟨Z2840,Z7189,Z2840,Z2840⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4236,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1584,(R (R Z5637 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6788,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3080 124),(R Z7385 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z992,Z4532,Z992,Z992⟩,⟨Z1774,Z5763,Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3246,Z7535,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z177,Z3559,(R Z7786 u64 64),Z177⟩,⟨(R u87 Z1200 87),Z5283,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1993 u70 70),Z6148,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2762,(R Z7058 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z531 43),Z3810,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z5498,Z1471,Z1471⟩,⟨Z2178,(R Z6650 u64 64),Z2178,Z2178⟩,⟨(R u88 Z2876 88),(R Z7302 u16 16),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z776,Z4356,Z776,Z776⟩,⟨Z1611,Z5662,Z1611,Z1611⟩,⟨(R u109 Z2357 109),(R Z6817 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3111 45),Z7412,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u88 Z1026 88),Z4586,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1833,Z5785,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z6929 u16 16) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3306,(R Z7587 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7620,(R u65 Z26 65)⟩,⟨Z1076,Z4690,Z1076,Z1076⟩,⟨Z1870,Z5839,Z1870,Z1870⟩,⟨Z2640,(R Z6963 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R u8 Z260 8),Z3633,Z7818,(R u8 Z260 8)⟩,⟨(R Z1302 u90 90),Z5372,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2049,Z6314,Z2049,Z2049⟩,⟨Z2787,(R Z7127 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3866,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1516,(R (R Z5604 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2234 107),(R Z6732 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R (R Z7331 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4452 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u88 Z1659 88),Z5701,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6854,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7458,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7735,(R u1 Z43 1)⟩,⟨(R u88 Z1122 88),Z5220,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1918 109),Z5978,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z7004 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z346 87),Z3686,(R Z7850 u64 64),(R u87 Z346 87)⟩,⟨Z1390,(R (R Z5437 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2066,Z6426,Z2066,Z2066⟩,⟨(R u87 Z2820 87),Z7159,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 Z663 109),Z4196,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1555 78),(R (R Z5623 u26 26) u90 90),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2308 45),(R Z6771 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3016 43),(R Z7366 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z960,Z4492,Z960,Z960⟩,⟨Z1731,Z5732,Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6878,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3208,(R Z7485 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z7771,(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5257,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1967,(R Z6068 u70 70),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z7025 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3762,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R (R (R Z1437 u12 12) u26 26) u60 60),Z5477,(R (R (R Z1437 u12 12) u26 26) u60 60),(R (R (R Z1437 u12 12) u26 26) u60 60)⟩,⟨(R Z2100 u72 72),Z6590,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2852,(R Z7226 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z746 u16 16),Z4252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1599,(R (R Z5642 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z6796,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3087 124),(R Z7392 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z999,Z4548,Z999,Z999⟩,⟨Z1779,Z5769,Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R Z6910 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3261,Z7541,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3581,(R Z7790 u64 64),(R u76 Z187 76)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5303,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2006,Z6202,Z2006,Z2006⟩,⟨Z2769,(R Z7062 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3818,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1489,(R (R Z5587 u26 26) u90 90),Z1489,Z1489⟩,⟨(R Z2203 u108 108),(R Z6670 u64 64),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2880,(R Z7307 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4422 u26 26) u90 90),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u87 Z1615 87),Z5668,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2361 109),(R Z6838 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3121 45),Z7417,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1030,Z4596,Z1030,Z1030⟩,⟨Z1841,Z5791,Z1841,Z1841⟩,⟨(R u113 Z2557 113),(R Z6935 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3314,Z7598,Z3314,Z3314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,Z7603,(R u1 Z8 1)⟩,⟨Z1035,Z4636,Z1035,Z1035⟩,⟨Z1856,Z5800,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z6940 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3601,(R Z7796 u64 64),(R u1 Z206 1)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5317,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2022,(R Z6256 u16 16),Z2022,Z2022⟩,⟨Z2776,Z7069,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z558 107),Z3826,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1497,(R (R Z5592 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u43 Z2213 43),(R Z6698 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2885 88),(R Z7317 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4432 u26 26) u90 90),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1625,Z5682,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6843,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z7435,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R Z7631 u64 64),(R u65 Z31 65)⟩,⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z1882,Z5846,Z1882,Z1882⟩,⟨(R Z2652 u60 60),(R (R Z6970 u64 64) u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z305 8),Z3652,(R Z7831 u64 64),(R u8 Z305 8)⟩,⟨Z1361,Z5390,Z1361,Z1361⟩,⟨Z2054,Z6336,Z2054,Z2054⟩,⟨Z2804,Z7138,Z2804,Z2804⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨Z1523,(R (R Z5610 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u107 Z2239 107),Z6740,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z7352 u16 16) u64 64),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z921,(R (R Z4465 u26 26) u90 90),Z921,Z921⟩,⟨(R u88 Z1666 88),Z5711,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R Z2483 u108 108),(R Z6862 u64 64),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3186,Z7464,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,Z7744,(R u65 Z65 65)⟩,⟨(R u88 Z1132 88),(R (R Z5238 u26 26) u90 90),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1939,Z6006,Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R Z7010 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3713,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1403,Z5443,Z1403,Z1403⟩,⟨Z2077,(R Z6446 u64 64),Z2077,Z2077⟩,⟨(R u87 Z2828 87),(R Z7166 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z709 78),Z4210,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1572,(R (R Z5628 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z6779,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7374 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z979 87),Z4508,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1756,Z5745,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6887 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3234 u64 64),Z7525,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z7778,Z139⟩,⟨(R u87 Z1187 87),Z5270,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1980,(R (R Z6098 u64 64) u70 70),Z1980,Z1980⟩,⟨Z2747,(R Z7031 u70 70),Z2747,Z2747⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3769,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5483,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6605,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7289 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z751,(R (R Z4318 u26 26) u90 90),Z751,Z751⟩,⟨Z1604,(R (R Z5649 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6803,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7402,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z1010 u24 24),Z4566,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u43 Z1789 43),Z5775,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3294,Z7557,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z7608,(R u65 Z19 65)⟩,⟨(R Z1064 u23 23),Z4652,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1861,Z5807,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z7803,(R u65 Z233 65)⟩,⟨(R Z1276 u26 26),(R (R Z5343 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2028,(R Z6264 u16 16),Z2028,Z2028⟩,⟨Z2780,Z7079,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z596 76),Z3831,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1501,(R (R Z5597 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u43 Z2221 43),(R Z6721 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2898 49),(R Z7323 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4442 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5689,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6847 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),Z7449,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,Z7701,(R u1 Z36 1)⟩,⟨Z1103,Z5198,Z1103,Z1103⟩,⟨(R Z1888 u108 108),Z5859,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2664,(R Z6994 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z326 u23 23),Z3672,(R Z7836 u64 64),(R Z326 u23 23)⟩,⟨Z1368,Z5417,Z1368,Z1368⟩,⟨(R u8 Z2059 8),(R Z6400 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2812 u23 23),Z7142,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3881,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5615 u26 26) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u43 Z2244 43),Z6755,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2983 124),(R Z7358 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z932,Z4470,Z932,Z932⟩,⟨(R u88 Z1671 88),Z5716,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u49 Z2491 49),Z6870,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3198,Z7475,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3493,(R Z7753 u64 64),(R Z87 u70 70)⟩,⟨(R Z1146 u70 70),(R (R Z5242 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1956,(R Z6026 u64 64),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨Z1409,Z5454,Z1409,Z1409⟩,⟨Z2086,(R Z6532 u64 64),Z2086,Z2086⟩,⟨(R u87 Z2832 87),(R Z7175 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4220,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1578,(R (R Z5633 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6785,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R (R Z7382 u16 16) u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z986,Z4520,Z986,Z986⟩,⟨Z1771,Z5757,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z6895 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3238,Z7532,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3553,Z7783,(R Z165 u12 12)⟩,⟨(R u87 Z1192 87),Z5275,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1990,Z6118,Z1990,Z1990⟩,⟨Z2754,(R Z7053 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z512,Z3795,Z512,Z512⟩,⟨Z1466,Z5490,Z1466,Z1466⟩,⟨Z2175,Z6630,Z2175,Z2175⟩,⟨Z2872,(R Z7298 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z773,Z4334,Z773,Z773⟩,⟨Z1608,Z5657,Z1608,Z1608⟩,⟨(R u45 Z2335 45),Z6811,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7407,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u88 Z1022 88),Z4582,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u107 Z1827 107),Z5781,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R (R Z6926 u16 16) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3301 124),(R Z7563 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R Z7617 u64 64),(R u65 Z23 65)⟩,⟨(R u87 Z1070 87),Z4680,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1866,Z5828,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6960 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3619,(R Z7811 u64 64),(R u8 Z250 8)⟩,⟨Z1293,(R (R Z5350 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2046,(R (R Z6291 u16 16) u64 64),Z2046,Z2046⟩,⟨Z2784,Z7098,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z603 76),Z3847,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1513,(R (R Z5601 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u43 Z2225 43),(R Z6725 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7327 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4449 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1653 88),Z5696,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,⟨Z3176,Z7455,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z7722 u64 64),(R u1 Z40 1)⟩,⟨Z1113,Z5211,Z1113,Z1113⟩,⟨(R u45 Z1898 45),Z5931,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,(R Z7001 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),Z3682,(R Z7842 u64 64),(R u87 Z343 87)⟩,⟨Z1387,(R (R Z5434 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2063,Z6416,Z2063,Z2063⟩,⟨(R u87 Z2817 87),Z7152,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z657 109),Z3885,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1549,(R (R Z5619 u26 26) u90 90),Z1549,Z1549⟩,⟨(R u45 Z2301 45),(R Z6766 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2997 u90 90),(R Z7363 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z957 u23 23),Z4484,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5724,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6874,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3205,Z7480,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z7765 u64 64),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5247,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1964,(R Z6044 u70 70),Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z7022 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3759,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5473,Z1413,Z1413⟩,⟨(R Z2097 u72 72),Z6580,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,Z7193,Z2841,Z2841⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4240,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1585,(R (R Z5638 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z6790,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3082 124),(R Z7386 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z993,Z4536,Z993,Z993⟩,⟨Z1775,Z5764,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R Z6901 u16 16) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z7536,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3572,Z7787,(R u76 Z181 76)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5287,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R Z1994 u70 70),(R Z6166 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2763,(R Z7059 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3813,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1474,Z5499,Z1474,Z1474⟩,⟨Z2199,(R Z6652 u64 64),Z2199,Z2199⟩,⟨Z2877,(R Z7303 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4364,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨(R u87 Z1612 87),Z5665,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2358 109),Z6829,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3115 45),Z7413,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u88 Z1027 88),Z4587,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1837,Z5788,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z6930 u16 16) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3307 124),Z7589,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R Z7622 u64 64),(R u65 Z27 65)⟩,⟨Z1077,Z4692,Z1077,Z1077⟩,⟨Z1873,Z5841,Z1873,Z1873⟩,⟨Z2647,(R Z6965 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z263 8),Z3635,Z7819,(R u8 Z263 8)⟩,⟨(R Z1304 u90 90),Z5377,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2050,Z6316,Z2050,Z2050⟩,⟨Z2789,Z7128,Z2789,Z2789⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3868,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1517,(R (R Z5606 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2235 107),Z6733,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,(R Z7344 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4454 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u88 Z1660 88),Z5703,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6855 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),Z7459,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7736,(R u1 Z44 1)⟩,⟨(R u88 Z1123 88),Z5221,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1924 109),Z5992,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),(R Z7005 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z348 u72 72),Z3688,(R Z7851 u64 64),(R Z348 u72 72)⟩,⟨Z1397,(R (R Z5438 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u8 Z2067 8),Z6430,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,Z7160,Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4202 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1559 78),(R (R Z5624 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2309 45),(R Z6773 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3018 43),(R (R Z7369 u16 16) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z962 u23 23),Z4496,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1742,Z5737,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z6880 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,Z7492,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z7772,(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5258,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1969,(R Z6074 u70 70),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3763,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u76 Z1445 76),Z5479,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2101 u72 72),Z6592,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2861 u64 64),Z7258,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4262 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1600 87),(R (R Z5643 u26 26) u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3089 124),(R (R Z7394 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1003,Z4552,Z1003,Z1003⟩,⟨Z1780,Z5770,Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R (R Z6916 u64 64) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3262,Z7552,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3585,Z7791,(R Z190 u72 72)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5305,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2017,(R Z6236 u16 16),Z2017,Z2017⟩,⟨Z2770,(R Z7063 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z551 107),Z3820,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1490,(R (R Z5588 u26 26) u90 90),Z1490,Z1490⟩,⟨(R Z2204 u108 108),(R Z6671 u64 64),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u88 Z2881 88),(R Z7310 u16 16),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4424 u26 26) u90 90),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u87 Z1616 87),Z5670,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6839,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3134 109),Z7418,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1031,Z4614,Z1031,Z1031⟩,⟨Z1849,Z5792,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z6936 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37288 ok37288)
