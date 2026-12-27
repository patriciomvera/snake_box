import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 129204361732267) (lf 109961766567966) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512007) (lf 801715504489578504) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1062946276330930224) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652502148) (lf 3342691) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071953480082866342) (lf 123156980039726) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832738501) (lf 78069486813198) (lf 14832738501) (lf 14832738501)) (node (lf 69826438094895) (lf 140746078797884) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 11363716799950966112276) (lf 131956428636256) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406084) (lf 6789194542823244169252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132506789224625)) (node (node (lf 100617059377319) (lf 9371657641756916432920) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244527) (lf 127557509644348) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 936839987327369254) (lf 15101305037) (lf 15101305037)) (lf 115457138711704186634747998))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 7379517376979811090472) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 936823494652968968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 9003083061446384140336) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1679493) (lf 3342703) (lf 1679493) (lf 1679493)) (node (lf 11216124835161333678120) (lf 8855392018564662329398) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405532717199) (lf 9445471637450629873684) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 1071986461069115452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428007049) (lf 1409068) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418983) (lf 1153044109281198088) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023635) (lf 7674674287159932289060) (lf 2023635) (lf 2023635)) (lf 2007157)) (node (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672815) (lf 1153051261139943532) (lf 69823216672815) (lf 69823216672815)) (node (lf 9445746397716005191888) (lf 8560081977201117233194) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 70927023611969))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 113260972589096) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 9445795890026731372552) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 9003074055346641010738) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564863656) (lf 9371954898024021098554) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192777) (lf 8707691946493453205524) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202577) (lf 9003074085033454960744) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1269909) (lf 109963645616186) (lf 1269909) (lf 1269909)) (node (lf 4362543145) (lf 1062972118612672548) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 1153011673150767140) (lf 729161) (lf 729161)) (lf 8523800631)) (node (node (lf 57728185999369) (lf 8855193846986918133790) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362575929) (lf 6125057697579801018376) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 936842186350624810) (lf 1876069) (lf 1876069)) (lf 3227907))) (node (node (node (lf 9740061028098481635332) (lf 3539285) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049810447) (lf 6863008546213539004462) (lf 61026049810447) (lf 61026049810447)) (node (lf 1053955576194228362) (lf 6789167509130851991566) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 132507057873101) (lf 8560226100085774745656) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876947) (lf 113259898847256) (lf 10268876947) (lf 10268876947)) (node (lf 4094058533) (lf 139650862661696) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898670280) (lf 747687702258040868) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419363565)) (node (node (lf 1351717) (lf 113263388508236) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 122607358148656) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 765703200144965670) (lf 2056413) (lf 2056413)) (lf 13872483031964266987576)) (node (node (lf 128104447385737) (lf 8264961087021922041886) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940561512800755716) (lf 8560036922513145774088) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 9003074050948594499626) (lf 15906676901) (lf 15906676901)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 9371900839435329765406) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035941177416278150) (lf 7674674271766769500168) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15503777959) (lf 882802288551772208) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171595) (lf 3309929) (lf 1171595) (lf 1171595)) (node (lf 1071952929991475342) (lf 7084387493895012302902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1695823) (lf 1071934784022216718) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 1071964470836232252) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6715326495144419672198) (lf 109962437656616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 1004392885984198664) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 8560081973902582349860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8892402629997261095088)) (node (node (lf 100617059360903) (lf 7600815246673852039192) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211743) (lf 129749620613180) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810637) (lf 1153012772662378534) (lf 1810637) (lf 1810637)) (lf 141304358985975))) (node (node (node (lf 11074084997) (lf 3162431) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 7084387486198430908456) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 8707745983091911983112) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 97860696113202) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125265038) (lf 765693304540315668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 1153052355081388092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972878684850667656) (lf 113261375242286) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1107986675685179542) (lf 116008006680590) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826967) (lf 9002839860469435924516) (lf 1826967) (lf 1826967)) (lf 958549)) (node (node (lf 31338833174537) (lf 116558433779736) (lf 31338833174537) (lf 31338833174537)) (node (lf 96114251527134608856891438) (lf 6272532570977943535624) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1153045214564909264) (lf 801734196187250730) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 70926084087873))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 131952670539816) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 6493992582353198022670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 936849882932019256) (lf 16040943787) (lf 16040943787))) (node (node (lf 927837191354310790) (lf 3408255) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 102816619585683) (lf 109964048269376) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 936830091722719252) (lf 123709085573325) (lf 123709085573325)) (lf 62129722695761)) (node (node (lf 4228112407) (lf 112163071557696) (lf 4228112407) (lf 4228112407)) (node (lf 101717107875993) (lf 1004399485067329574) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 9445669804630327558180) (lf 14564368537) (lf 14564368537)) (lf 17114783927)) (node (node (lf 128104447402149) (lf 94568603549726) (lf 128104447402149) (lf 128104447402149)) (node (lf 8657575993) (lf 738665109706276872) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 1098971775351881770) (lf 7852630117) (lf 7852630117)) (lf 3178761))) (node (node (node (lf 9740205152083657170950) (lf 3473751) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61027123585039) (lf 7084387489496965791790) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124497688531386436) (lf 8707628892800135020558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080994218402152652) (lf 9003056044246666379320) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117108257235077) (lf 92369580261406) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852154917) (lf 116561655005256) (lf 7852154917) (lf 7852154917)) (node (lf 1745107) (lf 8781397866791225835556) (lf 1745107) (lf 1745107)) (lf 132507192074417)) (node (node (lf 94569275629700) (lf 139651667968076) (lf 94569275629700) (lf 94569275629700)) (node (lf 138001260109995) (lf 1062965522348212272) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 7674638259462424887334) (lf 1728715) (lf 1728715)) (lf 8523833459)) (node (node (lf 128105521160329) (lf 7084387480700872769566) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 765686707470549000) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 8707664940288851722288) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204810) (lf 139648580960286) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 57729796874311) (lf 74770951929864) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161833) (lf 8560226095687728234544) (lf 7584161833) (lf 7584161833))) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 35737416605737) (lf 9371783759039157452854) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465358) (lf 8707800029585975410702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 1062963868517138492) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759285257) (lf 131952670539816) (lf 31337759285257) (lf 31337759285257)) (node (lf 65425170161703) (lf 122604673794056) (lf 65425170161703) (lf 65425170161703)) (node (lf 974919) (lf 9445525689442251440164) (lf 974919) (lf 974919)) (lf 1990771)) (node (node (lf 1035927981531660455) (lf 95667712540696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 69823350956063) (lf 140746078969916) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 8707908129171172032550) (lf 778271) (lf 778271)) (lf 1153061709118619870))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 105564391079976) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 9002947931467330224136) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 1062947375842558002) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751766697) (lf 105565599039546) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412365) (lf 792714902438805524) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 1062977062656868414) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 139649654702126) (lf 1269907) (lf 1269907)) (node (lf 3825655833) (lf 950356289404665892) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002143725928598) (lf 936838887815741476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134706416615636)) (node (node (lf 26940786647049) (lf 6420223629252828135454) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592317) (lf 7674485120582419595272) (lf 4362592317) (lf 4362592317)) (node (lf 1594336947366314084) (lf 7231952432688632627242) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141303419248833))) (node (node (node (lf 10134610055) (lf 3359055) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 7527055302971760164908) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302231115) (lf 8560027918612425900046) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1098979471933276216) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 133053390700723) (lf 113262583201856) (lf 133053390700723) (lf 133053390700723)) (node (lf 132506252353743) (lf 1098959680723976212) (lf 132506252353743) (lf 132506252353743)) (lf 70926084153425)) (node (node (lf 122056462254222) (lf 1572928) (lf 122056462254222) (lf 122056462254222)) (node (lf 105565532897432) (lf 1153044111294464038) (lf 105565532897432) (lf 105565532897432)) (node (lf 778333) (lf 9445777891021384646692) (lf 778333) (lf 778333)) (lf 7986815033)) (node (node (lf 101716168335497) (lf 7084333437505344225310) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953518256) (lf 8707601867903835865096) (lf 12953518256) (lf 12953518256)) (node (lf 7852564517) (lf 1044928579018145834) (lf 7852564517) (lf 7852564517)) (lf 3293449))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524477583) (lf 7379562416274619760686) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 792711603769704462) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 9445795916415010439224) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080579607) (lf 105563719991326) (lf 2080579607) (lf 2080579607)) (node (lf 7852236857) (lf 123158993305676) (lf 7852236857) (lf 7852236857)) (node (lf 64327135043605) (lf 765702100633337892) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347177)) (node (node (lf 125355869642884) (lf 1736788) (lf 125355869642884) (lf 125355869642884)) (node (lf 137451504222362) (lf 1098976173398679602) (lf 137451504222362) (lf 137451504222362)) (node (lf 1663131) (lf 828753594928267302) (lf 1663131) (lf 1663131)) (lf 17114816699)) (node (node (lf 8560118005452542083208) (lf 9371783745845017919518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 954875284611965060) (lf 8707628889501600137224) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274567) (lf 7674674293757002055728) (lf 7047274567) (lf 7047274567)) (lf 3309861)))) (node (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 95668786282536) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333745221) (lf 1062924286098374664) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 9003056039848619868208) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 3211631) (lf 13624500363) (lf 13624500363)) (node (lf 11215908654132681343016) (lf 109963377180726) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131405666967751) (lf 6567779561946705330196) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 1062977062656868412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715094462613) (lf 109962706092076) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 1044957718224109576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777863) (lf 9002812838871671652388) (lf 1777863) (lf 1777863)) (lf 16443662515)) (node (node (lf 1384489) (lf 7379562404179991855128) (lf 1384489) (lf 1384489)) (node (lf 34638576082975) (lf 1098994320709419076) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 9003074048749571244070) (lf 1826975) (lf 1826975)) (lf 2105473))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 9371846801737359360040) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 9003056017858387312648) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 1044932977064656946) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198697611) (lf 3473785) (lf 113811198697611) (lf 113811198697611)) (node (lf 864788446912544936) (lf 112162668904506) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 62128917192783) (lf 801722101559345172) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 9003074065242245660740) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 131953610063926) (lf 10671579275) (lf 10671579275)) (node (lf 3825655833) (lf 122606552858660) (lf 3825655833) (lf 3825655833)) (node (lf 729173) (lf 1098968476816998436) (lf 729173) (lf 729173)) (lf 1040503)) (node (node (lf 57727112224777) (lf 7527028273677414498334) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862583865) (lf 6272559592575707807752) (lf 70922862583865) (lf 70922862583865)) (node (lf 1925351) (lf 8781478934883053535274) (lf 1925351) (lf 1925351)) (lf 1157564758318907584))) (node (node (node (lf 13356032135) (lf 3293521) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 109962706092076) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 6494001589552452780046) (lf 15772262603) (lf 15772262603)) (node (lf 13429734148749317144620) (lf 1098979471933292600) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 4094107699) (lf 123158187999296) (lf 4094107699) (lf 4094107699)) (node (lf 132506252353737) (lf 6272640672762163413028) (lf 132506252353737) (lf 132506252353737)) (lf 111225898279995991998988336)) (node (node (lf 6509813785) (lf 123158724870216) (lf 6509813785) (lf 6509813785)) (node (lf 1531963) (lf 122606955495466) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 9445804912619148918820) (lf 1007691) (lf 1007691)) (lf 8657903673)) (node (node (lf 97318121808009) (lf 9371729702649489375262) (lf 97318121808009) (lf 97318121808009)) (node (lf 140750441873584) (lf 6494001586253917896712) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241477) (lf 8707908131370195288106) (lf 15638241477) (lf 15638241477)) (lf 3244303))) (node (node (node (lf 756688309476966532) (lf 3514795) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384971431) (lf 9371846805035894243374) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432133) (lf 828740400788733966) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574767) (lf 127550328651836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671562903) (lf 116558836432926) (lf 10671562903) (lf 10671562903)) (node (lf 4093943829) (lf 123159530176596) (lf 4093943829) (lf 4093943829)) (node (lf 102762974708232082422267924) (lf 8707628904894762926116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141303419347121)) (node (node (lf 10847144912193109426215) (lf 1966192) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4094124077) (lf 14965784636) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 8707691956389057855526) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 10994736881380318609451) (lf 9371810767442782191646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1630279) (lf 792708305234821128) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 96761184485424) (lf 6912794663) (lf 6912794663)) (lf 3227943))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 102815948431499) (lf 9371846796239801221150) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 7674647250169005228040) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1071953475719888944) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906480325) (lf 882783596854083598) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332567834702) (lf 936856480001851452) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671546503) (lf 94569274638376) (lf 10671546503) (lf 10671546503)) (node (lf 11363716797751540088852) (lf 9372026976508780085344) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8117540287063797563540) (lf 792723698397610020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419117745)) (node (node (lf 96218610196615) (lf 6715371531134182948888) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356244511) (lf 127558314950716) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 1044926379994873894) (lf 1843421) (lf 1843421)) (lf 115457138711704186634616894))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 7600878305864728363048) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135164195684672269221896) (lf 1062924286098391048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 828760191998033970) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (node (lf 11216124835161333661736) (lf 116560447045686) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125297862) (lf 747678906030800916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452463) (lf 1099008059235991612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828762948696850582) (lf 950340894765252622) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728663) (lf 8560118002699601379364) (lf 1728663) (lf 1728663)) (lf 7852679253)) (node (node (lf 31339370061863) (lf 9371864807339775852568) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672799) (lf 1153051261945249900) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764496) (lf 8707655929791062081578) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8657969249))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 9371873823335123632168) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906121) (lf 6493920524759159963662) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 9445831941913494585394) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394254614662) (lf 3416479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540220488) (lf 9002839851673342902292) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 70926084202545) (lf 9445795942803289505896) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1810581) (lf 1523770) (lf 1810581) (lf 1810581)) (node (lf 3825541145) (lf 1098994318561935396) (lf 3825541145) (lf 3825541145)) (node (lf 729113) (lf 9445615761434799013924) (lf 729113) (lf 729113)) (lf 17114783987)) (node (node (lf 97318121824421) (lf 92369580261406) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362575921) (lf 6272631650169745866760) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 1044928579018129450) (lf 7315726437) (lf 7315726437)) (lf 3252619))) (node (node (node (lf 9740205143286557491204) (lf 3359063) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 7084369475098456277038) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 765690006005432334) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 8707800052675719594040) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408787) (lf 123155503644696) (lf 14295408787) (lf 14295408787)) (node (lf 4094058517) (lf 8855355999663247949896) (lf 4094058517) (lf 4094058517)) (node (lf 1080987069898653896) (lf 7674593222366639472676) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192107217)) (node (node (lf 3020234789) (lf 123158993305676) (lf 3020234789) (lf 3020234789)) (node (lf 94905178124558541550665754) (lf 122607358165040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 9002776811174164250662) (lf 1810587) (lf 1810587)) (lf 13872528069060052320312)) (node (node (lf 101716705222793) (lf 8855256897381701435422) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910847266820) (lf 8707610875103090622472) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 9445795908718429044778) (lf 16443547845) (lf 16443547845)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 123155906297886) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1646665) (lf 8560117987306438590472) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1044931877553029168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 3342697) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7822257256844736544822) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 1152999578522845198) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332299202606) (lf 1098986069003108412) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1253401) (lf 112161460944936) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 1004393985495842824) (lf 31339772698647) (lf 31339772698647)) (node (lf 778329) (lf 8707655926492527198244) (lf 778329) (lf 778329)) (lf 9445818464107209818288)) (node (node (lf 127005875364007) (lf 92369177608216) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956087) (lf 129757338239036) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 1098969576328642598) (lf 794719) (lf 794719)) (lf 141304358985967))) (node (node (node (lf 13221568645) (lf 3211583) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865974057410602) (lf 9371783751342576058408) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128106595147973) (lf 8560226073697495678984) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 882803388063383602) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961448981879698046982) (lf 3506545) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783081) (lf 9372026953419035902006) (lf 106114751783081) (lf 106114751783081)) (node (lf 8781650092016033906830) (lf 7231889370199221420052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1153055653616320572) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 972878684850651272) (lf 123156980039726) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1107986125593821334) (lf 1004393987374891044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 9445561718239270469668) (lf 2023623) (lf 2023623)) (lf 134706416615636)) (node (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (node (lf 96114251527134608856825886) (lf 6493893499862860808200) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 843877) (lf 8707664936990316838954) (lf 843877) (lf 843877)) (lf 141304358904033))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994343) (lf 9372026945722454507560) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 6789140487533087719438) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1044936275599523896) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 9371846814931498893376) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 1044916484390223892) (lf 132505178595533) (lf 132505178595533)) (lf 62129722695729)) (node (node (lf 4228112399) (lf 113262583201856) (lf 4228112399) (lf 4228112399)) (node (lf 106115288604825) (lf 116009617293350) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 8707908128071660404772) (lf 15101272265) (lf 15101272265)) (lf 16577781943)) (node (node (lf 101716705222823) (lf 9371720695450234617886) (lf 101716705222823) (lf 101716705222823)) (node (lf 8657575985) (lf 738665109840494600) (lf 8657575985) (lf 8657575985)) (node (lf 7315693637) (lf 1153014971685634090) (lf 7315693637) (lf 7315693637)) (lf 3211529))) (node (node (node (lf 9740205152083657170948) (lf 3490135) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524510375) (lf 8264979110216524578862) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504266) (lf 8781415869095107444750) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080994218402152620) (lf 9445777902016500924472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295408773) (lf 95668115193886) (lf 14295408773) (lf 14295408773)) (node (lf 7852154901) (lf 131954818023496) (lf 7852154901) (lf 7852154901)) (node (lf 1990867) (lf 9445480653445977653284) (lf 1990867) (lf 1990867)) (lf 141303419363537)) (node (node (lf 125355869667493) (lf 123159127523406) (lf 125355869667493) (lf 125355869667493)) (node (lf 102816283967642) (lf 1062972119417978928) (lf 102816283967642) (lf 102816283967642)) (node (lf 2056403) (lf 8560081975002093977638) (lf 2056403) (lf 2056403)) (lf 8523833403)) (node (node (lf 6789194545579406164104) (lf 8264979101420431556638) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377215173) (lf 765686707604766728) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 9002812845468741419056) (lf 1892455) (lf 1892455)) (lf 3178789)))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 6715398561528040243240) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 57729259986953) (lf 882780298319200264) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 8707800048277673082928) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 105565330604086) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858300615) (lf 9003056021156922195982) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 1071971067906097212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825410057) (lf 1376296) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 882780299325898760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 6789203550022498926628) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 111830139851395719213236274)) (node (node (lf 1035923583082487942) (lf 100065759117336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638576148527) (lf 140751649374268) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 8781695105466144456742) (lf 1843423) (lf 1843423)) (lf 1153061709118554334))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 9371810772940340330536) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 9445669789237164769288) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1071954575231516722) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044522893318) (lf 3408249) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132503030833321) (lf 9371810782835944980538) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 8560081965106489327636) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 1099005860212703294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 102266795671606) (lf 1269899) (lf 1269899)) (node (lf 466999) (lf 1004399484933111844) (lf 466999) (lf 466999)) (node (lf 1777753) (lf 1044925280483246116) (lf 1777753) (lf 1777753)) (lf 134706416615636)) (node (node (lf 57727649128485) (lf 6862945487022662680606) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862583869) (lf 8707502788712033533960) (lf 70922862583869) (lf 70922862583869)) (node (lf 1892581) (lf 7674674290458467172394) (lf 1892581) (lf 1892581)) (lf 141304291786976))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 61027123601455) (lf 7822203208151649861676) (lf 61027123601455) (lf 61027123601455)) (node (lf 5167996939) (lf 8707601871202370748430) (lf 5167996939) (lf 5167996939)) (node (lf 59930564993069) (lf 1153022668267028536) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 133053122240658) (lf 9371873836529263165504) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709085556937) (lf 1153002877057728532) (lf 123709085556937) (lf 123709085556937)) (lf 70926084153393)) (node (node (lf 122056462221454) (lf 139650862661696) (lf 122056462221454) (lf 122056462221454)) (node (lf 101717040758936) (lf 1004399485335765034) (lf 101717040758936) (lf 101717040758936)) (node (lf 761931) (lf 8781713118765142343716) (lf 761931) (lf 761931)) (lf 8658002025)) (node (node (lf 128105521160359) (lf 7379481342685233922078) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441873584) (lf 8781388844198808289288) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778560549) (lf 1062942977796063274) (lf 6778560549) (lf 6778560549)) (lf 3326217))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403519221927) (lf 8855301942174068244526) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980293) (lf 792711603903922190) (lf 13758980293) (lf 13758980293)) (node (lf 1080994217999302828) (lf 9445831945212029468728) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3691192343) (lf 109961766567966) (lf 3691192343) (lf 3691192343)) (node (lf 3825508373) (lf 139651667968076) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632900) (lf 765702100767555620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057856721)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 1126002723126591642) (lf 1044951124375568440) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 828753595062485030) (lf 2056347) (lf 2056347)) (lf 16846315707)) (node (node (lf 8560118009301034107016) (lf 7379562407478526738462) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026932878649892996) (lf 8781415865796572561416) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274535) (lf 8707691961886615994416) (lf 7047274535) (lf 7047274535)) (lf 3326245)))) (node (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 9371729708147047514152) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166948361) (lf 1071931485487333384) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404841) (lf 8781713125362212110384) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1417355) (lf 3244399) (lf 1417355) (lf 1417355)) (node (lf 91882494649641645491191848) (lf 8265060179407863906358) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131405666967695) (lf 6789140490831622602772) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 1071984262045827132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715094462601) (lf 112161729380396) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 1062924286098563080) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023641) (lf 9445534696641506197540) (lf 2023641) (lf 2023641)) (lf 16577880243)) (node (node (lf 26940786663461) (lf 7527172385566955733016) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705583) (lf 1071984268823871592) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 9445795906519405789222) (lf 1843297) (lf 1843297)) (lf 8658083953))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 8265060171711282511912) (lf 15906250925) (lf 15906250925)) (node (lf 128106595131529) (lf 9445777875628221857800) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 1062947375842574386) (lf 7181262891) (lf 7181262891))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080961229026328744) (lf 8265096210403906191418) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750395977) (lf 9002812830075578630164) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202601) (lf 9445795923012080205892) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550660251) (lf 1490998) (lf 12550660251) (lf 12550660251)) (node (lf 532537) (lf 1004417077119418404) (lf 532537) (lf 532537)) (node (lf 5973385241) (lf 1153011673150750756) (lf 5973385241) (lf 5973385241)) (lf 974903)) (node (node (lf 31339370061833) (lf 7600815249972386922526) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592305) (lf 666607515668217864) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 9445561721537805353002) (lf 1990887) (lf 1990887)) (lf 141303352131776))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 113261241024556) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 747675607495917582) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 8560172056890246201400) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704425491) (lf 105563317338136) (lf 5704425491) (lf 5704425491)) (node (lf 3825623077) (lf 9371954901322555981888) (lf 3825623077) (lf 3825623077)) (node (lf 1008921229322191048) (lf 6494001601647080685604) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 111225898279995991730552880)) (node (node (lf 6510092319) (lf 131954818023496) (lf 6510092319) (lf 6510092319)) (node (lf 34638710399027) (lf 1062965521945559082) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608356753915930) (lf 9445831934216913190948) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872528069060857757784)) (node (node (lf 128104984289445) (lf 6863008537417445982238) (lf 128104984289445) (lf 128104984289445)) (node (lf 140750441873584) (lf 747672308961034248) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241445) (lf 9003056036550084984874) (lf 15638241445) (lf 15638241445)) (lf 3260687))) (node (node (node (lf 900803497552822404) (lf 3162467) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 8265060175009817395246) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832771277) (lf 8560117990604973473806) (lf 14832771277) (lf 14832771277)) (node (lf 62129856700463) (lf 129749620342844) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268893319) (lf 123155906297886) (lf 10268893319) (lf 10268893319)) (node (lf 7852236837) (lf 131955623329876) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 8781415881189735350308) (lf 134704738771093) (lf 134704738771093)) (lf 132507057660081)) (node (node (lf 10847144907794660253702) (lf 2080894) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362575917) (lf 116011630624828) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 9445561719338782097446) (lf 6510321741) (lf 6510321741)) (lf 70927023726655)) (node (node (lf 10994736874783114616842) (lf 7822320294045380313118) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302198343) (lf 7674638242969750470664) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 882802288551755824) (lf 16040927463) (lf 16040927463)) (lf 3260711))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 112160789856286) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 828737102253850632) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1098975073886765104) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 1071953480082866318) (lf 131953073193006) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15906611405) (lf 1044913185855340558) (lf 15906611405) (lf 15906611405)) (node (lf 110621361578709332567834670) (lf 1044942872669356092) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282224791) (lf 95668786282536) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 139653010145376) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 792723698531827748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464107210014928)) (node (node (lf 127005875314855) (lf 7084306412609045069848) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956091) (lf 129749620514876) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1062940778772791334) (lf 14832804045) (lf 14832804045)) (lf 115457138711701987074490430))) (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 59926672416805) (lf 100066832859176) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 1071931485487349768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 8781478939281100046386) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112161729888388) (lf 3441009) (lf 112161729888388) (lf 112161729888388)) (node (lf 97318524526761) (lf 123157516910646) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191291231262545068174) (lf 6494019607249497178132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773255855) (lf 1153051255569743932) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972861642219094152) (lf 102266258800686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986675685277862) (lf 950349690858405902) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827015) (lf 8707691955289546227748) (lf 1827015) (lf 1827015)) (lf 7852679253)) (node (node (lf 26940786663433) (lf 113259898847256) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216607263) (lf 1099009165123027054) (lf 69823216607263) (lf 69823216607263)) (node (lf 1153045214564942040) (lf 8781442906086034505770) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 8657969217))) (node (node (node (lf 2617434119) (lf 3408201) (lf 2617434119) (lf 2617434119)) (node (lf 34637904994347) (lf 123156577386536) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 6125057700878335901710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 101159230996536) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190347636870) (lf 3359103) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7717969971) (lf 9372026955618059157562) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078771788) (lf 81368021696532) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856716849) (lf 9445804952201567518828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14765211796) (lf 139650460008506) (lf 14765211796) (lf 14765211796)) (node (lf 106115288719529) (lf 1153037514090479652) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 8560226089090658467876) (lf 15101272277) (lf 15101272277)) (lf 16577880247)) (node (node (lf 101716168335525) (lf 9371702681051725103134) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362543153) (lf 6493992579054663139336) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 1062942977796046890) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 9740205152082650513412) (lf 3408215) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123585063) (lf 8264961095818015064110) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 7674611224670521081870) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 9445669815625443835960) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876933) (lf 131951596797976) (lf 10268876933) (lf 10268876933)) (node (lf 7852236851) (lf 112163608428616) (lf 7852236851) (lf 7852236851)) (node (lf 696403) (lf 8560036937906308562980) (lf 696403) (lf 696403)) (lf 132507192107185)) (node (node (lf 10773348923201055662084) (lf 131955086458956) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 94905178124557991190806554) (lf 1004417077924724784) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 792724797909237798) (lf 2056415) (lf 2056415)) (lf 13872528067960540692536)) (node (node (lf 128105521225897) (lf 100066161770526) (lf 128105521225897) (lf 128105521225897)) (node (lf 11953940565911115702276) (lf 8781397851398063046664) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547813) (lf 9445831937515448074282) (lf 16443547813) (lf 16443547813)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 131951999451166) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729259987013) (lf 8707691939896383438856) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1062946276330946608) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 3178861) (lf 1400971) (lf 1400971)) (node (lf 62125695688745) (lf 8264979114614571089974) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 1071934784022233102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 1153029265336860732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677893641) (lf 113260972589096) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680295) (lf 1004399483054063624) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 8781442902787499622436) (lf 729159) (lf 729159)) (lf 9445818464106941382832)) (node (node (lf 127005875298439) (lf 6420241640352802766872) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356146207) (lf 130856044576828) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 8707745999584586399782) (lf 778319) (lf 778319)) (lf 141304358953199))) (node (node (node (lf 1220741) (lf 3244351) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 8265006128515753967656) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 8707800026287440527368) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 936846584397135922) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849705) (lf 139650191573046) (lf 132503030849705) (lf 132503030849705)) (node (lf 1712209) (lf 9445498659048394145812) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 1062957271447273534) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3959676955) (lf 131953073193006) (lf 3959676955) (lf 3959676955)) (node (lf 1515577) (lf 950352990869733412) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 90164114718756) (lf 1630359) (lf 1630359)) (lf 16443654372)) (node (node (lf 57727112241161) (lf 131951596797976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 639585917903945736) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 828755793951522858) (lf 876645) (lf 876645)) (lf 141304358904001))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 139649252048936) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 738668408241160206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1062950674377441336) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 112163071557696) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573321) (lf 1062930883168141332) (lf 123709085573321) (lf 123709085573321)) (lf 70926084186161)) (node (node (lf 86441664369572064459407374) (lf 123158187999296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 122606687060006) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 8781695104366632828964) (lf 15101272217) (lf 15101272217)) (lf 1144050111280365750)) (node (node (lf 97318121824393) (lf 6715398556030482104350) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228421268288241712) (lf 7674584199774221926408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 882798990016888874) (lf 7315693605) (lf 7315693605)) (lf 3227913))) (node (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285802504260) (lf 6567833601843698991118) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8855504637150434525356) (lf 8781713129760258621496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954846693886673028) (lf 100066161770526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094107685) (lf 9372026963314640552008) (lf 4094107685) (lf 4094107685)) (node (lf 1728659) (lf 6494019616045590200356) (lf 1728659) (lf 1728659)) (lf 141303419363505)) (node (node (lf 1026915284316102788) (lf 131955220676686) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 137451504287914) (lf 1098994319367241776) (lf 137451504287914) (lf 137451504287914)) (node (lf 1728667) (lf 8707655927592038826022) (lf 1728667) (lf 1728667)) (lf 17114816755)) (node (node (lf 8560118009301034123428) (lf 8855274911780210950174) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111478853765) (lf 7674611221371986198536) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 828759092486406192) (lf 7449944167) (lf 7449944167)) (lf 3195173)))) (node (node (node (node (lf 80273610948740) (lf 3326257) (lf 80273610948740) (lf 80273610948740)) (node (lf 1417261) (lf 6862972514117985091624) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 936823494652952584) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 8707908134668730171440) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 9371810780636921724982) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967755) (lf 8781713106670514438158) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 1098992666072973372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84628054252196339615170568) (lf 139649252048936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407757334) (lf 950373879711924232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 801730897652367396) (lf 1777875) (lf 1777875)) (lf 16577896691)) (node (node (lf 1035927981128999046) (lf 8264979098121896673304) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 34638576148511) (lf 140746079068220) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 9003056034351061729318) (lf 1827023) (lf 1827023)) (lf 1153061708850118878))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 7527172394363048755240) (lf 15906218155) (lf 15906218155)) (node (lf 114912455598217) (lf 8707908112678497615880) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1098976173398392882) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 3424633) (lf 96217938911371) (lf 96217938911371)) (node (lf 132504104607917) (lf 8855337977568157040698) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 9002803822876323872788) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084202605) (lf 1099008059235991614) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1532059) (lf 116560447045686) (lf 1532059) (lf 1532059)) (node (lf 4362543159) (lf 116009483075620) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1062939679261163556) (lf 6510288981) (lf 6510288981)) (lf 16443539668)) (node (node (lf 31338833158153) (lf 7084306415907579953182) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356228145) (lf 8781289765007005958152) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 8560118005998136262698) (lf 1925349) (lf 1925349)) (lf 141304291786944))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 8264925065921484406828) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181295691) (lf 8781388847497343172622) (lf 7181295691) (lf 7181295691)) (node (lf 62129722466349) (lf 1044936275599540280) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013756563) (lf 92369177608216) (lf 12013756563) (lf 12013756563)) (node (lf 133053390676114) (lf 116561118134336) (lf 133053390676114) (lf 133053390676114)) (node (lf 132505178579145) (lf 1044916484390240276) (lf 132505178579145) (lf 132505178579145)) (lf 62129454063665)) (node (node (lf 999886538786652302) (lf 112163608428616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495894168) (lf 950357389318963242) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007709) (lf 9003074047650059616292) (lf 1007709) (lf 1007709)) (lf 8658001977)) (node (node (lf 128104447402121) (lf 8264925058224903012382) (lf 128104447402121) (lf 128104447402121)) (node (lf 17181450424) (lf 9445471630853560107016) (lf 17181450424) (lf 17181450424)) (node (lf 15906709733) (lf 9002893906963499352106) (lf 15906709733) (lf 15906709733)) (lf 3162383))) (node (node (node (lf 110511187370117) (lf 3473761) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221903) (lf 105564793733166) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480331) (lf 8781442890692871716878) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 107756703432764) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 7852204069) (lf 131955220676686) (lf 7852204069) (lf 7852204069)) (node (lf 102762089264516544363790356) (lf 7674611236765148987428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507057856689)) (node (node (lf 30239724216359) (lf 131956428636256) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575931) (lf 1062965522885083192) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956932425629850) (lf 7674674288259443916838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16846250171)) (node (node (lf 32438747504683) (lf 8855301933377975222302) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026937276696404100) (lf 9002776794681489833992) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 9002839867066505691184) (lf 7449927719) (lf 7449927719)) (lf 3162407)))) (node (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 6863008542915004121128) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 1098953083654209544) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 9003074054247129382960) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1679499) (lf 3285391) (lf 1679499) (lf 1679499)) (node (lf 11216124826914795126824) (lf 112162400469046) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 131405532717255) (lf 738671706776043540) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 1099005860212703292) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 101715094446217) (lf 113261241024556) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1062924286098661384) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 828752495416639524) (lf 1777815) (lf 1777815)) (lf 16846315699)) (node (node (lf 31338833174565) (lf 7822320290746845429784) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705567) (lf 1099005866588143720) (lf 69823216705567) (lf 69823216705567)) (node (lf 8657838161) (lf 792726996932493354) (lf 8657838161) (lf 8657838161)) (lf 8658083937))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 15906218149) (lf 8855355982071061905448) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 8781713103371979554824) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 1098976173398409266) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198697607) (lf 3539321) (lf 113811198697607) (lf 113811198697607)) (node (lf 1080969475564880044) (lf 116560715481146) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 9445534687845413175316) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 9445795929609149972560) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 139650191573046) (lf 12550627475) (lf 12550627475)) (node (lf 466985) (lf 1044957720103157796) (lf 466985) (lf 466985)) (node (lf 6510288969) (lf 1044925280483262500) (lf 6510288969) (lf 6510288969)) (lf 8523800691)) (node (node (lf 57728186064937) (lf 7822176178857304195102) (lf 57728186064937) (lf 57728186064937)) (node (lf 70922862583857) (lf 7674512142180183867400) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990891) (lf 93462649602090) (lf 1990891) (lf 1990891)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 131952938975276) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 8707610878401625505806) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 8707746009480191049784) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5704458261) (lf 109961363914776) (lf 5704458261) (lf 5704458261)) (node (lf 3825623061) (lf 131954281152576) (lf 3825623061) (lf 3825623061)) (node (lf 1080978823360118984) (lf 6789149506826970382372) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 111225898279994892218925104)) (node (node (lf 6510092313) (lf 1638472) (lf 6510092313) (lf 6510092313)) (node (lf 34638710399019) (lf 1098994318964588586) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 6494019617145101828134) (lf 1810643) (lf 1810643)) (lf 13872528069060857757752)) (node (node (lf 101716168319113) (lf 7084369466302363254814) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 747672309095251976) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 9445777894319919530026) (lf 16443613413) (lf 16443613413)) (lf 3293455))) (node (node (node (lf 900812293645844612) (lf 3195235) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 112161863598126) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513101) (lf 8707691943194918322190) (lf 15906513101) (lf 15906513101)) (node (lf 69826438324303) (lf 130849266188348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282175639) (lf 131951999451166) (lf 12282175639) (lf 12282175639)) (node (lf 7852236821) (lf 9372026969911710318676) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206597) (lf 9002776810074652622884) (lf 134705007206597) (lf 134705007206597)) (lf 141303419314385)) (node (node (lf 10847144912192706764806) (lf 7379409281792660979736) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1423172670715281452) (lf 122608700391484) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6241820749) (lf 91263626346534) (lf 6241820749) (lf 6241820749)) (lf 69827243663423)) (node (node (lf 10994736881380318601226) (lf 8265042151815214858270) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 13893181639) (lf 8560081958509419560968) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 936845484885508144) (lf 16577798375) (lf 16577798375)) (lf 3309863))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3309867) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102816082649227) (lf 116558836432926) (lf 102816082649227) (lf 102816082649227)) (node (lf 15503777927) (lf 828737102388068360) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1153018270220517424) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3228009) (lf 5033287691) (lf 5033287691)) (node (lf 1071953480082833550) (lf 139649654702126) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707854109071898132676) (lf 1062927584633257998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 1062957271447273532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282159239) (lf 105564391079976) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930803) (lf 139654083887216) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 7674638258362913259556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445818464107210014896)) (node (node (lf 127004935774343) (lf 7379454317788934766616) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356211759) (lf 129756532932668) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810645) (lf 1071947978161750054) (lf 1810645) (lf 1810645)) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3195197) (lf 10000343173) (lf 10000343173)) (node (lf 59927477755949) (lf 9371765736944066543656) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485861384) (lf 7674728314962298044424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 9002839868166017318962) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 9371954895824997842998) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297806) (lf 6789167512429386874900) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 1099009158747635772) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972878684850667668) (lf 109962840309806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1107986675685277846) (lf 950356287928270862) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023647) (lf 8781478931584518651940) (lf 2023647) (lf 2023647)) (lf 7852564565)) (node (node (lf 57727649128487) (lf 8265096191712208519192) (lf 57727649128487) (lf 57727649128487)) (node (lf 96111964126363120197550110) (lf 6051171642093026263048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564942032) (lf 9445525692740786323498) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8657838145))) (node (node (node (lf 4765048839) (lf 3424585) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349391) (lf 9371954888128416448552) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 6272631653468280750094) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 882806686598266936) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354310794) (lf 3383707) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 63225878470707) (lf 139650460008506) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858317001) (lf 882786895388966932) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084186217) (lf 9445831973799331790956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 1153044111160246308) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 8707800041680603316260) (lf 14564368585) (lf 14564368585)) (lf 17114783975)) (node (node (lf 92919941079177) (lf 6420241643651337650206) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862534705) (lf 6789140484234552836104) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 1071950177185005610) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 9371765740242601426990) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458500) (lf 8560054940210190172174) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507057823917) (lf 8707908139066776682552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295441557) (lf 1245208) (lf 14295441557) (lf 14295441557)) (node (lf 3422855189) (lf 8855392028460266979400) (lf 3422855189) (lf 3422855189)) (node (lf 942163) (lf 8707610890496253411364) (lf 942163) (lf 942163)) (lf 132507192074449)) (node (node (lf 125905692598437) (lf 1671244) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 1044957720908464176) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 7231916401692590342182) (lf 1826971) (lf 1826971)) (lf 2056315)) (node (node (lf 128104984289417) (lf 9371765731446508404766) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747322053) (lf 6789167505832317108232) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 801737494722134064) (lf 15369543845) (lf 15369543845)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 9372026940224896368670) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 9445561702846107680776) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 1098975073886781488) (lf 7584161865) (lf 7584161865))) (node (node (lf 1663115) (lf 3195245) (lf 1663115) (lf 1663115)) (node (lf 62126769446959) (lf 102266795671606) (lf 62126769446959) (lf 62126769446959)) (node (lf 100948774286038799349235726) (lf 9002893891570336563214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 1044949469739221052) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3825410069) (lf 123156577386536) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 116007604027400) (lf 34638307581975) (lf 34638307581975)) (node (lf 974937) (lf 9002803831672416895012) (lf 974937) (lf 974937)) (lf 9445818463007429755056)) (node (node (lf 819750800968704134) (lf 94568200896536) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823350956079) (lf 134154579509308) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 8560226090190170095654) (lf 1040479) (lf 1040479)) (lf 9445881521099734106334))) (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 8855301938875533361192) (lf 11879686315) (lf 11879686315)) (node (lf 114912455614601) (lf 8781587002582412951560) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 1044932977064640562) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132504104607919) (lf 8855301948771138011194) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523156041) (lf 792714902304587796) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762097385646) (lf 1062963868517138494) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302683) (lf 1425454) (lf 1302683) (lf 1302683)) (node (lf 3825655849) (lf 1004396186398179364) (lf 3825655849) (lf 3825655849)) (node (lf 2023575) (lf 882795691481989156) (lf 2023575) (lf 2023575)) (lf 16443654356)) (node (node (lf 31339370061861) (lf 139648178307096) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260913) (lf 639585918038163464) (lf 35738356260913) (lf 35738356260913)) (node (lf 876647) (lf 828755794085740586) (lf 876647) (lf 876647)) (lf 141304358772929))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 7379481350381815316524) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 7674584203072756809742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1071957873766400056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 102266796662930) (lf 8855365002464456196160) (lf 102266796662930) (lf 102266796662930)) (node (lf 132505178595529) (lf 1071938082557100052) (lf 132505178595529) (lf 132505178595529)) (lf 62129722499121)) (node (node (lf 122056462254230) (lf 131954281152576) (lf 122056462254230) (lf 122056462254230)) (node (lf 105565532897448) (lf 1044957720237375526) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564270233) (lf 9003056033251550101540) (lf 14564270233) (lf 14564270233)) (lf 8658018421)) (node (node (lf 128104984289447) (lf 6862972508620426952734) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695665) (lf 8560027915313891016712) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 936842186350641194) (lf 7852564549) (lf 7852564549)) (lf 3260681))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221931) (lf 9371783754641110941742) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432139) (lf 6789194530728616263694) (lf 14027432139) (lf 14027432139)) (node (lf 1080994218401956012) (lf 9003074058645175894072) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 102265185058846) (lf 1237015) (lf 1237015)) (node (lf 4094107669) (lf 139651399532616) (lf 4094107669) (lf 4094107669)) (node (lf 1744981) (lf 6789167521225479897124) (lf 1744981) (lf 1744981)) (lf 132507191877809)) (node (node (lf 125355601207428) (lf 1687630) (lf 125355601207428) (lf 125355601207428)) (node (lf 137451504287898) (lf 1098994319501459506) (lf 137451504287898) (lf 137451504287898)) (node (lf 2056395) (lf 801731997163995174) (lf 2056395) (lf 2056395)) (lf 17114816747)) (node (node (lf 8560081976655523119240) (lf 102265185058846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 8560054936911655288840) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 828759092620623920) (lf 7986815079) (lf 7986815079)) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8855220874082240544808) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1044909887320457224) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 8781695110963702595632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3162479) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 8855337975369133785142) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858300559) (lf 9445795893325266255886) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058031) (lf 1153035862406725692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 1004417075240370184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827033) (lf 8781451909986754379812) (lf 1827033) (lf 1827033)) (lf 16846332147)) (node (node (lf 1035927981531652230) (lf 102264782405656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69823216705591) (lf 140752454680636) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 8781713119864653971494) (lf 2089183) (lf 2089183)) (lf 1148555360443678942))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 109962437656616) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906181) (lf 8781695088973470040072) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 1153019369732145202) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607913) (lf 109963645616186) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434569) (lf 6789203541226405904404) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1153051255569743934) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 123157516910646) (lf 10671579283) (lf 10671579283)) (node (lf 3825655849) (lf 122606552842276) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 1071946878650122276) (lf 5973385289) (lf 5973385289)) (lf 974963)) (node (node (lf 57728185999397) (lf 7379454321087469649950) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592313) (lf 9002650693891923230728) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 8707691958588081111082) (lf 1990885) (lf 1990885)) (lf 141304291655872))) (node (node (node (lf 11208417415) (lf 3244369) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 9371729710346070769708) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 9445471634152094990350) (lf 13893214411) (lf 13893214411)) (node (lf 13429734148749317144652) (lf 1062950674377457720) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7748434236364146507923) (lf 95667712540696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376620322962) (lf 8855446067257749012544) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 132506252353741) (lf 9445669795834234535956) (lf 132506252353741) (lf 132506252353741)) (lf 111225898279995991999184944)) (node (node (lf 4362330137) (lf 113263120072776) (lf 4362330137) (lf 4362330137)) (node (lf 105565532782744) (lf 116009885728810) (lf 105565532782744) (lf 105565532782744)) (node (lf 761883) (lf 9445795905419894161444) (lf 761883) (lf 761883)) (lf 7852597305)) (node (node (lf 101716705222821) (lf 95668115193886) (lf 101716705222821) (lf 101716705222821)) (node (lf 17181450416) (lf 6272640657369000624136) (lf 17181450416) (lf 17181450416)) (node (lf 16443580645) (lf 8707800044979138199594) (lf 16443580645) (lf 16443580645)) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218744414351) (lf 109962840309806) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 9002803819577788989454) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 114354578505788) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893331) (lf 113260301500446) (lf 10268893331) (lf 10268893331)) (node (lf 7852204053) (lf 139651802185806) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632852) (lf 8560054952304818077732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419347153)) (node (node (lf 10846928735012546469894) (lf 1835104) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 35738222026797) (lf 1071972722139840568) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 8560118003799113007142) (lf 1810525) (lf 1810525)) (lf 1144052310303654074)) (node (node (lf 10994520702001000833034) (lf 105563719991326) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1026937276964839556) (lf 9445498652451324379144) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798631) (lf 9445561724836340236336) (lf 7986798631) (lf 7986798631)) (lf 3211559)))) (node (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 7084369471799921393704) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 1152996279987961864) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 9445795912016963928112) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1417349) (lf 3309935) (lf 1417349) (lf 1417349)) (node (lf 11216124835161333678124) (lf 113261912113206) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 113813078204559) (lf 9002749779680795328532) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 1153049056546455612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007061) (lf 131952938975276) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 1098994316682887176) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 828752495550857252) (lf 1728711) (lf 1728711)) (lf 9224480056519836713138)) (node (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638307647519) (lf 1099008065611399276) (lf 34638307647519) (lf 34638307647519)) (node (lf 106390194929471084095537232) (lf 7674638261661448142890) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 8658083905))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693907620) (lf 8855364989270316662824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311039013001) (lf 9003074032256896827400) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 9002893911361545863218) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080969475564880040) (lf 123157785346106) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 62128917192781) (lf 828743699323617300) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 9445831958406169002064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 105565599039546) (lf 12550627467) (lf 12550627467)) (node (lf 466969) (lf 1062965521542905892) (lf 466969) (lf 466969)) (node (lf 794713) (lf 1062939679261179940) (lf 794713) (lf 794713)) (lf 7986896951)) (node (node (lf 57727649128457) (lf 8264898036627138740254) (lf 57727649128457) (lf 57727649128457)) (node (lf 8657575999) (lf 8707529810309797806088) (lf 8657575999) (lf 8657575999)) (node (lf 133056612319460) (lf 882798990016872490) (lf 133056612319460) (lf 133056612319460)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 139649520484396) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 6494019603950962294798) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148748914294828) (lf 9445615772429915291704) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10182981044251920580612) (lf 112160387203096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7852204083) (lf 9372026958916594040896) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898670284) (lf 747687702123823140) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192107241)) (node (node (lf 158333969612824) (lf 139651399532616) (lf 158333969612824) (lf 158333969612824)) (node (lf 33539064487979) (lf 116010288382000) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 6789167522324991524902) (lf 1810635) (lf 1810635)) (lf 13872528069060857626680)) (node (node (lf 128105521160357) (lf 7822239229252087496734) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412161093) (lf 7674593206973476683784) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8781713122063677227050) (lf 15906676933) (lf 15906676933)) (lf 3178773))) (node (node (node (lf 900812294652502150) (lf 3228003) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 792729753094504590) (lf 113261375242286) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130306960629957) (lf 9445561706144642564110) (lf 130306960629957) (lf 130306960629957)) (node (lf 61030076637231) (lf 134148203724860) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10671546515) (lf 1294366) (lf 10671546515) (lf 10671546515)) (node (lf 7852040213) (lf 139652204838996) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 9445498667844487168036) (lf 134704470204565) (lf 134704470204565)) (lf 141303419314353)) (node (node (lf 10847144912193109417990) (lf 86871619387416) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 35738356244535) (lf 122609505796156) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 882796790993616934) (lf 15101305045) (lf 15101305045)) (lf 69826975227967)) (node (node (lf 102816082665643) (lf 8855337962174994251806) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503794375) (lf 8707655911099364409352) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1044931877553012784) (lf 15638257863) (lf 15638257863)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p32153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34478a4f9f846a08427cec2c5179a0c1418b8bdf033605e2069c31901a60b4a7cdc5d9069e0d5c18c831b023e3c2429885ff0c593d0e2eb8f429f33151c2984f978bae18aa7cac6df0c553e4e02c81949dfb00d477e4f91858a2f3460a8f1505c20bec6018c31062e3e3e38c8ec89f1b02240604f8b9022221e4578886827f04fc09e80149f13176c7a64f87918e22c27c2c8050f863c5a7c1c27700a6083c2dc81969f03094c14d4f7f8fea22fc40682989e831924049827b1e813df632585749ef722bc4484f79842a3d327bbcf6b05411f9624183f688ff173c27883e488e311fc23885748f8f1f1c3f24f758bb605ba7b6c0590a613d8632c829b1ebf3cb44474f3f80a6064a796c8c1101d0b1679f8f4f1e7e0b146188c151e5a0bf45f68bbd1d9e0b141ac8f53811a084279fc2c504622fb460a8f2d86ba308244ac0d11e5d1f163e288948f7f22fc3fa45c984623d52162c2c50b921ef610a8f548b930b142e485e102de00cc60a8bbd05fa0b8c6188f431805172616287bf058a209c6188f5504622fb461685c91e5a2fec2ed8c2b0d963b944468f6d0f7a20047af4f13806e179c0b748278bca1efe017816e858b1efc6018f3f1eea08c47ba882703be30ac0e28bdf0be63c4c3df8c0317da3d841628f77185a170c7a94f77847a3dd601787bf180605c42f28c3105ca30523e1c7c30ff13d4e7b48637101222062d887c51101209e10a8f2d17f600bc0b885e1104e30b2789c7bf18063cb47a98f13038a3cfe79f8c089ea709047968bfb1e7e30240e28bdf049e09346178bb10c92024c7a0c231041d1fa644e87e89e7f0b6460a47bf9e5a2fec7a98bbd00663cfc76781710bb617846158c2d0d963d0441387bf04823db41078093184209445d84827844e30523dfc1990536203c3df882706fa30527b4c63703f13d067968bfb182a0ebc6104f3f9ea62ef4068803303323cb47b48bed1e7e3d0460481c503be3d845ef8f1318560c147af85f31d92200c3b987bf0fee05ec01c8015027e0dc27a0cf53177a3dd476487191e813dd679f816705963054178872d18613dce3348f718c7e19042ba4f5f842a3d7a7b7c63d0d513db65f68f6d17f53cfe7b48f53177a034479782cf18620c147b08f3f18113db61228c209ec32fb410a81991e5a3d827b4cf53177a03447968bfb182a3da479782cf18620bc4604834518420ebc5584f69846630b460a8167042a034401981991e5a2fec0ff8203040a30841d78f690e320054618803905e230240e281df17be30ac12585f30d9605ec14d8f6b8fea22fc4064f699e5a2fec60a8c21075e3b247b48c3105e230240e2834517be092c53a4f699d9203440198f69031b16fc00a818d0b7e00543a5810706513da676480d100662c5458b831906360d2407684fb0a6216fc20380149ea73d4c7a685e518620bf460a4f6790021ef47b2c80d05393d8e2f2871902e200341694f5382ce305417e8f529ec307140ef8bdf1e2630ac2f981790fee1efc4018f5f83f218dc11e8c2c9ea730c47a1c7190e593cb611b8f2d18123d0c5de82f71ea53d7646088029eaf070c7ab4f3d838609ac7ad816d0b6616d479e4f5b8012002c0c98f598b72083a7abc2371eab00bc0b44f539e9e30c2790c2571e422fb27a8c13506dd3c86120826504c63c827a7c5e51e9b00bc0b84f4b806e179c1f94f49806e179c1fa4f478bb605aa7a2c8bf10013d0e01982371e5a30240b885e51e8330c479fc2f118293cf60c9800f041d3cee28e83289e73004420080ed1e6f153c2264f358a8e3cce2c385049e6322bc41e4f2f8e320b52796c02f03ae05a2795c0370bce05b2794c8910fdf22bc3f74f278c9a02641084f258c8619c2791c8050c7221fe3e1887f0b613c865d88c2f01263c7e324820e9e3b196c78dc801117e223278cc2cf05a200342db81708ce715fc2a285a28cdf19bc2da86729e2f010c12c817a819317ec31340c7818e003c0644f15979a305417c8bbc97e73c545f984bd095e25b278acbf312b612cc4ab4c25826204d416a4bf392c2259425b8954976b00fc2f9817a975f02642ba4ba98e3227fe2eb872a84bb27fc5d48bb504ba2fca5d4c26904be2ea24ffcbeb175e09846124833916a22dc41949c1938226dc30889fe909322a44244f1397be2fec1218bec9383185430789c08c631bf4317c6310b6618ba788c703057d3c3e2c984e90a8a14c2786c1a703362f3a785c5930992115c2524eef8b2a3bba784c437085614c2783c6490d553c16325820e9e0719143534f018eea1dcc2df4eff9dc20554227c13900291126227851908913bf627f85e307ed191e2f381708c8b191c32285749df704c409980149df3153c0944ef790e63bd6461885c88cf11442334ef388be12aa3c4c5970a621e242ba4ef18b2a0ff422b84c709493bbe1fe84a89ddb1dc43c94eeb8b26134c2c085a09dd3115c2434ee78ee21abe38e82d48d5b1924109436d8d5e16e4356412b8416083c09a864b0c9a15d2091c12b0a3a048a1b5c36d0ae60daa772c6370cb13b8e2f686390d0d3b8607f813702a93b7e13e81969dbb175c3134edb8276053a76cc2c306253b5e07980dd02293b562a183390ebd154635e86b71d31142e272850b0aa213da769c12f029d3b46045808f0ae93b3e2da8ecd806605c2765c25f06ba07e2764c0d105a5) (ReplayFast.packedGroup 6 0x2062803c59901f23b4a7e2c5871f89401634f8ffea007022400a4f878ebe3e1c40c50019f9222c2431c8c710c6144a7ffc7430e8e16fa7fec5971fc214bc3c84f3389d23cca41bc59309b2152c2d04835906e20d27fdc8cd10ab22a442a4ed98e760ccc76c4ff98a82183c3b14fbf9e023efa7fbc12f1f9d3fd629e84c10b3d3fce27585749f7f0dbc1b882cb1f7d3fc6300862a9fdf3b4400a4fed816a005276dc5991db53fae293852f1db517ae27485ea9fd30bec68d4fe78626207645b881c9fcb1a642514fe38b2e1e442b9814e9fc3165c7694fdf8ede1db42df4fdd84c2380a7edc5970ee21e5a282c4e90a0914061f385009fb317543354fd789d2140243bc87910ed02062cb869b0f2901fe03f800901013e562fd85d51f293f5634f86a30b7d3f4e34686930b7d3f4619883129f9f1664082814e9f9b160c0a24821906e20827e5c643041d3f2646388c49f8f04ec2cc8edb06de03fc08282d29f8b039c0a24fc38b1e1d041d187829f7f08242df4fb983160caa7d5c0e501c2005242ec3fd08990c061618300884f109c422c85d118621127d0c1051db53e7e2fd878e9f3703f409347e790f21f9a7c9c0f91db519ce2c98672827304e40a74f91804605927b4c5470b0e140a796c58507ce140a790c08d1e3f09e478f4f1580ca1fd63fa88bf0f913c2630486070a6130ce32486a898631dc43a48790985f1c642df4c2d8c123e4a06ac5bd01aa0b52615c5b9184301340c94c0991761f8e43c87e28da70ef4369829a980718045f6c5d50c512f7e2d585ad0d092f362eb8628977b08543354bb18b761cb258bc77b0d761a123fcc7f90ef622bc44d8684858b16f439640d3982a034c60182c505c22f3258ac643011a3e7a52bcf2d0fd90df618485f506f9272e30089ca812f025c2ba40d3858a2f340698c0905da305252ac5bd0cd5272e0298196938f1bd42ea8601039e18a24c6c63904c202140fd482b84e218040e78f3e904b03040288530900703441674801810a09640fd45eb8afe1412238cf090c4d0df60ce826502f1034e06984710bd62c547d08bbd075a305418b8bdf060a0d641be822f17d90df66108801117e20941be45eb962a2c5c7d08bbd0632034c2388edb079e30cc1a383ad182a0c5c5ef8c21060a0d6479089cb17da26342f58803118220ac1d383a902961dec5d88275185d26364c689c702b229542c185a693973e8418b8bdf18423c8458a8b17177a0c6406984711db60f3c619831b06d21e444e5814b176209b46138a570c9230aa4e5c9c7139609bc615c77b185d309e0498fb8962b034c2388c15177a0b145e68b15162e0854114821d185a2fb4046864306ce0da41078fb1055e19ba238c2c51e2a034c7b4823b1ed230545de82c5179a2c5458b8c31184e11c45f6821d162e2c540698bbd1ed230c4613847117da3e8418b8bdf18423c8460a830506b2200445f87eb1f563e4461581e51f353eae00181f71006120c460882b1f7d11c62ef836706d2190c238867098633da460a8fa1062e2f7c6108bbd05960c1406982c5179a0f742e980231f862fb410e8c310fd622fc400c7f510023eaa618cc15058a2f340b28f9105f606646158c310dea17547e345eb858a2f3410e85eb03ee30bc042827517613f0e7b48bbd162a2c5c1b383691f6200b47e04f69985a30541628bcd04523e8418b8bdf18422ef41ac80d31f8a22bc4028fc3045e2fb412b8f689f8f1cc4314862f09f617fc2234fc59f420c5c5ef8bbd01a61fe460a82c5179a08a4610830506b23f0c1178bed1f56200445f882507620df27e1c2c5179a08a461083b1122d3f0604680a49f7f00b4052808917620ec40a583a69f7b1c641694fbb8e3a0b4a41fc86f107d3ee6136820e9f6f1efc3f54f91858a2f342e38f909f5b16dc1694f9182ca3e447d64fb58b6e16f43384fb188ea12142ba4fad83422f7a7a1c5dd0e592ef61628bcd182a2ef46158f431f613b2e2eb872c977b0b1476582c5179a171c60a8c211f5a0c1418b8bdf0be606845de87eb117e1fd44008fb502fa3eac0218bed01262ec25dec2c5179a2ef40b24fb58fea20040bc8fab048209945f686ad185d3ece3bd8ae0977b0b145e6801f177a03447978c151f630bec6184faf88e615d27d6c0d3058a2f347d68bed043a30527d6cc15058a2f341148c2d011a190c7d34fab84ae0d740fc81f70b5e00140bf4fa98c6e19727d3c22f04213e9635988289f47100400a4bfb89e20f8a069cbfb058a2f34069819b17be066418b81b3185618040ca805700b2004458a8b1705a616dc38d853106a6153c31640d39f22034a7cec01105a53b2e5e682d1059e1c640688c3105fe2ef22f5c6391d95034e5fd8bdf01a6092c61040d397f617ac45f87eb182a0b145e6822305f630c438c80d3185a17340b28f150046309c2f184ff0e61034e38c80d3058a2f3458a8b170bba3e740b28f150ba6171c7648c2718560c6c01a84ff1e120fd27cec5dd058a2f3400b8023003e309c5de84ff0fc917ae5ef8bfb0bd63e82414c6350cb117ae41488010fea0b145e683051f3a05dc2f585ab0b5e17d46108001000a010c6178bb11f4605940fd87ed17da2304324827b0126203c1098359182a0ebc14d83a90d621de43544fa3858a3e8c5e64fa19f420b4c38c8c31058a2f3417d8c149f47088c60a4fa1858a)) (q (ReplayFast.packedGroup 6 0x13942a18799065a1e743cd853b09ee13e42ab857d21ee2afc5618ab921f3135c2d350f78b1e1cec19682c3072e43cc40d881f1032207440b88230e26219445888cb1c6a0c0c1b287610f0e0de42e986390be2222c44087f2a1eb2afc4528ab88a77163c39d80f309ca150c42d88611dea206443187c7116614ec3b0841321e62afc5618837156d43ce1cb8ed8a1e31ca44b8504b8ae6412a877c51d029d43b64c989af132e1cec29c872920853f9e4d48aa315fe2af4079873b206a0e5c1618fe7119543ae7ae880ea087410c81a50c780ee0d2407e8ef89ed304d486343ed87da03ac7b450e98f8a196a873c69b0f2543961658732a1c7024c00a4f8381263e0a870c40f10c5437e268869d0e194376046820ea1b71a7486cc4cb094d435e0269040a1ab0b4c009800d0149434e15b83d2a1a31a6c77650cf881a1d82866c5190945432e1038189002943267ef878ea18f1dc41b750c584e61aaa861c20906e143067ef8790a17f00240ca50bd90821fca85dc54d109d42e62ef83f2a16f1024298484f8b0640c2233c57d08ce213c27950b590ce232a859c5d717623b72858c7170e5942be07d807ca15b0ff425150ab81fa04a2854c06d01f60492853c611067a1d92852c0770245428e28d852f024902ee01883f0816b02d405d80149dbf014c76f50a18b123bec0a24ee989963ba238fc2cb0e3d427e22b84aaa13b179c1fb509b81f2054a84cc52f0251425e07c8128a12b03ec82850938a4215d2848c52b095513d619f875e884f0f7c2be842709e9423e80d84f6a11b19d43c0508b81e60cc408a508980620fca843c71d1d91421604480a4a10714bc0a75065899e4192840c5830a96168a0c2c1850e96182a83fc02b00f541f63a48796a0f7012403d50798ee21e4283bc48700620fd283ac20706e141ce76880a4a0e3144c4248424a0df16fc22ec45d0d1e128a836c6350b86185c32d900190f622127e1cfc320023b52835c13b02a941a6013807a908b21142795067804a0294007807a894319142508460a0670ce4819506587fa1292831c09d0029123e1fd848ea0c321a4442505f8bba19aa82ec52d094904060838100909f213c42f4ef78af21ca477b505b81fe005282cc5e307e5415e80684f28e6b115c251472f8e6a16dc39750378b06168a811c16514ae0a8a810c5c702c93bde2c58ef709ed3f9607f80d69f4b18140cb4f398c8a1aaa786c76b0f053bfe2ec83f29daf06041944bb58eb614442104b1788a21232461c67907421e12460c181064522fe013802b0a0522de08388b5809e14c2080c101002922be3cd9020915b002479c48a98b323bfa450c5ed162d191e01786468a7714ec76b489d85fa40da44bc4cf1fc9223e14890229117174c7c8487d8b863e9243cc1a51e19167e0d68bb489f3139427c448f8b1a123a27bc4e509ed13ce27284f28b17162c2cf47838b1e1e0a0a6c59102991e062c787808f0f163c3c3448d8b1a1232248c58d0921219643c8864909721e44254007915e001a3e6c8af0f9921a646088689077230441d47ed91821fb243dc8c1111d213e454884e90cf22dc433486f916e22d2389c8c30e25156e461855a909b230c42648179186205a405c8c3101520c641888a090db20c444548419062210242cc86f10b11f7643787dc8fa321bc3e8482f913a20ba2d8c8bf0b6121ae45f88968fab22fc3ea4713915a1c4a2d8c87b0b6121a643e85b08ab721b42ad451390d2144a433c8670a25219643585128f83219428940078f82001a82ac5f302f93fd62c58ff48a03151c2c28500a0a703e40a747858b1e1e1276ac73b1da93e7e2cb8f9e8273166409c4f6989d23da223fc02108fd3bb62cb8eec9de71654779471f89d61c7a06bc4ed01ad169e2c985a68b47164c2d145a18b261682284c4e90a11140e27485028a0f13a428344a58b2a12922d4c5930b51129e2ca84a68947165425144a98b2a12a2255c59509551e5e2cb87968f1f165c3c747938b2e1e4a0a9c59902a5053e2cc814e8f23165c3c847958b2e1e52452c54b11493cf61168f3c9dd7152c7754ee18b323b82828c0151f5603dc092504f8b0616962c9854b0b4941362c185930a9613642d141558b320552769c5991da5412e2b08144a0930ffc2985047802203b2822c13b02a316640a85043a0021d7a81ec597207941060128078a07f16ec314503d820a3b4a7cfc7471f3d40ee2978126a07316541fe8530a06f0bdc17f8d1c9ef706b466f48c7886214c2452c593118d20f67bd883c908f229442348c78b02134c2d1483390660f32462c7631162231c2c788c50f0540d63b5858f072e1d043c150338e761d8a27ac4e509e940c62c985a4a05f0fec21248a5916e2292618c597186140b60e08bd4a057048c09280fd069d3f961fe8fe4a05314b409250278ec619dc80fd01f117140962c9854d0b492f9661b8bd303422f92428c8c710a1408e14b891ea043163c39c86790db61e147e488a28a0313a42804f2d89d23cb280fc6db114f22a44534f938b323e4a18ac175062940762678eeea03740343af501988ae15d280bc69b0f753026604875e864b09ac191c3230a5e0c9280ac7ad07a9404e07380fd0a92049a808c5610ac60dba7d0c5991f41403e24d80c6a01b3bd4459500b8e521d7a79ac4e91e69208e4618822a01300940524819918e) (ReplayFast.packedGroup 6 0xdaa227c0ff02a60544081844ea1f73ffc3ca50f98b0e3b4c07f812f0a3a040c0a88503011200c400a50f5805e443a879c089018943b67ef90058f2240143c950e18c2e433e43687f2a11704bc82dc58902893c8e2b784869dab04ec1b743038a3a14b4225414d8696053418189711e46416c39480dd0af213dc77a88b3068a24ec76a87990f460f5c838c2b712f1416e1a588e6a08f1e744d747318b7a1cc2716c3791c593f9e07a8fe5a06a208487940ff826e03fc0a74fe3a17a0f82791c14d12ed38f63cc82b107ad36a609b8fe496e336a410b8de695f303fc76d4ac793260b0c4cb4abd8c2e019455dc7d111112a3e24d84de892311442484a8b85a60dba4efc56f0f252676081905a90cb14e42a0899c90b71ebc42d47e18e761f8242dc81f2062146c28e8fe29037206c4bd481f8ac61584841879090371e6c4bc47e38b0243e22c6c58d07f641c22c7c8490a2514ee2a584d90b510d9605f8150829b0d141a5814d06ca25c42c7858308261ca416187e301ba1cbc29d47e38e52163c29c84f90b06104c19687e3103615f44ef83df09e6216c40c897f060303d4180481b8b06169c29c84e509f2206c39d897f1342164407a839509923b644d2881f07f621924efc58308261f8c40dc5a5133d1f8e3cc87af21d9163e2c18413128515de09884610ae9155e2b987908a7732ec1678131028913e62c18467825e0512209c13502890d961a2893a829b05341b28345082627941a2834b082624dc0ac899288270d2c18183650e5e0d14845880301b223fc2098af902b226a2209c34b08262afc39482c3072a38f2209c57901ea1ca427b885b103205644cb8301872a3b620a6c14d0f5e0d2c2c190310a6616941b2834501b20cb447f88e7127625c439d80f10b221ca4180895c86cb05341a590fb1fc105360a6834b0b060d943cc90310a9614cc1a2908b01b243c43978803065a25cc209846715fe26bc5568aef01e60b0c5b8830088cf05342c183650f32169c25690310a9614cc1a290f10f3613e45518aa9153243e47218a9d08ce2a7a27cc3450696422c397814d06ca160c06c90f10f3613e41968799206214cc2a584130ed6200c0cc853b12e113e62c187992062152c4018557135a00d487c83f0882725cc5478ac7132e2adc55e80f30b1e0c021b2c14d0b361cbc1a2908b10060d2c06c832d1fce14e44b98365151e2b1c4cb80f30e52163c84783010afa43d455b436592e643b43948539211e1d7c2aa88b1116620647e48ef509f20f743f1812f06ca2ab450882c301e60e5418943658f0640d41ce89e4829b1cbc1a2908b10060d2c06c832d03320d940a6830308261cec7f38ac7219e2afa0a6c199068a0d2c06c908b10061cbc1b2832d029a04bc1818fe70aee2c14394876b21c115de2bc910486cb0d9418189cf154a26ac5828af901e61dac8798729103614ec77a857709ed273e3ce897a86cb2b1c3ce8abe829b0d940a6850b93de265c0ac8abe829b05344c98aad0a162a920a6c303139e053457c49cf8f3a26bc0ac8a10829b1ca4272873b13562c1450580f3072e05321b2ca8b06ca1cec4e7436586ca277c55e49cf9516273c7f389df14152a2e7f38aa513bf15e488349cf81ea0e548848555139e232c3c190fc939f207476c49cd842e08941118dc4934f087410f8e008213033c08449958012411a430c033102f17940b847e78f0e1f1e3e383a50736276a3e3c9cd073a29823c3c761072e0e8c4e74761873e0e4c1d089f08be3002c00980ec8a1714fc39c815913bd104e548873915150d9688189a7151a265455d89eb15821ca48898fc2860714fc4d3430189ca142c42d88611dea218c3e388b3022a104c3b0414d825a1dac2c78ed90586206c40f8819103a1c4c40b88230fce219445888cb06020c0c1b2814d0ec21e1c4c685c70be23c8a4efc9e113be433c4f34a8b951a2a2c54890cf8e524432821c03507ed1f863cd90428a17139428584f9223a04543f087c710c622f4867511d881e107443188b10ec1269e29c8543134d446e2be84f6a23310f42168530a22f17fc2fe853086030de418051158bca1cc2889c555211d44363ce910ca223085c4454fe9843a088c6d348d191a244447f48e36a2230b941748d3a91a3356c4688eaaa21f178411e817092e71ce44b9510d8af2423a885c53922031ca42be908ea1170d2c01680ed019e3b6c0689101211604d41a2836f0ece25c447f897b1276239c3948fc292e71cec49e493592e624d41d188f8a213441c57c89a902b2281a883c539220b441c39d9104a20f14e455687290e72423a882c729211d440e39c873b154d44061a58f6901a243da87fc71b1d9143f657f85791609422e3cc834b026a0f5c15882ab005a03b400980d11f970dbc782836a88cf0f7c2334e4389a2169a71fc2351f9523461708e42917707fc1b84821904223423f1c4e50a72438455689af158e1cec0798ed50586423c45888bb16e238fc2bc857d10c61f8c5828af3211622942078aeea1c314e439c908f0ebe15e42be88b1116622ec7e48ef50fc61e0c27c8fc90b1e139487690e1206a422c07990f510c6103c55b50e18b1e2a3c5528a9d073a22944f28a99029e03bc8708114a1f703fc87bc02d01d9155e3cc89a9135e265c4c9879d0f360b0c4d589ad1c7e169c41b84d7133e0f7c4d0453b81e6))) (q (q (ReplayFast.packedGroup 6 0x3b5e3a480fd06923b5a89bc0b91de544d607d806f024944265b290d70bc643f41f95101840e07fc05244a18a8215f41ef87290941435e0738f328e6316d439850d38e921d0c16950338a9613342d1502f8a860374880501b8a32168a067c103019e00527fac6110c1e261a4f3c37f070a279a584c8d302b6238a537cb0914dd3e9e0d391629def14fc77b44278a6e109a4f4c38b13d1230e3a088c2934f0bdc8b847c7842e269a3c3c7c70ef21e1a389c5432065139e2738712967b15e459e4f99839a435a706c5fb1c19042602581089cdf192489b4e3f805244d2432c54310c9225e2cb88969677151459d4e33868e03f48ab47838e721e0a43ac4a9094e101488446dd9fea130443a88a70db938963a387431fbe3f4c3c94d9389d23e62250d01b09e5025627485870aea02542504ce999d2364c17882fb1a49364e7268ea305ea34d2674ce6f1aaa0bb47514b658b0e2d925f2c5450afe3f5a5b1cb6317ca06b40dc8ce89a9b0e8c7594be183b205b25ecc4fb0a612d8e61b8d93033e353243ccbd916c621e467281b117c1302e6058d229aef0c0c77c4d17854e0f4a5fed14f047d2e8e0a690d296f30ad41ed4b538e922d4a5b5cdfb1906091c6df4b658a9235da5b1cbd917fa34240cf8d6a96b3076c7a34b5381fa14c25a8cb5116a6349c1708e4e96a70b6c16c8d3696a3345c71282ed1c652d3e0b882b102dd2d060468fa6908f12dc81788470db92cf629a858a967715fc2814b33812619248b24b2f96662cec5ac8223165d2cee10c91de96672d84599821d16a527664ec8a5e96730024595c00f014929768ee8a5d044608a45b54a5d9666089c5a047e58062177c3f24a5b96722de41118b628d2f2d9459d46918d2e1a442df49d994b619dc52e47e7928a0e5449e47618b2e16643f389d916561d841cc8a909657165c2cc89d90ec21f9c4f34b2197462e5c1148b469633023471f4b0b80864582584cb090dfe2d445a3819f16412c265858b2b167a06b45844b0b969e2c2c0d08b18969f067c0dc8b4e96ff013403c4b0da36e2c325b2cb6504462dfa8efc217166d47765c58b61044a2cda8edc1d30e114766046820aa3af18040c851d58bb60784014816ca37b07548de51d380ca47463e887f0a39f122c3ea80aca39b079c8e5c701058147262cb85930df21ee28e3c48b12d946de8db8b1903622cf28dbc1b3236d47163008b66a38718140ca4b678de22fb2586cb33161a06e45b351c18c0206528dfc04d00920a0a559c901070625124fccab313f12a261ce8a88a37b18048ddc04d032946e631b81faa36f06fc5844f1b9e36263253fc67714fd2bd63408af4a36b18140c84b4980a6063a537ca6f16922c340cf8b3294df29bc0cd81a5161129be58581b11655299e31a865a93b3165c2cc87e713b229bc53351b389163b8a8d8cb3716c2066c5a651af804e01f28d6c04d031d46ae3008192a3531e7452251a78d7e0a6a4edc39107160e144ed518d8b2e16648c685970b32469c4da839d1465469e2cb859907060e144e249e987460e5c4f451a5807e4622559c3951565468e3028192a343203c14e519f807e05f28cec7a71609466e2ca8599011245da8ccc63903f5465e35f91958bda185a8c9c04304ce4622537c39514dd464638987c0a31f0ad43d949b1942a286c1ce89b0a31b28a44d983911455462e0898060a31317d40bd5187810a43aa3f3c5970b321f9a8c2c0890185460e3ce8b00a30301948bfc7cd102145f60bd917b8c2e45e643687fea2ef0124061517591d2243c0ac88d4a2e7181479f517185de0bcc69c516f9a7a0bd47594109822e04228b6c09304ee083a8b5c01b02c945a602c80530949459e794865aa1d718e4124829d21d607ea8b1c04322c5459613d820ea2c717cc8b0c24d053a3dac0bd515f8b5616bc32d515d80ca456e42087d2996f456c65b82f91a25456e17182e11935456639c879b0f01455e2a68126a2ab14bc3c851538c7a19a28a8c6950806128a467c58508ae132c33283ef090d233621d85d900560fd2286c8cd119e215443b848d0a1a162a8a7c08d0425453601585d908760fca4c1c33d06660cfc4c1514b856a0a9c354513784de083a6bbc0e70a052f3e6058d2319ca06a45e74c0b981606740da8be09817302c0cf8d7697b32f640d981a7037e2f025ecd137037206845ec5137a26e2f126d0cda11b8634cc10b8dfe9b43368410c822319ed3686684821d1b41452632490dca28f004c1695145829627028a1cddd043a35428a0c1a1034e340a706c6df17d934166828e0d1a7e089c6964e0d8446089473d4d059a0a38341148df891b323640ac88eea27f05341a9513d84de44ee324820ca27301cc0368014a26f06b466d513583b205a2899c5e102d53b7e3028edea26315fc2a290308bfb17f43a6512f91ca12fc46f512d8f261e543a38fde9e1b1ce4786512b89b644a6387849b0e0d41868308616a1df00cc28445078ac643bc2835127806600dc28151258b6a1aaa891c1970e8e18143cb51218b0e3f5a88fc587082544763528eeca00703fc769812f01d6040c80181508ab3156424651138e323d0a7f6c0ff21f23b4c097815101d6040c7f6510f8e5a178c281510d8ac2158c1b8510988be0052796c5471e59441e2a3844ca20b16e431351038f5a0f5a87ec02d0062140a843c371210e) (ReplayFast.packedGroup 6 0x118c19383d10b0e104c07587b1245602940449234a4830cfc93152378e7225ea91ac979246a0cfc4735235a4ce48da917c59309d23bfc5f282c50bae11848588574a44715142c984e9021210d4217853117ca26a638a872d0b661d323f3c18f0322015c78444f59dfe42cc5f2449786d60c5c43c8903146e183c6d04327a2621ec43d785450ce6164c2c384e9028e118c19383cf09ea1f9c075926b068a26a404d849717ca3c4c911823f23d604041f9903307d610a421a8eb3063e1d2c3a2805b0b7e080406343f389ba0fcc03f84050b6a14c48a7831f017a016a911c58709d2493a24bc0eb0b0e13a49208933058a486c11f914f0282125c8f549a988c619bc0b4892108c619544d48f0d9d46488c70e49a98b0e13a449990728fcf161c2a2832708c60cb42f58b3b028a178c87e813307e62cec33984290a8a17ac2f191310f5e13bc39687151e1e03bc08089a912e6150c3af88b10fce3c32911c2231aa939a62a285eb20b22cea193c673095a44c43d887af08c60f44145922f01d6038c4bc927105620a9c19389af132e262c3348990864f0ac489887af0f6219cc4bc926b067e488c1938be51dfe39a43088912864f0a9c1588895058a486c19383230b66175c8a58f3f16a248dc3598c7b9caa052c63d5223a482488c91a8e511a520b541708e26a4e3118c3379271131e26bc4cb8655073a49ce1bc8e7aa4e30cfc49086551c9a49be1bc8942a45f44c43d887af0a8a19cc2c9858709d213bc2f58b3b028a178c91790fd211215cc09892691dfe40cc214907305620a9c11b836d12f23cbc39683270e2a3c3c93780ef135326a44c98fe5135d49be5df833f196e2d443598e4a864f3cbc39683230b761c540c98057064d49ae935899324db26bc7f38996a4d725cc2a1833f0ebe22c440c8943060224ea786cfc912f63c344a15269886a22fc1f95251a2621ec42c9858709d24942933c655124149962f19088a4c70cf44c544f5960e26b456187390ed6150c1ce8783119621bc27a52618c2222be1d288ae822b150c0788114a4bf02641094eb38802364a660c2231aad324e759814b1925154e321821088db0b240c6446988d2154c2364bbf977e3302334c611073a22ba320c6410bbe15d43ba8668a48716dc3bb92429dff10cc77f525d9dce15d292dc2ab07a1496609a92578ee20dc292ac7b307a9494e1ad850a892f06242ba8461092e12541435251a4822f94927c5df0c8219a431f924d828215d2320c5df0c8219a2925c2b107b5492615883d0a48f16e43345245854e0f425bcc7b116f1490e2c1859320e50b162da82c4a483488c7a149338e2e1ddc2da90b08fcf1f9c1ce83a3126548fe0248078a01b4034853523d8f5e0f5291dce5105f234a291cc73b0e72289a555c73b15552efe0878113177d48de72b814b18f948d611c866ea46744342095231845e3f02917c5e324461cb2916c7490f2948ae11d866ea453145c2ba52278b2e3c9c04685750ede0842912c5dd0bbe1422911c5b70b7a19a2660ccc1021a3032910c4010899487e321820ca43b056447350cb8bc205c250cd0cb1431080e1018370a43717940b74afd8b0e3cd457e52198bba1caa6d3cdcb1b4e088c67f5217880a12aa90ac5870ae9484e71f8d3aa4230cfc817520f8b0e443e8878f32a41b02f400a49a9932e447c4d4520b8abe15c40a2520987fe182a331c6630b7d3cee28d8f3aa40f0abc1eb4aab8e722aaa067c12f1da6054404480cea40b0cf4488520381ce2d942a48fc50062479489a8efaa40300941e8832923ff07348fec04d00f9239647288fca3f7179439651f986d60c5c14051f7894e12ac1fe84e2a3eb165c3b88baf06e147ce1188f4c95fb3d2c2844ab586662bf254bca971fce2ad24adc4bb12b5435e2a490d691cb25d40ac88e4a3e3039c8f28ab7917e0492147c28f052a24bc6d5892095231ca455b49f18c1e184448449e787120e0c54849db93b6279c4f851ef8012002c06051ed8a96133442e4297852e0a5448151eb81c603ac00a51e98caa2b0a8f3c61b0c423f7a87bd0f70289368e68587c71b4538ee6f08ea3043a35526d5c771117531a639d87391529314e3948ad4917704d445d435f990e314c10e8c6886b70d6c6e98e3b06be39ea1add1e71b8a0d6c6d551e786c20d747184e39842216d40b84577802613b42bb4cd59c7233541758eb2a3cb2d942a4905921ad425628e9094a3c709ac19451e18b6a16e431651df81ee035a81dc51b2075477607d805aa36f1ce42504e099c120eec1d88dfb1c0a13c46574e09a36e0f0c7078cb109e238228dbccc51cea13c473f51719cf639d42328e76a05314648144df79bee0f041e28e069bef37dc1e18e529bdf37bc1e083b7078a37e26f7d1711bde0f0c722517187760ec46f651658802016a4f3c38313cd458e22684470bb20fda8b0c5870a9244228abc049204f009403e500b8a9e04940938077069d3fee0ad88fe908b14e480547858a9e2d94073843502491d9625f84b312d5156e272857d0ab5108639c902680d72114210406980d20004035475d8eba143c3b24427897a183c21344918e7219dc3c28ffb0921415e575915715512ade2be8539156d407e3948539052e184480f90a6956f183c1ef90570ec92a66394853915322adc57ec73b1f0e0c02576caed15562bf48abc73b0941)) (q (ReplayFast.packedGroup 6 0x36407388c3084d22be7848194903b352c733819d1b2119a62d99246884f2aac45740c98a9a049c09180fb019201d440e40c980e6153409380fb204e048a039c71b21761ec43d78073019201b44c5807700ba036423184210e5e19bc4c783d103b2079c67486690caa109c52c40c98e3601cc40180e508c610842c1854d21761ec43d78593025203bc06490331322188c924872f132605c41e882ab06da118c3378ce916a219544ec499181f6148c07283031f56410c04d832720e503262a6812901f6039485d87b10f5e160c2d1859313223eac26e809b0a5a148c83980a5064e02240648ef2932349242a681290a46039485d87af132207cc0b88ecf248526462a6812901f614b407290bb0f621ebc2c185a30b260aac26e8efb08be26440528b4f011207c47d284aa88bf117c7d5466995d224d43078668926b051c49a499395522b0c7f28b06932303ec29183271f56117c2ba498f95522bec199905680e7153409190a900e6207677d8fcc8e3742ec3d887af0b0615342d1859308c60d1c07e90131c6604a439780e50e3604d41e8922b24620dac1b8856b0ade1dd440e898f206601bc21785310e960c84781899124620a9c8428288932342ec3d8898b0575263e8ab91af09ba4804007804f0e9602948a584aa903b0d1c1e89231026a0dc480980fd218e07640f380bb240217a43a58f008e3738cc06c8347202642ec3d887af103a230c38d498b81363eaa462c34707a1230e4b885390e52446c77a88b3214e244a457cafb240a442a40ec54d1c66038407e834702520f440e684688e371cbc5248afb15862c1c19e8729073a3962334d16f1ca9190629c908e8a87002405244f58112124224bc2371c7d124602480c088d30ca4191874505a910860738b650696048c03b802b23c90fce0a6924a806b00d44bb88e708d21ac42c183f3092e0a2c23485830f5e0f3c24884f50a9640cc2d184ad12f6150c489896f0c220d0c21044f58d62118c05d862f12e213d44ae4491879e1ebc2c182b1055619042a590330b4612b44bd892f074a1242320c46305161c6c05d864112ba24bc30788ae8c832bfc3348aee892f11a435885830c820fce2d283f300fe18bc24b43f3829a0fca320c7af07a20cb4320471b897a2572248c96f092224ba389c03721391246054849089eb183c1ef84f51cb519a61ef86b108c619bc52f86551cba13d60878113084d11a6473846909ea25e42c187b1209a169c03f8701092f244c24b895c89eb41c4234c8e708d20cb427a864192f61ce4817897089eb11a40a685830f5e169403f9103149218bc57584978c2a017c61d446992f21ec41f9c33f0e5e43c473942cb8e721dac1ce88c4831b16d42dc8628820f00cc0b740eb888218ba01ac46309d203ac39089770b261514898867317ca3ccc1f98135020e0f3c605818d059600d447342cb9e2608c41a29086806b161c89883cf065a04d423185450f62164c274872117ca19043398f33006a3bfc1ee84ad0f5e08fc88082cb12e603c44bd892f12760e9446188c911962134437881d08d21c4c18986cb05ca37e2165c345022b25ec489892f0c220e9408a418d826a00d477f8647014a3f04007836b210e0c6418d83450a6201e42148496820f161c1f9813508c644c43d8859309d21c845f286410ce612b43d78c0b07a20a2c0c689af020e0ac4153898b24c22642083c647020e263a0c6c3f322620f44231872117ca15147998c0b0b0e04d401a923106d60dc43ba908705961ec42c984e90c8244c423186730e422f942a28f33006a3bfc07187af067e13d404d82b1054e06341f589f112f624bc1d28e5489eb1c84323926719d10fce3908be50a8a3ccc23184f5181644c433483cf065a19cc01a8eff0f621ebc2c9922301360fcc4cb89af0e720e743b58783119621bc40e8ff90602267c4c98435068a1c6c789887913150fce07883f31e260d1423643f381363ccc01a8eff09d208fc7058345020247ac1f984350e3621e44895223924219544a1927312f60e744a14e0b81e211b2334cc0b0ce612b489887b10f5e0f44145927105620a9c4bd8943122619a44974c0ba26230263d8897889eb1c842a292511e6511b64bd89431fca24ea193c5b50b6e1dda146c0d105a9061e2c385091e6a48948444115851a382a083c65519d103ae2c384e908c625dc2c98545226219cc3d88327026a104c075846d079e302c04d8115046247ac1b59087020e0c6c7598531080a137208ac58709d2164c2a2867322621ebc3d88135082603ac1e78c0b0136061c1a99237022a18bc819922e822b0cb406c89130ce615142c984f50e36045443c471b863a0c7c75991ea89eb13a426e807f10f20c7418f91eb080a14c20c3c58709d2164c2a2867322621ebc3d88135082603ac1e78c0b01360cb406c8147068a47ac27a903324461004917818703dd13d64b984dd09ea10140c381ef022b01744738543181204520c3c057030e3c3c3a687730e360dba605c0a51f82003c1b5908706360c6418b83450a6205a403c891310f210b4317446d8b0e0c9c20980eb026a44c43d887af0ce6051c23183d124620dc41b590870ade1dcc3ba923501360ac4153823708da47ac2d98979229649044898611181640cc063922f18f5302e920897909ba13d403f84051816014c2554c0b922618446055235a262) (q (ReplayFast.packedGroup 6 0x477a902c64b0421389e9028d191c6a0bb47135205a40a34e416d8e50a40b0b641708d289c5b0b0c71652038f5e44c2900c347202547d6097908502a947c6321863f06e146de25184a7080a03028b7c043049a05ea85bc12f02a10cde78490b6841b192c10643158e760cdc18a5003825e2be4209900321ed452e61887490426192c3c7513f8ee21e3a89ac5d7022a18b288dc0dd07c5330e20e83e083ef02140fb42338466432a64dccbf19860bec64d51098c9a083a873c135013a028c7e55049817a42724f3d13f06a1276e4f389da827b04f4824471f8e8a1c7a86dc54f22694366326925ea1231d24860508da1221e521fcc3f90a22423425546dd8c261b72853c4ed09d60b4a84ec457242d42663d690e69ce739cc7df508f8a5a0ca283ace5f083a39aa561c61f158541c6017886ea0d3147419548c38ee204d42cb8371118645242908fdaa0af1c8486b8c52958718642df434186822b0a301c6030d55412616491dea08722dc03e502f88ae129a419c457106612aa80dc18323b9406622b90d8919f13a42ca84570996454446750178b2a4062806ce531ce208846dd4ff98b2a115c26591511dd219943308e549fe7115c86d4fef815225ba79ac47d08ea128a05cc0b924193cce23785749db345741f04e7383160a1a72dc61707c2396641d8884952f115c26390ac919f233c54b4e558b7e3c047f94a25944a1844554412d8e5204b2712c52301f63fba705c0e70245353628d909899ab04fc83a8014996f38943c84985867e0cf44c24c6990621ffa1b1c03302d10c0639d836306012ad629c87291569279e1c889e6933700d44cd4c0b834a46925dad1eb1e692ec62ec862888470fec2578422975f014c0ca431581ea0e7c18a4b9f8bbe17747eb4a71874a29c25a8c5b90cd52d3e0248014917b153445e4afb84c207f2577c97115db25741ef8966911f11e405d446d8e9211b214bc88f052e2442573c0530181263e4c7869909a2157c2b084a30a561e3a568c74906512aae09a8fc4917b160445e4a89932a41a245ed0250b46135c3da48338a3e15d21f3c3e708911d76419875c9163056c4b1485f81ce0492424c84915c6185451e48498c22183c51a48358b02132480d8734903315342d140c987da03248f5476b88b20824327475b8e5e15bc2b090b107de177424345eb90621fca279c69b20f912660f2862e87d71eac3f143138b2e1d2407e8fdb093214c2096c4bd0eb500d64bb858315da15342318035221204b201ac03515da25dc2a685830b46164c03b812d09d20fb45b280e70bd61e141f590a921623bec3b5403586262bb401a8463069e13cc096875f96ca4794073802b024513ce01a8313069e2bb44bb854d0b06168c0968b6501ce10d409143cd857e36ac160431388c625dc2c18aed0a9a03f418991f102590c4e57689770a9a160c2d180fd0f0a04b60968970851f0e8c544412d825a2bb44bb90bb006a1ed401a8313025a0a3c6348aed12ee15342c185a315560f32147caed12ee04b485d80350f6a2bb44bb80fd0a9a0a3c196812900ba049c06c83130afa14e427785830b4612b401a84d909a2314c27b885f10922b241ef842307f62b421e6c53909de1364629875f11663bd427983df15910c4e19d828f825a2bb44bb90bb006a1ed40968aed12ee15342c185a309b225ec8db895c825b00d44a8872906762b9c096857d0a7224ec39d838901ea423c3af88b1117a206441a83131db20b8c4a1828f07992b9e4bb8aed0ab742ec3d58978825b1ca44bb8aed0b0642ec3d5854d0b4612b44bc875b12ba1d2429c854d0b4612b42c890c72066244c4b7901f214e114433a88b320fa3f6c3b38943025a156a3adc57d07be183c3ad4aab86662a4a279c5390afa13ca465caab0ae923263a5904890df08c47e04845842a41ca411c7491fb51dae2ba808f21291d6e2a08ae686c72064458884485971ce4096839d0ed60b2c3c188c91196208c437875b05e20b7c1b14aed806a265c4734ae98a9613342d049918e922642573c4f310be3bd442488b317692b0e308875c95571dc48fa8aa186e22a663268460952f3c042ba4a91971e2db41138b9e9517152c1fe84cd088d297e018844694b3160c2a290fd1cd127662ef85d50889267e0f28356932f055c4a849938e9202024c8c7ab0101263e3d58e4293171d243c74935842e34ea461cbaf02551d1e2ea86268e37060c0f744a18e8e1e5a236c791202e1e5a213c5870e5d04ce203860a822b16cc5d840c982023aca039ccb71a3a388c1738cbe806b00d44bb90bb0f621ebc2c1854d0b26051c231871b00e60cb41a583cf2406032409a8413210e036407080e5023204740469051022a40cc88080c722ca1f9c275856b15150456099862f08c6440408a413395562bb4317872f1186442c5248ae7154218546a640c988c642ec039920306960cb438d87b10f5e032406c842712e214e42be8729221613dc8069238819342ec38d85830a9a168c3d780c90266110409280ef08d904ce2a691351f9a04cc0988015004a00c41818124819342ec3d787b10e3601cc1968463240603241a5862f1f9a04c4167872f09422a4454c44a195d224d43078cd481932aac5768a9709422bea039c46300e6160c20980e5026a1c6c06483d091871ca457d40c9a462421a039c71b21761ec43d780730192) (ReplayFast.packedGroup 6 0x1d40a08f9b0c0501d62a6872f060242ec2c18e0516da01d43d590370b2e3f3407280e101be15d422f845b0251037e6fa8ee701bd0c0685d87af00ea1cbc2c183490c060cb45b68799206e166c2cb8e051f9a04647698e0f07622a4c56a89f7060200d45588acd0ee23cca301c135026205041679237196910a647880351291022e3948a0680eb01d485d87af0a9a160c2cb902b01ca0384073872f01160d3c094845f1dce37bc6298df51c0a037e16c8dea819b21043e980628117153485d87af00ea40ac07080e5011605a4066844b01363e8a066d0bb0f5e153403a902b01ca022c0b480e70e5e03843d590370136005405184dd080a0334249408ba176022c2a680750f5e40ac07380e1206e1eac39780df0c5e1e642c1859b0b2e05047e790f11c32381468789c1006a0b844248deb08de497206fcb6d16be0bec598408b8a9a42ec3d780752056039c39780e50f56160c81b88a5019a1d2407e85970926232488c84290802414404d8ed10cde17a47ef4075811603647e680df00ea01bc77d44938b2e2d4a204c34f2075037e012807d011603642a690af21761ebc06f834f0e5e3ea4066d0f116d9022e81b90bb0f5603ac3d784930116033406f872f0c060094629807d01f6054c204811d1bdd10262048cb28c070334249808b206e42ec3d580eb1c3232d408b81531382052c70740cda06e10d45b280cd0e5e05048788cb4819b153481b843516ca10bc249808b21761ebc2c18fcd0e5e045c08e8603019a37bc62940cd8b2e2db46fa87890a6215bc3a4878d1c1e0334710814b076e09a44e84493a06e455c03a84cd0925180e08b8ed2892702249384091812204bc06144099382052c65843138b662d4217bc73120bd03363cb82870c0e46ea045c08b217615342c18597019a31d435186a50f1a1e2c17b831301ce049487e8460862742ec3d78c730e5e31dc1898c5285ef2c9c81b854d081214c408d8c6f022e310c06f872f05ee31da204c42f009e1022230c58308bd037e2c190370a9a2d9445f843508f24792066c08b048242ec3d7854d0b0640dc2308c770e5e13bc5b280e7241e178c38c8c6d019a11e493440cd988603340858bab2056048c00c819901be1f7c3df91a518b207141738c4888c342ec3d7905718e60c4e1d88c7081d31f44034408b964e42ec3d5854d0b0640dc2cb808b026a1dc4189857518e23f140a2808f08de1cbc07280e11c4a31dc1728c6d1d92434c2de853109261182045d0bb0f5e15342c190370b2e022c3a480fd02a62c9c63980e90e5e31dc3018c5314da0e0c4eb460398a60e341c089ee81d303f43c2901301ce03a41a490430249022e85d87af0a9a160c639909b18e20ec4530808b01c2039c167872f18da0b9463b408b98e62c9c0a285730116180c62c825704ca317c3568c7494c329a44e8839514c5180e2cb912321521f9a1b0c36104ae0c3453043138b2e03f43a48823062614c4322860288bf03dc712445b81c2039403b806d002a117c22d84dca5471c0c15e513b9862083489d878ea5434a842a88e8f0d663a42950ce931d361b2475047c7a54227343e38d9ca543340c69a821b19e14a7e7298d3b033a362294ed29d0eb21d5474e529d9d561d5c74f523b836a06a466f4c9b9b020674698489d9936227491d4d1385f6344a711c2e51c4d0b7e71182df05ea3452711cd1d05d2388a94dc9a7113a3942101c13f04054a5608e9294a533006c8cf92979f6e059294ac02703c648fa58bc24f0d0d14464288fc9162e14443c04325879e0c92949c58325230514067c02d019d4a3e0e791aa8a771ec429d528d8a3640c23f1c7b10fc523e680388f8a51701640c9528983aa01f281bc54d206d4a1e07d806f1df14a167528d3b043e372a774c4cb1dd211748a892838cca16fa912c29b10221f0c8c94f859f0a2002282d2250a121414241854721114a0613b86011e7d49fe232841707c149f62a685a889871adc24584c2a4831c0488c862e9607147418e805695b72c0c92087a30f362b6a463c443118d015e616819500ae14c293dc6f517d949e621d924a9a332a043d38a749253122c4944cbb8bea066c58542eb801e002c03e42e385c649e493d82fb05c232ea171d27d05c634e41758d1485c70b8c17e8d18a4fb326464e82e5193d49ee93c8cb905d2334293cc2ff05f20b9c71a49cf939e25da93bc6b914cd49d635b8a66998f49d400f8023198d49d664e80211a5d49ce18f91bca4e348fc0249007018549ae090844300fd498e21e862e9e2700747898064a4c302144c680ad0fba201a92fc7ff101249460bd800503f5493e2b98154a1931a647ff90c8a497176431644478a9e3e8c00a806f088d390e3d88e42a493012487950af824e42bc0914fa98b2e1d2445b4cbd843e3ea2458c949116223d2584cb0911b532869248cbd19420b8c68d4cbd85f20b8465e52499a76334c1738e36a48f307c20e8e8ca487008c3f6883b111619541f0524196062b7c3ce8ad696071e7c3d287a7160548e63b887b2a46f38141718deaa3a31e8c524517fa2fe01a2789d1d11115112e789816f0bb6112a8adc5c5083a01a48ad83e0a46b00a47ba4ab78126082a074c54901d22ada168c71905a148be2e185f3083e1b2430b52238b8a167c90bc3e1241b20ec3fb511b8ba620ec88d4137811201e400a8491026e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c1f2510783160ca238fc7730e3d3e061de8f80a1fb16242c383f69fc7174c7f1888aa1f3013408850b980621f942419107217143be13e9172a18f17340b2503f848e02148dc4d299a56348c3a98d289c23058c5e38d23035a33726c7c25b04ca36ba6b4cd691b1e341c0d38d449b1f06840cd8e109ad3363c6b481b319c5053e2cc85750a46053a6cbc4b112d9238e89788e2992b002c049844e991b17348b54c5d991a365c12a8c5c991b093c1268c948f0346a448a458b901e0a6a2bdc5b7207d144607684128a1f3fac7ed450d874a3232228c57b08a21434288878110e2143c2c550bd856a02926d2cdc71b4a088c67d4d9f9b82367c1118cf4a1531474769508d8a8e4482249c54f0925420e3cf8034a0c7372c703821b1d49418659d886117c9415e13e80c49a27389c8288d1305bd414671382f105bd410e0ca8288a07b162424345038a92140a61cc05f18713ca60f09234958b18d42e686591e5245aa345c64322d91a2634485af0d150e0e1c18ac4a06b467457050298b021682331c6670cc5407e1388f3ea0273dc47ec500b883e01a27f8c22d14013f460ee921a9f9f11e44ef4fcb84722d622c7c5831c85150e28e884e884702242a190f287f70fec2c78422997f1e7454348818bea22025ddcbc9034a337a45fc8bf197e044c5dd48bf821e043460248219f96083c2de82d28e830e5c3a08821206922de45b88bf00f115661fd84b70cee15648ac4faf8aea11bc839482190423eba4c7c7ab131d3ebe07982c31fa13ea61a390aa9f3f15343d8884e9f3709d415e4f6da09a1e22393cfb722d51c8e393872320c13cce2c09024895f449c40b43379eda0cda035c53707be12bc1fd806a9dff09b455b44bb923612ec48c4ef58882138a6f8c0fb025135d677a8df11aea066c6904ef59dea341c0d18ce29deb06740d78d689daf3ca4445468d89de1cba320c01d0c81193e346864e9d4f48b434990909c6b48ec5ed45578d3602042ab87929c4b359463882591b39388627684e90ada43da6fac02701d9155e2b9908282a3054c0a8852f0aad37ae26790ac998716ec3164cb5825e47d40168144996712b4658c5830b4d31de898814c98eb175436f866a98e709640218f1718df02ac636c7dd0ff9317e8db80c698b311e477f4c498bb24222088c27323450066088801900cd310e298831f115d2fee2f6861711061efc12d859e97c300c47d79072819b00ec00e85cb082e033493f4bab90d61a1a5c7c5491fad2dbe38187ba96a306b45a84b6d804a02248ab827524e22a5c0524b538f7e1f4c8cf833900cd2d462f9841d003a172c911859f0caa45ea5a1c02117f52c9e374828895ab012c08d807895a306842f9804322f92ac61398192919b23340f3843b21ae01fa554c43513be01ea536c1cf1fe129a642087d300cd298e85d84e294c32214444911b0fa2019a500c02917c127de01590b893c70b1433849dfa3ca0fc24e8c27115cd27262e983e3138b42f444549b3804a01ea4a4c03721dd23e67e7857320f923264ce853091673e7c3164849868e2b4209bc049004a04da419c79922611f7e4ef908c8f1342ec03a87b487b3480c3d789e707b11e1606790f88ebb04bc949473ba12a04a2356c49b06d91a8e351839907362712351c9b3074a28aa320c5c51985180e09d92568ab717d431c825b24a113de3df8f451e2e16bc40044a19b86360c12c8c8488b706448da84a0879b3aa46e5825b1b110dd62ca858910650dce8538ec90e3a15d21a0c05304ee063a180c7a315b9045e394833f0c8103e67938643012e084206fc72121ae43c203ac0df026203e403a90bb0f5e1eac2a680a30142050416090a920c5037e85d90370b061eac3d7807508b6037c07c8373028a0384073872f022e1e2c77390070116180c051847d05823b5c19d83751ca238d40f2834106010dd61bd89c886833a8c75386b31d39045e2a690bb206e160c3d587af00ea03e40a280df06e6180c2ad90070b2e039c3978ed71006022c04e846f022e15d41a08b6f171e075c1708b4286e704d405183cd057a3b5c1ba87710a42429c7ed826f06e50dd609a87710b2e3cca1a0c12900da3eaa08bc0e5022e425207cc0df01f2401c50240df81f2259c22d8075051642ec3d787ab0b2e0dd405183cd057a3b5c19d903709a642ec3cc897912ba248449d80df0c1e0dec1c4834086eb40dc269845b00ea0a2c85d87ab0f32165c4bc894312ba037c19d838306ea183c1a0d0f10eb903e62cb80df01f1049609281e3024d04b627582d481f340dc07c84cd21761e642cd80350f561e648038a01140e04b450640f9a1761e642cd803508c6116c3d787ab206e137407c8341060a0cd439d900b11f203643cc910a868342ec3cc859b006a1eac1a08aa9207a28321a0c9710a9a42ec3d5845b01f2118c81b84dd0f32166c01a857d200e1ca429c84ad0f32165c4f28749218e270c80f83410cea22cc3cb8ef50ad613dc29880d9085e40a207cd0bb0f32166c01a80f911fd180e05192a28ab7028c1604461809a46ba03ac07508b742ec3d7895080eb401c03a90bb0f32166c49088ff076300d40518966860327b416189e280eb01d414a855a852f0a5c48b89070526253a03ac59701be43c403a40df8b0640dc2a68b6501ce435c87e920f08f2499438b84610f0901d62a6872f0602) (ReplayFast.packedGroup 6 0x389c83b4559896e183c2ac46db8e9a121a2acc6770db6228c4288fc90ab111462588450a0031acc8004fcf80623f3a58bc5f5162d46ce0cf9298a0073e4c801476b8eea1daa501c5c31405130e00e84c2a2f717148bd5051865a4142710c6bd236515762ae8e209607148c581522f835a48ba95bc01b256d49a63709268a233007488c4c5980623162807c275201d2c9e9398b26a5ab026c3374ee988ae3ba2530c01f14c12fee0d68bfa88bf14a422f5225849a4892639c08518e52b462e38ad093c717744f151b384c246ca753c7ad1d4d0f6603a83d8822f037408b49d38bda274a837c74b20dd11367d1844ca0df14ac3a2906ea5a7122c13391baa00b191c8304fd59faa40128a7ce4f1b5a098463c4af5a26225c245bc4e9116d2a6e57a8a8494f7453c9584a3b94f62a6c0ba8a3aa5a3003c0cb50778b0241da967c4c90e694a2e2988f09251518ae2ec862aa59b3a041da8e52a5971d243b88790816b03fc05a506ba0d63f6a7eecc711fba3672927c7950f2614bc927506b8a5e41aa946c46f08f615d2941d261047d496e2b0928ca0531efc2cf4fd3a0f2146c8144d8b833634c265bc1751b152bde8fb84de950f15bc2b8836e94ff3f4c65b474d8cc24a0a33dc14d24b50cde19b8f090e9919e633c8af70cf62a1a33cc67914fd27164e2910aa5930b4c1714f7b9ef62f22930c02f1ee9367e0d08d70948f307c69d81b91d3d28b65238a2d0f3a28ca523c7a70f3e291a676c2171b9127366cf8ced043a2732676cced1a61330e2db8cc29fd3069c1268f7724c132a600d8abd807e17cc55e4b7199520b9c5b84ca9995e085c6544ca5843a088c17c8ca49b4f146428d860a9b47371c12a8c628b5716ac2d6868699db367c10c8d06939b370410b8dfc926b369c4e689351c0d27367f482191a211f1e3e389cd19da08641138cf899db342c1108cec939b1f1c4e682291b454b1e66c8cdb0432337a6aecd5d1ac2085c6b24d5d844608746ae482d8f8620b2962c24d1ac1432e166832a994f00a486540b5816a113a5dcc4690652034481d410f977204340878be697732ee40898ca6a58700a40e38168895f12bc7eb52c1a22e18b295fc1c91e8d4af60148168a5774aec1e84fbba576240a1fcc3f9084928ae117910c91f31d2408288f90651289e2b5907c91f323e48778152943b3c246104a1b9492183c51b4a15a09e1372509d131217603b24d8c36b1f760dc2351c911097e242a1cdc6a313610e5e1cd8a13142a0e5c50d439b943a0e6c1c98a26943b28741d08a2aa3a3474452252bb8562244a87dc5b30b7243ea95cc7b50b4d44e62b0878ea0db0d2c89c8122961316042d34a79961229e40ae815711f529e64a6815911e1299e13d804909360e3a501c6b314cd274e359906c871f024c062438d871a0e3c1c889d2871b29e41c68a028f231e5c37687908feb01843fa91a4a56f171c0dc8164a56b18e412d81faa567165c2ca836c88e3176423850ed806243f2355c6ab21da1a9a7b3c1c921dd086e10d82471ece40fa866d0cd0b454ac611f87c712413f563b6876f1faa43ea335d05f0cd6178416f49d587262752957c5f31f094ab644e828d05bd3f4e3b6876f1fa643ea952d2a517b52e7e5cf87070bb2175c7eb52ab801a01f2954c37f1d014a969528d82a21f151488752a784b209846c352a58372337a096c4ed025941de264845720ed4a4e13b8ab6a34f22943d94a43849e469a511c255053926ee5118a43074626ea182c30506a949fe59a81b3170149ae0d39260a4d318f482f5243838e30828d3c5f502f146660de91a6a22b09248cc4f7f907e224c444915f0c2d2d5e72c861696ab302c12781a51efd0b962b6856b06e20b92596c5230a2a04a2172c4eb09da0b545aa8b5724862cb427482e496bb077c7ba42e585ca44545ae52618be645ba92ec5c7034217cc30b52578546057403452518dce2a3a605c24f1815490e92182fb16ad37d608e8df4a277107489d524396ba13a439752378dca18f435552358882409a914c03b00c9488e021826302ed485601284ed169f02245a74b5b96b62cfc1108b2c96b708a410e8b5aa41f145491451f5833e46ea261c465098546ee2fa9193235f31a434351a9a3261ff43ee80aca33b17b400d81b9083e43868708164a06b1c0c2714e278b6616d43544d1389d248524d3d035134e1e7456c4cd192aa12fc4ac4c9f8abe128a24fc5950a3e127c2ba49a78f3e40d244ec89d193e269c64e82f519a10b7e68982df1c4d388e00880130181344e7118d12993f22744d382ed05e2327a87cc88b218e3a1a42bc1cd21f1130e88c84171e62215c261517d882a3f8a70bd17d1c2e1b1c70d517d8d6a1aec70a4fef9fde24ba8bdc41d07c545ce37a922aa0af022424d805320ad40062e185ed10fa400430b515b8dde2a3a581c52f16054566130926092530954494513b803a488a897c01d22b5449e2e99242a237007c88d4fe380463f8a035c57d00d5193e3b7864ea03701b480d49c980462722424c0fd1091448e3a4913aa233172c93f4cbd8b9a32f2885c5d3221540fe10d903e98eb18f463a4b4383d249aa2e7c5cf16851c5638a8eca9fa300a47e84a99846e2d6211ec23d2265026604c8a98a21302648844f3f84ee3cfc2dc916c919f16144674fb98e963ee24c2c33b13090a3e1c8828ea217)) (q (ReplayFast.packedGroup 6 0x307c75285db02de3a5c367842d0896322c10d91f31b95112e0448ea51c0e3a5c367802f014a08c46e589791d2e381c38586251ece242c6c484b10486243434e8904885b3d2c97b8e8d08ca25520b7ce07005e307c2cd8c591d1a00740b7840b085a322c91487c91e8a40fc29a442d8b36307c0b7843d085a102c62c8e8d003a00bc9288ea90d0636240e4844a8d0700fc78a8c0a82df05bc2fecc8b005e138c358821b0a6b21bc6e5416f8bb600bc27184db24a21ac42448ea90c6a01046c481c902dd01066058c69162d006660f8ea5160234ec00d85cd0032381c0d88225191a1fc43f987d110da01042059229191614d474f86cb232e49747548d8920ae1c3c4bc4535803608940d88c8d0fe21f4420585cd0a6a3a5c367806902ba408a29ac01b044a06c464687f10fa2102c9148c8b0b36494475486b9158910ae029827701823fdc4e54041983e3a9469d8b010032381c11281b1191a1fb440787f10fa2166c020842b1d4a34ec7038225036232343f6880f1c0e3a9474f86cb09c6136c8948c8b1d02094414e4437822601a2215cb011a76381c0d88ea5044a32343f887d10fda203c020859b0856372c27186b10dce3aa4124829c8857381c11281b1191a1fb440787eb0f7e173400d8b010b36138c35886e71d52302c6c48a2319164a040e983039bee408a020ce071d4a3a5c36792f724ad006669d8c1f1d4a2e4c5cb842b042a087c6e5808d00320664523819f036a3624729860104d647640958191007b0c5c80840199d4a34ec215821f1b96023410a8e6f1d52173460f859b0032102c01e8e97246200b40188cd31d1a010474f830310e2298401d803f1916362476989d0808348c40188e8d081602347378ea90e02137c244804105760af40f283d4808318d4120826d04d6322c6c491f52326449c3fb403d8816087c6e5808d042a39bc75485cd003612b401e8c8b1dde00ec24580650f921f4c3df886d232621c46c48e9f039e290201ec08d1cde309c136864d215a108a00ccea5011a39bc75486350b9a006c2cd8b91172a006474b923109c6136c01680310d621c042448cd31d1a3a7c21b841d0bda220c4428a610b6221ac41d803d00821a0c17f83e30e7a1da41738535232100660468e6f00323a342f7c0312461006697b8ea91d4a1adc2568465223228d457188410e0a1f4c9188019005a334a215cd3b0b9a307c00d859b08563a5c2fe8c8d0bde1fc43f98c5900621f443e2886d1d3e48c46e58aa7081621c4754915b2452322a553ce970b36138c3588ee48bfb34ec60f8b93172e0664523819f036a1c046c48e5309be138c415860124c62c0c1fe8531063e15ec3f385fd04e61f7a438c6b3232900660e781e51b12394c01f80188bdf3a3474b859b183e173444587f310da10dc271840b13922cf4438853517222e545538e9f1e2600f401d80411916218c8ad85ef1d521acc30b4aa79e2600ec01f92f0886f1ac438086ef1d3e3aa420e9194885734ec60f8b93172e12b49858e8d00622a9c0cc8a47033e06d462485d9086e10ac6c48e5322c618045818d93063e18a43f388af05522caa553c4ad0b9a307c00d8c8d0fe21fcc3e8886d261a16cc2ec85e31d3e3aac20f86c9245e185c3ab80651b1217b472980391d522a9c558530d8062307c84483f70816151c0328039007600fc6458d89105609c442e90f2a61734ec2e68c1f082e119488c8fe3107e0664523819f036a224c6c48e5324ea180475486e904e6475c18b8bcd11a116b68758ea926120a74408880d110e3d140fd85ad0b5e185a984c2470486322c6c481c721dd4c1e2c38732a60b08543234a018bc208e450053038dc62a3a980d15b10ae322c6c481a109ee1fac44552ff882a0f8297dc029009244a40f0807c92b74bec25f895aa5fb085433752fb92ca13044aa52f59d2e3a94387846525e94be62ef9088a5ef107c20b8e9f25eb312474652f38cda190c49a52f1991620ac6c44a6d983e34ec523819f0baa29b46c452ef8816079c0e684351d3e362474b86c924b9488e1849222a5db0c2482a52eb97262e5c9279062a5d33a7c9238908a4cf0224645524f811a04aa636c2ab07ad2b2e6c486352375232e3b888ca94e331dc1ed49f393e629c4565499b83b2076c636497d8ee21e4c83c84950a3616822fcc99b12f9011e2fc804702f542f69358d88897b12f44ba50a9845e0dc275ac69b249d39063df8f649bc308540524d99804a48fa40fc12f02a2207c0a283d7005a022485e42c1842a0b02636d2471d3d2b06854884e897b258c25e8cd0954f06640f281e303ae072c74f8c1f1a7636242e3916b219e4972541c4f11d190e4e5608aa707262a0a557c92700be2412507c2ad069d27d64778a0a93db31b405948df806a237a06ac0d50ae923be01a8962870b0e14477438393da2abc1c18ade93db27d4507838513d92abe1c8839d155d2c064bb9131209e02ec5778e8c94e7394c69d929f036a215c60f4a559602499c57843619bc2390475a83611b3111de5f284770ce528be2db8a548eef192c3bb48c1945e24e44608a72a5cf2a1c79352e5a57a05a40198122a20f1d2c88349ad935a19544d052e39a6a0b6c71852e195ba1954566518fa31e0f5296fc90700be251a96ec7b122614b6e0e48708a5b318e401f85f504b64b5e0bd8c690d094a663d28b0090a3) (ReplayFast.packedGroup 6 0x156c4c68d89191607548ab41fb9a76381c012859b03f63f046e584011d521b8c33741fb8b360ffc74f81b3095a194410a82351b96100475486e3151e138c645840b086a091c0428e8d222227247f187eb0af22cf47a2887303f6213431d846a88030ffc74f85c7036610042058435232e3a3444287ed2221100612483ff1d3e1afc0d984db13ee12247468ee30bd644421ffc6f31de901de87a807687bf122c8dd433184761bec96a80a480ef34ec1ef8e9f0b8e291c1988e97183e01dc11d8b93172e0ffc22480310bbe43f4839863f0ce10ffe20f859b12b633443728ea90bda185c44487d100d2242415b815d128d0f7e8b98076866301dc37d922a80ef43d403b416f803a17149148abb232d01de60f8b93172e01dc0b78331089200c43f285df2172161c1ff83fd08023bec7b885bf0ce2026c7d18bb50e2e15da198ce9f1c0e307c74b841f12b6255438684b112ae1a7458c89271b9609161228e8082df381c69d85d502de0cc42ea83df22a63a5c1ef85d517262e5c75486c5148242b42af85711ee50f7e20581b100361ac436f86251d52240c11a8dcb049243ac14e8005230105be2ea8e071d2e34ec4ad8c4925ee1b7c7468ea902de0cc610a8f25126905be2e981b122d63c4c48c87eb000a08d47a291151b9501de60f8e071a76166c03b8e9f02de102c19892b7042a24d47e0808d1632190c2a9800d005a04d46698ca105e60bfc7298eab1f7a177438c8317063619b47df869124110cc62e381b100361fc43f987d110da48a48cb8c8b26063aa20b7cd3b0b8e307c70381b10036138c3718ea925f23a3492391971106221444487bf0fda1f444459229042a24d4645868b1816362203bcd3b1c0e17543798077042a4bca03bcc591d1a174c2cd86f309c6102c25681b1003619448b589c91fc61fac3f88579167a1efc7a287d110e648a44268c8b08d64c0c2298ea9222a302c6e58d8904ee2c6200ccb01003205bc24b80251d4a2e4c5cb8d3b00ee06641988e9f036e06847298d8915aa3e64026811d024222bc18b8ca08663166c69d83311d2e066401292311b96087c2e6863717264534746802308ca0f7c205844307c220fc44992750cb63aa425c8a7312c22b5481c87151d56423487843dfa29a3a3423280252462372c31b895b22ae1ac43748c8b0cb63c6c7544331833200945c98b9708963a7c0db81a11ca6362456a8f99009a048403e88af085e05f618f853080ef3a9401292311b96087c2e6859b0d1e3a5c1ef8e9f0d9210b420580770d461c1442b8d8924ba221443d8ee480ef1a3c74b80252462372c10f840b092a3a3431b81e3039a4bbc03b8e531b12220c44285f30f7e1fb432f90c711c60004198817c885b3a7c74b8ea5004a48c46e586370976256c159870522ae215c2168c8a87bf079c35186b107bd1a3e01292311b96087c2e6863708963a7c347840b086a3a34980888b1d521a563f9886d10e11a3e2258e9f004a48c46e584e30dde3aa42f6865f22ae01f4645804d1f0a362232fc0252462372c0e682b31b1202947c2926688971c0477a416f803200945808e0702de112c0cc8f291d3e069c0de8d891ca601347e88eab00f2435c08e871319a62a0c4b8402187c2008466945ad95aa01f4217843f1885112e7528e070b36112c74b86cf004a21bc6e590630c6e16b4205865f1d3e1c3c2e185fd0d46071c6c4465f9d2e3a948a681e11d1a119448545ad8b36112c74b895b0e1e4bd40f0890a8897381c0128ea510de372c831844b0816110439e8e9f19161b2c04285ac889700944378dcb1c0e3a9427184db09124bec645844b207e3a7c38388050d2a1a743e192432179112e35881e123aa48d43738231009a3aa41e68aca82df381c00c8b93172e34ec0b78199035e06cc0cd8e531d3e362402691bd24e60c74463902682df3a947038d3b00322c040b7844b1d4a34ec703822502de102c74b84951d1a4534387859b0d4601dc4718e071d2e1b3c1eb815d129d12562328fe28897102c11285cd086a11047468e9f11161b2c3f987c510da185c2d7865882df3a947038d3b044a05bc74b86cf07be1c3c4ad43df8b9a4534746888b08ca0c0e3f987c50cbd05be7528e071a760894012859b09c6136c244816f08961c1c645869d06063f048338dcb13be2d941238e8d14a6293c1ef8a508607166c27184db1d4a00947038d3b091205bc383868f092a1a5434e844b0d622e5c11f8bfd026a0c0c74683f120b2344c29ac36911a10c0e6458e9f1d4a381c69d82250b9a008c44587eb0f7e49ac6c48c2103a20c0a0b7c6b1044a45343738e8d1d52222c31a87eb10d62c5c6c4804d2511006600c802f02de08dc29a885d833205a229acc1f1d4a2a6474f8237005e48c40528dcb011218dc64585351eae362412c8b510a8f191c74645359206070c216d2af1b1105be00c802f183e2c04703816f033206fc7ba8e9e82df00bc0b782151f82418a0b7ce07183e3a942cd816f1d3e1b2c29a8e970e1e10b422487130a8e2174520cd9712c914d67528e9f0b86381c365853508161cf46458fa7043636246e5808d04623c7c75491971f16288a39ecea51d3e170c70386cb005e022405282311b9618dc2fe8d8920ae3aa438391970bda092426f888309122eaa2fec2430be6185c436925e8a6b381c75285fd089744ac271416f9c0e))) (q (q (ReplayFast.packedGroup 6 0x10542e285fd1b1108ce03b8021010e00a41194077808e3a5c0108e070032118c69d80771d3e06cc11ac48322fa3a3203bcd3b008e3a5c7038ea90d8a01dc64582351976362211acd3b00ee00842ea80870c0246f40ea8c21050a021c026802103f7009458a813f1ce501de7038ea90042021c00c846300ee36240cd848303f63a346e58fe308160ffa0fdc235120607a412240778042021c00c8b93172e07548de86010baa00940449157020210c422186290a6219843a28ac2808f114c010404583aa4a02010c0211d2e3a9425d8e9f0b86381c3658047010e0064231804503f636240d385f300ee08548318b332292322c120926b0ffe1efc436880d0c2e0a8420a92cd1d1a07747954077892e01dc6458f411b9507ee7528e07038e43bc3028c8b184209e46e590630849011625d80210e1e3a5c7038ea51d3e1b2c02380871d5218d4022821520c602349618d89034e093c1ef8c8b03f607741eb829683f7394c0148e0700920f6c00a8e81259a0c2449c88c1059238e2022cea5004212ec3878e071d3e1b2c0fd40218976011c04380191d4a3a7c70386cb0052118c5c98b9708f611e47468021008a0854831808d1e422ccc8a486491b12322c108926b026a1fdc7d7883b0ee60da421f8fd103ba0d8c755847f19a510fe7408d891c6e0c347298323253a24e42f28690808b11ec2e18e070d96118c0228d89034e17cc03b8dcb04620c7c0ee8902863f08c4122404580522e4c5cb804d038e470c877860500fa01e407e8c2109aa131c217843f092614c47818e8111520c7c09f83831a2e0912010ce8d1d4a3a7c70386cb00522e445ca8ea90e0e00846c48045042a418c975853703ba05a229bcea91c0e36241278e9f034e00a41438e53011a381c5c98b9700920f6c74092cd06123bec00a893911823ebc1649204808b093c0d385ed0c6a170c36589d314061064206888d0f8a1efc43585b1102a290c0bd86850e7e1da414d838b008a42d43c1402180523a94703804d038e01f403c840b0042144e10a81688043170c4e98a03037a22447298f31023a008225dc047091b3ca4043430f809201f203bc637048643a492f40479a7601dc023870f1d4a381c74b86cf044a07ea03bcea51c0e011c74b86cf003234ec11285cd08c60c3c6c4819b091a3aa424b8c8b00ee372c31b82430cb622344488f450fde46e400190c680ef01dc59944978d9e0934585829d1ebe457a246c19b044a173493a824f111a22443df87ef23120004863430f9d4a381c0238e970d9e34ec11285cd010e0064231860103aa308418790ef04f2322c6e584258c6e3c7481f430f9d4a381c0238e970d9e34ec112870b03f50c0e54b927083f70064051891e808f3a947038d3b044a1734043801908c611e47468023008e3a7c36581b30606431a023cd3b00463a9470382250b9a18341758d890336431c7f189c50fd61fcc29b87bf0f8a49dc754804703f6372a023c4ad00ba2e445ca8a6719160934021916f008e05dc2fb84251086218c1878e8085d701340ea9234810f0bac87a808688d705ec1218dca88a711f400c42eb9d4a021c60f8e0705d60854831846b1d2e114c8a48f21048236247c48e9f0b3e45e491744539d52191c229446b983e006423184791d1a114c75491491e4209046c4913b1f123a7a229ce8d0b96307c00c84631f123a7c0df8401a48e0cc63208e5910e10bae7528e0705d63a5c3678077123e1c3c7c4808685d73a940438c1f1c0e006423184791d1a172c03b8f891d3e1b2c0df92471efe1902122ce07259a0f4c48b41fb8c6e172c3f987c50cb907e60e49260810f307c00c80871c0e34ec0d8801b08c611f42418e971d1a174c20b8fe307c2085449a88410fa648a40328c8b007e1a2c6c440878032118c7038ea51a7617341128c1f003606c486387f30f8a49dc75487ed101e021c74b86cf0cb60a7431b82411b96028c8a440878032118c7038ea51a7617341128c1f003606c486387f30f8a49dc75487ed101e1fc441f87eb0faa3d143df8b91172a12b423c8e8d07c2442c20d840f09de01dc0fc8c8b007640fc6e58f2122923624120916f02ee0a6474085f7061e0e2428980ab01622154043848c83f334ec7038225183e06c4481801b218e1fac7a287bf1666415c6e58d8903d618dc01f8243029a07e40bb92a9122d01de05180199602006403b81fb048a280469d424583f608ec03b8025014a0cc474f80892462372c12282eb0dca48aa175c5c71d2e322c75486bd091618e41308ee3113622644438f5d131a058c2f691bb0c2e362420581cd05d50cc637a92d4848b07ec03b8025066107ee87a807703f63a5c01282451f82029449a8089011e12ec48d84b1097e2474832891e848b01dc0fd8e971a76381c0128215046a026c6e584011d3e1b540d984530816091474687e50bbe43f424b846b1b11125e0d98243089511ae0268efb23d60512225c5c70be6497444188850f7e1fb40bd816580020592122ce07048a112a229c1b313ee3a3420a8aed1391100611a8dcb042a453474684011d521b7c22981991c19114e4ad840b229a3a347f186a3097e075422582431b1110060128b93172e1b1412484010862110c2258199035e066c7298d8924e62b54298444ba22210b63f691a0880300941ff8199033601f40268d8887ff44443f587bf1e8a) (ReplayFast.packedGroup 6 0x2a6469d81fb1b9618dc10f848d033229cc0cf8c1f092e322c02180851002201406d84931d19036e01180da892f009413a804922ae13d491f923521e610ec82984570ac6121a246ca991a7607ec6e5821f0b9a17ec374848d191613dc3f58c8d1116307c74681e7092710ec315448d953234ec37482750926394c1e68c1f03ce12321e6c01b22d61fc43e883cc89270794246cfbb057d0f3601f918a83f709bc324808680ef011c01086e9003209cc0e780a30575011e01080191d52011c03b8a01183e07ec74f83cd1b1206b42f68c1f08c611f42418e971d1a491c35e85c508d72d5c32043cd8042011c03b81c3047907ee01080471f9601de0238ea9003234ec03b8e9f03f6362423e8483046a3a5c746883f0d7a1054444925c846b171c231847d09063a5c746802325fd07ee75480771d3e17b469d85c7008e008400c846303f6372c23e84831d2e3a3435e8023082a0f8441c883f10d622247108617191608d452341fb88d6011a03bcd3b00ee011c75480210032118c37a89c71b1207ec1e6847d09063a5c746848d183e079c21f448d8ba6008c0cf803f082e485c8c4447f807602b2235c02104d62c6221fc2bb16da0a220fdc021008e1bd403b86431fb1036e798910b000e13bc06580db1bea334a03bc04704760082023cea9004200647528047042a07ec03b8dcb043e484a03bc2151c7e0854752863508c62e4c5cb8d3b0b9a02342c4812b048209b41358c8b1b12010c03b8e9f0d6606848c48425863e1fda03bcd3b0b1208540468b93172e04ac1358d890bea09b464582410b9a18d423180771d2e1adc200c48b0d0e0ffe44c831f90f6195a0fdc047042a3aa475280210032118c60f831f03f6372c0178a991d3e170c359840110ba0ffa200ca991d3e3cac23c81c31d2e36241efc41f17f507ee60f8ea50c6a008400c84631e7a36241ef8e9f0b861acc0d683ff17262e5c0fd43df96b2008218fcc1f008e08547548ea50c6a008400c846317262e5c69d85cd043e372c18f8d89033e0f7c74f86b307fe07ee23c81fb1d2e4b4c64543df9d5217d40cf8ea5008e087c6e582150c6a00642008c8b04ce464c3fb84251d1a11e474b86b707bd109641d8ea50b9a18d4231910b10d213bc392871113fe3aaa200c02100322e4c5cb826d184e44242dc85bd03f610040f282bb0e02162436d4401972e2e4c0fd826d2212100481e41fb84da02340fd440184da1c041ea82bc863f3a940238d3b043e372c04685cd183e085475480210032118c5c98b9704d60c7c74f8a4703f60ffe60f84011d190c7e02382151d4a087c6e5808d004209ac10785b90b6a3aa400c8b93172e20ac0e78c8b0c521c0474b84c31d1a07ee240812a808f3aa475286350042006423180471d3e17b43598a03111a22447a2886b1e6207ec18f8c1f03b200a41ff8d89084a372c1e6898d256a1a1c6458083091249c2212c1d91fe208b42f285e71d563a3423f836319a50ffe01481d917262e5c79e804d1b962634645901f04e248fc03e91ad01fa153c784431f83f63aa400c846314062244798888d0f7e1904746831f1b12167c1328e80863f00840e182371e5507ee754801908c6280c44887ef111a3d143df80211a764adc60f81fb1b96263464582351b1206842ad423584e2073402490f3152e455a0fdc01908c6280c44887ef1a764adc60f8887111a1efc35981fb1b12068492e90c72326222c205801f19163a340468cd300923eac83f41fb9a764adc60f8021039a09ac6158087845e4372023c04715320082023cea51d52008400c8047183e079c69d85cd0c6a118c0438dcb03f6322c4c688090f8a49d432d8e970d6203aa0fdc5cd0092455c91a840b08763a5c7469275004620f41f040879a76173431a846317262e5c117808d0b1204ac120826d04d6322c6c485f500ee3a5c35b927509162eac446407783ce1c0407540479a76173475480210032011c6e580771b120f3401f819f0bea1c9c0bd407788c620ac645898d10121f1465e40478b9a008411780471b12067c8b589030fd607943df8e5306fa3a02023c08d004208bc00c81cf04d6240c10591d7036a394c18b90e6804300642318e07010e00840238e9700ee07ec01485e1046a3a7c18f821502da06640e38d8907fe120c74643ff8be61b542e284150c2e220c44287bf107649ac1f08c8b00022ccc235431f808e3a5c11a8e9f03f601dc01080870032381c36a8463090608f47468199038e07742e284151b120c7c2f98dcb0c2e4c2413cc883110a1efc41d817b00020f8211ac48d03f701dc0238e970042381c00c8d3b03f63a7c36a8235042a24d47908b3309062c646c48c8b1d1a0904122c41515a108d669d8e0703f63a7c0d980471d2e008400c8463046907ee69d802100ee07ec119c21518e907ee00c8087004201dc70381fb1b12066c36f85fb08c6120c7468fe308161d1a0fdc6df0bf6175431e81d51f2a43bc77886aa80ef011c74b8021010e006403b8215194e08547548e0708c62e4c5cb8d3b126a120c74680230ba607ec74f81b3082a0f8472c919683f7121423a8b150c862c640468025090617540fd8287009204fc7d88e550ee617fc7ec8ee90c3649c20fdc5d5163201348de804503f501de0238e971c0e3aa43628021010e006403b848d1d3e08cc6e58639090608f47468199038e)) (q (ReplayFast.packedGroup 6 0x34dc6c385cd00364a0481181d3091900f600c92b1042a01dc01e8cdf158a361201ec08d0855008600c8021007a18ac4908e011c061ad431a8b5f16c24ac4046868f23b204ac776858301230f5c4d3403d8ca2008462c8019007a01dc048865c8d233a841128d36812301dc62c803d12224ac47e0802d00121ac431d848908460244903904d0c3e1a2e53f89a68ca3008400c862b0ca2380470186b50c6a17d43458c712326099c3ff88310d0a1dec6fc468b8ca2380470186350d6a2d7c4908a5d25620234345868f23b204ac1eb8eed0b062b6a347c5f5048246943fc8d048d173f0401680091c06189404884890cda09946fc466d8bea46bc8d2465f9e024812328c0770ca219760b9865f190e3174750865d2325197e49082251a6e302c127865d8f7e20341e582a08ca34ac47e08009005a18ec24480910c4a10f442784de8c7724840208ea11816093c3ff88310d121dec6824041844a34dc31a80408123136c0488fcc8c57316410a803d1a063804701801b21f2173435a86298fe61f1429b403d842a18a43668215007a18a67508d351816006c7db90f8807b085401e8d2f1a6e172c31a8c0b0bd71fdc2bcc87b0cb100f610a823480430064010803d0af2380470186b5149115e600c8077007a0084524403d803200f4490823918b24ac40e9849b02be340c2f58c7082bf01dc2bc8d2f1a6e313468e801d02bd15e649085790545126e0468053093508e611c8cde89374a4c13b8f831f42030201ec021007a085400c849b1a06380470186b51589126e03b8910892f01dc00d849b0ba6125c088c11118f100f60108019007a340c69a8d3719be1ae42fbc1d30a8f347427bc3c707a6253a01ec2150042006400d803d1aca36146c386b90b9a0f2c811403d98b2085400d90f90fe61f1400c81d307a600f46fd8e011c06174c35a8536807b006401e80778d9a1b0c750403d842a006403b803d1c9901de5628e4f007b0f1c56e402180324ac403b8921007a340c69b8cdf0c02008479f8c4d04aa13dc682877b0a8d13de30091d7032647647ad80111431008662c8d2f003a34dc68186b1256200840e98c4d1a3a057e01d84f6807b006403b892114ba1ac4958808d047217dc3008f3f054618a401e8d0502be2c0c1eb815302960efc4da45479f8200240ca89931499057e701877b1bda0f4c2a383b9146616d47768210807b2d7c04691d723b2057c6f6803d025518a600c892125623cfc151860114ba15e45818d05077a0f5c0a9814b136917de00c89210d624ac40e98021054615e42f5cded02bf00ec00d8113079201843e787e902be052c6fc45798076006c49082251c9a3a8427bc3c704aa13dc15042a398e2089464342399aca08946c24021811a074c13b8f830042108a03bc6b10032085403b82a3047215de6b28cdf1b0a361c62d8c8d14ae288a11cc2150d62316400c8239048215dc6818d351a5e34dc69686350b960ef47b045778482006c87c87ed101e0a747008ac51c05151e1e98ded1c0637e43bd83b91faa28ca25dc88b14ae3e0211cc2391a0634dc6268255120908e610a86b100324ac400d85470b8245ac25d87f30fda1f1440782390a6d151e8eb8601011a452c00c862d09b21e0229bce011052380a151c21525624a041514077842a1ac400c80770547359466f8d85046b32343f6880f07960a8a03bc2150d62316400c81d300ee08d46818d2f1a6e3474626801d144600ec27bc8110f9a462a11ac2150d6208d424d44bb99122b14643449b80363a1c7238dfb0b9a044211ac21511161fc43e885d300361ac411a803b00c2125c0898dec892f222c3f6880f0ba6006c5119023091b0f1c72742358036085411a4239944639f41de9022846b31e46388111878e408a06dc4db2192269a03bc1d300324ac4046827700a6272c023d0f30043452c26883d3134d0066010804700ee036c50082390bc2307c5ac8e9f003206640d6816d1b1200240884019804201dc06d80191402307c2318483153208f47468e9f0386075c4cd801d0c8236247298839108200fc2f98b5281b7011c0108077003234ec06d8199046a307c42b8d890342383474f4453804a2b5211acd3b0c7a1b9402e819f148e29b46c485fb10563bc486240db80ee011c010801901b6307c2468dcb10ae362469d823b08a6322c63a8e9f0be608d49068f1688a708ec37282751f360aec0f183d481b734ec03b801908a6362406d8e97007e006c23184831d1a174c20b8ed8891b01dc023802104de2c62229cd3b008e01dc31e80210dca00641398605246e1aa422b80db22d2064c0cb81cb1862394c17a82f305b63aac66988951c6d036e2298077808e008400c8ea500ee3a7c06d8d3b005e08dc42e80db1a7608dc2468e3f183d123606d8d3b046e118c2468d890936125c74b449b83f6372c23184791d1a44ec12c84931915125e9178885107619042a3449384ea1bbc24d900f0d5a43cc0818fe0891b017413986050386064c79580391d1a491c320801d22b9036e0fd8dcb0c6e118c10f80db183e215c6c481a110ae36242f981fb1b96087c31b85c31f0a322c13a804921e6126c74b86c90cb6223444887bf0fde431c000801f20aa334c19992951ca5036e2e18463256e1fc43f9883f0f8a190432d8e8d0d9211e474b4077808e008400c80771b1217ec3748ea508c6) (q (ReplayFast.packedGroup 6 0x3e9c5d6462b8bda17d46c145eb842a05942f58c191d321d6472685f783a224422f5c09f042a1734074888b0756119c0268aa888cf010460843ab9cea01061de804082cb31640b283ab08ce321c743858ba3263edc44544678bea31642e680e911162c2c64143ab9afe316c44582550fda203c1e5829a82cb31641758c1311161fb44078f81182104fe10a801900ee008409f8c190756119c6c2824f1cf61dec7c08811101a1fbc3e1886b23122f7c0b2449b81fe0052233c215256202342bb82eb1d32171c23385830286138c666840b086a007c8cb90cf21f10eae0108c190092085400c807725621c1c0238c59246a361474381e9049e222c72687ed078e162a09fc0192562008404f821500ee18d42e683ab007a04fc120831107ba126c22ac0e9218e00042f591888623173422a413fa56201dc01e85cd013e085409f85830286138c20583110bee093c54245f79b06126c8cb84bba19e222a188c5cd18b2331c07490f8827f4ac403b803d013e023409f83110936093c50b81ef08ce124224dcd7f17b610d4198c9df20f504fe2e68635013e085462c813f0661123e02483f394c601ea01ec08d04ee15dc02984670ac2161c2c1803d07e62b6c8a5878f0c0e065a233c12f252110ae90a8b0e8757173410a801900ee0084958870718b2011c21583ab0482115622a80e91116431c73a80011f023dac8c440e98c6a03a222acd7f097635f2215cc590b9a18d410a8143198e03a487c43ab98b2027c958808d06220cc660984910882012483d8fab08cd0c462e68635042a04fe44580e98fe61f1432c40478e0e023413b80532502272c0e980468043006401080e90e1604fc2318d031c02380c6fe86b70c6a0c4410a8b5f16c24ac404683310756103e2c4812a8757380431a92b104ee1a3c6b243319c02380c6fe86b7030504fe010813f063f1a44151c0a3124104fe07482a31a6a18d459a80192562008438580770146248409f8a5d011a24442c4812b063e1a3c66f431f80ee1c2c2fb42a381d20064010870b00ee028c49082251d222e1c9588a5d011a162409582410306126c6c28d0518160ef47bb4183854640bc8e340e98042118c23c80e91a0638047018dfb0b9a060c6ff841d0661060e0748019004211bc23d8e0308c6340c70086350d6a0c4418f8c7108f237ec2e6801b030635942fa91930fee20ec43483e50e221c9427789ff1c09060e00c802108de11ec074860108c6340c7008e030c6a1ad4188821516be2d84958808d014234143bd81830b6a0844776897a830704ac32f8fd50aea24540c18efa863f085470086b50c6a2d7c5b092b1011a08d41d58d64862317348b38c8c81d3006403b802108f611bc23c846301d224843488311081e313412a8d3508f234bc2e58463003234d431a89211a0a0ef4150831f101d106e1eb8952881f248415184791242089474384630032174c12a803b1242089400d8d05077a0a844088f310f9a0f9403080dd199a033c1f1c3d7029623c2188c9210d22297403b84ad256202341888b351a6a08d431a8cdf07571a3c095431192421a4452e80772562023400d8225170e2e245c28e870ba608d46c28c0b0c761fdc41d83e1081e106c0958c0b0ff620bc12780a7124202343478d050c66115433e83bd0422123c1ac885307560ea407a831110cd08d6949916d0aee04ec7be40e980320084231847901d2085403b823481d3085403b80e91a6a34bc31a85cb0cb61f1440a8f811a5903a610a8077003643e43f987ed0f8a203c7c08e7b0b9a49da010c019004210ac074413fa542017434883e31a6a34cc69886350b8617b420f9197110622143df886b1076302c88c82391a5e00c409f8c4d04aa122c343413f9e7e4a4c8b68f8300a607cc09f864b062e0dba1f1c05d003608947488e99083e171c8cb8abd111208e43e8922905463cfc8b68f8303e60c5c71882c505d23a8a074d2b101d2340c7018e010b9a006c6ff8fc1005a00c46578dfb083a21c4442883b05fe0f8c3468e0481d32484383869101d234d41e583d725c103a649092b1044a03a474c416f883a05ba074c5c7044a3f040168031199a3a1c20e9197110a222488d80e88aef09dc573442b8032008410a842b1a0638047018e17158908d675082351a6d10ae00c802102bf1c1c03b83cb00830f5c4a7403d9fee063a010c01925620234010870b007a057c4908a5d008237f47008b5f1c061adc31a868f0256160c2ce8a5480830064010803d02be248401f80770d22302c3fe87d10aee089431a80411a624b4c244842b189915de7488d350036019424bc40b082e12366248e868857006449086350d1e108a0afc03f042a057c6fe8d031c02006c64687f1107e1f4488c8dfb1892102c032415f807e01dc0888ea11d2634dc00d8c8d0fe220fc3e8911900ca3a242058c488223302c1278e40807b0084958803d1bfa340c7008e031aca057c10a849b18e204442618dfa82bf380c6fe86b7158900f600c8021256200f44908239093601dc38592b1022212340af411180623f0201ec01900ee00843858215007a15dc2158ea11a6e1234088442b842a006401080770e1610ac246c1d3122110ae00c807700421c2c2a38497022231247488c871dde471a088c0770036125c2e68c8d18921fc420587d12452044201ec215003201dc958803d1d42) (ReplayFast.packedGroup 6 0x6c44908bad04aa30443bd83bd0186004406d81ff03120b3c60082e9183a106c2eb8a7e81b7475c9168930818718048e081931326106a01ec00100420664958808d04ee15dc1a08053032604142dc8edb042500865dd81b103362f6a000c019004200047008e0317f218d435a803d042a0104061870b1bfa036c638902f09164b4c51f823903a237b41e98d0507722b3a06dc0c30e16085402080251c02380c35a8b5f01d24ac2061c2150082118c0128e011c061ad45af8b6125620234237847b081e030c09f8287009a036a09fcd030482085470086b50b9a18d45af8b612562023411a8d6507fe3412061c025011a1c1c175813f050d01060128fc1256100f6000801900422fe4490803d0e1637f40518e011c061ad431a8d03008231c49698d65018637fc8a681d51bf6119451e40c39c02380c2e6824d1bf6030c442875310e2381420592648187380470186b50b9a21ec29b40418d6a0c7c6fd914d066237fc2059000807b0064010800117f200947008e030d6a18d46818041007a31c406187071bfe0c440268d6504ce46ec225848908161372188c5cd15520fcc6fd840b0d2a222a061cc5905d637ec2c58d648083173423184790cb63b5c6fd403d804200045fc8049003200947008e030d6a340c2e68aa91bf618a44454001804200649588077007a1c2c000804101861a441c18b351a620c4481791c718990e0e061869100324ac4010803d0e1600040208077044a2e1c74881830623085401280e98092162406dcefb1a0a1dec5838eed244d030e151800080830a6c151400180424ac400082150cb1000601e870b003201dc01080011a6a2f2469b86350082337c24a85f50bd5010648881d10a8d000600c803d0e1601dc01080db018600047508e93191224444b284651d12453474d8fa71b0e07443ac8e4e80030064010803d01b6030c03b80410002361464385f51615000632886350b9a0c441c1914d0c5603a48638001053a204440687c310d64624343848b18b50e0e31a84251afe4b4c64143118b9a03a444590c71d06007c8a684548083030c01289210e1601dc958808d009a00540208e91190e0954245892d122225b40ff81d10fbe3b8473d83d307050106188914d008209541298c8080830234012842b0b9a03a48638001000601043ac8911053a074440691cf18f101060208e78885717340268e8f01d21d648638e49003e074466483ab9f5601e2188c5cd01d2222c1d540c3804a1c2c03b92b1011a10ac02480c31d423a4c1888d87063e3a248a68e9b0662102c21c844b04821244062899d215a40e47f590d886630094198431f88ca2592188c91103a213dc72740c3804a4ac43858077063e0c448a6849501863a646c2844b08160cc224ac24f1b0232c42ce89748187173431a914d0c56012404680e9218e000400f8455125a125406184890d0e226c43587c3101a46247c08d7c892b02fc0678bf31946332c205844a88ab3a3c6648efd0ea63a52188c3111d0e3614445824f08590c462128d7f049e0c42212c5cd01d2222a18fc70b00ee4ac418f82530bee4ac40468577019e39141798cc4863f09dc54240db807a006403b8021182a306460d80db175a0954245829d102220343f787d5218e000400180ac81b7008400c80771832306c06d8bdb12424ac4046857700a6027c24d424d882a125206dc5cd0c6a093c22a403d807a0c7c00c803d08f2118c03b802101b6093469a8bc91a5e172c265842505d61c1c69985f70eb23472212cc4d0c6a337c212919289974ac40468a5d042a2cd420782411a6a11e469785cb0c6a11ec2378463046a341466f83ff8ef617d41ff8684849b297410a847b00ee4ac40468225170e3064012840f049a0a1c175804d0e0e3bec6828faf0ef60ef4902877115be292c128c1d107a50936958808d14ba08541128b87081e009423c8e8708f611bc2318049046a341411c877b077a04fc1268e99091e102c83d915704a207b2247c5d300460f8472c925c84a30474850424d80920094220923520f607a485d83db09c22b7c77d911d244d04fe02484cb09aa030c803907a81b70a8c01e4047849e462201ec01900ee008409f8d370d22306c012803d1912011c3838e9b01b6361c93585f30fee1fb431d40db809a2aa4744888b0fda203c06d82511cf9036e3698e7c808f31641758e891b0e222c126842c807b0064010813f18364ac40128691124234dc03b803d1b0e011c247840b088210d474d8e8909764972023c021027e306c0248019256202340128707088248d483d861b0c4207a48f290bb07b6036c7d58ccf0e624a6a01ec047007904fe01092b1027e19664908fc1004a0a6e5e48225183104fe00c80770042085409f8d35179218d414d8c4d0cb21c1c69987591a3a17dc66f91930fee21ec43e465984aa0bac2208cdf2376489424483c709b6347485d81e900fd0a6e09f8d350c6a085400c807725620a6c01e8cdf0bea093c2f5cd2d0ef63e040b286848537008409f8bc9009234d431a8019013e085403b92b10e0e011c220923519be41ec0f485f5049e42ec68e84db078e122414d868702cb20c440a413f842a006403b8021027e059438385eb0c5619646438b0b1b09196631585cd01d218ea328c24f04aa316a31dc88b0c76194421a80bb2262138a328cc83161635fa31dcbdb182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec6fc8c71216e036a083c495020e0c446ff83830031041e00081070929126e0cf8bf8892b0f5c233c2350031115622a819b034e34ca22accdf0366360a14ac29512a110e61eb8234885736042328d7e86031ea418044258d4a2854658441b8b064ac432485fb1e0e29ec09a87710b2e25f4849907887ff023472a821085d30f5c17443f38bf618bc57486a687c7413c31343cb825e29e21e4c599119105564ce8154877f3ffc8604235846a2542188c3d706210ef64e7801887733cc42e742438772318c1218c5a8773091c9624331975a091c5f4431180320f2c4a8424da176160c44e82df0282034489890f6820f1b9c658403d80522dfa000c107007a006400083111bfe093419843838ea638141a0c84f0a8a1cba198c753104e3812126cdff1c020cc45388e030d6a093417443319c02380c35a8291049b1d4c70285e5049a47ea03bc33100ed0c4608383110682413c3174341807a00040e48d6503c22fe41888a710332160c0838e011c0618d400c86b506821de41744341807e2d7c5b0829b25b209046ce8231249d0c4601e810700020064701926103be0f6c6f68e010d6a0f2403b415f82be2b32083c10700021c1c93081df07b5041e383870b0032000408384d70681041e0008707007a00641c181df020e42ec1ab41078bb6077c0838019134e0c442ed81df0c323f7c4c5834e8623412c18843838e0e176c3858e011bda0e0c26c90bb077a18b403f860117f235940d483b8877b1c2c1c184d91bda1c1c2ed8e01033207840e48bf90773380c6b285f5007e3d2c6fd85cb0c6a1ad4017886f1b3a096c0bd87f710f621a43888ee5042a418439587551c0905960b28a3087071c1c1a0c5db0d150a6e2fa92d6807b006401e829a86631e9c94c431f8a4215ac3c743119166269a01ec03d00021c1c2ed80a31e990c0e3ce8a1085d32b743cf8b06859f024c2bb421b95aa0f6a0afcaf10f422bca01ec03d02be00620c1d0bb209e01fa01ec03d1e52000209fc63525a501de1808ad6807b00f4000801900ee04fc0c18c17034e2f6a0c1c1bf034a360a09fc019000200f40c18077805e21bc03b821b0506010409f8a171eea1c1a09fc02f10de086c020828300ee04fc383892c827f00bc43780770436077c09f83c700820a0c1678a7114e90b3e1ed8d18853f32fc540421b8436057a14dc07712f10a468c18b06849b42c43a1878e8437086c0178b5c843702241ed821a84733d142ad421b805e029410a895100ee0f1c6028e4f022235c201ec03d0002086c00c42358f4e25da0c1c02f0305086e017807703061c1c4bc418383323dd201ec001003201dc01e81830e0e24420c1c03d24c105963d38a44807b07240e2803c827f31e4726821b1b5901066d18249048e322201ec70700ee0f6c1e5894e800300649588001033200f4681813f008205946b291411bfe08d46fe870b1c02380c35a8199014624840c18025011a0c0c8ab423596be2d840518290808300f411a8dfd0e16006409f8041042a00947008e030d6a18d468185cd16be2d84000819902ca35948a0819d0bea37fc6f6914d16862b546fd91170046119432d888d112216c4798910b07c21c942058f971c09059609f80252562023401e8b5f16c2340c0008199009a059403c807d002a3bec6ff854f1f56477c07b81b7115e0c5c6f64235827e00f46818001033208d46b29141033a37fc6f692350092093211ac03d027e2d7c5b08d03000206640b282131bfe06dc6f6413f807a2fe400c803d2562340c000819f1aca06e46ff81b51bda06649408b610c022c0c63881531bf20f5c06dc14b077e23c201ec0010332006403b803d042a297406d813f046a08e48a0819b1a662cd495882910e1625e2148c08d081e48d40248286846b000401e80db027e0664958804d004a023403c81af9f56428209fc05d042a196495840e9844a3a6206dc03d2562000401080c3053606c40dd8d1d1a0a066452e86011606085479f8291189a054c1f1403d9242028c00c80770002066401e80e91a6a036c66f9141034634cc68e914d1a5e06bc126813e835f45346978d35009248d409fc70b063e34c206dc019007a03a469b8d350c6a2cd459b80770002066495881651a6617b40de8d1d042634c406d8c4d04aa122c343886b101a0f2c14f40db809a009404680db00f103a600c80770002066495881b3035e066c09f82351b0635c46c2914d1afe03a4126d2350882013c03f90bb023a136c90584aa846b0064958800100ee04fc0d781b3004a066402681650e0e3a6c642927f1706392c1098e8f091601f4777896c8427013401285ac82cb013400c800103320bac8de870b245a009403c90bb118a2b6a09fc19b036600940cc808d0092455c03c80db1b0636148a684411afe03a6385831f1b01036e8038576807b000401e8d370362306a01ec0010042030c300819900324ac49408077007a1c2c06d8d351a622f2462684c3176234ba06dc199250206c45d68c1504aa122c608877b077a1a240b2829e8187030c5e481bf1a65030e0d981b1182d00f6000801900ee00f40618d351792313431a81bf04aa34cc62c8d2f1a5a172c06d40c38186006400080770362119a061c019007a01dc3838c59018634d46978c4d0c6a172c12a8d2d01b70ef414f8579101d030e00c8707007a000401081992562) (ReplayFast.packedGroup 6 0x17cc2a380a909aa1c141c1840b092a119c157809d0d6211242e1815f08e60fa430b88830f7e167c12c8175112e1a4c0638fdf1ff905d600c849508ce0adc3c041518152187c00c80c194fe273a054c49508ce0adc00080a1014605a4000849508ce0adc0ba82af014611ac05491d902a2439c18b83d48153028c04e892101420adc8fe82af0b86128406086ef0c0a46d4877838303263fdc267841f091e249c4ab80a911e5123e22b9168818312842a382b708c61ac438284790182190420e883f112624240dc8d3519e218dc32b446b8032125423382b702ea0abc37491d7245a273a0bac49508ce0adc00080a1014605a424a8467055e0adc00c80010146248404e81750dd21bbc0fd84a107060ba423591570b3a15dc0d083f3125511ae0af85c3077b107c4844175877a125423382af056e006400080a3124202743588eed245a47640ba870108f211ac27b807e82eb028c490838305d21674487892b02ea24da235c4630b8611ac2f5840f169a2cdc5be848f170517ae5a58b3516f62e04247c41d091d11ae231815f08d6170a2e7cfd5134d11ae25082e90182151c2f9841d08d5173605a8a788b872c44587840f08a516c669b821f1b8d16b655788d687c7014c87940c187c63a1a000c0010182119c2c5c2b7056a3d522bcc5791d0a107c6094579882a105c60b40c1803200040608467055e0ad415b8b3923460ad449086ef03f60e0c15782b70dd215dc49081fb05d212840d08cf11a5a095c21545778b3a243a2a3c5c30b8e34d2250c5471d31096617484cf09420fcc12c85c717d2107c65444cb9d1e34c40dc8c1488a72f2460c821f17d10b7616d8d1505ba327216dc2db05e632e21f9ccf119be0964626438387063a421d5ce9b1b86098464242c79b7a34b410f8e7a818303040008237005e0b1c15b8168858f03040178001046e02940449231000208dc00c82c70572070c1f98d18858f0004132c237005e0ab40b440278092009c1d5415f84ca4a920a8c18f0322003c7ac41078f1e44fc10640d39dda08343c940c18032000406086b101a6054412082a9055a0abc4908b39020e1de491690d108a6133c2ad82e902be010c01280a500fa004c041840b0996151c2e185f315a234dc67886350d0a226c44c87c310fe3d740bf871103fa0b1c16b8d148ab748b487d819488a724841388b6d02bf0594229815f05d30ba46c245479a66087c6e144cb9d3234d45688d8487ef3f141fb426588a6057e0d081ad1791054606980190002099423382b701821c1459c89210996133c4e7922d031e0fcc0a8815f004a2aa427b80788a6f051481d913889ef2d941c9912c82bf2ce4916818f120a057c26dc14b13ad133e2618c8689970adc59c8f8d1fee2d2440f825f053d130e626821f18c5114e6998c17033e360a12fc45304be361c12b8dc688a736f473e825b1af9099600082b3056a034c00c89a71a3209941f9831f863e165c91687950a361f9a132c001056a00644d38d190566059404d809f01a60304132870487ff455c267924887271cbc2f44265a45a2d241329157099e49c2132cb6302be097e132825f1ac1057e73c8d7d035a3042069c001045e006406982af23b2057c00c40d3845e023406989a70623434414dd2050f25034e0609231004a00b41178b39010e0ae48ec85b9134e448c89f819721460d440f840c18e021ac40698ea11d2234d40608dc50c720a6c15b82b5055e248459c91ab1b0a0c44643816325a50c4615a8b39055e3a4475083111f1a3fdc097881f06e239ec2ce877b07250a6e6e286390e023a445c58b870d620ffc12082a9055a2ce42618d850536321c24592d323ea067460c8e4d004a01f4218844308a62c9c298429b84822db460c8e7b033e00fc3bd829a89870ab48e084659326269a1ffc3ff0572073c23243ff8e023a4410a82b307fe11966c2825b1a310ffe41586011842321c60c803b09164562060c0d31a6a1c047488ea10d62023411792311672009460c8235056e0abc7ad808723b244246c286330182067c9698c8681a71c041ff80d3046a0adc15a82af12422ce41c189cf13163ff48eb8f8d07e610ae2ce892a8837157c0a240d3845e034c157838fa3b2057e77689ce81830e3c06084a30a5a3b6a069d23100620094117892107fe1c04358841b048209b413582ad0f26057c32991710856034c2328d2f1d12304c641848b23e9034e74980d31a621dec0cf8a4c8837021c2da912d134d0ffe38084c30c4a187c30c83fe87e70fcc6c38d6104c2316a1ffc3ff1fbe269c15a82af12422ce4188829f0326106c17443ff8ae615bc2b285610c9608bc1ff44c3989215bc38089cf23ce1dc43b78b41046a0ad4157922d12420c448eb838307c6129c174846515ca28ec25a896087e70fcc953825b1911106e1f9825b043e34da1f9cdc704ce318a1f1cd2f043e36fa1c1cdc1043e34c2188cb390ade158487980890182128c2968cb485d3337c10f8d6084f7021c083c2af134d036e20e8ad08003041c24a83110032000406d83830bf609ec2c18b5f16c24ac4324808d08361a9417480a30142084409a8fd30ee23eba174c583142a37f42d0854b17e5036e24a81070622000400c80db05d20e0e1c18dfe85d317ec13dc5db07c5036e70092b104f6036c6ff427b8d8e0ba206dc6490b0617ec1f98c3314e2)) (q (ReplayFast.packedGroup 6 0x3c3a13ec32f1525097e4c08035134509462a690aa848f153484b4243933a3b4a11dc5b52209065e0cb89f91529086e4a98105820a23c20cbc28f032d07ce5999044832f27a44ee416589a60f9a0a8c391070904e60ab8900820b0e7449f40c1806a259a048c15711fd02062d1852d193d01de2c18ed30a3a168a02cc4a9094e14642af85a28083237c469402192124074486401980320006010804100b209c4000808100ee1b940a8800100b201dc37280810082008413880530566269c91681970b66182437d86e504e20f8c79a845d0ce101de03b80818082000402c802104e2014c04086e50df60adc15a901f169216cc2dc86090ce21cd406380c5020a04e2040c02100820164138808121de2d24916829081030084020805904e2014c00082b105220c4c0cb922d0112119a02cc0210082014c02c90ef012202048d583d700ee0ffc386408181220084020805900a60f5c8cd92151b32455c2a78077134e264c040852f115d0246010804100b243bc060831f012103061eb80210082016487784550002016411e802100820f5c0298baf238216cc0618fd51459016602c80210082014c060816521e6269c34c922d21f6065a0b2c0c104be0164010804100a6000404483d303a60d140a68edf032e1c342dd847d022a042400a80e3030d0426006802d2591030603b80210082014c02c90f300020f4c1a281970c123b7c79a866880b30104010800104fa01640ea81d107a6009404480770e1a11f44d380a50cce3f5202cc021008209dc00083d700ee01640e981c5134e3f542ee8667124236843a983be80b30f5c000805903e617542e7405980ee00042f0868a80830084060804100b2073442b810902a30c7c4d34109808200840608059039a46b40008a01009a11ac148829f0f020ad40848f5b02ca01e2084c04d039a46ac42b8439075615dc0db914e80b3008402080c100b2308430291ad000248b40844059846a0104128802080830304020802100b20c7c4e7410984860a7a083c5b3087d016602080c1004200048da80590dca08ec15d40599c1a273c02c8913046a030c2f08ea680b317ac8e840418082086c02c80210082072c0e780c102a20a4403b82b1245a3bb408383ab0eb2453a02cc04100021b940b440418182000458c8059008224ba02cc0c100022c64010860502d21b7c3718235125e0cc408483db068a065c02c90b908922dac20e895c8213091c6ff40c1818200840848273000208ec18e82ad134e156c896866516710c7603b80c18042042413982af05560304026855b052105961a383d48183042415582a7055e008413980c1000219bc11e848308fa11248e884cb085615e457541098182090401080010c0e0f5c11e8165018617dc30c804d004a41048fe854f00ee269c2678eb513261c34457821322aa04242b9853682fb0c740be4619a4fe2d7a303c23502d2273c34d90990f2a44b42b08ba30a362e7a2fbcb8316c206cc59b45eb847a030a22ad22d134d030600084550baa030222ac4550002300c010448f948225d222ac2350042073c2f5443f8b7219c221ccd37189a098467843bf9c0a33b469c427b803a45ea123cc85048e370a121cb1900810086000802104f605a434d869904860efc333866508450efe13d802102d20004349863d077d090e13d802102d21a6c00086e51632090a13dc2910002269c01086e507ad0086000802104f63bb458a427b8522024401080010c8609ea140c08d201105a60b4897884bf43d40004021800243d421c80210502097c0a8442b8da21b0474d402180420aac03b82818042086e15b82348043244c21f8021004a123c11a800104360a04215802123622fb407585f70bfe115490a8b2916be2e3425489288bef2fb43178443222d10fe2478001047610fc7ec85b924f510fe21f815e835f02740d7448f846a123c0108281004a086c4e785f71fc213d22fbc48f0502090e121892e891f000411a86f50df60abc15a815f04be0a7c0128a7f0f2a199428d852b1672276403e44559bfa362c6c0442b88aa35948a08dfe804310ac0108d648237013408d8347024222ba083c48f020d01060208fdc8aef01342bb90408187030c6818bf9037237fa2f5c1d307b50cc61988bf88b870724220802923f915de1a391ac8a8f323401f91d289ef093c7bb8c0a899f269c34d8d188937012c45a449596862b5488b424384863892215c0210936340a0a8c15115090a4621582908923138484e84e2891f181c968820a88d7215c91691ac853707ec14d446793a23fdc76f442b8f361e8c58243f38e3230940a2429b9dda0a6a1c7c6bb0d8e3a82180cb491fee2742174c02523f9096664d8e48832700b490541759b5a393410f8d1c8003000400c81698f4625da0a8c7a315010006000897880ef01dc18087a515b102a61e48824804f009c71a8d70804f009c0cf923b1a39009e5e4819d1809000601380010152135424a8467055e0adc00c81510e0a181442b91b508920fa484889ce804f000424a8467056e028c05081690002125423382af0032028c04e80271cde0e3a013c0010152135424a8467055e0adc00c80a3124202741c18151094205d4013825903260ba212cc0a90002125400c80a31242119c15784d508560e0a013c491004e422a0c9c3f3034215da0bac0010146248417481510942) (ReplayFast.packedGroup 6 0x88c1148e148bef352c1138d088bd7002c7aa45bb9a7235541138d0e8563002c15889208b2332c44d3458586f628c2096c09d0142090a06ac12d01a90e361c689f28a8f006c0cf85468aff0de42854577836a2fc2228c5f308a1157649c86551539156e1d3882f0fb5029609680a520e6004c35745599faa448a25cd1e91571123e506865514090b76247876505ba12e44b142dd8eca2582051c0a305b908fe11f87c71241026e04d89208a7f22ec49045338b66449225ec5611e4512be8a18e9e878b0f4c74043c187820f0c1e28e4c878338041e08df2893b08a4688445b84620daa228c14b18e50fee22c8f71090d0fb68838fbe835f02840d743c9a4b21eca1d8c8490f650e960ce8d828747039c52c83a18ce611e459d439fa50a0e7c6ab822119fd0e7e10e82291bc50c566c8819f18690b6e1108c46859709b415d410f821e2efc11088be856347643e342a7812644247828574840b1f1c04691d90422481434f907c8407191c257416981fa2ee419140f58b0a2e3a054c95b0979028e03982db05de0b6464c400f801e0b2a005c00b01462de491e881b01523fdc47f80a30b360ec2079c13506e1028e051800b0629028e10180a3001640544bc40a38d62028c3d982a6814702a47fb80a313ea1ac400583d101ea0ac430880f309c6256c317833d1cc103ce054800b07a20ac47fb80a313ea49140798168815302a43ae800b040a0c563cc83d4840b15fc05440f580164aea054c20501ea080c04f809b073e16642748fe1216e1474296852f0151080e005820281eb25dc18a80f511cd0e7e0059244856b2a5c83d42058016081207ac00b014603d4102c205056a1cbc11b839881eb1d7c07a8fc4856b002c10282b524aa04d43b890a887330b7c401889c860701c491040c980da37c2007c0c911d60e8400742cb927a24041cf8930812b02544f5809514d60e7c54642c99aa239ac0da8c3a854f002c1ea420580160f42101d18f07a103ce42492870a9e468c513855881930e8c007400b801603243c2814c819303cc005c2050192002c1538913068a0d2c16482cb13de25fc50589e50606080a165d21d12ed0b263d88c76854f0a9c47f80c90f5a31dc4bb834b24390a9e489820591fe16441028199019225ec39c82a70f32273c2c18e430a763e7c3f19031030644c44b7895d11ce259c2998aef0176017c0788b1307f50a9e00589431fce24ec1a380a311ce259c0ac8034840b032415a910281eb039c1f680f484071d0450840c98192401c064809f01361574769851d0a5a14bc1e440f39fee401c1a940c981920d14079858308b6080c3cc91312062169c827818324c6244c39790f112f225744f88c38840715fc079c0f308b603220c8c8e701e70c544bb40c99276064410180c901e644c43cc92030016250c7f2897a819303244bf819122621e6490180c9001649b2101c977062a032447341918192279a0b4c31511cd032606490d716ca3f1407385e30146027c84480f5a1b63bea064c34b00160cb4064807521761e644a180f5144a27945518aad0a720b2a07ac0f5011628345038a110a721f8207ac0f5156a3f9457f40c9819205a449d88ff156a25c2064c00b128503061e98e9e812b02544f0839914c902561ca89d48017002c3ae800b012a160c09a809f028a0f3c117836b01a2284a04ac8ff0016028c2cd83d70f320302005c3a5040a002c15380a308a1002e10288fb00160254618820501910256102809511f5002e102800b0322080c1eb41918f3223ec2c488ee8017081447d85eb021614fc0058205012a032605183d7056a0a444774095840a1e642ad400b826a15dc2cb87711ed21d24411800b06320b2418b90f70146104c2ae80c91a2602548f588cb00fe127402d418f8322063c2dd8f9c8bd7081429f8347135514fe10281350146104c843822f08a30f5c3cc89f4840b08140ff88bb06d644343b984511fee14fa228c315040a07fc15385eb013e028c1b5831704fe02248fc867505920d1c45d87671b56411c4d089af08a2005405e89a48bd708140ff910d06d622ec3b9853f9d92104a102c205074b3fdc7c983a4840b23fc0ac820508b70d1c47343a58aee0d4a18ac15911fd081649d8315040a273a18ac20511fe15dc489832d06a62aac29f892f21e225cc7c38314840b23fc2bb89130ee2116c1a98aab125e1cbc878839f196d080e09a82050406421a102ca2b0825080e1028086801f248c1d288ec8017003c00582028b9f11e42f445778aee053441985770eba15fe051859b018223fa2bbce3d0aee05342c390028aef23fc1a5921d0ab700d40518af08ab303f42cb87492516212229bc2d305bd143e58c848689a7004495544cf904226c20f9d29d1ca5054628781f30c0504160a8810482370d2c08d43df8d7a0f7a109c1d10425112e0d0844a899700ac554429b845e0a6a16dc2ed05b505be0df816e88d71e6c2ac42e9839a0ba21f1c27107c500f60e3803c88cf120c97c4455994a2dc221fc1ad157910e613391f48857357496343ff8afe443a1f3c775218500060008e0687b719e454d8b0687a71e6400043bf82b227921d5c7770ae90e766d7811317d50e16473815d12a10cc66b98ce1036a2f7218fc589202e3ce214dc08d05350a7e3d2829e863b1344658429f8f362b820cbc9db032d0a3e03d804b009e))) (q (q (ReplayFast.packedGroup 6 0xb8439a88391ff10b864c7859b1216241c4749083122908062c98deb151615a42b785710db507be0c284d1206e1a741368081105202fc13b80bd01261c2486f8d690aa61ec419481ef03d9061626890370d3a09b40408829017e09dc05e8093030a1c2486f85530f620ca40f7887903db241c46a815711d106160c280810d3a12242cd86b1056a0c141008223044a066c0f68c191d4200fc605801b0ffa1f4442c8065098a102c20b846309190806182818509a2080434e826d01020ad426884890e161ec418e82e117fe08a45fc431d9c0608a470d42e1833e0904358866d0c6618d4700858505f60b8430d86211c3a30bc6f443058d3a09b44148081056a061426890370482122435883af178a343401f85f5063a1ec43788d0b0c6a1a1c336889b033206a43e18d01060a05fa1d7c69d04da20a404082b5030a02fc12084890d620ebc5e48d2d1a6e0694605866d0ffe18d44188d350d121bc43bd8d3a856b134481b8025056a0a021d7c22709a2263c2cd81ed0e1634145e887990f620ebc0d28907043610a43108625026a233c83b41ed89a208020c2c081105209b413b84d1030a07b41de8cdf19b6089c1008ce6877b13441de8d65045208046b643bd89a2088c1128d8504031bc465841ed9ad633941118d82830b160c268869d04da020441480bf04ee02f4049859b0c1a1c2486f85530f3204d419481ef10f247b410081ed030a105401a89b68653190c2689037065241fc2ef8a970c8d0ca609a85831ff20a02100c60d03de21e48f681ed030a0f7420a8ff9146907b6306887903de0ef45e04185830a119c6b341858446119c6bf4081830a0204414826d04ee002c268903706a207ac0f68625013e41ea0c2c081040209b434e84d1030a0ca43a280bd04ee134434e826d040202040c28329013e024c87181012195061620181848653198c2df86210e11061630d8184810307fc1368277017a1a742a3883d10661344285906f00160d5c79d8081065120f62688709013e160c8268efb0b46330c0a2828d104120e6201924a9067134481b4547801607fc4c780bf032e20a41368277017a1a742688547162a1c222a3c00b069e134458a88331072102c81b9041130a35cc68f8c070a8e395a41cc00b069e330c39683989067002c1a785d7073120a634e883520e11f1e2f087c6904f18e40428afa904b0224029801490470b1410748218a3641a240fc2c50c8d205e16286ba902b175c96047f98232047c78447f199fe32b417f8de4831f0c5c0c747e996ca1cba3f3c74906551f866a48ebf05fe335a3efcfff1fb51f6e47984c111f91f4e13690b6870b0e144bb46498c9208423e7c649041d1f1e2ed87088f8b182c2df47bb87a62e4a3d4c5c5082a17b472d47a78b8a107421f465388fa32c210ac2150ca51e9610a8f528c7b085431e4559842a15623d1c2151f69029610a80a488b7116c49042cb842a0b2a153c215054d081610a820482a308540a84203842a080a3d0c21525c9002e0058920820f0854083479d842a4212267c215099d0c4e10a831281a70854069478f842a2ce2140c21505010c4610a83108f0708549734781842a29523b4c215145d103e10a840e8cbf085432f4765842a40123afd28312411d0610a92bc8e7f08547a7473d842a4afa393c215258503e610a80f88e4b08547ec4717842a476238ac2151dfd1c4e10a92928e1f0854934466b842a19aa14bc215052d154e10a85528e1b085480946638cc624821b1c21506c5108e10a84228de708547d746e7842a278a371c21516d91b7e10a91ca8db708545f046d3842a32d2368c2151f350bde10a82f68d9f085495146cd842a4812106c21504191b2e10a8ab68d8f085488446c1842a205a35dc21520bd1ae610a88c28d6b085490f46af842a3f02355c215244d1a9e10a91d48d3f08548e64699842a3d1a34ac21522911a4e10a913c8d230854737468f842a44ca346c21510c11a2e10a90d48d0b0854833467d842a3e0a338c2151d9919be10a8c268cd308547954667842a3c9a32ec2151ec5196e10a8f188cb308547824657842a3b3a0b8c21502e108c61188920846f08dc490409f813e2482116c22d124108be117892084030804490416b842a05aa0b6c21502d90ae610a82b88577085415d420b842a082a15ec21505790ace159892085530aa44904647842a19c2108c2150421083e10a820e82cf059c490450b8cce2482095c21502550a96152892083ff07fc49043bf87a6394a086c025005a30640868ccc8433050c768421785ca0efc10c821716690efe5af821d16610b0e22484d50f75092e0eb81df03ba071410a834b029a0d143238f1909de142c1258785042a401432b82c3077e2b1a161c2c311b1195e55282c3157d092e6f38e291c5630046b78e2f04f6092c81488388a170d2c0a68215200a0de43c2850a8ca700b40a08fb120e516b613085ac8ca33ac46e882211cf108e63df82388c7b02342078b388c7706a48d2463787a63a92314c1432499189e7488d31044a37f230fc6110c2a2baa30ccbc319b206a4677460984521824606819d17c518260da819f1af1181e3038d4b043a3762303c229044233da301c603036e367a301ccdf035634721d2ce4b074a34ca2fbc00b0cdd0b2616485f7036e06e460745f7a05a34aa074c5f71a6603a46ff45f78bee) (ReplayFast.packedGroup 6 0xabc1e7828b001609a4192897906264bf48e288a5106a11844f8823b067a24541d08113186e19dc48643a1931211ac4c34325832209c485b426985560abc1e7800b0f5e0c4c0c880b511f242fa11ec2ab0bd508ee6da8e4b043a08f46914097879e097403587af0b02002c04b8b1508fa11d432181350b46483c18e866a812f09740fd8835013a229403587af12f216040058593012e09a41558087025616d42de823b0e5a19e45cd8757174909a604b825d00d6002c15d82cb04d609a419284e907420504212432584ba025c134800b00d60aec13588a50c5e0f3c04e80a10b02164c19283a30a9a40dc22f8fcf0e761cbc857846f09a617a40a0837307da11a21d1c25d012e09a4005806b057609ac16588a5079e0274050807f130604048f185210a56109402d8efa864b0f3c219426980161ebc03582bb04ba0f3c452831d064a10cc1d18982812f097409683cf013a229403587af12f21e642c0800b0b2609a4155826d04d618bc04b854507460e84339807f028211bc23c81c11a2644843b3831d0e420c942508c7b138512864e0860f1fea28847e18a3884d307ec043812b047609a204bc25d03f60f3c452806b0f5e25e400582bb0c5e0b2c1358269012e109418e84338e5e0b7a04bc135012d109604e80a1114a16040058593028a15d43798547206e168c068807f0a321474246426996ea2ddc3598b7284bb01ac005800f04ba09a41e792fd02ea1abc2c18031005a2cec209809684d30f54898825d00d6002c0a68269065a109415d4269a262053412e806b00160aec827862f086609bc134443380d6002c658904f09ba44c40a6862f109e146412e82bb0b0644dc6f0802d028a15c425582cb04d34bf4035800b073e09a4078432d8f2a496c3c9426992f21e6c308891484bb01ac00592fd047e1abc0468583006200b43108b3b082608442de873100833094171400f865a0f4400584a10b0601ac3cc832d0f1e003c0a284131df600c401286d31676010404bc0970f49010612e92fd0b36043c020400f8016097400782ab00d625e401692310f3a0cf497e81cf06be0cfc0a588e884bb42dc27c802d0f39025e2de87312559003e03584a10f5e25e400592fd001e025c2c1903306da1e3c87990b702d203c412e835f067e052c1ee826911d50f766ef8ea1043a354a12ec36d0caa1acc2478af314fa3fbc28641698e2e04d43104097801e002c25087af00d6025a052c1131831025e15d86230c3a164c2c18169014a18842b68096814b0aec30e86230b0605a497e832d04ba164c15a88451266029212ec54b0b06168c219802d07b905a609a8f010cd9003e00584a10f5e01ac15d8979065a09740f3823b0b06312404390b317ca05a43ae8413005a378400782510be1003e97e81cf001e0cfe3bb8e7a839f19544b341698576073c97e832d067e0e6467481691359097612e84a100d6166c4bc800b25fa1e642c1875d082604d431080f106d6183c3ab84e51c763e3c3979201067e17e2272c65515c9097600584a10f5e01ac15d859b12f24bf43cc832d0b26097434982b501e21e3c307858309ca1a140f88fa50c0a3fdc35485f90c8a0504087425d80161c5c00584a100d60aec4bc92fd0f320cb4078860f09ca1d7412e44e58016160c2c986d308421cbc052c0a505bd09763c78f8d0b361a142fc811304ba29da250c32d07a90fae71d8221045233f2035c7b100d60f52078c607094101ae03b87b10a764b740a683eb0b1e3e7c4328cb1095a25c4489895d0b36259c30a84e511ce25bc47f805f00d603c401a874f0b19082e3b2800a83e707cc94e8e4b0ea6394204bc6c7041a025c105474786261d1a230c07f009a118471981949053229497e47e3802600346f047a98a2605ac0068fac8f4f06dc673822119b11e7e0188b648eef1ddc110821d1a7d1dde67982291ba51b4e012802d024519c633886b58b6e3b22158c00b0d6a0ac234ecaf91fee04bc0059003221a3254267466d8c4203ca331c049136518860a2802d0d5d187e3c790408c1b1af43d44109805e04222fec61f143515a600e87a68497092c005455383564bb22a3c78300150c7638e831c86370c6c87f431fa5660c7a2a1c1a70bf912560f4849486231a6c188430184e20c02285c79f098b131457a84c50a16055c26280770a162b0447a87392421142e56090bb00ee166c02044d78eba23fa262c75d0b361e64262803511fd131603b896687d7160c03b800b0f62150c36940778fc625441f5809109ae01da1f5c7e307d622f4473449f80de009400a448d80b600521eec89d16761cba1dec6f919610ebe6bc8e67227639721a8cc0d04422f9a194d2df11b505d60ba832919de08a46db4329843a0884692431d86d21dda182c95106ee250a172c72f11390b861708b31167e089c59a42e185c2088c1148b6885c32e1c1128b5e856b2d6c1728b87043e2cd2100c89d06360b8a0f7c6c70f9e46da040ceef09a621d202cc4d10d3a020402c4185830a384a0f5d1eb1cd107065e7860303d618240d681c119b907ae3048bcf178e06ac5e041858452341a040c4d104ee09b44149037030a163c040819906ae35d2040c69d04da20a4040858303de0ad410084d1206e02fc13b809305c2186c31081eb0cbe0c1424f84a30cce3efc1a843058b0615c486642e18b0613448f08211026a)) (q (ReplayFast.packedGroup 6 0xcbc128880300261ebc3c0835b157d004e0058033067e002c00785eb065e07641e7879900261e1c04a87610066050c0a0825f1ef240dc59683270de5004e00585eb006607641e7879d1bc2004c04783430b263de43b2832701da2cb410c43438016094400783431c4e3de21a1c08315ee373c75782211ced0cbe005802f065e0cfe3ce90b6865f166c12883c9005e002c2f58de10026166c0e181d903b6094400783cf0e7e3de498285b705aa0cc421081230b360cc4070832e866326b4929432f8646166c07680df1aee0d8405490350aba38b425c42e98a0e142216dc26309b50946007825100150aae76d8c951339094604380bf8b6a3de2041c4ad05ba3bbc054400f801e12b41578083017e09444bc896f096612dc4b388a512b90946157800f095a020c05f812d05b902fe05f836502a615c482e4083855e020c4bc800f095a002c128865512ce22942c0895d0b4612dc28c896f259e09d4785425184a2020c19e8799055e003c25687af12f225ec39c867312e214e4308828b0ec622e445386d70cea19dc4b7883505d1094615589128107003c15582af079e020c8ba823d04d2242448884c1121d08f6351890e810708f404141ab82960d0c469412982ea096413782291c9d020e041800f02520abc1e7800b03220ec40d582510d6e24ec0b1832f04b305d41378d2684a30abc4bc41ab82c6349469f8ce7061224ea041c19102520abc1d8800b25fa1da41e78083035e004429b40bd880a02f42524083902e002a007c00f0016020c15792fd025a0644007800b055e0aac34781ab010604a41e78979035201fc48989f1179d08ee3218bbc8357003c15582af00160c4c5b34083855e0aac007800b079e4bf4094847d206e0ec42418b65035e00443b48083243214da0d4c829001502ce1898bec810728041288122801f08f400781ab016609b413782ab055e0f3c14587990016028485b80830352017411d862f00fa412424889090a82244448689f12542211c1148d44847709a48ba41a98106003c13690b70356028404680b302520aac1e781a90252003c136808d0356028417680b300160f3c15590b7010609642c482af1df6428416d823b064b1b342ba42ed8a46147c276848c85b70284046854701a200540d4c1a9058f146428e805a84b3145c0d4423b826a48e42ba41a98e7645d20c6ce491cc608a469040838356003c136826f02520aac1578241079e06340418603074a03ac12c4083879e090415782ab0252003c137826d0356063485b800b067a020c1148e631af203ac0d0881c810734846938d251a3e312c075814b01061acc47e418d811a002c01381c10c1218bc0c68b41216e06a468f8c4b029623fa0d4c359216e02841d681a90662338c5e08c45029610f4089873b12fd06a60d48bcb17a62e9c0a583090bea010c0bf882d074d06ae059800f079e09b485b819101731b4c91840b3812e003a041c81d074a08a4691400f80160e0c04182af12f20f3c00581750556003c45286310649020e005838302520aac1e78083017202cc1d18175033a01fc22080f10c0606ac3d340b380160f3c0948383010602e40da821f029605d415582af213608ec1638221045233644e180b303560bb2163c00b079e04a40ba838304761e64155808308f202e40da821f0296426c15788fd05160a2433a86d9115621dc16380b300ba212c4518fc908de2d940d7928709c21a9416d89fd0c260bb607580f085b72cf450489fb0dba14f4309855507f10b1e4df8b65167a26f211dc3cf0252020c05c909b001606d410f814b055e04a415583cf1386009c30180eb0749087e3bb82c6836b0d7c261822905b502e600582ab055e0224371819d036a1b4c09180e1212a02e477c84e0833b06740ba41b5825a45d2041c3cf001605d409482ab055e137c24480830f3a1b8c05f86d322ea067601380b38c12109430c81a90442339a041c00b0f1e0f3c0ba8129055642dc0419175208206d4013822104521862041c00b079e05d409482ab055e09043698de1010602cc11d819d1b7a087c696419da16e0674626814b091d067610f8c631ac2052c0ce88fd0caa26e211dc33f06be34d46c2814b033a0c2402189ed02ed02ce1e7800b02ea0bb40058777079e1b4c6f08083216e05d409482af04820eb416d814b091e339c67c830900860d742ad80b282530abc1e7800b04d609cc1388129074208ec1fd845f0da6378404791f715ee10ce16e8383870610cc110822919e910ce6eb821d1a8d0fee11e823b074204a4138826b05560abc1e7800b02ea0e647cc90b722ea073c0dac33f036a10cc10e857684770e84138823b216e06420dac453036a34d21ccd0b711c908ee22f827307f60f3c11d8d4d1fb606bc70581890e5e0e6222fc3a105560f3c00587a1032200bc05a443385b6052c212811311a510965e1822117a10b6e16d835e87f70e8415787b2874742dc8ba43a1825209ac15582af001625e417488a50c5e08f4192c9f101e10ba600582ab0f7a097211dcf99009a06ba094c23b064a0ba409442518bc200cc0b64129855e48ac242847d08ce08ec1e78123165a0aac157800b06260944094851701c2050410a87b31dce0fec3354325879e0abc9158269a50e06ba094cb2d025235347d4852900ad09462c9854d08c22cb46a6825100ad08ee139826b0556) (q (ReplayFast.packedGroup 6 0x2c6d08217165e030c8a0811b0855025e0cc8da10afe030c8a0809720810496886836b01e6104c38e8ec9118a064205cc7b10172043e1a58190817345d486b80b7829a244a04bc04d0855023e24292fc80a3003c11f4013891e26b40ac8780801f004c00783cf0016025c05c810f0262023c3d68051216e3b4c28e852d016e0e0c092879d0152009452f41259da614b4097858908ae1cd43c5814e816f04b491540518b2a014405b922b0b12115c050902f094a1e2c28f8405042a428205bc21f070606d40a588fd11f612fc3ed8ef111e9014615d859501123e3427a89d100a21e3c20281f10b12115c39a85fb04661e3415a8471090d023e0b480b70262049408780b9012e004c00783cf00160aec37c86ed02ea087c1cd8177094e40640d5808f0da637820bbc08909ea27440ce40b7824a043c05c8013001e0f3c00590b7200e3fdc05b81690576366418086f9043e06741cb4169856e073a098c0970e061ecc0b4800b001e1c0c15d810f0172165404b8013079e05dc0bc81930d4204c404e922b206a0ad410c90a5032104c60058177057607bc23e82b5063e0504098906d032107be6f086d30321064e3cb852b1de6427c25581931bc105e627a84930f2e35340c84177a16e3b4c249852f0f2d05a62b08573028a033c2b78703024a043c05c809700260f3c0b4878b02ee022404e91f682ef1db42b98561028a00b40058de108fa0a34005817520a206440a4c5731f8a1cba092c10f0172025c007910d01e64964209856f0eea033c092814902d31c0c3d94149894a129c20186ed0d51049604487b30dda1c0c8db410f801e002c38b869d001602340078659017216543638717026a344c0fd8097079e07bc381810f1c463e3427a91ef0f1e18f42c48b2d0a21043e1ba91f68173002c00780b90f5a0aec04b8013079e05240fd87171632043c35c851b0a5e16240a1812502d208320a4c00b001e05dc85b80b90f5a004c1e78179029107f626f843282f3002c3b492591e864ab205cc0970026003c1e78179039e1c0c15b800b02ee42dc0fe86c70e2e021c2da81910da602e4555858904d20fd428741fd801605d40fe81aa82ef05dc21141ab843e42dc0da81ab22e907f6005821f200e031c0da814b067a23a20e7c0970f6505a621184df05ba42dc1c181cf02d20a046488eaf02862efc0fe420d841a108c1cc420d82ee0e620bcc0970df21eca04bc013001e1ec43d78179012d07f60a588d282f3002c0bc85832066097426488350ce621420bcd22b06263dbc41a40978f6225e43d78013001e002c12e88a502ee42dc04b8b1908fa1d1c052836d02f207f410e83db191107f662a8c510d7a313a0bccc6b18ce1af46324177825a031a04bc013001e002c85b8097029302940da410f8f2e3f6c10640a59fde23fa009c58b0025025685b812d0f39004e1e7800b04a217ac0ec90f5012a004c1a88c048027002c00782510bd607641e7801321ea02540528be905e21cfc5fa40a588c6043c00581d9038606640a4873f0149052600581770be60eb41108c230612095c1ae81790ff620bc1d3814702962ecc063858908ae4c14184835d04ae17cc0bc87fb105e0e9c0a58bb302920ea43bc87ff0fee20ec7ae8b1b163a118c61484870b8a1ab461e863911021df43bf81fd00060f8420c840d0f820bc416c84e682ef2f8c5ed822117ad02561e782510bd6004c23190f5021e070c0ec81db0332002c0bb825f04420b6c1778113012a44bc6c642ef80160884231803f012a0bbc12b913b05e21cfc75c42ef864e0bbc75642db8442118c6bc8e5704ae4c141d7425f82ee0f3c12885eb0026118c87a810f0386002c12f8e4d1c8a35c412b8b510b3e391c3ff847910da48bc724425fa1ea09441e785eb0026118c08781c30332044c12f8095225e35fa12fc11308c6002c01f82ef260a002c39f87571d1505de1e782510bd6004c23190f5021e070c00581771b5a35846de803f0aa61fdc982883b0c8236fa0bbc00b21ea09441e785eb0026118c08781c302ee36dc6af825f1b661b244bc425f9b5e11e46d88b511b1e098c6dc849318c105de87a8251079e17ac0098463021e0664089825f007e05dc6e982db1b9e11e46e682ef883a190400e8a6885b748bc55d900a84bf09442f581c300161cfc1788d6282ef002c2f98309233e1fdc17782f110764c143208cab0d1a3752087c1c303b2076c0cc800b0ca2043c0bb8dc31b6a0bc439f8dda82ef002c12f8e4b1b060c2401f825702ee00bc3fb883b260a05c439f8e850b823a7400e872907c9097e00582211cce0bc439f8ec0821f30d460b822117dd0256982800a802743d42f581c303b2076c0cc8251001e0f3c0058013021e1a34019809504be08841ce832f1abe033c3ce82db18c10cbe08982f117e9097e12f8e450226304212fc68d04be35c47258c051b5a095c5a893051c8d097e0898c17014b1d5c60e4095864e02540528e4c812b002c04a825f022630fa193ce570226308a12fc00b05e202566bc8db71cce1e742288c7c802717ac0ec8251079e002c0098123012a48cc32d802f0f1e1e7477d844f028a160c198409580161f8c00585eb03860f3c191801304a248cc16a85b71ef1004e2f581c303b20f3c005868d0066004c1918f3b01a23ea4982912101d9004e128800b002619c41b540138016) (ReplayFast.packedGroup 6 0x1ac43d28fff070603c43c8856f1fbe45448c281b5051230b418282c709161a2444d889f0f9a1f7416f8453083e00ec23f800300c50b7e012807d0a9e0fdc2224233826a0f9c3ef40fb80b2036c381903702b21bb40a982330b12036c15480590e0640dc0ac82ad02a60abc07d84590ede193c3c885210d56050420440fb80b2036c381903702b2054c07d8011035d03ee15482ad02d61e9415a8fff013a02842cb87030dfe005407d82df05ca0bdc2a7844c85ef02841fa854910bd0b9600a849f093615241fa42df897a1e42119c76b0fbd056606d82af0f6d036e06d805921760abc11a40db8552054c156816b073e09bc0ce826b04da016415782410d6242ec8038217032e04d410480db0e020b7c01886af21fa3fcc23981591d4a1eec74b8ea91a76322c6c48b970c6a122c72a92d308724a7c24a8c1e82b3065c11982291ab235246758c5702b2122c12b8d1b061a2a7a119cec5192e3af4245894b04662a7a16fc39f02160b7c140802185ca03346ab8c411d8a325c6cd8ebb1d7a105c245819f004103361148d431a92315c0668bd485cb3a9474b8e8d1916033460f42df96ca04d43588463097a0dbc5d481291d4a3a5c7548c8b1b1218d4969834f253d04a63588129045235646a18d4919d6315c31a85cb0bea1002094cd5705f63b1a06dc15305520ab40b5839f04de067402c82af2176085c382825116ca0d3c397820d1ca604a467440c1848a03041148c41192e366c76180db1d75094623c85ee81833a940608e8d1b122d4460f42459aa2350c6758bd516a2355a10bcd41078a08a475b4153855e0ab41a78152842b101c8ee415380b2094437286f50df20aa415782ad02d608540a983bf042e08644d341538df61be493e4059855e0ab44c2835502a61be437d805919620efa02cc2a9055a0abc4c2835502d601640a982150df61b9437c82170b2208667768304842f36ec10e8d2a842b0aa4156816b0df61b9437c82af04821ac4136826b225a190c32380770906269c72f8e6518fe35ec73582451a55054e15682a905ee09b41378059055e05ac10c81530e0629fc10a89a7077e04a473842158e0601dc918802d22620b920a9c2f702d6023416f8705042a11240a98077246200b452c82e482a729e43db815320d614bc3668790842b08542408077042d0b7e03f861f00ee13542c4821680b30aa415782ad0dfe1bd4374870105ee09b41358a7f02d6063410c8301025239c47368c7d134e0ecc3bd848b00b22b4a094c12904520b7c69543018d620efc7268d711c9e31e403b86350c3e009c96942f782d605d2178c48b12950bbe6ee81b917ed0586114816104d60c540dc81a117c50586114821d02c203c40dc8bf0835b09ac0d642df87663eca0d6c1ad1a790b761368152835b33840d68bca85b70abc156890685b3058c2c242c78b620f7213ec37b04fa1612134c6670755097e3e98a7884af1dc41b487b7134e0e7a128c2af055a0832119c38b0712240210cce451cae08a468f421782ea023453c8153133a00c424390450ccd085633480310d5e05d2106c33b067a0ccc50f41ef9aa233ac0d68bd4839f1b8c14441ab9ef606e40d08bda83533a6489d8e86833b02343c98eed0d99064e91e800b032609740d4923d033a043c775858100ee028c42d800b05360cb489890310b4e087c807814d24c606d48a280f08353067408780a3001608fc2ac83d8821f00bc087419d96121324775858100ee3ccc051923d10b6002c2cb83d705360cb48989031201e14cc0a685150a361474139924100fe0b1c0ce80f1043e45140da419da2620534005802f06c642820c9c20b005e061e0a685128147194c05c4073814601ca0bcc8e702ae135a0bbc779139e01ac40d41698b4629e2076c34701d905665a28b470ae9053e694814f1ab61d646a7414f8eae1d546a84131913a034416f410f82e2002a05cc00b016602e41e7810f005a033c91887a325fa1bec658811506d61a2c092c3470321045600c926f0015043e05c800b25fa0abc58c923300161e8c3f190f50dce041e16a82e2818700b400587e3142502e605c802d21ea002c35783d7019e014205cc0b90c8643d400587a30c8e177402080c3016602e458a86430016191c2ee8187029a175497e87a3020e2c6487a901107ae1b843c7810f050e0c5c0ca410f829a40442c1827710f2043c7fb88c522e9043e345800a818702e4140800a808301040a240b9801643d43f187a30dce0b8c1698ff700a20f5a059c3d5012f003c1e8408f8e96423c30540518166023c08a8050811f1cbc0594051801e002c02880b3042e2cbc04785dd1e8642c47d887a2811f003c0058051011e1bdc4e686f10f6202cc2ee870f042e2cbc2b18573042a02e423184830cc2140c61784551b4204d404b857f1a6e34bc663860c8173177440f800a811f003c005805101664bf423e89cd09061aec31f8313011e1c3c10b8b2f042a030c17b8b3b1e5a3b746d080b911c9030e00592fd0906023c28182f681731b5435e80b88167003c05983d081733694701821d1a1902ce0058051001e02e42fb80b308ee25e40d4814d0e8e030a059c051017217dc087800f0016014423e80a1013a120c05c80b31b42046c0d78011088e17f208dc8e50c2245d2061c9f11b4102e600783d10016003c02886f10f6202e4092809724de))))) (q (q (q (ReplayFast.packedGroup 6 0x307c75483df1b11035e22482c90b0a4ba202cc08f055e0ab402c4057811e0abc156805700b301642db85dd0261015e15682a9011e015c37a82af01ae17740f982d9029d035e06b815502820ab4154808f01fa015c37a82af07da03ec0f9814f06f20dec0b18a2881f7039c39740d7811e055407e8057004a0aa444e85dd00e61c6406b878f0fc63bec1f68f2e81af177424284830a061caa02bc2ad05521b8c04786e50042055402f82af023a015c4c9805b134e3282060c02105c6016e18b828880af023c37282a900b2015c2db86650bba3bb402d408f80be0084154839f055e119402f802105520e7c1e982af00ae1a6c10c405b8fc6040a010c1550216017c15482af055a09bc136826b011a023c07d80c10dfe1c040ce805701fa269c0d582170042176401890fd00b63bec7d58015027a049c06b82cd04d1049e537918c80b7459402d85ff2495030607d808f011a09ac136826f00be0aa415782410d62049c094813f0e0a09444d380c0827f023402f813f024d054e07e90a3028a3094195412984de04fc9164127811e0234135826d04de055402c80570b6a2d047ed852b23ba08ca07dc15504de0aa437c819d00ae03f437a808f04d609b407d86af0f3e02340aa82a904de09b4135808f0dea1be40ce805701fa03ec3c78fab0df6017c15782ad0fca112409385dd134e1f8409489090b0a15e2094c16303dd049e3218647055103ee58a8135011a19940508fbf05da1d2c7dc860b06d214947d8408f84d609bc0aa82a9055a03ec09386f5162a1994241813502a63efc5b281cf011d049e09481c102aa03f415482ad04d609bc07d81ad16ca073c8f187450a4e148479d832304da3fcc2c48025055e049c0a0828d06d20dec37982db067a058c0c6825905e2312a094c1c102aa0aa4156826b04de03ec0d68b650252073e07e8589023a04840d78145009e15b42b381350a621e943988200825307040aa80fd23c61d240d68b650252017c15787b70e5e07ca0e0c155035a2d94094839300b106b615482ad04d609bc07d8589035a016402b85b50b2e2d043b88fdb026a148436d41ad84de04a41288705011a017c09fc2a9055e1edc23692cb0d9904a615482ad04d609bc07d826d02aa017c15782410dfe1c040ce8129087644d446641298b12118c3588b65090e199c54389a7175204a469d8ea91d2e322c7528d8902c604fa0aac05f055e29e40aa8ff70aae015a0aac155055e017c53c8ff7038105560d68031055e017c0e7826d011a055453c41ad835a0abc156805d0e061bfc22483290552017c37c824504da0872122c38301e2107c46e815d12b10876157805f216e29e20e7c05f055e0f2a0cac26d032906b615782a900be1be40d680250b9906b612f8196832b1b8c0cb405f855e05640ca805f0f3205863ae88e712a213144cb890080bf065415682a900ee05643c790410b060abc41b8cb10df605840cb83290a16017c4af419788a61094114821d17e1017e48a805f11cd058665887010df601dc1548583106e44c405d8195055a05643c79041055e09041358197048a06b4194850b122a05840af41ad983e08a46204197855e254465887010df60aa403b8195055a05643c790410a162454135815f02c20ecc0d641958552056415782ad0d3626443d58355130a06740ba86fb0779056681b87032175040e16b82e280c715842af869b094614ac3c8405780ae1d74031405780c60aa415782ad02b206540cb80570dfe070413582dd02060d344c28585208238420e0c6f905520abc156834d130a05d202bc0571da6018a02bc19502b2018c15781c1134e0ab4291859900b216cc28e852f00ae040c15482af04821ac41cf9041011a09b44ce8031005a03042eb835511390706296851d032a056402c82af055a1bd437d85df13b201fc4d38355130a0b246079075146d065e0ca82af055a0d344c287b7077d056615682af055201640ac8062832b401c03141598bc2401c4d387b706aa26143e9900c80c709940314131869e04c2031c0590b6e16cc15482ad00c61b942ee86650f1e065408486af0f3a0a2207dc281039d018e03180590b6e03ec098c1310a6d03ee0ac82a9055e0ab40cb870301f61c0c02c85e30bae0aa415782ad04821ac4136826b134e030414084d50fd201fa0d5c7bb168a08a45d0419780b2178c2da82a9055e070425e8197168207b40d58011001a42820f6cf8f02820dba0cbc21f01e6065a0e0c7e3035600b40a086af210e065c10f41ab9f7a01ca0acc0590b660aa415782ad00ee05640f681ab206e1e3c30f8195130a0ef40ba9231005a22742eb81c08357056413e86ed00b201dc2d982a9055a1f8c838802f0f3a21d40d5427d82b232c20f6c159055e0ab481b835482b3056438182af055a42ec1a641598e061c0437d807700b20aa415782ad04fa17940ac826b050242ec0e0c1c103d909f626887010dde1bec03b805905520ab42d981ab04a241c42f441ab8f1e461482141598bca05d485d898481f70e7c0ba827d07a5036e25781ab03de08741774063855e283a02cc0db0dda0164381903702b203ec16f8fff00c615cc3c842df85521e3c80382ad0b721dbc0ca87910a5611748c28289011a0a04119cfab2145018e06d86ed05520164381903702b203ec119878f200e1de437f82ad02d6054c08582af0482) (ReplayFast.packedGroup 6 0x37c07480b5005a0b8c00780df017a00cc06d808d01d202d4016904b001e037c05e803301b60234074800b1daa1e947f6873081d3002c15886591da9037e08780df017a01440078033011a002c06d878301ea1b343b990b10e5e175c07481190f62064208cc00b023625e41ff802d0d5e05944f8410f81be025c1a9800b006601440078127017a023406d878301ea054c36686590ae6158431080a102023ee4780810f07de43c2087c4870bd21bf48d3863081bf02f4028800f0066002c06d878301ea052406f812681eb03d40288033001e002c1708a5d01b618a416282e281eb02f4019800b011a036c7a882108067025c07a80bd0016043c0a6834504964c141558edb0066147417482030cba404207ac09701ea043e0058363017a043c0b540f5812e05341a5820b0321038e02c8049035d02f600783d1001e014411f802f001602f409a824b0a2502f60078051047e02f4005802f028a161c0c340bd801605041b1814d068a092c07189b0816f380474c86bf1d41014605c812d016e43d402840b7827a2c6400783d121ea2c5404680b908fa11d4242848301ea00b40a08f691ea215ac2b28773029e20647e288c5035e0384223811d0232047c05e87b3066e1bc443c80b6829f2c5401682ab0322003c58a80f501720f4423e8f510eb6190c241800b0f622f94840872512f2053405b829313e243c470c410f821e16d42c484130f49043e017800b021e179457e8186827b02e42428413162903e60298f8c81eb43d406dc0f9011a03d438c800f0016444c52e82e1027a30940a780d1112a3e3c0a1802d06d223141e883190256335406d813f063610145ec414f81ea1c646128427028904f6007800b01ea03e488982e114ba0304050800b011a103c05a858901a222547c78141002a0da446283d106320c5c4ca928d06360d1427d86731d6622dc8ba881510f103e6007823f00a204b405c40f5827a02e407a812d00a103d6005813d01f2053c05c858901ea43dc005813d01f202e42c480d10289053e09e80b90b12002c274815100a203e40a78fd70a2e055658a83691f61054605c85890b3204bc7fb847506e614120a7c483017103d609e80b90b1204f40a8814f0172003c005848308fa03d40aa8b1516320234829836902b23ec480b859714b61a5c46281af028a02841e8867b00223b2408e844719862c3448489bb096a243a0acc00f118a429a0aac15120a601420a8c00b01f204bc02840f98ae6159c2b6856301f1053e09e80b90b02053c23e881881f30d9c07c414f827a002c3d887690172160423b813f984a051406890f6824f049c786413d801e04fc09e80e70016049c87890d70f0a064209ec00b001e04fc09382e114ba08fc18e814f21e204c486b87850279053e005800f029e049a09fc00b001e3c3411f808d14ba04fc073814f02a604c40a890f121ae06420a9c7710d99053e2c390f0827f002c0078f0d05c2297411f831d21e2435c2c38785026204f61b386db17ca0642098c66701ab03543d2412985fa0bfc69a41278b7608a41128e04820b0b143d241038a3e13ac3e240fd8abe162457b40fb83c6022a073c7af0325039637f81e50581035e37f8498818316241f940bb9ed21aaa04dc049009a09fc324828681170ae401082c0806b1e240ac80351bde254201ac78900ee3db48b0903709a242ec37581590eba1cbc01a80c1026a3f3407280e11bea026c063808b014a2eda04dd10123f226c2045c08b006a1e2403b8f6d22c21cbc05d903709a242ec37b86fd02b21d7403a838d01f6107470c8ec11d3a089c045903721761e2437e80771eda4584397803500ea1d741c684d1017603ec20e81591c320eec0638c930dee030409a8fcd01c237d406b85830b26026c7d580db0ee6039c78085e908b6059c16983171b2a06944da40fb818e029464740e78ff2085206dcaa10ae9035e2b58a91173a2c7c5cc853f083a0e32060c08b0eba01d406d408b8f1201dc7b6916102b21cbc01a8e0f1cfe0f0c4a840358f1201dc7b691610eba42ec3cc80750b36314c045850b006a25a203cc47d25f9018e3138185044e088c6a3405f955629e202dd1bf00f10086132802080b300bc3ce405787ba0b1c110822919f5008602b86f900420aa415782ad00b20d3c106817480b30abc154805f0042015c37c808f0dfe03c43818383055a1bb402c8289032a107c3718089043e055480380fd00b6030406b918501b611b43f3871d00c6054a047c08f06d5035e82d878e81830abc2b9813509e6036a02dc0e71f5622b4484894706f6057a02cc15500ae1be415480210e060e0c376879900be0abc13881b5043e401c02c87e300b600b443a814b116227d425888f680b70aa402c87e302aa0abc02f802100ae1be41389007043e062c37680d70182016c1b580db08da3f7c39785e316c9036e0828ab30435035e44e80731e5e023e12b80f280b305540c481ae80af01644c9808f00ae1bec37286f50042017c15482af055a035c2318483134e112425780db148e307c69d8ea91d1a3a5c00d860c81b70dec2c286151591035e06b80591326023c02f82a9055e1f8c4d386470f460b1446882d5184a47c206bc0591326023c0aa80570df61b9437a802100be0aa415782ad0b8219942ee85df134e1e3c25788d101ae016c18b808901b63eac2c287f10fc2)) (q (ReplayFast.packedGroup 6 0x17e0e88d8480af0eec73d40559d3215a49828e86808304446c2400d8be609e430b4009801201040318011004200342c480550e2e1ae43db405580c6004438183830dfe03c4006809d0dda00840208009014e06d407a808f00aa115c6f5821f200e017c331841f032d0156004804100c6004404586ed0dfe1c0c0068589056a027401080a7036a03d42cc812f249243cc1f1838301e2065c20f895100aa026402b80d3124a25043408303058625146d386db07d23f7a069c0090082018c00886ff0e06003405381b5004249248798055070603c40cb841f0116026437680570bda0664358837701a6256449585010cfe07d44b887231b91034e05381b50022008403187030dda003404e80f50187057480388e6813325ac4a589571e6e0262053c06300221c0c1c186ed00ae0034053848b203225ba006c06300221c0c376804100121f8c00692310f3a015c1c181b510ea122c4b5894b02b623dc84d809982ba2382006c0090022018c38186ff004200c40128449001a1c5c0788383032e107c10f805f924e25041c08946801b0024008802d05c6018c02082570f6e1f8c00640118082002411f8127011a004402f80990b0e034a04cc0090082049c008805f0825004611f808d0012018c02087b702a60b8452e8667040a18a4171801101b5018e0208009046a0264031823f011a0c44031823f011a0b8452e88d1063a035433386490c52030c38540d580c6049c020800901aa017e067805f21e1035609a841b00c608fc1b48135011a0b8452e80090c5215d468980d38b12378401889711c12254204cc063047e02341708a5d0082002438b86c70d2a103c10786590c521c1c3f18281113a02641ab91e10a9e40aa04cc385026a0d2426740638042018c38b8135011a00240458041013206ac590840f0fc637841c284cf06921b4a04cc02100c607ec020800901a6269a031c009008208d41cf4041808232cc02080d500c6134404c40d58b06164c01080d5070616840468515025503563ae80770f1e00847c685830b26134405281b5011a1abc095802d16462ca417c8b248133160c02080770b2608fc170808d0d5e0264095802d05c60c4418e8575026a0352020c009006a1e643d58160801b434c3c8400980660f5c081808d0082008438082b703f61c5c04386c70cb216f48f090ad016642040828009001a00b406282e3208a04260c88107868e0b4a082d2311ea216242808413027e0d1c7644103847e003c1cf80df00821c041c1859d12ed03d662f8457018d0106020823f01e2003c1cf80df07a61d4c1f540df80ee0972020c03301be07ec38280210e2e02343638659010e16f412880b301da0b8c1b380411f8e03d423d814481eb48c4092810881db00b40a081431ea2483c76480d1224203b206fc707240e1a52008c011001a42843f140db85ae16f410840c3811a08442de82e30262041c23d87e2817b193431440bb804a2d3a05ac04d251d02c623c80310d5d02be03b87e28147177411d4051806644c4028800b1ef201cc05180b1016a053412e8077015d02d600580511ef200cc12640b180660d02057c00b1dd618bc2fe80f08147002c0288f79013600cc89881fb0e5e028c3d28087240e19ec13580b304ba16047758f33206218bc4f38da70e3e16fa051c0b30c9616f401991310016023439780511ef2026c2c9814d00820aec104826b04ba16047999031026220844f34041801601dc6f0802d0b06010204dc03307ad01e626c862c80e700cc051405180a2002c3b280730f79014604d80b90b6616dc02880330b02002c03c85a6813700cc05791310b0616dc812813f0e5e17a404d807701860b8a057d1310b06169444785a6813700cc89885a50c5e01ce0a680b280a31d3405c404b8066012c012808d050216240a281350ace15b420790a10ae6026c04581d903c604c4039404b85020094046858900660504028824300961be48e4847d015e14540b440af962a11f42c4803302aa3da495c87b88097023401280330486012c53c40718cce0c92025c08d02820a042c988a50096199c3668d131511012e0128281114a01ec0258051006601dc15e808d0282022c0f381e303b20734348858900e202bc0a987b4815f22942c9928d0ce62a22038c2090a2a14842b585a323c6040c0f685ce80a3009404682810066090c057807100a201ea057c08d1632083c32b809594ba0b842074071804a02341408243006629e403b87b5050200cc0468025048629e4024804d050e0254038878d051e265204ac03300fe01464528a788067002c0078051017a037c04a808d004a0a040198a5d05c2103c05a80af00fe22940c840af87a21624005811d035e104c04d4097815e0014058409581be0144007809703ba009405e808d0016297406d814d09d20a042c4812b012a3da405d809b1df5025600580bd01be025c1408025012a1ac40a6834506961ecc4528673051e151423c89a92241025606f8097004a002c1a5809501e901b603681ae81eb30240c840e980521b0206fc0df017a01440078033011a002c1708a5d01b603a401686af081e050c0a08547017615d436687730cf647ac38d8ecb01ea121c5f286fd0f6503d623c83ef0ce63c0430d87b281d3037c01980db01d201cc88f814c81d300cc06d80bd05c6041400540df817a003c019808d01b6) (q (ReplayFast.packedGroup 6 0x1c700823f04aa004460c801b036200e4748848b0d8a00ec5118811101a1fbc43585ab22d500ee7008e910d8a321c04686750076044c72680471b0a4b4c3198287041d011e7008e910d8a321c2458675008e129c817855f0ae21882023c96d23b6243201dce910d8a122c01d825500c21f243e887d510d6204c04b868905420e4473d4039990e001c7008011183234d40d8801b007608fc0468b87171600e4085809900c236143e587ed004202c40258e871c9a05bc17a8e991d464b8c17986010bae3334053865f017900e664380071c02004460c8d350362006c01d823f011a19d4473803901623a1c0b78e99022639340258d85008e1a0c3fb840b10760134016808e809b3a1c66680dd12e2442c59d84630c6e1bf4271404b800e38046438011183208fc0588e8702de3a643008d350362074c025891100121bf42eb80790c6d012e35886c3052e00cc75240399c0206c412a80210fda203c14c80571c01008695b888b1d3231647434011800e38046438d3500421ac4008804d1b0a066c2fa80391616009411f808d1bc201dc0258636807334d40038e01002201346c2819b0072011c3fb87ed009e009411f808d0cea01bc7e78e87011e222a008c04f00420094003823f011a321c7008d35002a025474c85ed015e004403d40af8366171c20584d5086a465c14084bb1d0d00460128efb1c0234d40d9823f011a00547d58ccd23be007c0579021002203046f040af970e2e2c3f587bf22de361417980a98426393204ac6b1246a1bf4175819903d218dc7528d851c9a02bc1e39224809f0084003823f1c02321c69a86750e1202a402781af0129013e64380071c023a4433a8d35047e008438480a9205e122c494870b0d6201340278d85033617d44868b0b2036012a054c6b1011a0a048a680a9009a32ec6c240a99d0e009400a8efb012a2d947d58971199a477c2788ba91d450256012807b0c4a4102010c025000e3804643867500423a4424586c512da3bbc254902f0152101481b807a804300940038c871c02095469a86750042066405a81d5009a074405b8e4d012a0a8c2658e87085a222a04ac23f011a2e1c5c58de1012a3bec2c48181251a01c473d893906d20c1c71840b5804206640128007047e02347008c871a6a19d46c28043008e17d43fb87ed011e38044458e8718b202dc5854021804a001c7008c871a6a00846c280430336011c3fb87ed016a222c74384351f9e01fa05ac007047e023433a808f9bc20a1c04a4021800e380469a867505d63a6405b81b31221001e6438d350cea2e1c5c5800718320094056808f045e37144c688050fde1f0c0108e91016a032c0648d8505d647fc1098e99086a39342e38e87036e3e42065c199039a03c2064d193034203ac74c40b58e060acc31b84d9006a01fa010c08f190e08bc6e2898d101220c41308639000e30642458e211d32032435880210d0e02d42fa8d848193001c60c808f045e3714643898d101220c47108e9903ce19d40568025170e2e2c15f80c90c0246f48ff8431088605f45e68ce8819319d4144408f8cea001c60c80ad0516321c69a8b851712022c07d808f033207340f38e4d1d224a846c28e9925a6099c319863915a2371411585410ea21d5c20a8411010e1e9440587c11d463a1c010813501de0c2c2f183ed127102b600781251d4a079c15b8e99071e25e2047c0071832321c69a869f011603ec74c8199039a39342e385ed1b0a464c3fb8f5d011e0a043f18dc50c72209c1ac88690e220b54971408f8332321c6c291930fee20ec72680251a6a118c04e84791d0e008c1f0910b081613bc67482f325c633340688fbd1512005479d80c8800f017408c8c191a6a006c643803b0cea049c09781310116066400380ad01960af436786ff011d032e120826b1cf6036c6c240ad803600ec244848b1d221c0c12884e109be3a1c20584630159001e0cc8d350036321c01d8dc5027a118c003848909163a44381847909c23a1c20580ad8ba63b62003c261010a066469a801b007603d40568d850fb21f5c0e580071eba3934065813e827b321c6e28261010a066401d87e3027a03d40568d850fae072c7ae8e4d027f209c9718ce906b23cba09ec489091607f43818e90826308bc1518dc522b212242458e910e06137a097c7990076166c01a88e7025e022c11782a31b8a0214130898d100e1f74055814702ae10a2097c03511ce04bc0cc801b0cea044c72681e503963a640478d850b8e1b3c94b9192825f066400d803b0cea090401082a5022639340f281cb1d32023c6c2859f0ffa1f44032840b083a3a1c05884791b8a1374042848901e9049e64386750c6e00d4473812f004204c4093808a826318dc01d822f054637148ac848909162854748412f8c6e160c01a812f01160afc11788370b5a3712097c637006a239c33a81279d4a18dc658904f2262044c4478e4d1d0e07940e58e991b0a0e3c2b44125801e060c31b411f81160466007811180a218da087c0770c6d041601d8263029631bc2cf41038f3216a41e940f58086099c8d440f1a326361206dd19302961ff43ee809681ab1a6411840d39272107c19a833922fe0a82053c5d7185d02660d2803f049e1fd2047cea103323a4474c92a1083e17b42e3843f0c2e361444481cb0fa210dc7264063837e06c474c86991a69) (ReplayFast.packedGroup 6 0x2e1c5c581c7007a47f4109854f01ee10bc72688af0a620c8473d836b06b60ed45144025803a00846e280070052380400f8c87010a00946c281c723fa170c20584351d323a1c2e2919711063d143939114804b321c7008dc5049218e400f80070cea05cc2fa82831f0a241435381dd1d3239343ab873f1d4500860038231000e1a9c74c802103ba393401287571d45009607480068047001c3ab86c11d4500863a08006803b001c00e822d004230640ec81250115008608c8007003a3cf46c2803f045a007c04581d703b6393474c811300420904136863b190e39ec3fe81050fa2000c0304021845a41c415e86cf021d00766e28007003a008a007c01f001e18dc752817701ce245200ec0070022306400f81d703b6070c726862b1b0a044c01f825b02f61ff43e888e700c201a4705801d08163d247434011800e0764008401f803e06640118006803f06640038e01003e30640df80631d3208c43af401f800e00bc700801f190e066433a8021007a01fc6c281a71d320354220805b1d2202044944021800e06642e480211c9a04840cc8007005e2b54700801f0cea2e1c5c58dc5004a3a640d38d85050a2872012c0211c9a047466681210332001c0178ad524363a8c00f8c87170e2e2c2ed8699092a263493c92c1100a3a1c20583b88043001c700801f033219d40de81bb03463a6460c8d8501aa18041428c20803f001c00f8c19033200847008023823e08da010c199037e498474c401f800e06640088e01011202ec010801f1d3100860cc8029247e03dc024807d0a9e2e1c5c581bd034e39346c288af01fe05f41fe9176803f49840034011824a022c11b40079a6a001c008801f004230640248199170e2e2c91a8e99034206dc0548d84804306e40d8819f008d007e00380210046007c6c28025013e2092012c0ff01f1007e00f80210046001c7008e7b07762d5460c80bb01fe13d2011c021003e08fc7008007048209dc0ff8d851cf60eec5aa8c19017603fc70083bb00160a64478893f10220e543e18a428043001c00f823f1c02004401082771b0a39ec1dd8023183213dc3618ea500660a52011c04901760a0401280ff035e4614263907a804334d40038011004e3a1c0118089047e38045c38b8b0d96196431e8f8d02763e84946867d0f3a0a046c2810d0132306200fc041003e306400880071a6a01140058021045e1fac6e282391b0a014c41583e301f23a6401581cb056639343ac8ea500622dbc726800b18321334123811306762662018c08908161074743847900620fc40f584e280570afc788802a808b046415e86cf0c6e01dc2688422808334d400f8c190022001c120827104da36146e285f5234a18e404487f70fda00840138e870ba621a43888119008233a40458e4d03e24b8c17985d7199a00b47648895184a04041f640419a6a090400f8c19000e09c46c291a50fee1fb4008826d0042009c08c87ff10621ff43e88dc50c7217d473d80411d4a228474c81e50dbd0106743883b007e006c3cc800f01ca3a642e381a9083a09ec2be886900ce1cdc08b402788f200c43ce401f800e007c013402b89a218da00fc675015a00440038d35252a078c07d8ccd003e00ac35882bf04e209b46c28dc5047203ac3f590211d3100ae69a8007252a333400f8675015a03ec008802b0816110474c85c70bda4382015c1e322ad00460038d350cea3a440088c1900920104022804f015a4a540f1804b01f6333474c92a1003e171c2f690210fe621b430b840b082a01f40158e86809f19d40038011183201040228e911c021b1402787091222017c0038e91002230640208675008a3804362823f009e1c244888d351d32171c05d8025011201245c38b8b049e015c83d840b0896378477d8463152e1624038800d22ee3a1c0678da906d21b6a02bc0251a6a04741a48ccd02520b9c4968ea31c6206bc88082d0809f07a45a181031d4a00cc026c057120d011669a804d1c0208fc0d9819b1d3201146c2404d833234d494a804b1d3206846c2827116920c5c09b404ba52a33345c38b8b1686009424a81031d4a1bfc5e681291d45011e7008e9910563612020c00700223064013ce4d1a6a4b8c1798ccd01a202ea008c0071a6a01740088e010082012c41580471b0a393401383cd0b82174c2e88e871d464b8c1798719199a225476484ff21c9012e74886751d324a842e3919c808f01040088e01000e34d44158d85008e08bc6e24047833e002c00d80470216267a020ce9100223804020804b1716001c1368b870e2a19d404986c718be04ec153866f0b6a20ac6c2803f1a6a067c00d863d21da031474390ad082e0134726811300ce1f243df837d1cf501360f280d70222022a025cd35000e20ac6c2819f0036371402381131c9a079408f404784b646943fe87d1007e0182020c0111c0234d474880070cea3a6495085c70bda06e420f8617110a222441d87d10232022c0208dc507be36140e58e4d0226402a020c1191d322e1c5c5809304da19bc38a82bd0d8e16d42de800918be04ec153873309de13f413d8e8680230044003828b047e01046c282cf0e263e8433e40419a6a06c474886c50077015c27b4011851608fc69a81b11d221b1400380411d221b14145867504ee004401cc2531cf50046748892d120a1c2431282a3092e249a003cd35190e)))) (q (q (ReplayFast.packedGroup 5 0x1272001c0031d42001c002875d001a263c34d80c7001d003600280070022142c1d6800c80230014003806b12a10016003800501ce2544003800500ea05e2002c00712f239ec002805112a100161d6829f000a3a92007c0a5190d003601a875d0272239a003c637006618dc4a88e7b000b000c75083bb076e380472686ed000a0af415f819903ca078c0e581d71d3230646c28d350be600fc00d90210b8e1fac8d987bf070e05ea002c3bb1c02000c750824104ea09cc1378c871b0a37140a58043010a001405587d90fae1f0c7ae880103ee16bc1bf817e800b000c75086ed0da2321c15e826f1b8a02141398d8500860904045819918e602ac2f987d91d321f0c07292231c99000e0088003000e00140e1800e800b380401c801d001a3a4470086c50022007c0038675002e001200ec0110006003400386750e7a1c2200bc00d1d221b14008801f000e24440e381c50392060460c8e4d01a63a62008c00d1d22007c6c280111c021b1400b803b1831005e6c280170006001c01486a703ba3a640118e4c802f001c00186691d0e003474880111c021b1400f867512221c243e386a702da306400b84170d0500460018011001f003c04540118006001c0088c19001a3a440ed855100a9001648292db1259000e0068e91003e001c11b82311c0237143628003230e321a001c007046e38041188dc50492003474886c5005e007c33a800318320014384801d038e361411c8f64803b48fc15190370479001679480068007001c11b8e0104623714124800d1d221b1400f90eb053a000c0028811101a1f3411c80651b0a107c0fc8e98801b008400e8e01003e013400f84ad003a00340108027005630640128e0080570f4c60c8e4d0782044c4a688e70246382c06c8ef712e1009e0068c190042009c7268113006a239a013c021003e009c483803511ce055c3ae88e8804f003460c801d1c02007c012c0070cea077c0e28e99016e36141278c0b0ad21efc743880d006e179c0b8829c8043007404d400d803a38040038675001a0eb400586a71d3202dc0108c87004a00f47f48d84804b00cc85d8636804319d4003800d001600a4044805900422a5c12191768043455c036907a801b001c00e8e01003e00846e28249004e361401581e103ba3a64726800d0472203419d9198801b001c0128029001a038c83d400d803a19d4003802b03c202dc74c80271b0a009470080211b8a092431c801f081610d4006402b804e36140128049003a38040108dc5049218e40038029003e19d41879235081610d474c80b7001b3a1c2e2800d0a86118c02c4027800e00740108025017601240148e01003e) (ReplayFast.packedGroup 4 0xb2c00880130b12050c04187e08027000c00680510016000414d80b3000a001c555872f06963e4c59081ab0022234418e82cb011a0d1c085813508261b6c01680e1023a3b2422380190af603342fe8ec28023000c0fd8051000e04d400580150c42003c9464005801a002c002800300a200040fd80070026004400ac0030166002c2c380fd029a0b2a009c00d001600140018051000207ec05980150b12161c0a682bb05961f4c04180131d79005602880070023104c0678190800b014400380030166003400580b90ed2028c11d85890bbe104c23a853501d9000e0018073000a001c09a83710ee20a440068003017216240058007026a0014059876908260dc42b2856b0e1a04b4257836b01a2041c76483450235001600180b3017201dc003809d0142162420992070cca0dac1eb80f301a20c6c37286f5056e3c040c781330029000e05980030016003400480df000e44341b584130e32400c068810880070034005839f000601440034003a4b2206a000c001000a000c69d4005800a3302000c001000a387a007c00706d2001c3b88291032200340a488d0801b17ac0198c6d0016003404680bf041d0036007836b01660d14006400f849602ca006c00b260a19743d4814d0b0e252428486b502e1000e1128002800f00cc08a4005844e)) (q (ReplayFast.packedGroup 2 0x16001800d0016481c58c8009011a208c005400180a2000c006800b000a481c58c800900022c840d5808d010e04ac2da85bd260d00160288007000602cc005800515563e4c397801101721da411d85890bbe104c23a800f01d90046059800500a2001c555872f1f260d2c001800d0016000459081ab03f6) (q (ReplayFast.packedGroup 1 0xd2001c951000300cc001800b00a2001c00080050012081c1eb86911dda0a42004c00500020144003800300160a4483c8eed18623da43a191470f9d) (ReplayFast.packedGroup 0 0x600044bb80c31ff500063ae800111ce024400140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32153 : (runProg 6 (evenMask 217) (s32153,get4 s32153 0) p32153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u60 := (R (R (R (R (R Z4901 u8 8) u62 62) u72 72) u124 124) u126 126)
  have good : Claims4 f s32153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1072,(R (R Z5283 u62 62) u126 126),Z1072,Z1072⟩,⟨(R u107 Z1819 107),(R Z6830 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7656 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3774,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1196 u95 95),(R (R Z5579 u62 62) u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u70 Z1987 70),(R (R Z7137 u94 94) u95 95),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2807,(R (R Z7775 u94 94) u95 95),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4783 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1330 26),(R (R Z5864 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,Z7424,Z2202,Z2202⟩,Z2885⟩,⟨⟨Z967,Z4936,Z967,Z967⟩,⟨Z1574,(R Z6582 u94 94),Z1574,Z1574⟩,⟨(R u109 Z2357 109),(R Z7533 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3232⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,Z5354,Z1104,Z1104⟩,⟨Z1858,(R Z6857 u95 95),Z1858,Z1858⟩,⟨Z2667,Z7685,Z2667,Z2667⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3825,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1226 u8 8),Z5694,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2038,Z7201,Z2038,Z2038⟩,⟨Z2830,(R Z7791 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z611,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),Z611,Z611⟩,⟨Z1401,Z6028,Z1401,Z1401⟩,⟨(R u107 Z2233 107),Z7447,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2946⟩,⟨⟨Z993,(R (R Z5034 u62 62) u126 126),Z993,Z993⟩,⟨Z1590,Z6698,Z1590,Z1590⟩,⟨Z2482,Z7573,Z2482,Z2482⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z5401 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1882,Z6880,Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z7728,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1253 u72 72),Z5746,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2066,Z7253,Z2066,Z2066⟩,⟨Z2848,Z7844,Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4850 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u60 Z1431 60),Z6336,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7467 u95 95),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u43 Z3018 43)⟩,⟨⟨Z1009,Z5204,Z1009,Z1009⟩,⟨(R u16 Z1637 16),Z6779,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2522,(R Z7599 u94 94),Z2522,Z2522⟩,Z3321⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3715,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1164,Z5521,Z1164,Z1164⟩,⟨(R Z1939 u97 97),Z7097,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2763,Z7754,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4744 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),(R (R Z5788 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2100 u72 72),(R Z7403 u95 95),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2868⟩,⟨⟨Z883,(R (R Z4876 u8 8) u72 72),Z883,Z883⟩,⟨Z1477,(R Z6460 u94 94),Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R Z7492 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3076 60)⟩,⟨⟨Z1031,Z5253,Z1031,Z1031⟩,⟨(R Z1754 u33 33),Z6801,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2555 113),Z7628,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z5302,Z1083,Z1083⟩,⟨(R Z1833 u97 97),Z6842,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2617 113),(R Z7660 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3799,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1200 u95 95),Z5653,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1996,(R Z7142 u94 94),Z1996,Z1996⟩,⟨Z2811,(R Z7779 u94 94),Z2811,Z2811⟩⟩,⟨⟨Z559,(R (R Z4790 u8 8) u72 72),Z559,Z559⟩,⟨Z1365,Z5972,Z1365,Z1365⟩,⟨Z2206,Z7429,Z2206,Z2206⟩,Z2889⟩,⟨⟨Z979,Z4945,Z979,Z979⟩,⟨Z1578,(R Z6587 u94 94),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7538 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3606,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,Z5363,Z1113,Z1113⟩,⟨Z1864,Z6865,Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R Z7697 u94 94) u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨Z1231,(R (R Z5703 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2047,(R Z7218 u94 94),Z2047,Z2047⟩,⟨Z2835,(R Z7795 u94 94),Z2835,Z2835⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4819 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1411 u95 95),(R Z6134 u94 94),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2237 107),Z7451,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨Z997,(R (R Z5045 u62 62) u126 126),Z997,Z997⟩,⟨Z1594,Z6735,Z1594,Z1594⟩,⟨(R Z2486 u80 80),(R Z7579 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,(R (R Z5413 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1886,Z7070,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z7735 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3882,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1292,(R (R Z5759 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2077,(R Z7259 u94 94),Z2077,Z2077⟩,Z2852⟩,⟨⟨(R u16 Z730 16),(R (R Z4860 u8 8) u72 72),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1447,Z6356,Z1447,Z1447⟩,⟨(R u107 Z2272 107),Z7478,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z1019,(R (R Z5220 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u16 Z1644 16),(R Z6784 u94 94),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2527 49),(R Z7603 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3351⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3721,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1168,Z5532,Z1168,Z1168⟩,⟨(R Z1966 u6 6),Z7103,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2781 u126 126),Z7761,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z500,(R (R Z4768 u8 8) u72 72),Z500,Z500⟩,⟨(R u26 Z1316 26),(R (R Z5805 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7408,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2873⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4882 u8 8) u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1510,Z6478,Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z7506,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1035,Z5258,Z1035,Z1035⟩,⟨Z1769,(R Z6809 u94 94),Z1769,Z1769⟩,⟨Z2574,Z7639,Z2574,Z2574⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u81 81),(R (R Z5312 u62 62) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1843,(R (R Z6848 u94 94) u95 95),Z1843,Z1843⟩,⟨(R u60 Z2646 60),Z7673,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1212,Z5662,Z1212,Z1212⟩,⟨Z2020,Z7159,Z2020,Z2020⟩,⟨Z2817,(R Z7783 u94 94),Z2817,Z2817⟩⟩,⟨⟨Z579,(R (R Z4795 u8 8) u72 72),Z579,Z579⟩,⟨Z1378,(R Z5996 u94 94),Z1378,Z1378⟩,⟨(R u43 Z2222 43),Z7433,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2893⟩,⟨⟨(R Z984 u81 81),(R (R Z4977 u62 62) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1582,(R Z6597 u94 94),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7557,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3260 u95 95)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1127 70),(R (R Z5380 u62 62) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1873,Z6872,Z1873,Z1873⟩,⟨(R Z2680 u124 124),(R Z7701 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z325 u8 8),Z3858,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1238,(R (R Z5715 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2051,(R Z7230 u95 95),Z2051,Z2051⟩,⟨Z2840,(R Z7808 u95 95),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4825 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1416 26),Z6302,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2241 107),(R Z7455 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z1001,Z5194,Z1001,Z1001⟩,⟨(R u16 Z1628 16),Z6742,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7590,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,Z5423,Z1156,Z1156⟩,⟨(R u45 Z1892 45),Z7077,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7739 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5772 u62 62) u126 126),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2083,(R Z7263 u94 94),Z2083,Z2083⟩,Z2857⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6400,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2297 45),Z7482,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z1023,Z5225,Z1023,Z1023⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z6789,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2531 49),(R Z7607 u95 95),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3357⟩⟩,⟨⟨⟨Z177,Z3758,Z177,Z177⟩,⟨Z1180,Z5542,Z1180,Z1180⟩,⟨Z1975,(R Z7109 u94 94),Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z7765,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4774 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1320 26),(R (R Z5830 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2175,(R Z7414 u94 94),Z2175,Z2175⟩,Z2877⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R Z1516 u94 94) u95 95),Z6527,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2326 109),(R Z7522 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1039,Z5267,Z1039,Z1039⟩,⟨(R Z1779 u97 97),Z6814,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2578 49),Z7646,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1097,(R (R Z5338 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1851,(R Z6852 u94 94),Z1851,Z1851⟩,⟨Z2660,Z7680,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z3820,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1222 u8 8),(R (R Z5678 u62 62) u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2028,Z7191,Z2028,Z2028⟩,⟨Z2821,(R Z7787 u94 94),Z2821,Z2821⟩⟩,⟨⟨Z594,(R (R Z4804 u8 8) u72 72),Z594,Z594⟩,⟨Z1389,Z6012,Z1389,Z1389⟩,⟨(R u107 Z2228 107),Z7442,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z989,Z5012,Z989,Z989⟩,⟨Z1586,Z6646,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7562,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3264⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z1134,Z5389,Z1134,Z1134⟩,⟨Z1878,Z6876,Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R Z7707 u95 95),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z342,Z3862,Z342,Z342⟩,⟨(R Z1248 u72 72),(R (R Z5730 u62 62) u126 126),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2057,(R Z7239 u94 94),Z2057,Z2057⟩,⟨Z2844,Z7828,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4845 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 Z1423 60),(R Z6320 u95 95),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7459 u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z1005,Z5200,Z1005,Z1005⟩,⟨Z1632,Z6751,Z1632,Z1632⟩,⟨(R u113 Z2511 113),Z7594,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R (R Z5479 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u109 Z1924 109),Z7083,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u62 62),(R Z7746 u95 95),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z459,(R (R Z4740 u8 8) u72 72),Z459,Z459⟩,⟨(R u26 Z1308 26),(R (R Z5781 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2092,Z7398,Z2092,Z2092⟩,Z2864⟩,⟨⟨(R u16 Z784 16),(R (R Z4871 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1466,(R Z6416 u94 94),Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z7487,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u60 Z3070 60)⟩,⟨⟨Z1027,Z5234,Z1027,Z1027⟩,⟨(R (R Z1676 u80 80) u95 95),Z6794,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2551 113),Z7623,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3385⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3763,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1187,Z5558,Z1187,Z1187⟩,⟨(R u70 Z1982 70),(R Z7128 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2796,(R (R Z7771 u94 94) u95 95),Z2796,Z2796⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4778 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1324 26),(R (R Z5855 u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2179,Z7419,Z2179,Z2179⟩,Z2881⟩,⟨⟨(R Z958 u17 17),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u26 Z1524 26),(R (R Z6572 u94 94) u95 95),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2330 45),Z7527,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨(R Z1064 u17 17),Z5276,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1784,(R Z6820 u94 94),Z1784,Z1784⟩,⟨(R u49 Z2591 49),(R (R Z7652 u94 94) u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5284,Z1076,Z1076⟩,⟨(R u107 Z1827 107),Z6833,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7657 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,Z3793,Z194,Z194⟩,⟨Z1197,Z5580,Z1197,Z1197⟩,⟨(R u70 Z1988 70),(R Z7138 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2808,(R Z7776 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4784 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1331 26),Z5865,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2203,(R Z7425 u94 94),Z2203,Z2203⟩,Z2886⟩,⟨⟨Z968,Z4940,Z968,Z968⟩,⟨Z1575,(R Z6584 u94 94),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7534 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,Z5356,Z1106,Z1106⟩,⟨Z1859,(R Z6859 u95 95),Z1859,Z1859⟩,⟨Z2670,(R Z7688 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3826,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1227 u8 8),(R (R Z5696 u62 62) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2043,(R Z7206 u94 94),Z2043,Z2043⟩,⟨Z2831,(R Z7792 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4814 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1407 u95 95),Z6102,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2234 107),Z7448,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u60 Z2949 60)⟩,⟨⟨Z994,Z5035,Z994,Z994⟩,⟨Z1591,Z6700,Z1591,Z1591⟩,⟨(R Z2483 u80 80),Z7574,(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u60 Z3281 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,Z5402,Z1149,Z1149⟩,⟨Z1883,Z7041,Z1883,Z1883⟩,⟨(R u113 Z2714 113),Z7732,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3875,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1255 26),(R (R Z5748 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2072 u8 8),Z7255,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2849,Z7845,Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u60 Z1433 60),Z6342,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7473,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u107 Z3037 107)⟩,⟨⟨Z1016,(R (R Z5206 u62 62) u126 126),Z1016,Z1016⟩,⟨(R u16 Z1639 16),Z6780,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2523 49),(R Z7600 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3716,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1165,Z5522,Z1165,Z1165⟩,⟨Z1943,(R Z7098 u94 94),Z1943,Z1943⟩,⟨Z2764,Z7755,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4746 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1313 26),Z5792,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2101 u72 72),Z7405,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2869⟩,⟨⟨(R u26 Z894 26),(R (R Z4878 u8 8) u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1489,(R Z6464 u95 95),Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z7499,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u60 Z3077 60)⟩,⟨⟨Z1032,Z5254,Z1032,Z1032⟩,⟨(R Z1755 u33 33),Z6802,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2556 113),Z7629,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u81 81),(R (R Z5305 u62 62) u126 126),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1837,Z6843,Z1837,Z1837⟩,⟨Z2626,(R Z7662 u95 95),Z2626,Z2626⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3800,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,Z5657,Z1201,Z1201⟩,⟨Z2006,(R Z7144 u94 94),Z2006,Z2006⟩,⟨Z2812,(R Z7780 u94 94),Z2812,Z2812⟩⟩,⟨⟨Z565,(R (R Z4791 u8 8) u72 72),Z565,Z565⟩,⟨Z1368,Z5976,Z1368,Z1368⟩,⟨(R u43 Z2211 43),Z7430,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2890⟩,⟨⟨Z980,(R (R Z4950 u62 62) u126 126),Z980,Z980⟩,⟨Z1579,(R Z6588 u94 94),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7544 u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3608,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1119 u6 6),Z5372,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1866,Z6869,Z1866,Z1866⟩,⟨Z2677,(R Z7698 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R Z321 u8 8),Z3831,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1232,Z5704,Z1232,Z1232⟩,⟨Z2048,Z7220,Z2048,Z2048⟩,⟨Z2836,(R Z7796 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4821 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1412 u95 95),Z6296,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2238 107),Z7452,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z998,(R (R Z5049 u62 62) u126 126),Z998,Z998⟩,⟨Z1596,Z6736,Z1596,Z1596⟩,⟨(R u49 Z2490 49),Z7584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,Z5414,Z1153,Z1153⟩,⟨Z1887,Z7072,Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z7736 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1293,Z5760,Z1293,Z1293⟩,⟨Z2078,(R Z7260 u94 94),Z2078,Z2078⟩,Z2853⟩,⟨⟨(R u16 Z732 16),(R (R Z4861 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1456,(R Z6366 u94 94),Z1456,Z1456⟩,⟨(R u107 Z2273 107),Z7479,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z1020,Z5221,Z1020,Z1020⟩,⟨(R u16 Z1645 16),(R Z6785 u95 95),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2528 49),(R Z7604 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3722,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1175,Z5537,Z1175,Z1175⟩,⟨(R Z1967 u6 6),Z7104,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2782 u126 126),Z7762,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4770 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1317 26),(R (R Z5812 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7410,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2874⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z4884 u8 8) u72 72),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1513 u94 94) u95 95),Z6480,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2323 109),Z7507,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1036,Z5263,Z1036,Z1036⟩,⟨Z1771,(R Z6810 u95 95),Z1771,Z1771⟩,⟨Z2575,Z7641,Z2575,Z2575⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1094 u81 81),Z5328,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1847,(R Z6849 u94 94),Z1847,Z1847⟩,⟨Z2647,Z7674,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1214,(R (R Z5670 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2023,Z7165,Z2023,Z2023⟩,⟨Z2818,(R Z7784 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,Z6001,Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z7434,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2916⟩,⟨⟨(R Z985 u81 81),(R (R Z5000 u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1583,(R Z6598 u94 94),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7558,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3261 u95 95)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z5381,Z1128,Z1128⟩,⟨Z1875,Z6873,Z1875,Z1875⟩,⟨Z2681,(R Z7702 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z326,Z3859,Z326,Z326⟩,⟨Z1240,Z5716,Z1240,Z1240⟩,⟨Z2052,Z7233,Z2052,Z2052⟩,⟨Z2841,(R Z7810 u95 95),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4838 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u60 (R u26 Z1417 26) 60),Z6304,(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,⟨Z2242,(R Z7456 u94 94),Z2242,Z2242⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z1002,Z5197,Z1002,Z1002⟩,⟨Z1629,Z6744,Z1629,Z1629⟩,⟨(R u113 Z2506 113),Z7591,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1157,Z5425,Z1157,Z1157⟩,⟨(R u45 Z1899 45),Z7078,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2744,(R Z7740 u94 94),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4734 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5773,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2086,(R Z7264 u94 94),Z2086,Z2086⟩,Z2858⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4867 u8 8) u72 72),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6404,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),Z7483,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u60 Z3063 60)⟩,⟨⟨Z1024,Z5226,Z1024,Z1024⟩,⟨(R (R Z1673 u94 94) u95 95),Z6790,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u49 Z2532 49),(R Z7608 u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3359⟩⟩,⟨⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1181,Z5547,Z1181,Z1181⟩,⟨(R u70 Z1976 70),(R Z7110 u95 95),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2786 u126 126),Z7768,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4775 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1321 26),(R (R Z5837 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2176,(R Z7415 u95 95),Z2176,Z2176⟩,Z2878⟩,⟨⟨Z936,(R (R Z4893 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1518 u95 95),Z6550,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2327 109),(R Z7523 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1041,Z5268,Z1041,Z1041⟩,⟨(R Z1780 u97 97),Z6815,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2579 49),Z7648,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,Z5339,Z1099,Z1099⟩,⟨Z1852,(R Z6853 u94 94),Z1852,Z1852⟩,⟨Z2661,Z7682,Z2661,Z2661⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3821,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1223,Z5682,Z1223,Z1223⟩,⟨Z2032,Z7192,Z2032,Z2032⟩,⟨Z2822,(R Z7788 u94 94),Z2822,Z2822⟩⟩,⟨⟨Z599,(R (R Z4805 u8 8) u72 72),Z599,Z599⟩,⟨Z1390,Z6013,Z1390,Z1390⟩,⟨(R u107 Z2229 107),Z7443,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z990,Z5021,Z990,Z990⟩,⟨Z1587,Z6678,Z1587,Z1587⟩,⟨Z2435,Z7563,Z2435,Z2435⟩,(R u60 Z3269 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1137 70),Z5392,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1879,Z6877,Z1879,Z1879⟩,⟨(R u49 Z2700 49),(R Z7708 u95 95),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨(R Z1250 u72 72),Z5738,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2060,Z7246,Z2060,Z2060⟩,⟨Z2845,Z7829,Z2845,Z2845⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z6328,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u43 Z2246 43),(R Z7460 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z1006,Z5201,Z1006,Z1006⟩,⟨(R u16 Z1633 16),(R Z6755 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),Z7596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z139,Z3707,Z139,Z139⟩,⟨Z1161,(R (R Z5492 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u109 Z1925 109),(R Z7086 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,Z7749,Z2757,Z2757⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4741 u8 8) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1309 26),Z5782,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2097 u72 72),Z7399,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2865⟩,⟨⟨(R u16 Z787 16),(R (R Z4872 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1467,Z6434,Z1467,Z1467⟩,⟨(R u45 Z2312 45),Z7488,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3073 60)⟩,⟨⟨Z1028,Z5247,Z1028,Z1028⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6797 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),Z7625,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3386⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3765,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1190,Z5561,Z1190,Z1190⟩,⟨(R u70 Z1984 70),Z7132,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2797,(R (R Z7772 u94 94) u95 95),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4779 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1325 26),(R (R Z5858 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,Z7420,Z2197,Z2197⟩,Z2882⟩,⟨⟨(R Z959 u17 17),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u26 Z1530 26),(R Z6574 u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2331 45),Z7530,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3220⟩,⟨⟨(R Z1065 u17 17),Z5279,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u43 Z1789 43),Z6823,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z7653 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,(R (R Z5290 u62 62) u126 126),Z1077,Z1077⟩,⟨(R u107 Z1828 107),(R Z6839 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7658 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1198 u95 95),(R (R Z5582 u62 62) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1989 70),(R Z7140 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2809,(R Z7777 u94 94),Z2809,Z2809⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4785 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R (R Z5868 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2204,(R Z7426 u95 95),Z2204,Z2204⟩,Z2887⟩,⟨⟨Z971,Z4942,Z971,Z971⟩,⟨Z1576,(R Z6585 u94 94),Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R Z7535 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3236⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1108,(R (R Z5361 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1862,(R Z6860 u95 95),Z1862,Z1862⟩,⟨Z2673,Z7694,Z2673,Z2673⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3828,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1228,(R (R Z5700 u62 62) u126 126),Z1228,Z1228⟩,⟨Z2044,Z7215,Z2044,Z2044⟩,⟨Z2833,(R Z7793 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4815 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1408 u95 95),Z6110,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2235 107),Z7449,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u26 Z2956 26)⟩,⟨⟨Z995,(R (R Z5040 u62 62) u126 126),Z995,Z995⟩,⟨Z1592,Z6702,Z1592,Z1592⟩,⟨(R Z2484 u80 80),Z7575,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u60 Z3282 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1150,(R (R Z5410 u62 62) u126 126),Z1150,Z1150⟩,⟨Z1884,Z7068,Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z7733 u94 94) u95 95),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3880,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1258 26),Z5749,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z2073 u8 8),(R (R Z7257 u94 94) u95 95),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2850,Z7850,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4858 u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1444,Z6346,Z1444,Z1444⟩,⟨(R u107 Z2269 107),Z7474,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z1017,Z5207,Z1017,Z1017⟩,⟨(R u16 Z1642 16),Z6781,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2525 49),(R Z7601 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3718,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1166,Z5527,Z1166,Z1166⟩,⟨Z1955,Z7101,Z1955,Z1955⟩,⟨Z2772,Z7758,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4747 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1314 26),(R (R Z5794 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2870⟩,⟨⟨(R Z906 u17 17),(R (R Z4879 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1492,Z6472,Z1492,Z1492⟩,⟨(R u109 Z2320 109),(R Z7503 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 Z3078 60)⟩,⟨⟨Z1033,(R (R Z5256 u62 62) u126 126),Z1033,Z1033⟩,⟨(R Z1756 u33 33),Z6803,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2557 113),Z7632,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u81 81),(R (R Z5308 u62 62) u126 126),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1840,Z6844,Z1840,Z1840⟩,⟨Z2628,(R Z7663 u95 95),Z2628,Z2628⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3810,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1208,Z5658,Z1208,Z1208⟩,⟨Z2017,(R Z7149 u95 95),Z2017,Z2017⟩,⟨Z2815,(R Z7781 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4792 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1371,Z5984,Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z7431,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2891⟩,⟨⟨Z982,Z4952,Z982,Z982⟩,⟨Z1580,(R Z6590 u94 94),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7548,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3609,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1122,Z5377,Z1122,Z1122⟩,⟨Z1869,Z6870,Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R Z7699 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,(R (R Z5707 u62 62) u126 126),Z1234,Z1234⟩,⟨Z2049,Z7226,Z2049,Z2049⟩,⟨Z2837,(R Z7799 u95 95),Z2837,Z2837⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4822 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1413,Z6298,Z1413,Z1413⟩,⟨(R u107 Z2239 107),(R (R Z7453 u94 94) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z999,(R (R Z5052 u62 62) u126 126),Z999,Z999⟩,⟨Z1625,(R Z6739 u94 94),Z1625,Z1625⟩,⟨(R u49 Z2491 49),(R Z7588 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z5417 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1888,(R Z7073 u94 94),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z7737 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R (R Z5766 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2080,(R Z7261 u94 94),Z2080,Z2080⟩,Z2855⟩,⟨⟨Z750,(R (R Z4863 u8 8) u72 72),Z750,Z750⟩,⟨(R Z1460 u90 90),(R Z6368 u94 94),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2275 107),Z7480,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z1021,Z5223,Z1021,Z1021⟩,⟨Z1647,Z6787,Z1647,Z1647⟩,⟨(R u49 Z2529 49),(R Z7605 u95 95),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3353⟩⟩,⟨⟨⟨Z175,Z3735,Z175,Z175⟩,⟨Z1177,(R (R Z5540 u62 62) u126 126),Z1177,Z1177⟩,⟨(R Z1969 u6 6),Z7107,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2783,Z7763,Z2783,Z2783⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4772 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1318 26),Z5813,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7411,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2875⟩,⟨⟨(R Z932 u81 81),(R (R Z4885 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1514 u94 94) u95 95),Z6486,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2324 109),Z7508,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1037,Z5264,Z1037,Z1037⟩,⟨Z1772,Z6812,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z7643 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3551,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,Z5329,Z1095,Z1095⟩,⟨Z1849,(R Z6850 u94 94),Z1849,Z1849⟩,⟨(R u60 Z2648 60),Z7678,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,Z5671,Z1216,Z1216⟩,⟨Z2025,Z7167,Z2025,Z2025⟩,⟨Z2819,(R Z7785 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z589,(R (R Z4798 u8 8) u72 72),Z589,Z589⟩,⟨Z1385,Z6006,Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z7435 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z986 u81 81),Z5007,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1584,(R Z6599 u94 94),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7559,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3262 u95 95)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1131 70),Z5382,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1876,Z6874,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7703 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z3860,Z340,Z340⟩,⟨Z1242,Z5721,Z1242,Z1242⟩,⟨Z2054,Z7236,Z2054,Z2054⟩,⟨Z2842,(R Z7813 u95 95),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4843 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u60 Z1420 60),(R Z6314 u94 94),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2243 43),(R Z7457 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z1003,Z5198,Z1003,Z1003⟩,⟨Z1630,Z6745,Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z7592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z5426,Z1158,Z1158⟩,⟨(R u45 Z1904 45),Z7079,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2750,(R Z7743 u95 95),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4735 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5777 u62 62) u126 126),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2087,(R Z7267 u95 95),Z2087,Z2087⟩,Z2859⟩,⟨⟨(R Z776 u95 95),(R (R Z4868 u8 8) u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1464 u124 124),Z6406,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2300 45),Z7484,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u60 Z3065 60)⟩,⟨⟨Z1025,Z5230,Z1025,Z1025⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),Z6792,(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2549 113),Z7616,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3382⟩⟩,⟨⟨⟨Z182,Z3761,Z182,Z182⟩,⟨Z1184,(R (R Z5549 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u70 Z1979 70),Z7115,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2787,(R (R Z7769 u94 94) u95 95),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4776 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1322 26),(R (R Z5848 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2177,Z7417,Z2177,Z2177⟩,Z2879⟩,⟨⟨Z941,(R (R Z4894 u8 8) u72 72),Z941,Z941⟩,⟨(R u26 Z1520 26),Z6554,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2328 109),Z7525,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1044,Z5273,Z1044,Z1044⟩,⟨(R Z1781 u97 97),Z6816,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2588 49),Z7650,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,Z5352,Z1100,Z1100⟩,⟨Z1853,(R Z6854 u94 94),Z1853,Z1853⟩,⟨Z2664,Z7683,Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3823,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1224 u8 8),(R (R Z5685 u62 62) u126 126),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2034,(R Z7193 u94 94),Z2034,Z2034⟩,⟨Z2823,(R Z7789 u94 94),Z2823,Z2823⟩⟩,⟨⟨Z605,(R (R Z4806 u8 8) u72 72),Z605,Z605⟩,⟨Z1394,Z6015,Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R Z7444 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z991,Z5023,Z991,Z991⟩,⟨Z1588,Z6682,Z1588,Z1588⟩,⟨(R u16 Z2455 16),(R Z7569 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u60 Z3270 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u70 Z1140 70),Z5393,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1880,Z6878,Z1880,Z1880⟩,⟨(R u113 Z2708 113),(R Z7710 u95 95),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z345,Z3864,Z345,Z345⟩,⟨(R Z1251 u72 72),(R (R Z5741 u62 62) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2061,Z7247,Z2061,Z2061⟩,⟨Z2846,Z7839,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4848 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u60 (R u26 Z1428 26) 60),Z6332,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u43 Z2247 43),(R Z7463 u95 95),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z1007,Z5202,Z1007,Z1007⟩,⟨Z1634,Z6758,Z1634,Z1634⟩,⟨(R u113 Z2515 113),(R (R Z7597 u94 94) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1162,(R (R Z5504 u62 62) u126 126),Z1162,Z1162⟩,⟨(R u109 Z1930 109),Z7091,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u62 62),Z7750,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4742 u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1310 26),(R (R Z5784 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2098 u72 72),Z7401,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2866⟩,⟨⟨(R u16 Z796 16),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1468,Z6442,Z1468,Z1468⟩,⟨(R u109 Z2314 109),Z7489,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u60 Z3074 60)⟩,⟨⟨Z1029,Z5248,Z1029,Z1029⟩,⟨Z1731,(R Z6798 u95 95),Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z7626,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3388⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3767,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R (R Z5564 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u70 Z1985 70),Z7133,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2801,(R (R Z7773 u94 94) u95 95),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4780 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1326 26),Z5859,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2198,Z7421,Z2198,Z2198⟩,Z2883⟩,⟨⟨(R Z960 u17 17),Z4928,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z6576 u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2334 45),(R (R Z7531 u94 94) u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3226⟩,⟨⟨(R Z1068 u17 17),Z5280,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u107 Z1815 107),Z6824,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z7654 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3524,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1082,(R (R Z5301 u62 62) u126 126),Z1082,Z1082⟩,⟨(R u107 Z1830 107),(R Z6840 u95 95),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R Z7659 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3795,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1199 u95 95),(R (R Z5586 u62 62) u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1990,(R Z7141 u94 94),Z1990,Z1990⟩,⟨Z2810,(R Z7778 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4789 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1361,(R (R Z5871 u62 62) u126 126),Z1361,Z1361⟩,⟨Z2205,Z7428,Z2205,Z2205⟩,Z2888⟩,⟨⟨Z972,Z4943,Z972,Z972⟩,⟨Z1577,(R Z6586 u94 94),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7536 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3599,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,Z5362,Z1110,Z1110⟩,⟨Z1863,Z6863,Z1863,Z1863⟩,⟨(R Z2675 u124 124),Z7695,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1229,Z5701,Z1229,Z1229⟩,⟨Z2046,Z7217,Z2046,Z2046⟩,⟨Z2834,(R Z7794 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4817 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1409 u95 95),Z6122,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2236 107),Z7450,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u60 Z2960 60)⟩,⟨⟨Z996,Z5042,Z996,Z996⟩,⟨Z1593,Z6733,Z1593,Z1593⟩,⟨(R Z2485 u80 80),Z7577,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u60 Z3283 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1151,Z5411,Z1151,Z1151⟩,⟨Z1885,Z7069,Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R Z7734 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3881,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1267,(R (R Z5752 u62 62) u126 126),Z1267,Z1267⟩,⟨Z2076,(R Z7258 u94 94),Z2076,Z2076⟩,⟨Z2851,Z7851,Z2851,Z2851⟩⟩,⟨⟨Z724,(R (R Z4859 u8 8) u72 72),Z724,Z724⟩,⟨Z1445,Z6348,Z1445,Z1445⟩,⟨(R u107 Z2270 107),Z7475,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z1018,Z5208,Z1018,Z1018⟩,⟨Z1643,Z6783,Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R Z7602 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩⟩,⟨⟨⟨Z165,Z3719,Z165,Z165⟩,⟨Z1167,Z5531,Z1167,Z1167⟩,⟨(R Z1965 u6 6),Z7102,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2773,Z7759,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1315 26),Z5803,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7407,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2872⟩,⟨⟨Z922,(R (R (R (R Z4881 u8 8) u62 62) u72 72) u126 126),Z922,Z922⟩,⟨Z1509,Z6476,Z1509,Z1509⟩,⟨(R u109 Z2321 109),Z7505,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩,⟨⟨Z1034,Z5257,Z1034,Z1034⟩,⟨Z1768,Z6808,Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7634 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u81 81),Z5309,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1841,Z6847,Z1841,Z1841⟩,⟨(R u60 Z2645 60),(R Z7665 u95 95),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3811,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1210,(R (R Z5661 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2018,Z7156,Z2018,Z2018⟩,⟨Z2816,(R Z7782 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4794 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1377,(R Z5994 u94 94),Z1377,Z1377⟩,⟨(R u43 Z2213 43),Z7432,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2892⟩,⟨⟨(R Z983 u81 81),(R (R Z4964 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1581,(R Z6594 u94 94),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7552,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1124 70),Z5378,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1870,Z6871,Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R Z7700 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z324 u8 8),Z3854,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1236,Z5713,Z1236,Z1236⟩,⟨Z2050,(R Z7229 u94 94),Z2050,Z2050⟩,⟨Z2838,(R Z7804 u95 95),Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1415 26),Z6300,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2240 107),(R Z7454 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z1000,(R (R Z5056 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1627,(R Z6740 u95 95),Z1627,Z1627⟩,⟨(R u49 Z2495 49),(R Z7589 u95 95),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z5422,Z1155,Z1155⟩,⟨Z1889,Z7076,Z1889,Z1889⟩,⟨Z2731,(R Z7738 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5770,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2081,(R Z7262 u94 94),Z2081,Z2081⟩,Z2856⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4864 u8 8) u72 72),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6384,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),Z7481,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u60 Z3053 60)⟩,⟨⟨Z1022,Z5224,Z1022,Z1022⟩,⟨Z1669,Z6788,Z1669,Z1669⟩,⟨(R u49 Z2530 49),(R Z7606 u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3355⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1178,Z5541,Z1178,Z1178⟩,⟨(R u70 Z1973 70),Z7108,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2784 u126 126),Z7764,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z512,(R (R Z4773 u8 8) u72 72),Z512,Z512⟩,⟨(R u26 Z1319 26),(R (R Z5816 u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,Z7413,Z2155,Z2155⟩,Z2876⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1515 u94 94) u95 95),Z6526,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2325 109),(R Z7513 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1038,(R (R Z5266 u62 62) u126 126),Z1038,Z1038⟩,⟨Z1774,Z6813,Z1774,Z1774⟩,⟨(R u49 Z2577 49),(R Z7644 u95 95),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z1096,Z5336,Z1096,Z1096⟩,⟨Z1850,(R Z6851 u94 94),Z1850,Z1850⟩,⟨Z2651,Z7679,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z237 65),Z3818,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,Z5676,Z1219,Z1219⟩,⟨Z2026,Z7169,Z2026,Z2026⟩,⟨Z2820,(R Z7786 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z593,(R (R Z4803 u8 8) u72 72),Z593,Z593⟩,⟨Z1388,Z6008,Z1388,Z1388⟩,⟨(R u107 Z2227 107),Z7441,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z988 u81 81),(R (R Z5010 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1585,(R Z6600 u94 94),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7561,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1133 70),(R (R Z5388 u62 62) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1877,Z6875,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R Z7704 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z3861,Z341,Z341⟩,⟨Z1245,(R (R Z5723 u62 62) u126 126),Z1245,Z1245⟩,⟨Z2055,Z7238,Z2055,Z2055⟩,⟨Z2843,(R Z7814 u95 95),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4844 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 Z1422 60),(R Z6316 u94 94),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2244 43),(R Z7458 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z1004,Z5199,Z1004,Z1004⟩,⟨(R u16 Z1631 16),Z6746,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2508 113),Z7593,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,Z5430,Z1159,Z1159⟩,⟨(R u109 Z1918 109),Z7081,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2755 u62 62),(R Z7744 u95 95),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z455,(R (R Z4737 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1306 u81 81),Z5779,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2089,Z7282,Z2089,Z2089⟩,Z2862⟩,⟨⟨(R u16 Z783 16),(R (R Z4869 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6414 u94 94),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),Z7485,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z1026,(R (R Z5233 u62 62) u126 126),Z1026,Z1026⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),Z6793,(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2550 113),Z7619,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3384⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,⟨Z1186,(R (R Z5557 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1981,Z7116,Z1981,Z1981⟩,⟨Z2795,(R (R Z7770 u94 94) u95 95),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4777 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1323 26),(R (R Z5852 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2178,Z7418,Z2178,Z2178⟩,Z2880⟩,⟨⟨(R Z957 u17 17),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1521,Z6558,Z1521,Z1521⟩,⟨Z2329,Z7526,Z2329,Z2329⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z1063 u17 17),(R (R Z5275 u62 62) u126 126),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R Z1782 u97 97),Z6817,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2590 49),Z7651,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5353,Z1102,Z1102⟩,⟨Z1856,(R Z6855 u94 94),Z1856,Z1856⟩,⟨Z2666,Z7684,Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3824,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1225 u8 8),(R (R Z5691 u62 62) u126 126),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2035,Z7200,Z2035,Z2035⟩,⟨Z2828,(R Z7790 u94 94),Z2828,Z2828⟩⟩,⟨⟨Z607,(R (R Z4809 u8 8) u72 72),Z607,Z607⟩,⟨Z1395,Z6022,Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R Z7445 u95 95),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2942⟩,⟨⟨Z992,(R (R Z5027 u62 62) u126 126),Z992,Z992⟩,⟨Z1589,Z6694,Z1589,Z1589⟩,⟨Z2456,Z7572,Z2456,Z2456⟩,(R u60 Z3271 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u94 94),Z5399,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1881,Z6879,Z1881,Z1881⟩,⟨(R u113 Z2712 113),Z7716,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z346,Z3866,Z346,Z346⟩,⟨(R Z1252 u72 72),(R (R Z5745 u62 62) u126 126),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2063,(R Z7248 u94 94),Z2063,Z2063⟩,⟨Z2847,Z7842,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4849 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 (R u26 Z1429 26) 60),Z6334,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7464 u95 95),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u43 Z3015 43)⟩,⟨⟨Z1008,Z5203,Z1008,Z1008⟩,⟨(R u16 Z1635 16),Z6760,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7598 u94 94),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3320⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨Z1163,(R (R Z5508 u62 62) u126 126),Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z7095,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2760 u62 62),Z7753,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4743 u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1311 26),Z5785,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2099 u72 72),(R Z7402 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2867⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z4875 u8 8) u72 72),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1471,(R Z6458 u94 94),Z1471,Z1471⟩,⟨(R u109 Z2315 109),Z7491,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3075 60)⟩,⟨⟨Z1030,Z5252,Z1030,Z1030⟩,⟨Z1742,Z6800,Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z7627,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3769,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1195 u95 95),(R (R Z5570 u62 62) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1986,Z7136,Z1986,Z1986⟩,⟨Z2803,(R (R Z7774 u94 94) u95 95),Z2803,Z2803⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1327 26),(R (R Z5862 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,Z7422,Z2201,Z2201⟩,Z2884⟩,⟨⟨(R Z962 u17 17),(R (R Z4935 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1573,(R Z6580 u94 94),Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R Z7532 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3229⟩,⟨⟨Z1070,Z5281,Z1070,Z1070⟩,⟨(R u107 Z1818 107),Z6825,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z7655 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32153 ok32153)
