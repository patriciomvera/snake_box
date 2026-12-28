import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32883 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 11704606938150) (lf 3589)) (node (lf 31317117577) (lf 6415121812836382) (lf 31317117577) (lf 31317117577)) (node (lf 104131) (lf 6768204634420270) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 16795918985266) (lf 30722629) (lf 30722629))) (node (node (lf 71179) (lf 214359) (lf 15965762911274) (lf 71179)) (node (lf 14910510607) (lf 7050089782607902) (lf 14910510607) (lf 14910510607)) (node (lf 11688643994620996) (lf 27681397812) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32823853) (lf 12112897269768) (lf 32823853) (lf 32823853))) (node (node (lf 55913093) (lf 13425303909406) (lf 16241715608626) (lf 55913093)) (node (lf 7126927893) (lf 8949360036965416) (lf 7126927893) (lf 7126927893)) (node (lf 6128983214411523140) (lf 17479744679994) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16808995429) (lf 8315625528123406) (lf 16808995429) (lf 16808995429))) (node (node (lf 5263726380768838660) (lf 26220228662) (lf 16383181627454) (lf 5263726380768838660)) (node (lf 25145463962) (lf 6767929488075820) (lf 25145463962) (lf 25145463962)) (node (lf 108187) (lf 15346490689544) (lf 108187) (lf 108187)) (node (lf 9024756340350174) (lf 8174203796737060) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 75399) (lf 220471) (lf 8175441015762982) (lf 75399)) (node (lf 5372024291182003210) (lf 7048715393062942) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20746823) (lf 14179597589550) (lf 20746823) (lf 20746823)) (node (lf 27577895) (lf 34418262076) (lf 27577895) (lf 27577895))) (node (node (lf 105133) (lf 207203) (lf 12255705457712) (lf 105133)) (node (lf 12118160657550) (lf 14040011151390) (lf 12118160657550) (lf 12118160657550)) (node (lf 14919441935) (lf 12806281786422) (lf 14919441935) (lf 14919441935)) (node (lf 33349167) (lf 15961199507464) (lf 33349167) (lf 33349167))) (node (node (lf 48573065) (lf 17480961031198) (lf 15967641959480) (lf 48573065)) (node (lf 8470687271) (lf 7191378370007080) (lf 8470687271) (lf 8470687271)) (node (lf 36375) (lf 14182014557248) (lf 36375) (lf 36375)) (node (lf 31780407) (lf 8177087061991438) (lf 31780407) (lf 31780407))) (node (node (lf 23532490375) (lf 14594751899712) (lf 8600957656027216) (lf 23532490375)) (node (lf 11122667829094444) (lf 7190829151060012) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 113357) (lf 14523474927652) (lf 113357) (lf 113357)) (node (lf 17346916961) (lf 6908253586874404) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 70277) (lf 211265) (lf 8388196517322790) (lf 70277)) (node (lf 14641550885) (lf 7893277768440862) (lf 14641550885) (lf 14641550885)) (node (lf 28104298181) (lf 15417615608884) (lf 28104298181) (lf 28104298181)) (node (lf 27577929) (lf 7328125834763272) (lf 27577929) (lf 27577929))) (node (node (lf 14179603649670) (lf 200053) (lf 16241447173168) (lf 14179603649670)) (node (lf 33329) (lf 11842312230952) (lf 33329) (lf 33329)) (node (lf 13040393805) (lf 14043233425462) (lf 13040393805) (lf 13040393805)) (node (lf 29153873) (lf 8599298724896776) (lf 29153873) (lf 29153873))) (node (node (lf 41760403) (lf 23396640814) (lf 26324532284) (lf 41760403)) (node (lf 16929735402646) (lf 8951009304419368) (lf 16929735402646) (lf 16929735402646)) (node (lf 126615) (lf 14595405162568) (lf 126615) (lf 126615)) (node (lf 6777679273082794040) (lf 8596276678510612) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14103629349) (lf 14595952257100) (lf 14103629349) (lf 14103629349)) (node (lf 8471207455) (lf 7895341231806508) (lf 8471207455) (lf 8471207455)) (node (lf 17622443342032) (lf 29974100006) (lf 17622443342032) (lf 17622443342032)) (node (lf 201607) (lf 8316178236731428) (lf 201607) (lf 201607)))) (node (node (node (lf 52236935) (lf 212301) (lf 12254899627050) (lf 52236935)) (node (lf 16241464267940) (lf 7049402587835422) (lf 16241464267940) (lf 16241464267940)) (node (lf 8177095005538440) (lf 25801293876) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120427) (lf 6203875186985992) (lf 120427) (lf 120427))) (node (node (lf 39660179) (lf 219517) (lf 9023440707180592) (lf 39660179)) (node (lf 5516420955041973266) (lf 12529507526696) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 49745) (lf 7472306008916026) (lf 49745) (lf 49745)) (node (lf 27566641) (lf 8314800894396430) (lf 27566641) (lf 27566641))) (node (node (lf 49695) (lf 28505319476) (lf 17620136927292) (lf 49695)) (node (lf 10985779033828392) (lf 7259960945171500) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 47643) (lf 17482160599116) (lf 47643) (lf 47643)) (node (lf 17346910781) (lf 16787446986772) (lf 17346910781) (lf 17346910781))) (node (node (lf 14107824649) (lf 28505339988) (lf 14107824649) (lf 14107824649)) (node (lf 17071665) (lf 17477865631788) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 17620550615082) (lf 118467) (lf 118467)) (node (lf 210207) (lf 8177090014781476) (lf 210207) (lf 210207))))) (node (node (node (node (lf 5639) (lf 204075) (lf 8596691411293222) (lf 5639)) (node (lf 31321313929) (lf 7189178004557854) (lf 31321313929) (lf 31321313929)) (node (lf 5840189336398889988) (lf 8949635720180782) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64344805) (lf 16795920558136) (lf 64344805) (lf 64344805))) (node (node (lf 73355) (lf 215387) (lf 8598478654572586) (lf 73355)) (node (lf 14914706959) (lf 7894514719031326) (lf 14914706959) (lf 14914706959)) (node (lf 31863445189) (lf 17483234322484) (lf 31863445189) (lf 31863445189)) (node (lf 31871060172) (lf 8315624722817032) (lf 31871060172) (lf 31871060172))) (node (node (lf 77459) (lf 13426109218846) (lf 8319478650687538) (lf 77459)) (node (lf 8202250773) (lf 7471891276133416) (lf 8202250773) (lf 8202250773)) (node (lf 32940337813) (lf 7472856570040384) (lf 32940337813) (lf 32940337813)) (node (lf 16807930421) (lf 12663458394126) (lf 16807930421) (lf 16807930421))) (node (node (lf 15691170269858) (lf 13770116599866) (lf 16798721298494) (lf 15691170269858)) (node (lf 17205014647962) (lf 12530061700140) (lf 17205014647962) (lf 17205014647962)) (node (lf 8811378329097370) (lf 14527762571272) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17557085609182) (lf 6204153822991396) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 83595) (lf 207161) (lf 13491315439654) (lf 83595)) (node (lf 25144678027) (lf 7893140329486366) (lf 25144678027) (lf 25144678027)) (node (lf 60661447) (lf 14591915501614) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 15972903735376) (lf 62771943) (lf 62771943))) (node (node (lf 20725263) (lf 209257) (lf 12668022321200) (lf 20725263)) (node (lf 16378903743630) (lf 14177450105886) (lf 16378903743630) (lf 16378903743630)) (node (lf 6020685853485730830) (lf 7190830493237302) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288293551) (lf 17610473240584) (lf 34288293551) (lf 34288293551))) (node (node (lf 24735459464) (lf 13766486691880) (lf 8598480533620792) (lf 24735459464)) (node (lf 8470154775) (lf 13766475419688) (lf 8470154775) (lf 8470154775)) (node (lf 114393) (lf 15418964099136) (lf 114393) (lf 114393)) (node (lf 64874167) (lf 9021511998414862) (lf 64874167) (lf 64874167))) (node (node (lf 31052357287) (lf 26222852160) (lf 9023445002147920) (lf 31052357287)) (node (lf 8740697655) (lf 13217256472620) (lf 8740697655) (lf 8740697655)) (node (lf 48671) (lf 29973576740) (lf 48671) (lf 48671)) (node (lf 17346904641) (lf 8385997225615396) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 76421) (lf 222127) (lf 8601226896791590) (lf 76421)) (node (lf 14645748269) (lf 12528165349406) (lf 14645748269) (lf 14645748269)) (node (lf 31325523593) (lf 13219120837684) (lf 31325523593) (lf 31325523593)) (node (lf 31773225) (lf 7328538151626760) (lf 31773225) (lf 31773225))) (node (node (lf 12852745) (lf 213369) (lf 8317004481071152) (lf 12852745)) (node (lf 25950509737) (lf 7470929203451944) (lf 25950509737) (lf 25950509737)) (node (lf 21274185) (lf 14592988194870) (lf 21274185) (lf 21274185)) (node (lf 29151793) (lf 8600947992350728) (lf 29151793) (lf 29151793))) (node (node (lf 49100427) (lf 14044991363118) (lf 31972686908) (lf 49100427)) (node (lf 94777) (lf 8951421621282856) (lf 94777) (lf 94777)) (node (lf 31765077) (lf 26876112968) (lf 31765077) (lf 31765077)) (node (lf 33356411) (lf 12114508406804) (lf 33356411) (lf 33356411))) (node (node (lf 7661178377) (lf 27431596108) (lf 7661178377) (lf 7661178377)) (node (lf 17062194735) (lf 7473266202549292) (lf 17062194735) (lf 17062194735)) (node (lf 58981) (lf 15348110221354) (lf 58981) (lf 58981)) (node (lf 207763) (lf 22027991076) (lf 207763) (lf 207763)))) (node (node (node (lf 43855495) (lf 210255) (lf 7331016616210474) (lf 43855495)) (node (lf 6589011471) (lf 7893827524258846) (lf 6589011471) (lf 6589011471)) (node (lf 104011) (lf 14595394670644) (lf 104011) (lf 104011)) (node (lf 28087851) (lf 8174200038640648) (lf 28087851) (lf 28087851))) (node (node (lf 47003283) (lf 213375) (lf 12668290232370) (lf 47003283)) (node (lf 12806297306258) (lf 14041341782056) (lf 12806297306258) (lf 12806297306258)) (node (lf 30253882057) (lf 7472855764734010) (lf 30253882057) (lf 30253882057)) (node (lf 12956659812966448) (lf 11426507803662) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 22051) (lf 51179572) (lf 17623358165052) (lf 22051)) (node (lf 48590505) (lf 11980306930732) (lf 48590505) (lf 48590505)) (node (lf 63003) (lf 15420844195918) (lf 63003) (lf 63003)) (node (lf 6849983639570135100) (lf 8598475701782548) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31317118629) (lf 30115950688) (lf 31317118629) (lf 31317118629)) (node (lf 17331155505) (lf 13767268132910) (lf 17331155505) (lf 17331155505)) (node (lf 120483) (lf 29976721456) (lf 120483) (lf 120483)) (node (lf 220447) (lf 9021514951204900) (lf 220447) (lf 220447))))) (node (node (node (node (lf 34323) (lf 197939) (lf 8174891259944998) (lf 34323)) (node (lf 8175441434724488) (lf 11566109970462) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 28641168005) (lf 7894516866514990) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 31730751548) (lf 62245573) (lf 62245573))) (node (node (lf 40705675) (lf 215393) (lf 8319477576945706) (lf 40705675)) (node (lf 32124526251) (lf 7191377027829790) (lf 32124526251) (lf 32124526251)) (node (lf 58041037) (lf 32567348) (lf 58041037) (lf 58041037)) (node (lf 16317982808236) (lf 12662653087752) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 41758355) (lf 14182426123294) (lf 24712345656) (lf 41758355)) (node (lf 15718443541) (lf 8949634914874408) (lf 15718443541) (lf 15718443541)) (node (lf 7755433910044820) (lf 7473131447949376) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32946899156) (lf 14312731080718) (lf 32946899156) (lf 32946899156))) (node (node (lf 85543) (lf 15419384053818) (lf 8599306777960516) (lf 85543)) (node (lf 16794286651) (lf 7049679344792620) (lf 16794286651) (lf 16794286651)) (node (lf 24422989) (lf 14522663851022) (lf 24422989) (lf 24422989)) (node (lf 17347443297) (lf 7330053738222628) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 6836920372497540) (lf 198973) (lf 16377544472614) (lf 6836920372497540)) (node (lf 8245123388097674) (lf 11978409008158) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 9816541705) (lf 23386452014) (lf 9816541705) (lf 9816541705)) (node (lf 64872167) (lf 16799283079276) (lf 64872167) (lf 64872167))) (node (node (lf 27824823947) (lf 209263) (lf 13492657616944) (lf 27824823947)) (node (lf 12869161) (lf 14589768017950) (lf 12869161) (lf 12869161)) (node (lf 28105870991) (lf 13218598649910) (lf 28105870991) (lf 28105870991)) (node (lf 34288279215) (lf 16236078464008) (lf 34288279215) (lf 34288279215))) (node (node (lf 29039340680) (lf 13423696960556) (lf 9021517635559480) (lf 29039340680)) (node (lf 24878343831) (lf 7473128226723880) (lf 24878343831) (lf 24878343831)) (node (lf 108231) (lf 17480549986368) (lf 108231) (lf 108231)) (node (lf 17487962426550) (lf 8390117441460238) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 8104935923207842) (lf 14045667956808) (lf 8601235755161704) (lf 8104935923207842)) (node (lf 8740695599) (lf 7261747651579948) (lf 8740695599) (lf 8740695599)) (node (lf 114335) (lf 15972892200996) (lf 114335) (lf 114335)) (node (lf 33866305) (lf 12254094320676) (lf 33866305) (lf 33866305)))) (node (node (node (lf 51718789) (lf 206149) (lf 12117461196842) (lf 51718789)) (node (lf 31856089771) (lf 14039999604766) (lf 31856089771) (lf 31856089771)) (node (lf 31329718981) (lf 24995984436) (lf 31329718981) (lf 31329718981)) (node (lf 31333388969) (lf 6485212726839304) (lf 31333388969) (lf 31333388969))) (node (node (lf 21258767) (lf 219513) (lf 8599304093605936) (lf 21258767)) (node (lf 25816292520) (lf 8948672842192936) (lf 25816292520) (lf 25816292520)) (node (lf 21273161) (lf 15417622970422) (lf 21273161) (lf 21273161)) (node (lf 33872489) (lf 9023435338471432) (lf 33872489) (lf 33872489))) (node (node (lf 81439) (lf 26218131502) (lf 15969252575292) (lf 81439)) (node (lf 16257413687) (lf 22581145640) (lf 16257413687) (lf 16257413687)) (node (lf 59093717) (lf 7895895282591820) (lf 59093717) (lf 59093717)) (node (lf 66975475) (lf 6486176410133524) (lf 66975475) (lf 66975475))) (node (node (lf 6587435529) (lf 14596229081166) (lf 6587435529) (lf 6587435529)) (node (lf 5733016363415923758) (lf 7895890987624492) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 6381115388755739682) (lf 29975148586) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 206089) (lf 16377276037156) (lf 206089) (lf 206089)))) (node (node (node (lf 19157513) (lf 218447) (lf 13491852310570) (lf 19157513)) (node (lf 14911036967) (lf 6768202486936606) (lf 14911036967) (lf 14911036967)) (node (lf 61709003) (lf 17481623703604) (lf 61709003) (lf 61709003)) (node (lf 62248619) (lf 11700580406280) (lf 62248619) (lf 62248619))) (node (node (lf 18973560415236) (lf 221567) (lf 8597655094587442) (lf 18973560415236)) (node (lf 8527424342803602) (lf 22581110824) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30119663816) (lf 8950874281383994) (lf 30119663816) (lf 30119663816)) (node (lf 65923827) (lf 8174475721856014) (lf 65923827) (lf 65923827))) (node (node (lf 87715) (lf 12806293058614) (lf 16799526607932) (lf 87715)) (node (lf 8471737907) (lf 13217241786412) (lf 8471737907) (lf 8471737907)) (node (lf 113355) (lf 28486725716) (lf 113355) (lf 113355)) (node (lf 6886012574028586078) (lf 9023436949084180) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 24874667657) (lf 17484863044704) (lf 24874667657) (lf 24874667657)) (node (lf 34410426544) (lf 15416541866030) (lf 34410426544) (lf 34410426544)) (node (lf 8530729332999330) (lf 15352406777904) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 204069) (lf 9023164218658852) (lf 204069) (lf 204069))))) (node (node (node (node (lf 75397) (lf 210231) (lf 12254363280422) (lf 75397)) (node (lf 5370334616419582986) (lf 11840970053662) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036082504795268) (lf 13767280726062) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60132005) (lf 32804497468) (lf 60132005) (lf 60132005))) (node (node (lf 88715) (lf 221537) (lf 8601227433662506) (lf 88715)) (node (lf 23533014671) (lf 13765134290974) (lf 23533014671) (lf 23533014671)) (node (lf 62233285) (lf 7190418176373814) (lf 62233285) (lf 62233285)) (node (lf 29152815) (lf 9019861925654536) (lf 29152815) (lf 29152815))) (node (node (lf 48049799) (lf 26213937182) (lf 16242520913976) (lf 48049799)) (node (lf 15717386773) (lf 7472303592996904) (lf 15717386773) (lf 15717386773)) (node (lf 45639) (lf 8950875086690368) (lf 45639) (lf 45639)) (node (lf 32946899156) (lf 16786641680398) (lf 32946899156) (lf 32946899156))) (node (node (lf 5299825134215644166) (lf 17479754382394) (lf 8601230923323460) (lf 5299825134215644166)) (node (lf 8740170285) (lf 12804939609132) (lf 8740170285) (lf 8740170285)) (node (lf 59095757) (lf 28357195790) (lf 59095757) (lf 59095757)) (node (lf 17347441217) (lf 9018903611069476) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 18092549) (lf 201023) (lf 7331840713066534) (lf 18092549)) (node (lf 6588487205) (lf 7048852832017438) (lf 6588487205) (lf 6588487205)) (node (lf 14114132489) (lf 13218583964724) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 17624990548084) (lf 60657319) (lf 60657319))) (node (node (lf 27829018247) (lf 216433) (lf 16378886649904) (lf 27829018247)) (node (lf 17064493) (lf 8952244912832542) (lf 17064493) (lf 17064493)) (node (lf 8389164252632206) (lf 13768355516470) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17486886575278) (lf 8387367857063944) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 81563) (lf 15419380383788) (lf 8601229312710712) (lf 81563)) (node (lf 24608853655) (lf 8950871865464872) (lf 24608853655) (lf 24608853655)) (node (lf 126687) (lf 14045649344584) (lf 126687) (lf 126687)) (node (lf 17345860153) (lf 6203739358644244) (lf 17345860153) (lf 17345860153))) (node (node (lf 86569) (lf 26894725192) (lf 9023997979191400) (lf 86569)) (node (lf 17062723103) (lf 13767013339180) (lf 17062723103) (lf 17062723103)) (node (lf 34553049809) (lf 17620549042212) (lf 34553049809) (lf 34553049809)) (node (lf 34560655552) (lf 12666411184164) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 10231303) (lf 214345) (lf 8315629286219818) (lf 10231303)) (node (lf 46488229) (lf 21238933534) (lf 46488229) (lf 46488229)) (node (lf 31327621769) (lf 14044563013684) (lf 31327621769) (lf 31327621769)) (node (lf 16042568028328) (lf 8174062599686152) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 41521) (lf 212349) (lf 8600953361059888) (lf 41521)) (node (lf 15449483827) (lf 6767379195386920) (lf 15449483827) (lf 15449483827)) (node (lf 41549) (lf 17479207811126) (lf 41549) (lf 41549)) (node (lf 33872433) (lf 6203738553337870) (lf 33872433) (lf 33872433))) (node (node (lf 29838095502) (lf 26221245492) (lf 15970863194172) (lf 29838095502)) (node (lf 16257413673) (lf 6415536008748076) (lf 16257413673) (lf 16257413673)) (node (lf 115417) (lf 15420574711884) (lf 115417) (lf 115417)) (node (lf 65918651) (lf 8597651068055572) (lf 65918651) (lf 65918651))) (node (node (lf 14103628297) (lf 27700033614) (lf 14103628297) (lf 14103628297)) (node (lf 8740698673) (lf 15416279744556) (lf 8740698673) (lf 8740698673)) (node (lf 117443) (lf 15971283161130) (lf 117443) (lf 117443)) (node (lf 220433) (lf 15964957604900) (lf 220433) (lf 220433)))) (node (node (node (lf 44372613) (lf 217429) (lf 16378081343530) (lf 44372613)) (node (lf 6319525391) (lf 7894102402167838) (lf 6319525391) (lf 6319525391)) (node (lf 105037) (lf 27412961332) (lf 105037) (lf 105037)) (node (lf 65918635) (lf 8174474916549640) (lf 65918635) (lf 65918635))) (node (node (lf 18977863510532) (lf 21918935070) (lf 16379155085362) (lf 18977863510532)) (node (lf 15718443571) (lf 7260510164118568) (lf 15718443571) (lf 15718443571)) (node (lf 124627) (lf 8951424037201978) (lf 124627) (lf 124627)) (node (lf 125557) (lf 12113702576142) (lf 125557) (lf 125557))) (node (node (lf 13569905189) (lf 14182432414774) (lf 15969252575294) (lf 13569905189)) (node (lf 16525325867) (lf 23116933164) (lf 16525325867) (lf 16525325867)) (node (lf 128735) (lf 17484844953696) (lf 128735) (lf 128735)) (node (lf 34560931575) (lf 6485353923890212) (lf 34560931575) (lf 34560931575))) (node (node (lf 23800924809) (lf 34142485628) (lf 23800924809) (lf 23800924809)) (node (lf 34410426544) (lf 6556823522405422) (lf 34410426544) (lf 34410426544)) (node (lf 27576901) (lf 16247773255728) (lf 27576901) (lf 27576901)) (node (lf 200999) (lf 9023576535522340) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 5637) (lf 197931) (lf 6907841538446374) (lf 5637)) (node (lf 24876765833) (lf 6555859302240286) (lf 24876765833) (lf 24876765833)) (node (lf 100933) (lf 7894104549651502) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 15971286831160) (lf 30722597) (lf 30722597))) (node (node (lf 11279883) (lf 218455) (lf 16240641866794) (lf 11279883)) (node (lf 8468057615) (lf 7190827272011806) (lf 8468057615) (lf 8468057615)) (node (lf 11688645606021706) (lf 15421642156084) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 28613165) (lf 6908249828777992) (lf 28613165) (lf 28613165))) (node (node (lf 55913093) (lf 13215362729502) (lf 16791473519666) (lf 55913093)) (node (lf 15717393957) (lf 6768203829113896) (lf 15717393957) (lf 15717393957)) (node (lf 6128138514200037396) (lf 17479744682042) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16808995413) (lf 8385994272825358) (lf 16808995413) (lf 16808995413))) (node (node (lf 5263726381305709572) (lf 24470419510) (lf 16795500060734) (lf 5263726381305709572)) (node (lf 33603544234) (lf 7049404466883628) (lf 33603544234) (lf 33603544234)) (node (lf 128715) (lf 14522662278152) (lf 128715) (lf 128715)) (node (lf 17626477227230) (lf 8314941286140964) (lf 17626477227230) (lf 17626477227230)))) (node (node (node (lf 83591) (lf 198969) (lf 8316178505166886) (lf 83591)) (node (lf 25144679083) (lf 7189452882466846) (lf 25144679083) (lf 25144679083)) (node (lf 54366919) (lf 14179598638126) (lf 54366919) (lf 54366919)) (node (lf 29150759) (lf 14527778299972) (lf 29150759) (lf 29150759))) (node (node (lf 27425576068) (lf 209251) (lf 8315767530480688) (lf 27425576068)) (node (lf 16378903745702) (lf 14040012199966) (lf 16378903745702) (lf 16378903745702)) (node (lf 6020685853485732934) (lf 12806282834998) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29138479) (lf 16236078462984) (lf 29138479) (lf 29138479))) (node (node (lf 56961673) (lf 22562230307) (lf 16242520915000) (lf 56961673)) (node (lf 7664848407) (lf 7261747114709032) (lf 7664848407) (lf 7664848407)) (node (lf 60951) (lf 7895893671979072) (lf 60951) (lf 60951)) (node (lf 33353331) (lf 8317824551395342) (lf 33353331) (lf 33353331))) (node (node (lf 24606232199) (lf 15418975371328) (lf 9023170124238928) (lf 24606232199)) (node (lf 5696917197384345644) (lf 7261197895761964) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 49759) (lf 15348108648484) (lf 49759) (lf 49759)) (node (lf 17346916929) (lf 7330466055086116) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 39129733) (lf 213313) (lf 9021515219640358) (lf 39129733)) (node (lf 14645746219) (lf 11978426833950) (lf 14645746219) (lf 14645746219)) (node (lf 31325523653) (lf 24459111476) (lf 31325523653) (lf 31325523653)) (node (lf 31773285) (lf 8172550771186696) (lf 31773285) (lf 31773285))) (node (node (lf 14179607584394) (lf 205173) (lf 16791205084208) (lf 14179607584394)) (node (lf 23802501801) (lf 6415398032922664) (lf 23802501801) (lf 23802501801)) (node (lf 21274189) (lf 8950873744513078) (lf 21274189) (lf 21274189)) (node (lf 29153841) (lf 9021511193108488) (lf 29153841) (lf 29153841))) (node (node (lf 41760395) (lf 12805219316782) (lf 27938290748) (lf 41760395)) (node (lf 8668024526163094) (lf 7895890450753576) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8670640303869078) (lf 8951425916250184) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777925770114281528) (lf 9018489146722324) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 7663276583) (lf 14595960645708) (lf 7663276583) (lf 7663276583)) (node (lf 17062196783) (lf 14041890199596) (lf 17062196783) (lf 17062196783)) (node (lf 17622443339984) (lf 14527770435622) (lf 17622443339984) (lf 17622443339984)) (node (lf 201987) (lf 8386546981433380) (lf 201987) (lf 201987)))) (node (node (node (lf 39657095) (lf 215373) (lf 8315766725174314) (lf 39657095)) (node (lf 89647) (lf 7190140077239326) (lf 89647) (lf 89647)) (node (lf 8177644761352328) (lf 25802342452) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29153899) (lf 11425702497288) (lf 29153899) (lf 29153899))) (node (node (lf 40708755) (lf 221565) (lf 8601365677923376) (lf 40708755)) (node (lf 32664022707) (lf 12804386482216) (lf 32664022707) (lf 32664022707)) (node (lf 28105874121) (lf 7894518477127738) (lf 28105874121) (lf 28105874121)) (node (lf 33858097) (lf 8385169639098382) (lf 33858097) (lf 33858097))) (node (node (lf 49729) (lf 30107549748) (lf 16248963387452) (lf 49729)) (node (lf 10985779033827368) (lf 7471067179277356) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 42571) (lf 17482160601164) (lf 42571) (lf 42571)) (node (lf 16807942717) (lf 17612083853332) (lf 16807942717) (lf 16807942717))) (node (node (lf 23800925861) (lf 17483244043348) (lf 23800925861) (lf 23800925861)) (node (lf 17070649) (lf 17477865633836) (lf 17070649) (lf 17070649)) (node (lf 118435) (lf 14523746509872) (lf 118435) (lf 118435)) (node (lf 213279) (lf 8317827504185380) (lf 213279) (lf 213279))))) (node (node (node (node (lf 9735) (lf 207147) (lf 12116923801638) (lf 9735)) (node (lf 6486041818646664) (lf 7259546749259806) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 5840189336935760900) (lf 7050091930091566) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196997) (lf 58489916) (lf 61196997) (lf 61196997))) (node (node (lf 79499) (lf 207763) (lf 8177090820087850) (lf 79499)) (node (lf 5444222897855679502) (lf 13215377424414) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 53843653) (lf 30096277556) (lf 53843653) (lf 53843653)) (node (lf 31871060140) (lf 8597099701624840) (lf 31871060140) (lf 31871060140))) (node (node (lf 81559) (lf 13765814292510) (lf 8600953629495346) (lf 81559)) (node (lf 15719494197) (lf 7894103744345128) (lf 15719494197) (lf 15719494197)) (node (lf 32941386389) (lf 7895069038252096) (lf 32941386389) (lf 32941386389)) (node (lf 6705727369736931380) (lf 8175437794537486) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 8033879178167428) (lf 14044994508858) (lf 16799258171454) (lf 8033879178167428)) (node (lf 17205014647962) (lf 12530062748716) (lf 17205014647962) (lf 17205014647962)) (node (lf 25475669) (lf 15352396292104) (lf 25475669) (lf 25475669)) (node (lf 131713) (lf 6485628801799204) (lf 131713) (lf 131713)))) (node (node (node (lf 99979) (lf 212283) (lf 14315952306214) (lf 99979)) (node (lf 31590276779) (lf 11840987879454) (lf 31590276779) (lf 31590276779)) (node (lf 54365831) (lf 15416548180014) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 16248990390376) (lf 64869095) (lf 64869095))) (node (node (lf 20733455) (lf 203117) (lf 8597654826151984) (lf 20733455)) (node (lf 16378768215182) (lf 14177451154462) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105873095) (lf 7261199237939254) (lf 28105873095) (lf 28105873095)) (node (lf 34288291535) (lf 13487288908808) (lf 34288291535) (lf 34288291535))) (node (node (lf 29030426760) (lf 13770111881256) (lf 9020693001832504) (lf 29030426760)) (node (lf 5588619561984091158) (lf 13766476468264) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 15418965147712) (lf 111303) (lf 111303)) (node (lf 66973415) (lf 8319473818849294) (lf 66973415) (lf 66973415))) (node (node (lf 31050256007) (lf 17480549957667) (lf 9023582441102416) (lf 31050256007)) (node (lf 8740697647) (lf 13217257521196) (lf 8740697647) (lf 8740697647)) (node (lf 115423) (lf 14527769911332) (lf 115423) (lf 115423)) (node (lf 33878625) (lf 8597103459721252) (lf 33878625) (lf 33878625)))) (node (node (node (lf 84613) (lf 198981) (lf 9023439365003302) (lf 84613)) (node (lf 14645746213) (lf 12803044304926) (lf 14645746213) (lf 14645746213)) (node (lf 29180138181) (lf 13768878748724) (lf 29180138181) (lf 29180138181)) (node (lf 27562537) (lf 5851894024521736) (lf 27562537) (lf 27562537))) (node (node (lf 21241353) (lf 214393) (lf 8177091625394224) (lf 21241353)) (node (lf 13217941772456) (lf 7893141671663656) (lf 13217941772456) (lf 13217941772456)) (node (lf 25469519) (lf 14592989243446) (lf 25469519) (lf 25469519)) (node (lf 33873489) (lf 9023160460562440) (lf 33873489) (lf 33873489))) (node (node (lf 79509) (lf 14182430317614) (lf 32779566140) (lf 79509)) (node (lf 8739122741) (lf 15415742873640) (lf 8739122741) (lf 8739122741)) (node (lf 25473609) (lf 17481623728200) (lf 25473609) (lf 25473609)) (node (lf 32831091) (lf 8174888844025876) (lf 32831091) (lf 32831091))) (node (node (lf 14107824679) (lf 27423209548) (lf 14107824679) (lf 14107824679)) (node (lf 17062194719) (lf 14179329154092) (lf 17062194719) (lf 17062194719)) (node (lf 54887) (lf 14523744937002) (lf 54887) (lf 54887)) (node (lf 209815) (lf 14315683870756) (lf 209815) (lf 209815)))) (node (node (node (lf 52252295) (lf 213327) (lf 8175441552633898) (lf 52252295)) (node (lf 14911036971) (lf 12528182651934) (lf 14911036971) (lf 14911036971)) (node (lf 20748875) (lf 15420031537204) (lf 20748875) (lf 20748875)) (node (lf 62773995) (lf 8314937528044552) (lf 62773995) (lf 62773995))) (node (node (lf 7400970914441363) (lf 215423) (lf 12668290756658) (lf 7400970914441363)) (node (lf 16655125669538) (lf 14591099693096) (lf 16655125669538) (lf 16655125669538)) (node (lf 28105611464) (lf 13768892387386) (lf 28105611464) (lf 28105611464)) (node (lf 12956659544530992) (lf 8314938333350926) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 26147) (lf 42793012) (lf 16386939738172) (lf 26147)) (node (lf 50688681) (lf 8948810818018348) (lf 50688681) (lf 50688681)) (node (lf 6237280849675981850) (lf 17482429036622) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6849983639568037948) (lf 9021512803721236) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 24876765863) (lf 30107564128) (lf 24876765863) (lf 24876765863)) (node (lf 5769115597764849712) (lf 14042147088430) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124611) (lf 29976722480) (lf 124611) (lf 124611)) (node (lf 198949) (lf 8319476771639332) (lf 198949) (lf 198949))))) (node (node (node (node (lf 4650039322884967428) (lf 199987) (lf 8315628749348902) (lf 4650039322884967428)) (node (lf 8175442375036040) (lf 11566111019038) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 30788651653) (lf 13217524908078) (lf 30788651653) (lf 30788651653)) (node (lf 62245541) (lf 31733897276) (lf 62245541) (lf 62245541))) (node (node (lf 44899979) (lf 217441) (lf 8389846321647658) (lf 44899979)) (node (lf 23802498703) (lf 7472852006637598) (lf 23802498703) (lf 23802498703)) (node (lf 62235341) (lf 34124394548) (lf 62235341) (lf 62235341)) (node (lf 31869474988) (lf 7331012052807688) (lf 31869474988) (lf 31869474988))) (node (node (lf 48049811) (lf 14594742986782) (lf 13493731358776) (lf 48049811)) (node (lf 8201194005) (lf 7050091124785192) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530516) (lf 7895343916161088) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349412) (lf 15962004813838) (lf 64349412) (lf 64349412))) (node (node (lf 7394316839) (lf 26221277242) (lf 9021519246172228) (lf 7394316839)) (node (lf 8202775085) (lf 7190416834196524) (lf 8202775085) (lf 8202775085)) (node (lf 32815701) (lf 14523469160462) (lf 32815701) (lf 32815701)) (node (lf 17347443265) (lf 8174478674646052) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 68101) (lf 203069) (lf 17614499772454) (lf 68101)) (node (lf 8245948021818506) (lf 6415534129699870) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132549) (lf 17478134067246) (lf 14114132549) (lf 14114132549)) (node (lf 62770887) (lf 17623916806252) (lf 62770887) (lf 62770887))) (node (node (lf 27829018251) (lf 211313) (lf 14317294483504) (lf 27829018251)) (node (lf 12869161) (lf 8951420279105566) (lf 12869161) (lf 12869161)) (node (lf 32132931215) (lf 13218599698486) (lf 32132931215) (lf 32132931215)) (node (lf 17486886587598) (lf 16785836375048) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 29039339656) (lf 13770112929836) (lf 8319479455993912) (lf 29039339656)) (node (lf 33200369331) (lf 7895340694935592) (lf 33200369331) (lf 33200369331)) (node (lf 126675) (lf 7262026287585352) (lf 126675) (lf 126675)) (node (lf 17345866345) (lf 8601223675566094) (lf 17345866345) (lf 17345866345))) (node (node (lf 8104385361822854) (lf 14183106911304) (lf 9023448223373416) (lf 8104385361822854)) (node (lf 8740695583) (lf 7472853885685804) (lf 8740695583) (lf 8740695583)) (node (lf 115297) (lf 16246159497252) (lf 115297) (lf 115297)) (node (lf 34560918209) (lf 8386134664569892) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 51726981) (lf 209221) (lf 6908254392180778) (lf 51726981)) (node (lf 45438629) (lf 14589757515806) (lf 45438629) (lf 45438629)) (node (lf 31325522569) (lf 24997033012) (lf 31325522569) (lf 31325522569)) (node (lf 31332864681) (lf 11288263542792) (lf 31332864681) (lf 31332864681))) (node (node (lf 25097) (lf 199555) (lf 9021516561817648) (lf 25097)) (node (lf 25816291496) (lf 11979751185448) (lf 25816291496) (lf 25816291496)) (node (lf 21273161) (lf 8952248134058038) (lf 21273161) (lf 21273161)) (node (lf 28627537) (lf 9023985094289416) (lf 28627537) (lf 28627537))) (node (node (lf 16530959) (lf 26218133550) (lf 16244131530812) (lf 16530959)) (node (lf 16255315497) (lf 17477328760872) (lf 16255315497) (lf 16255315497)) (node (lf 56994505) (lf 14595940984908) (lf 56994505) (lf 56994505)) (node (lf 66975467) (lf 12251946837012) (lf 66975467) (lf 66975467))) (node (node (lf 14105727525) (lf 15420854419534) (lf 14105727525) (lf 14105727525)) (node (lf 5733016363414871070) (lf 14591646017580) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 118501) (lf 28364536874) (lf 118501) (lf 118501)) (node (lf 208137) (lf 16789594470436) (lf 208137) (lf 208137)))) (node (node (node (lf 9293627404848132) (lf 211285) (lf 14316489177130) (lf 9293627404848132)) (node (lf 8468585999) (lf 7190414955148318) (lf 8468585999) (lf 8468585999)) (node (lf 53843595) (lf 14595931543604) (lf 53843595) (lf 53843595)) (node (lf 65920747) (lf 11700580930568) (lf 65920747) (lf 65920747))) (node (node (lf 18977855382532) (lf 13422887981086) (lf 23907039282) (lf 18977855382532)) (node (lf 8202250803) (lf 17477328726056) (lf 8202250803) (lf 8202250803)) (node (lf 43603) (lf 7895892866672698) (lf 43603) (lf 43603)) (node (lf 64349875) (lf 8315213211259918) (lf 64349875) (lf 64349875))) (node (node (lf 91811) (lf 13425310200886) (lf 17624163474492) (lf 91811)) (node (lf 8471737899) (lf 14041878652972) (lf 8471737899) (lf 8471737899)) (node (lf 128733) (lf 17483234340948) (lf 128733) (lf 128733)) (node (lf 6886012574028577854) (lf 9023986704902164) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 31321313959) (lf 42793080) (lf 31321313959) (lf 31321313959)) (node (lf 67207864) (lf 23385368622) (lf 67207864) (lf 67207864)) (node (lf 117349) (lf 15971284734000) (lf 117349) (lf 117349)) (node (lf 207141) (lf 8390120394250276) (lf 207141) (lf 207141))))) (node (node (node (node (lf 83589) (lf 213303) (lf 8597241167111206) (lf 83589)) (node (lf 5372024291182269986) (lf 6415396690745374) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632260609156) (lf 7473129032030254) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8601235784829092) (lf 34393335356) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 105099) (lf 197987) (lf 9023439901874218) (lf 105099)) (node (lf 32123999911) (lf 8950595645378590) (lf 32123999911) (lf 32123999911)) (node (lf 62241485) (lf 7260786921075766) (lf 62241485) (lf 62241485)) (node (lf 33349223) (lf 18269894664) (lf 33349223) (lf 33349223))) (node (node (lf 39660169) (lf 21918971934) (lf 16379960391736) (lf 39660169)) (node (lf 93751) (lf 7894516061208616) (lf 93751) (lf 93751)) (node (lf 61017) (lf 7473268886903872) (lf 61017) (lf 61017)) (node (lf 64342228) (lf 17611278546958) (lf 64342228) (lf 64342228))) (node (node (lf 5299825683971458054) (lf 13770118172736) (lf 9023443391535172) (lf 5299825683971458054)) (node (lf 16794286645) (lf 12804940657708) (lf 16794286645) (lf 16794286645)) (node (lf 115421) (lf 14522665423892) (lf 115421) (lf 115421)) (node (lf 33881697) (lf 6274934884556836) (lf 33881697) (lf 33881697)))) (node (node (node (lf 9710085) (lf 203071) (lf 8317003138893862) (lf 9710085)) (node (lf 8200149547) (lf 7189590321421342) (lf 8200149547) (lf 8200149547)) (node (lf 5912387943877872708) (lf 13768341875764) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8671741968485542) (lf 5991119685426184) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27829026447) (lf 218023) (lf 16791205083184) (lf 27829026447)) (node (lf 25133) (lf 21238968350) (lf 25133) (lf 25133)) (node (lf 8389164252630158) (lf 8950598866604086) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17486885526702) (lf 8177086256685064) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 79507) (lf 26217607212) (lf 9023441780922424) (lf 79507)) (node (lf 33199842983) (lf 7895478133890088) (lf 33199842983) (lf 33199842983)) (node (lf 114327) (lf 14183087250504) (lf 114327) (lf 114327)) (node (lf 6777925770117435480) (lf 6274108103346196) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 6587436581) (lf 26894727240) (lf 9023586199198828) (lf 6587436581)) (node (lf 8471211567) (lf 8950597524426796) (lf 8471211567) (lf 8471211567)) (node (lf 9022690991124688) (lf 17622159654948) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34560655552) (lf 12666411708452) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 18632199) (lf 216393) (lf 8385998030921770) (lf 18632199)) (node (lf 31856089765) (lf 17475986548766) (lf 31856089765) (lf 31856089765)) (node (lf 31329718921) (lf 14182002491444) (lf 31329718921) (lf 31329718921)) (node (lf 16042568028328) (lf 8314800089090056) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 18702447680520) (lf 213919) (lf 9023165829271600) (lf 18702447680520)) (node (lf 5514450355327091730) (lf 7893279110618152) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 25469513) (lf 7050093540704314) (lf 25469513) (lf 25469513)) (node (lf 28615217) (lf 11289068849166) (lf 28615217) (lf 28615217))) (node (node (lf 29838093454) (lf 25812566068) (lf 16245742149692) (lf 29838093454)) (node (lf 10981929802819624) (lf 6556273498151980) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 111305) (lf 15420575760460) (lf 111305) (lf 111305)) (node (lf 17488499299514) (lf 9019863536267284) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 7663276553) (lf 17482447125582) (lf 7663276553) (lf 7663276553)) (node (lf 17071677) (lf 15416280793132) (lf 17071677) (lf 17071677)) (node (lf 117411) (lf 16246161070122) (lf 117411) (lf 117411)) (node (lf 198933) (lf 16239836560420) (lf 198933) (lf 198933)))) (node (node (node (lf 52761221) (lf 218453) (lf 17615036643370) (lf 52761221)) (node (lf 14910510631) (lf 12803060560926) (lf 14910510631) (lf 14910510631)) (node (lf 14649955909) (lf 17482160576564) (lf 14649955909) (lf 14649955909)) (node (lf 61707947) (lf 8315212405953544) (lf 61707947) (lf 61707947))) (node (node (lf 76435) (lf 26213902366) (lf 16791473518642) (lf 76435)) (node (lf 8201201189) (lf 7893828866436136) (lf 8201201189) (lf 8201201189)) (node (lf 108179) (lf 15418158792762) (lf 108179) (lf 108179)) (node (lf 16808995443) (lf 12113703100430) (lf 16808995443) (lf 16808995443))) (node (node (lf 5262036981152760836) (lf 15417633194038) (lf 16244131530814) (lf 5262036981152760836)) (node (lf 5660817894048293914) (lf 23117981740) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114331) (lf 17484844955744) (lf 114331) (lf 114331)) (node (lf 34560931567) (lf 11429460593700) (lf 34560931567) (lf 34560931567))) (node (node (lf 31319216805) (lf 6063278089326622) (lf 31319216805) (lf 31319216805)) (node (lf 35395) (lf 6767929756511278) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 16795918460976) (lf 27576869) (lf 27576869)) (node (lf 202023) (lf 9023988852385828) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 9733) (lf 199979) (lf 8174478943081510) (lf 9733)) (node (lf 31321318057) (lf 6766965536346142) (lf 31321318057) (lf 31321318057)) (node (lf 11428729413) (lf 12805208044590) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 16246164740152) (lf 26511909) (lf 26511909))) (node (node (lf 11286027) (lf 210267) (lf 7331841249937450) (lf 11286027)) (node (lf 14914706983) (lf 7261196016713758) (lf 14914706983) (lf 14914706983)) (node (lf 11688645606021700) (lf 28485658676) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 16805829165) (lf 7330462296989704) (lf 16805829165) (lf 16805829165))) (node (node (lf 77335) (lf 13216058474526) (lf 7331842323679282) (lf 77335)) (node (lf 15717393941) (lf 7049678807921704) (lf 15717393941) (lf 15717393941)) (node (lf 6128983214411523092) (lf 7191381591232576) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16808995381) (lf 8597100506931214) (lf 16808995381) (lf 16808995381))) (node (node (lf 30781297317) (lf 26220230710) (lf 17620136927294) (lf 30781297317)) (node (lf 33603544218) (lf 7260510700989484) (lf 33603544218) (lf 33603544218)) (node (lf 104091) (lf 14523467587592) (lf 104091) (lf 104091)) (node (lf 17626477223134) (lf 8385310030842916) (lf 17626477223134) (lf 17626477223134)))) (node (node (node (lf 99975) (lf 201017) (lf 8597653483974694) (lf 99975)) (node (lf 25144153739) (lf 7259821627168798) (lf 25144153739) (lf 25144153739)) (node (lf 60658375) (lf 7895891256059950) (lf 60658375) (lf 60658375)) (node (lf 31247911) (lf 15352412020804) (lf 31247911) (lf 31247911))) (node (node (lf 73231) (lf 204137) (lf 8597242509288496) (lf 73231)) (node (lf 8385998717799566) (lf 8950870523287582) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020121941324106766) (lf 8949636793922614) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597710727469374510) (lf 16373517940744) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 56980117) (lf 22591334440) (lf 16792278826040) (lf 56980117)) (node (lf 15986880039) (lf 7472853348814888) (lf 15986880039) (lf 15986880039)) (node (lf 6165082517612825622) (lf 14594330372160) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 8388193296097294) (lf 33353271) (lf 33353271))) (node (node (lf 31052354215) (lf 15419385626688) (lf 8390126299830352) (lf 31052354215)) (node (lf 11126791401141292) (lf 7472304129867820) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 48719) (lf 28362962980) (lf 48719) (lf 48719)) (node (lf 33880673) (lf 8174890991509540) (lf 33880673) (lf 33880673)))) (node (node (node (lf 43324037) (lf 215361) (lf 8319477040074790) (lf 43324037)) (node (lf 8200149541) (lf 11978427882526) (lf 8200149541) (lf 8200149541)) (node (lf 31327621831) (lf 24460160052) (lf 31327621831) (lf 31327621831)) (node (lf 27576905) (lf 8313288260590600) (lf 27576905) (lf 27576905))) (node (node (lf 14179607584390) (lf 203659) (lf 7331842055243824) (lf 14179607584390)) (node (lf 25950510765) (lf 6556135522326568) (lf 25950510765) (lf 25950510765)) (node (lf 13040393801) (lf 14180672379958) (lf 13040393801) (lf 13040393801)) (node (lf 33873513) (lf 8319473013542920) (lf 33873513) (lf 33873513))) (node (node (lf 49102491) (lf 13426113413166) (lf 31165807676) (lf 49102491)) (node (lf 16929735396502) (lf 14591109146664) (lf 16929735396502) (lf 16929735396502)) (node (lf 25473621) (lf 15420037840968) (lf 25473621) (lf 25473621)) (node (lf 6777925769845846072) (lf 6907839122527252) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 6587436553) (lf 15420585984076) (lf 6587436553) (lf 6587436553)) (node (lf 17062196767) (lf 14041891248172) (lf 17062196767) (lf 17062196767)) (node (lf 52837) (lf 15352404156454) (lf 52837) (lf 52837)) (node (lf 203659) (lf 8597653215539236) (lf 203659) (lf 203659)))) (node (node (node (lf 43851399) (lf 216397) (lf 12667216490538) (lf 43851399)) (node (lf 6589011495) (lf 7260508821941278) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701663880) (lf 17480549957684) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28628523) (lf 11425703021576) (lf 28628523) (lf 28628523))) (node (node (lf 47000211) (lf 210303) (lf 9023578146135088) (lf 47000211)) (node (lf 32662972051) (lf 13216704915496) (lf 32662972051) (lf 32662972051)) (node (lf 30253883085) (lf 13219135520826) (lf 30253883085) (lf 30253883085)) (node (lf 12956659814027344) (lf 9018488341415950) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 18979) (lf 30115938356) (lf 16386402865212) (lf 18979)) (node (lf 25952612009) (lf 7893279647489068) (lf 25952612009) (lf 25952612009)) (node (lf 63059) (lf 14596210468942) (lf 63059) (lf 63059)) (node (lf 6849983639570143324) (lf 15962810121236) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 24874667685) (lf 17483252431956) (lf 24874667685) (lf 24874667685)) (node (lf 17070641) (lf 12530312833070) (lf 17070641) (lf 17070641)) (node (lf 124651) (lf 14524551819312) (lf 124651) (lf 124651)) (node (lf 217375) (lf 8388196248887332) (lf 217375) (lf 217375))))) (node (node (node (node (lf 34311) (lf 208171) (lf 12116924325926) (lf 34311)) (node (lf 8175442375036068) (lf 7470652983365662) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 28642218693) (lf 7190829419495470) (lf 28642218693) (lf 28642218693)) (node (lf 61196965) (lf 28374507580) (lf 61196965) (lf 61196965))) (node (node (lf 87691) (lf 211297) (lf 8317828309491754) (lf 87691)) (node (lf 23802500775) (lf 13215378472990) (lf 23802500775) (lf 23802500775)) (node (lf 62233291) (lf 30097326132) (lf 62233291) (lf 62233291)) (node (lf 16317982808236) (lf 12250336224264) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 77447) (lf 13770109259806) (lf 8601228507404338) (lf 77447)) (node (lf 7664323093) (lf 12804402738216) (lf 7664323093) (lf 7664323093)) (node (lf 32939281045) (lf 13769696645184) (lf 32939281045) (lf 32939281045)) (node (lf 6705727163172169780) (lf 8316175283941390) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 15690632610948) (lf 14182433463354) (lf 17624968783934) (lf 15690632610948)) (node (lf 8740173365) (lf 8949360573836332) (lf 8740173365) (lf 8740173365)) (node (lf 25475661) (lf 15971274248200) (lf 25475661) (lf 25475661)) (node (lf 17347443321) (lf 11704338502692) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 83603) (lf 215355) (lf 15965226039334) (lf 83603)) (node (lf 6556273527833738) (lf 11840988928030) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8106588688450694) (lf 15416549228590) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61198023) (lf 16386429344872) (lf 61198023) (lf 61198023))) (node (node (lf 4866635143709463558) (lf 209261) (lf 9019867294363696) (lf 4866635143709463558)) (node (lf 90673) (lf 7895889108576286) (lf 90673) (lf 90673)) (node (lf 32132931275) (lf 7472305472045110) (lf 32132931275) (lf 32132931275)) (node (lf 34288291503) (lf 14311925775368) (lf 34288291503) (lf 34288291503))) (node (node (lf 29039340692) (lf 14182428744744) (lf 8177092699136056) (lf 29039340692)) (node (lf 5588619561984085014) (lf 8950596987555880) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126681) (lf 8952249476235328) (lf 126681) (lf 126681)) (node (lf 66973367) (lf 8389842563551246) (lf 66973367) (lf 66973367))) (node (node (lf 31052353159) (lf 17480549959232) (lf 9023994757965904) (lf 31052353159)) (node (lf 8740697631) (lf 8950047768608812) (lf 8740697631) (lf 8740697631)) (node (lf 114383) (lf 15352403632164) (lf 114383) (lf 114383)) (node (lf 33878593) (lf 9019315927932964) (lf 33878593) (lf 33878593)))) (node (node (node (lf 100997) (lf 200005) (lf 9023989120821286) (lf 100997)) (node (lf 23801976485) (lf 13215362738206) (lf 23801976485) (lf 23801976485)) (node (lf 31327621829) (lf 14593515615284) (lf 31327621829) (lf 31327621829)) (node (lf 16267907625) (lf 5992631513925640) (lf 16267907625) (lf 16267907625))) (node (node (lf 25103) (lf 215971) (lf 8317829114798128) (lf 25103)) (node (lf 23802239144) (lf 11842330056744) (lf 23802239144) (lf 23802239144)) (node (lf 41551) (lf 8951423500331062) (lf 41551) (lf 41551)) (node (lf 33873457) (lf 8390116636153864) (lf 33873457) (lf 33873457))) (node (node (lf 113301) (lf 14594747181102) (lf 34393324604) (lf 113301)) (node (lf 7664855593) (lf 15415743922216) (lf 7664855593) (lf 7664855593)) (node (lf 31769177) (lf 7895482965728332) (lf 31769177) (lf 31769177)) (node (lf 32831035) (lf 8315626333429780) (lf 32831035) (lf 32831035))) (node (node (lf 14103629321) (lf 27431598156) (lf 14103629321) (lf 14103629321)) (node (lf 17062190623) (lf 14179330202668) (lf 17062190623) (lf 17062190623)) (node (lf 58983) (lf 14524550246442) (lf 58983) (lf 58983)) (node (lf 220075) (lf 15964957603876) (lf 220075) (lf 220075)))) (node (node (node (lf 6977933276680327) (lf 215375) (lf 8316179042037802) (lf 6977933276680327)) (node (lf 8468586023) (lf 12528183700510) (lf 8468586023) (lf 8468586023)) (node (lf 20223499) (lf 26875039796) (lf 20223499) (lf 20223499)) (node (lf 65919723) (lf 9018624975064072) (lf 65919723) (lf 65919723))) (node (node (lf 76309) (lf 217471) (lf 8175442626375730) (lf 76309)) (node (lf 16654588003474) (lf 15415736559656) (lf 16654588003474) (lf 16654588003474)) (node (lf 30119664844) (lf 7895343110854714) (lf 30119664844) (lf 30119664844)) (node (lf 124531) (lf 6204150870201358) (lf 124531) (lf 124531))) (node (node (lf 84643) (lf 51181620) (lf 16799258171452) (lf 84643)) (node (lf 25818393768) (lf 12530044397612) (lf 25818393768) (lf 25818393768)) (node (lf 114397) (lf 15421648453716) (lf 114397) (lf 114397)) (node (lf 6849983638762731580) (lf 8600949602963476) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 23800925833) (lf 30115952736) (lf 23800925833) (lf 23800925833)) (node (lf 34544644785) (lf 14179586566190) (lf 34544644785) (lf 34544644785)) (node (lf 124579) (lf 14526162438192) (lf 124579) (lf 124579)) (node (lf 199973) (lf 8389845516341284) (lf 199973) (lf 199973))))) (node (node (node (node (lf 69253) (lf 202035) (lf 8597103728156710) (lf 69253)) (node (lf 8175442375035016) (lf 8948396622106654) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 30791801541) (lf 13217525956654) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 31999188028) (lf 64342725) (lf 64342725))) (node (node (lf 44906123) (lf 218465) (lf 8600952555753514) (lf 44906123)) (node (lf 32124526247) (lf 7895064474849310) (lf 32124526247) (lf 32124526247)) (node (lf 31867640517) (lf 34124396596) (lf 31867640517) (lf 31867640517)) (node (lf 122479) (lf 8175436989231112) (lf 122479) (lf 122479))) (node (node (lf 41758343) (lf 15415081746462) (lf 14318368225336) (lf 41758343)) (node (lf 15719492133) (lf 7190828614189096) (lf 15719492133) (lf 15719492133)) (node (lf 8599858840176788) (lf 14044574554176) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64349396) (lf 16236883769358) (lf 64349396) (lf 64349396))) (node (node (lf 5298136284355380230) (lf 25007290426) (lf 8319481066606660) (lf 5298136284355380230)) (node (lf 16793237045) (lf 7260785578898476) (lf 16793237045) (lf 16793237045)) (node (lf 32815693) (lf 14524542906382) (lf 32815693) (lf 32815693)) (node (lf 33881721) (lf 8315216164049956) (lf 33881721) (lf 33881721)))) (node (node (node (lf 5509637) (lf 205117) (lf 15965226040358) (lf 5509637)) (node (lf 8245948290253962) (lf 6556271619103774) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 10890807817) (lf 17478134069294) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 17623919951980) (lf 62770855) (lf 62770855))) (node (node (lf 23529856647) (lf 213361) (lf 15966568216624) (lf 23529856647)) (node (lf 25135) (lf 15414400696350) (lf 25135) (lf 25135)) (node (lf 8389164252632262) (lf 7472855227863094) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17486886587566) (lf 7331836686534664) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 79387) (lf 14044990838828) (lf 8600954434801720) (lf 79387)) (node (lf 24878337687) (lf 14041353328680) (lf 24878337687) (lf 24878337687)) (node (lf 108183) (lf 7895344989902920) (lf 108183) (lf 108183)) (node (lf 17345866297) (lf 8601361114520590) (lf 17345866297) (lf 17345866297))) (node (node (lf 8104935117636742) (lf 14595423774792) (lf 8601373194116200) (lf 8104935117636742)) (node (lf 17062723127) (lf 7895066353897516) (lf 17062723127) (lf 17062723127)) (node (lf 6345578553394901072) (lf 16247770109988) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 67501280) (lf 8597240898675748) (lf 67501280) (lf 67501280)))) (node (node (node (lf 69127) (lf 211273) (lf 7330466860392490) (lf 69127)) (node (lf 31855040165) (lf 15414394382366) (lf 31855040165) (lf 31855040165)) (node (lf 31329723081) (lf 17479744648244) (lf 31329723081) (lf 31329723081)) (node (lf 31333140680) (lf 11288264067080) (lf 31333140680) (lf 31333140680))) (node (node (lf 41481) (lf 201607) (lf 8319478382252080) (lf 41481)) (node (lf 91699) (lf 6415535471877160) (lf 91699) (lf 91699)) (node (lf 25469517) (lf 24460193846) (lf 25469517) (lf 25469517)) (node (lf 28627505) (lf 6202639041701902) (lf 28627505) (lf 28627505))) (node (node (lf 5155429569463331854) (lf 24470383668) (lf 16793889441852) (lf 5155429569463331854)) (node (lf 16257413685) (lf 17477328762920) (lf 16257413685) (lf 16257413685)) (node (lf 111317) (lf 14595942033484) (lf 111317) (lf 111317)) (node (lf 66975419) (lf 8597238751192084) (lf 66975419) (lf 66975419))) (node (node (lf 7661177353) (lf 15420862808142) (lf 7661177353) (lf 7661177353)) (node (lf 98881) (lf 14591647066156) (lf 98881) (lf 98881)) (node (lf 120549) (lf 14526160865322) (lf 120549) (lf 120549)) (node (lf 204047) (lf 17614231336996) (lf 204047) (lf 204047)))) (node (node (node (lf 44372615) (lf 212309) (lf 15965762910250) (lf 44372615)) (node (lf 14911036943) (lf 7260783699850270) (lf 14911036943) (lf 14911036943)) (node (lf 54367883) (lf 15420568410164) (lf 54367883) (lf 54367883)) (node (lf 62772939) (lf 6907837511914504) (lf 62772939) (lf 62772939))) (node (node (lf 9716666117399556) (lf 11841668929566) (lf 14317562918962) (lf 9716666117399556)) (node (lf 7664330277) (lf 6556822717099048) (lf 7664330277) (lf 7664330277)) (node (lf 109267) (lf 14593525065786) (lf 109267) (lf 109267)) (node (lf 64874163) (lf 6274931931766798) (lf 64874163) (lf 64874163))) (node (node (lf 84517) (lf 13426115510326) (lf 17624968783932) (lf 84517)) (node (lf 8202774059) (lf 14591636564012) (lf 8202774059) (lf 8202774059)) (node (lf 113307) (lf 17483234342996) (lf 113307) (lf 113307)) (node (lf 6886012574026480702) (lf 5992772710976548) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 31317118601) (lf 51181688) (lf 31317118601) (lf 31317118601)) (node (lf 67207856) (lf 23386417198) (lf 67207856) (lf 67207856)) (node (lf 28627557) (lf 15972895346736) (lf 28627557) (lf 28627557)) (node (lf 208165) (lf 8601226628356132) (lf 208165) (lf 208165))))) (node (node (node (node (lf 99973) (lf 214327) (lf 12666679619622) (lf 99973)) (node (lf 5372023466279846922) (lf 6556134180149278) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036632797480068) (lf 7895341500241966) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118375) (lf 34415116348) (lf 118375) (lf 118375))) (node (node (lf 88709) (lf 200035) (lf 9023989657692202) (lf 88709)) (node (lf 32123999887) (lf 7473126884546590) (lf 32123999887) (lf 32123999887)) (node (lf 8318658068976836) (lf 7471893155181622) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29150767) (lf 13487288907784) (lf 29150767) (lf 29150767))) (node (node (lf 48574101) (lf 26213939230) (lf 16792278825016) (lf 48574101)) (node (lf 8470687283) (lf 13216719601704) (lf 8470687283) (lf 8470687283)) (node (lf 45591) (lf 7895481355115584) (lf 45591) (lf 45591)) (node (lf 126583) (lf 16374323248142) (lf 126583) (lf 126583))) (node (node (lf 5299825684776764422) (lf 14044996081728) (lf 8319482677219408) (lf 5299825684776764422)) (node (lf 16794286637) (lf 8949635451745324) (lf 16794286637) (lf 16794286637)) (node (lf 58043085) (lf 14522669618212) (lf 58043085) (lf 58043085)) (node (lf 33881665) (lf 12116655366180) (lf 33881665) (lf 33881665)))) (node (node (node (lf 18098693) (lf 205119) (lf 8177090283216934) (lf 18098693)) (node (lf 14642600491) (lf 7259959066123294) (lf 14642600491) (lf 14642600491)) (node (lf 5912387943877872648) (lf 14180660309044) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 6202225919532040) (lf 119401) (lf 119401))) (node (node (lf 11978432910470) (lf 219505) (lf 17615841949744) (lf 11978432910470)) (node (lf 17064489) (lf 17475986583582) (lf 17064489) (lf 17064489)) (node (lf 8389164117101710) (lf 7473130105772086) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29153897) (lf 8317823746088968) (lf 29153897) (lf 29153897))) (node (node (lf 79499) (lf 17477875334188) (lf 9023579219876920) (lf 79499)) (node (lf 12668992310422) (lf 14178792283176) (lf 12668992310422) (lf 12668992310422)) (node (lf 126663) (lf 14183088299080) (lf 126663) (lf 126663)) (node (lf 6777925770117435448) (lf 6485214337452052) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 7661178405) (lf 17481641819208) (lf 9023998516062316) (lf 7661178405)) (node (lf 8471211551) (lf 7262022529488940) (lf 8471211551) (lf 8471211551)) (node (lf 15491736383696) (lf 14522670142502) (lf 15491736383696) (lf 15491736383696)) (node (lf 67485888) (lf 7331015810904100) (lf 67485888) (lf 67485888)))) (node (node (node (lf 37556871) (lf 218441) (lf 8597104265027626) (lf 37556871)) (node (lf 62218925) (lf 6556821374921758) (lf 62218925) (lf 62218925)) (node (lf 8177645701663940) (lf 14594320924724) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333126312) (lf 9018487536109576) (lf 31333126312) (lf 31333126312))) (node (node (lf 75283) (lf 215421) (lf 8390122004863024) (lf 75283)) (node (lf 5516420955310679586) (lf 11979770059816) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 25469513) (lf 7190831030108218) (lf 25469513) (lf 25469513)) (node (lf 33870417) (lf 7329638468569102) (lf 33870417) (lf 33870417))) (node (node (lf 15277104901262) (lf 26222821428) (lf 16383181627452) (lf 15277104901262)) (node (lf 5624718865320142888) (lf 7048854711065644) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 47691) (lf 8952251086848076) (lf 47691) (lf 47691)) (node (lf 17346914925) (lf 19880507412) (lf 17346914925) (lf 17346914925))) (node (node (lf 14107828777) (lf 15421668114516) (lf 14107828777) (lf 14107828777)) (node (lf 8740696625) (lf 8952246791880748) (lf 8740696625) (lf 8740696625)) (node (lf 120551) (lf 16383600024618) (lf 120551) (lf 120551)) (node (lf 205077) (lf 16789594471460) (lf 205077) (lf 205077)))) (node (node (node (lf 52777609) (lf 210263) (lf 13491852311594) (lf 52777609)) (node (lf 8468059663) (lf 12803061609502) (lf 8468059663) (lf 8468059663)) (node (lf 14651005509) (lf 14596199980084) (lf 14651005509) (lf 14651005509)) (node (lf 121453) (lf 8385581150655496) (lf 121453) (lf 121453))) (node (node (lf 76421) (lf 12528863702046) (lf 17616110385202) (lf 76421)) (node (lf 8201201173) (lf 12529524829224) (lf 8201201173) (lf 8201201173)) (node (lf 109141) (lf 15418159841338) (lf 109141) (lf 109141)) (node (lf 16271074901) (lf 7330463102296078) (lf 16271074901) (lf 16271074901))) (node (node (lf 5263726381306497570) (lf 15419383005238) (lf 15970863194174) (lf 5263726381306497570)) (node (lf 25145726619) (lf 17477865596972) (lf 25145726619) (lf 25145726619)) (node (lf 108235) (lf 34124396664) (lf 108235) (lf 108235)) (node (lf 34560929519) (lf 11429461117988) (lf 34560929519) (lf 34560929519))) (node (node (lf 24874666633) (lf 6133646834028574) (lf 24874666633) (lf 24874666633)) (node (lf 101059) (lf 7893829671742510) (lf 101059) (lf 101059)) (node (lf 28625477) (lf 17620552187952) (lf 28625477) (lf 28625477)) (node (lf 204071) (lf 6204154091426854) (lf 204071) (lf 204071)))))) (node (node (node (node (node (lf 34309) (lf 203051) (lf 8315216432485414) (lf 34309)) (node (lf 31319216777) (lf 7048440515153950) (lf 31319216777) (lf 31319216777)) (node (lf 5840188786643076100) (lf 12805209093166) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62247653) (lf 16383603694648) (lf 62247653) (lf 62247653))) (node (node (lf 19682827) (lf 212315) (lf 8176266186360874) (lf 19682827)) (node (lf 14910508559) (lf 7472302250819614) (lf 14910508559) (lf 14910508559)) (node (lf 54893259) (lf 28486707252) (lf 54893259) (lf 54893259)) (node (lf 6561611424266754092) (lf 8174887233413128) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 14433815) (lf 13215363530782) (lf 8177091893829682) (lf 14433815)) (node (lf 8202250789) (lf 7190416297325608) (lf 8202250789) (lf 8202250789)) (node (lf 32940337861) (lf 7261750335934528) (lf 32940337861) (lf 32940337861)) (node (lf 16271059509) (lf 8597237945885710) (lf 16271059509) (lf 16271059509))) (node (node (lf 11842341913732) (lf 13426116558906) (lf 16248963387454) (lf 11842341913732)) (node (lf 33603540122) (lf 7893829403307052) (lf 33603540122) (lf 33603540122)) (node (lf 128667) (lf 15348101308424) (lf 128667) (lf 128667)) (node (lf 17626476174558) (lf 9018628733160484) (lf 17626476174558) (lf 17626476174558)))) (node (node (node (lf 75403) (lf 205113) (lf 22296426534) (lf 75403)) (node (lf 31590275755) (lf 7470927861274654) (lf 31590275755) (lf 31590275755)) (node (lf 52792967) (lf 14591914453038) (lf 52792967) (lf 52792967)) (node (lf 27037223) (lf 15971293122640) (lf 27037223) (lf 27037223))) (node (node (lf 12336655) (lf 207209) (lf 12668021796912) (lf 12336655)) (node (lf 16378903745678) (lf 7473264323501086) (lf 16378903745678) (lf 16378903745678)) (node (lf 6020685853485732878) (lf 7050093003833398) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288293583) (lf 16785836374024) (lf 34288293583) (lf 34288293583))) (node (node (lf 56980105) (lf 12804414010408) (lf 8317005554812984) (lf 56980105)) (node (lf 8470160935) (lf 7895065817026600) (lf 8470160935) (lf 8470160935)) (node (lf 111315) (lf 14594331420736) (lf 111315) (lf 111315)) (node (lf 66973427) (lf 8599299530203150) (lf 66973427) (lf 66973427))) (node (node (lf 24607805063) (lf 26222850112) (lf 8601232533936208) (lf 24607805063)) (node (lf 11126790997698604) (lf 7894516598079532) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 65119) (lf 29973575716) (lf 65119) (lf 65119)) (node (lf 33880641) (lf 8315628480913444) (lf 33880641) (lf 33880641)))) (node (node (node (lf 51712645) (lf 220481) (lf 9023164487094310) (lf 51712645)) (node (lf 14642600485) (lf 8948808938970142) (lf 14642600485) (lf 14642600485)) (node (lf 28104298121) (lf 17479207775284) (lf 28104298121) (lf 28104298121)) (node (lf 31773257) (lf 10188751906824) (lf 31773257) (lf 31773257))) (node (node (lf 7689) (lf 211321) (lf 8176266991667248) (lf 7689)) (node (lf 25950510761) (lf 6767241756432424) (lf 25950510761) (lf 25950510761)) (node (lf 21274185) (lf 7895892329801782) (lf 21274185) (lf 21274185)) (node (lf 29151825) (lf 8389841758244872) (lf 29151825) (lf 29151825))) (node (node (lf 49100435) (lf 13770113454126) (lf 31703727164) (lf 49100435)) (node (lf 16929599868054) (lf 14591110195240) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374409) (lf 15420038889544) (lf 23374409) (lf 23374409)) (node (lf 128635) (lf 12114507882516) (lf 128635) (lf 128635))) (node (node (lf 14105727527) (lf 15420594372684) (lf 14105727527) (lf 14105727527)) (node (lf 8470158879) (lf 8950872402335788) (lf 8470158879) (lf 8470158879)) (node (lf 54885) (lf 14523476500522) (lf 54885) (lf 54885)) (node (lf 205711) (lf 9019865683750948) (lf 205711) (lf 205711)))) (node (node (node (lf 52240007) (lf 218445) (lf 6908804147998762) (lf 52240007)) (node (lf 8468586027) (lf 7471615056047134) (lf 8468586027) (lf 8468586027)) (node (lf 8177645701662856) (lf 14183076237364) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29152811) (lf 7329775102217224) (lf 29152811) (lf 29152811))) (node (node (lf 47001235) (lf 211867) (lf 9023990462998576) (lf 47001235)) (node (lf 32664020627) (lf 13766462826536) (lf 32664020627) (lf 32664020627)) (node (lf 30253883081) (lf 13219136569402) (lf 30253883081) (lf 30253883081)) (node (lf 12956659814015024) (lf 6203875992292366) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 20003) (lf 42790964) (lf 16798721298492) (lf 20003)) (node (lf 50688695) (lf 11980305882156) (lf 50688695) (lf 50688695)) (node (lf 63051) (lf 15420843147342) (lf 63051) (lf 63051)) (node (lf 6849983639570143292) (lf 16787446987796) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 22726658697) (lf 30107562080) (lf 22726658697) (lf 22726658697)) (node (lf 17068593) (lf 13217510221870) (lf 17068593) (lf 17068593)) (node (lf 120515) (lf 28366108720) (lf 120515) (lf 120515)) (node (lf 218399) (lf 8599302482993188) (lf 218399) (lf 218399))))) (node (node (node (node (lf 9739) (lf 216367) (lf 7330466323521574) (lf 9739)) (node (lf 8174891678910600) (lf 7892865451577374) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 30789702341) (lf 7472304398303278) (lf 30789702341) (lf 30789702341)) (node (lf 64346853) (lf 29985120316) (lf 64346853) (lf 64346853))) (node (node (lf 104075) (lf 213345) (lf 9021515756511274) (lf 104075)) (node (lf 23802500751) (lf 8950045889560606) (lf 23802500751) (lf 23802500751)) (node (lf 54893253) (lf 17484844941364) (lf 54893253) (lf 54893253)) (node (lf 31871047852) (lf 7330599735944200) (lf 31871047852) (lf 31871047852))) (node (node (lf 93847) (lf 14044987168798) (lf 9023990731434034) (lf 93847)) (node (lf 15718443557) (lf 12804403786792) (lf 15718443557) (lf 15718443557)) (node (lf 8600134121530564) (lf 13769697693760) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6705727369733253172) (lf 19075201038) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 15691169481860) (lf 15418170064954) (lf 8317831799152708) (lf 15691169481860)) (node (lf 8740173357) (lf 6768204365984812) (lf 8740173357) (lf 8740173357)) (node (lf 32817757) (lf 15972884860936) (lf 32817757) (lf 32817757)) (node (lf 33881725) (lf 11704339026980) (lf 33881725) (lf 33881725)))) (node (node (node (lf 99987) (lf 220475) (lf 16240104994854) (lf 99987)) (node (lf 8245948290520738) (lf 8948671500015646) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 102985) (lf 8952247060316206) (lf 102985) (lf 102985)) (node (lf 61197991) (lf 16798746208360) (lf 61197991) (lf 61197991))) (node (node (lf 23529856651) (lf 205711) (lf 23638603824) (lf 23529856651)) (node (lf 12869165) (lf 14589766969374) (lf 12869165) (lf 12869165)) (node (lf 32132931271) (lf 7894517940256822) (lf 32132931271) (lf 32132931271)) (node (lf 32138698415) (lf 15961199508488) (lf 32138698415) (lf 32138698415))) (node (node (lf 14868142434440) (lf 11980317154348) (lf 8317830188539960) (lf 14868142434440)) (node (lf 24878343847) (lf 7262021992618024) (lf 24878343847) (lf 24878343847)) (node (lf 111255) (lf 25802371136) (lf 111255) (lf 111255)) (node (lf 64868023) (lf 8600948797657102) (lf 64868023) (lf 64868023))) (node (node (lf 6415535501558918) (lf 17480969944128) (lf 8390129521055848) (lf 6415535501558918)) (node (lf 17062723131) (lf 7191378906877996) (lf 17062723131) (lf 17062723131)) (node (lf 130783) (lf 15971281588260) (lf 130783) (lf 130783)) (node (lf 17345856065) (lf 6486178557617188) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 43330181) (lf 202053) (lf 12117460672554) (lf 43330181)) (node (lf 46488235) (lf 13765120649246) (lf 46488235) (lf 46488235)) (node (lf 28104297097) (lf 15418152481844) (lf 28104297097) (lf 28104297097)) (node (lf 6489412817325690920) (lf 6203737748031496) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 41487) (lf 217465) (lf 8388197859500080) (lf 41487)) (node (lf 25816292524) (lf 11842331105320) (lf 25816292524) (lf 25816292524)) (node (lf 13040392777) (lf 15417621921846) (lf 13040392777) (lf 13040392777)) (node (lf 29139505) (lf 8601222870259720) (lf 29139505) (lf 29139505))) (node (node (lf 57750676) (lf 15419380908078) (lf 14319978842172) (lf 57750676)) (node (lf 16255315509) (lf 8952246255009832) (lf 16255315509) (lf 16255315509)) (node (lf 31765065) (lf 14183625169996) (lf 31765065) (lf 31765065)) (node (lf 33355323) (lf 8597101312237588) (lf 33355323) (lf 33355323))) (node (node (lf 7663276581) (lf 17482178690124) (lf 7663276581) (lf 7663276581)) (node (lf 5730834862954798110) (lf 8951009841290284) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 58987) (lf 28364535850) (lf 58987) (lf 58987)) (node (lf 198921) (lf 16239836559396) (lf 198921) (lf 198921)))) (node (node (node (lf 70153) (lf 216399) (lf 22833297450) (lf 70153)) (node (lf 6589009423) (lf 8949358694788126) (lf 6589009423) (lf 6589009423)) (node (lf 54368971) (lf 26876088372) (lf 54368971) (lf 54368971)) (node (lf 62248651) (lf 6485625043702792) (lf 62248651) (lf 62248651))) (node (node (lf 11422411283) (lf 219519) (lf 8386548860481586) (lf 11422411283)) (node (lf 16655124874386) (lf 22580062248) (lf 16655124874386) (lf 16655124874386)) (node (lf 30119664840) (lf 14043770296378) (lf 30119664840) (lf 30119664840)) (node (lf 30729779) (lf 11701385712654) (lf 30729779) (lf 30729779))) (node (node (lf 85667) (lf 34134096948) (lf 17623895038012) (lf 85667)) (node (lf 95803) (lf 12804923353132) (lf 95803) (lf 95803)) (node (lf 113363) (lf 15421649502292) (lf 113363) (lf 113363)) (node (lf 130687) (lf 8601224480872468) (lf 130687) (lf 130687))) (node (node (lf 31319216807) (lf 17484854656096) (lf 31319216807) (lf 31319216807)) (node (lf 50688176) (lf 14591904999470) (lf 50688176) (lf 50688176)) (node (lf 100003) (lf 14527773057072) (lf 100003) (lf 100003)) (node (lf 202021) (lf 8600951750447140) (lf 202021) (lf 202021))))) (node (node (node (node (lf 71301) (lf 205107) (lf 12254362756134) (lf 71301)) (node (lf 14376786475) (lf 6133921711937566) (lf 14376786475) (lf 14376786475)) (node (lf 7473132551373956) (lf 8950048037044270) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342693) (lf 32002333756) (lf 64342693) (lf 64342693))) (node (node (lf 53302923) (lf 220075) (lf 8390121199556650) (lf 53302923)) (node (lf 32124526223) (lf 13765133242398) (lf 32124526223) (lf 32124526223)) (node (lf 58038981) (lf 6768205708162102) (lf 58038981) (lf 58038981)) (node (lf 33349227) (lf 8316174478635016) (lf 33349227) (lf 33349227))) (node (node (lf 48053911) (lf 15419376713758) (lf 15967641958456) (lf 48053911)) (node (lf 15719492117) (lf 7261197358891048) (lf 15719492117) (lf 15719492117)) (node (lf 8600133718083732) (lf 14044575602752) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32946899156) (lf 16374323247118) (lf 32946899156) (lf 32946899156))) (node (node (lf 5299825684777029154) (lf 26221279290) (lf 8600956045414468) (lf 5299825684777029154)) (node (lf 16793237037) (lf 7894104281216044) (lf 16793237037) (lf 16793237037)) (node (lf 59095765) (lf 15349176627214) (lf 59095765) (lf 59095765)) (node (lf 17347441249) (lf 8385584908751908) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 9703941) (lf 197951) (lf 17614499773478) (lf 9703941)) (node (lf 88621) (lf 6767377853209630) (lf 88621) (lf 88621)) (node (lf 14112033289) (lf 12806265531444) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 16799551514734) (lf 64868007) (lf 64868007))) (node (node (lf 27824823943) (lf 215409) (lf 16241447172144) (lf 27824823943)) (node (lf 12868137) (lf 15414401744926) (lf 12868137) (lf 12868137)) (node (lf 7825252091006094) (lf 13768354467894) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16455422287022) (lf 8316999112361992) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 15482395) (lf 14182429793324) (lf 9023166903013432) (lf 15482395)) (node (lf 33200369319) (lf 14041354377256) (lf 33200369319) (lf 33200369319)) (node (lf 114375) (lf 14045648296008) (lf 114375) (lf 114375)) (node (lf 16271069753) (lf 9023985899595790) (lf 16271069753) (lf 16271069753))) (node (node (lf 8104935922943110) (lf 15420057501768) (lf 9023585662327912) (lf 8104935922943110)) (node (lf 8740691487) (lf 13767012290604) (lf 8740691487) (lf 8740691487)) (node (lf 34553051857) (lf 16795915315236) (lf 34553051857) (lf 34553051857)) (node (lf 67501248) (lf 9019453366887460) (lf 67501248) (lf 67501248)))) (node (node (node (lf 10228231) (lf 213321) (lf 8174891796815914) (lf 10228231)) (node (lf 62216875) (lf 21237884958) (lf 62216875) (lf 62216875)) (node (lf 29180138121) (lf 13769684058164) (lf 29180138121) (lf 29180138121)) (node (lf 31333140648) (lf 7329637663262728) (lf 31333140648) (lf 31333140648))) (node (node (lf 21258761) (lf 211325) (lf 8389847126954032) (lf 21258761)) (node (lf 7933291059) (lf 6556272961281064) (lf 7933291059) (lf 7933291059)) (node (lf 25469517) (lf 17479207809078) (lf 25469517) (lf 25469517)) (node (lf 33872465) (lf 5992632319232014) (lf 33872465) (lf 33872465))) (node (node (lf 29838095510) (lf 25007256628) (lf 17618526308412) (lf 29838095510)) (node (lf 16255314473) (lf 11980288056364) (lf 16255314473) (lf 16255314473)) (node (lf 59093705) (lf 8951426453121100) (lf 59093705) (lf 59093705)) (node (lf 65922747) (lf 12664263700500) (lf 65922747) (lf 65922747))) (node (node (lf 14107824677) (lf 27700031566) (lf 14107824677) (lf 14107824677)) (node (lf 8740698681) (lf 8951422158153772) (lf 8740698681) (lf 8740698681)) (node (lf 124645) (lf 14527771484202) (lf 124645) (lf 124645)) (node (lf 206095) (lf 14315683871780) (lf 206095) (lf 206095)))) (node (node (node (lf 52761223) (lf 214357) (lf 16240641865770) (lf 52761223)) (node (lf 8468059687) (lf 7471889933956126) (lf 8468059687) (lf 8468059687)) (node (lf 8247326714725514) (lf 27411912756) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772907) (lf 7330049980126216) (lf 62772907) (lf 62772907))) (node (node (lf 9716666117399556) (lf 13423693290526) (lf 16241715607602) (lf 9716666117399556)) (node (lf 7664330261) (lf 6767928951204904) (lf 7664330261) (lf 7664330261)) (node (lf 108227) (lf 14593526114362) (lf 108227) (lf 108227)) (node (lf 65922739) (lf 6486038165872654) (lf 65922739) (lf 65922739))) (node (node (lf 7125357093) (lf 13770115551286) (lf 14319978842174) (lf 7125357093)) (node (lf 8471209515) (lf 15416273430572) (lf 8471209515) (lf 8471209515)) (node (lf 114379) (lf 30097338464) (lf 114379) (lf 114379)) (node (lf 6886012573489609790) (lf 6203878945082404) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 24876765861) (lf 34142485624) (lf 24876765861) (lf 24876765861)) (node (lf 34410426544) (lf 17478134032430) (lf 34410426544) (lf 34410426544)) (node (lf 30724709) (lf 16246162642992) (lf 30724709) (lf 30724709)) (node (lf 197927) (lf 9023439096567844) (lf 197927) (lf 197927))))) (node (node (node (node (lf 71303) (lf 219447) (lf 12666680143910) (lf 71303)) (node (lf 5372024290913567754) (lf 6767240414255134) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101959) (lf 14042159683630) (lf 101959) (lf 101959)) (node (lf 29151847) (lf 34393341500) (lf 29151847) (lf 29151847))) (node (node (lf 105093) (lf 202083) (lf 12255704933424) (lf 105093)) (node (lf 32123997839) (lf 7895339352758302) (lf 32123997839) (lf 32123997839)) (node (lf 106063) (lf 7894105623393334) (lf 106063) (lf 106063)) (node (lf 33349199) (lf 14311925774344) (lf 33349199) (lf 33349199))) (node (node (lf 48574089) (lf 17476666063902) (lf 17616915691576) (lf 48574089)) (node (lf 7664854567) (lf 13216720650280) (lf 7664854567) (lf 7664854567)) (node (lf 60999) (lf 14182013508672) (lf 60999) (lf 60999)) (node (lf 33354359) (lf 7331837491841038) (lf 33354359) (lf 33354359))) (node (node (lf 24607806119) (lf 14182435036224) (lf 8389851421921360) (lf 24607806119)) (node (lf 16793233965) (lf 7050091661656108) (lf 16793233965) (lf 16793233965)) (node (lf 113365) (lf 15347303339044) (lf 113365) (lf 113365)) (node (lf 33880697) (lf 12116655890468) (lf 33880697) (lf 33880697)))) (node (node (node (lf 18106885) (lf 209815) (lf 8317827772620838) (lf 18106885)) (node (lf 8199099941) (lf 7471065300229150) (lf 8199099941) (lf 8199099941)) (node (lf 5912387943877871624) (lf 14592978742324) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31773287) (lf 9776435043336) (lf 31773287) (lf 31773287))) (node (node (lf 14177456166022) (lf 199029) (lf 15966568217648) (lf 14177456166022)) (node (lf 25129) (lf 17475986585630) (lf 25129) (lf 25129)) (node (lf 107089) (lf 7895342573983798) (lf 107089) (lf 107089)) (node (lf 33873517) (lf 8388192490790920) (lf 33873517) (lf 33873517))) (node (node (lf 95899) (lf 17480964701228) (lf 9023991536740408) (lf 95899)) (node (lf 16929735402662) (lf 14178793331752) (lf 16929735402662) (lf 16929735402662)) (node (lf 102039) (lf 7895894745720904) (lf 102039) (lf 102039)) (node (lf 6777925770117427256) (lf 11289874155540) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 5513169417) (lf 14183643782220) (lf 9023998784497774) (lf 5513169417)) (node (lf 17062196791) (lf 7473128763594796) (lf 17062196791) (lf 17062196791)) (node (lf 17622443342040) (lf 14523475451942) (lf 17622443342040) (lf 17622443342040)) (node (lf 199555) (lf 8175440747327524) (lf 199555) (lf 199555)))) (node (node (node (lf 43848327) (lf 211277) (lf 9019316733239338) (lf 43848327)) (node (lf 62216869) (lf 6767927609027614) (lf 62216869) (lf 62216869)) (node (lf 7614145052117128) (lf 15418957791284) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31332602024) (lf 5992768952880136) (lf 31332602024) (lf 31332602024))) (node (node (lf 13380115) (lf 217469) (lf 8601228238968880) (lf 13380115)) (node (lf 5516420680164066322) (lf 8948810281147432) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 41545) (lf 7261199774810170) (lf 41545) (lf 41545)) (node (lf 33870385) (lf 8174063404992526) (lf 33870385) (lf 33870385))) (node (node (lf 33311) (lf 27700010036) (lf 16795500060732) (lf 33311)) (node (lf 10985778093516840) (lf 7189592200469548) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 63069) (lf 27412983884) (lf 63069) (lf 63069)) (node (lf 17346914877) (lf 16237689075732) (lf 17346914877) (lf 17346914877))) (node (node (lf 14105727497) (lf 28505337940) (lf 14105727497) (lf 14105727497)) (node (lf 17071673) (lf 23118016556) (lf 17071673) (lf 17071673)) (node (lf 124647) (lf 16795916888106) (lf 124647) (lf 124647)) (node (lf 206101) (lf 7331840444631076) (lf 206101) (lf 206101)))) (node (node (node (lf 13766479907972) (lf 213335) (lf 14316489178154) (lf 13766479907972)) (node (lf 14914706987) (lf 8949633572697118) (lf 14914706987) (lf 14914706987)) (node (lf 5984586550283113540) (lf 15420836846644) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32823885) (lf 8596687384761352) (lf 32823885) (lf 32823885))) (node (node (lf 109205) (lf 13424767036446) (lf 15966836653106) (lf 109205)) (node (lf 15719492147) (lf 12529525877800) (lf 15719492147) (lf 15719492147)) (node (lf 15725791765) (lf 24997064762) (lf 15725791765) (lf 15725791765)) (node (lf 15733664309) (lf 8174888038719502) (lf 15733664309) (lf 15733664309))) (node (node (lf 5263725831013024772) (lf 24470417462) (lf 16245742149694) (lf 5263725831013024772)) (node (lf 33737762475) (lf 6556823253969964) (lf 33737762475) (lf 33737762475)) (node (lf 128723) (lf 14521856968712) (lf 128723) (lf 128723)) (node (lf 34291445487) (lf 7329778860313636) (lf 34291445487) (lf 34291445487))) (node (node (lf 31321313957) (lf 11566092144670) (lf 31321313957) (lf 31321313957)) (node (lf 102083) (lf 8949360842271790) (lf 102083) (lf 102083)) (node (lf 28625445) (lf 17622162800688) (lf 28625445) (lf 28625445)) (node (lf 207143) (lf 6485629070234662) (lf 207143) (lf 207143)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc29d3e18486167249d82072a466379844a11386fe1be8a15911c2ce733a4420f29d260b6a44a724809e0c78c2e91164430b4914a73b430f0b6830d452c4a645f430f11b830d006c01a0b6a442309831a0279d3e724862e17e9d824529d1d910c01a0b6a44275e81ea7428c1a927648f0b680a630c8319922c2da30ba44302583192facc5232b401b9109d1e923a4ca129801916cc33202c9c81006e4ca93083fe75d83ca7338c4292fa442747837273ba48a91d85b24028f823fc8332006a4ce75e8bea93164cf12fa4cb025a44274782da0c78c2e76085fe74f4f8b3e28ff5931e496332901a2e88f9645164c311ba4b70b686be0ff9d7607a9d0a309a4b592fe44274781ea92fa4160f2a48f9239d2592fc4c607a9d0a0b6a48e74983ca73384e21379d7e7208cee049a4bb1298461923c5e674f644307a9d0a0b6a48e724809e910831e3068c2675da4b736a9d7992cc49274f64973328435910e48e72481ca027837207a82da9259cee910a4b274983ca0ffa48a733a41675d863691d8c428e1900a2f58eae3e08ff20cc80aa01882921c364b39239c920b6a4b28e18de691164b3910830a1719d3e1858e2676064af344a4ab3368cde2c464a73db9d8591dc46e91d64a33358d69910e4969239c9207282da91985d27608636922a442749648b73b846e0dc81ea92264979239c9207281ea74282da12a9d3e75ea49691985d276086163b19d261b29d5a1ec99cd925c4aa75e9d3e0c281ea74286fe1be8446112844e9258de6760861674983fe927cdaa75d649707a9d0a74f9d5a1ec9d7a0b6a3862859d821858ec674983ca1b29cce1369829285c2da8e181ca0279b126c5a4960d688022c48a1638c435b2f880620d68be20188e5e926c2321a264970b686d28e1648f923a44b9128ce9924c2da30b8de60c78032176648f0c29d3e18ba459922c3ca0ff9cce9059d76310832e3fc8f82402a47710d8cca918c4be75e645b760914b3798e2507ac2da12ca462749a47672481ea188914990ecff275cd1aa40241eb07a91830f184b245fc2da0c3c0960c3514b7608c2e1af509706f85b53efc4ee3ef9ced414c27e1c24fbf131850a141a4393e3cc2e33a4e1f0b6831d07ac1ea7608c2e12c8ceb0b686bf025831d07adcce07a84b29189d26165c64275641eb733a47672484b29189d2607a83720fd9d762fb8e6e310859627e89fe75a87fa0298c3220d885e327914a3e3904e1af459773384b20b6859675a80a633a459791d9c9201e88061fd81ea0fd9d7631084b29189d2639b8bee0dc82ce1658f7e3fb832e1af904a3e0909a46088123ef8e1d1afc6be7494fbf12ca4627498e6e3ef9d7a34096f13efcc263458cd63389d71165c7f62fb909645f88161658e1d07ae47672484b29189d269169d6a1fd8c0201e89fe9229d7639ba48e38781ea3fb8f7e4258816165c8f233f8d1e75e41eb749839631082ce0cb88ce13180167249d2616587aa1ae905207a8f933e48fbd923c39631082ce45f91823df8f823fb904a0cb86ba13187aa165648b12ca4870b68c1a0c46483469900591dc4b20b6809e91d9d7a309831d91fcff291ed1aa409647702784b29189d260b6831e30b9d8291d9cee9109d8274f8ec612196f591dc4b20b6809e0c78c1a75da39204684621488d7a75f647300f846191bca5e1a2646b2cf8a25427d18a427646737985dd918c0960fba45f0b6830d916c2da0298c320c564574628fdd914cbfe01d8305913ccf604b8465912cc2e760862e74f6447760a4431859d3d90fcf8a44f8ba190edc8275f812690dccee1184d272cb8aa22de4d1f3478baa34964330b480b213c83313f0d1ce3f0418b3148ca9061c18600f818990bdcae74f86267245a6726f89b22669a6590ac2e609d827e177642702b8c420cc642304b8b11907cc123884cbf32f940e324952d906d19e42dd17642d64177339d0a1329ced904d49e32394ad75ce41213d9d7e2199d71904dcee2199ce932fcc96323942132eccbe2e98cb9903c38e0dd9cb125dcb5627288de25b48a32d68975221c8a22218a85902ccee35b640733c8461900cce635963ff3ac8eae2f863c38f082ba8fec28601848cf3108335230c8ce29588c18fdc7fa2868c2a20e63f30b68ceb30c831d339ccea3398b118fbc27609e80618facab609863e7447a3e346d90e98f7d1b644763db23a8979438c2da0b784213bccb5e2a18ef22c44f9b3e690e18f5cb5a21188de271896d8f4cb56273897721189758f3c8462d589ce25b63cb3aa8f098f1c6d65084d773aa8dee1774d7333b84691c1cd762ee8d71099c45a118827e33c8cf62c442530998a5e09447031c18b0e1c063c308882820ae63bf3538d5206063bb14f836d8edcc1232a63b30a282ad8ebc6961d4a3ab16b86558e9cd8e360a2c58e8e3a20b182be55a63a354582c2694639f09c82ad8e6dd7e75e8d867426397045811e2c463932f48baa8e3c09e0c7638b0b484fe1b984358e1c1ca17663830b282fd) (ReplayFast.packedGroup 6 0x1479d7e7208c4694fc0b20ce653b13b86e610d84322e580120ce65373328d0d16cc2e60069cae0b285b211a804e04985e2720863602c833516cc01a72b82ca131851e16c6513127846592dc84e018638f1fd89fe20444e7742801a72b84e60dd9cce0dc865e0b983a6386dd76317836a03480d60109b126c585da2eb8dea2a18ab632d44e77428e1a197a5121b784e6131a53673ba4b68e3801a72b8bbe31a8c5e75f9d762fda53992dc6de032a4b672065377428e1a94484e614d9d7e8e68d9275da503303a4d30f9a4d1139c65e0b984e694d835e0db83e631aa50275d653b0b9801a72b82ca11c84d63338436403918a3f782fe01da3867246537197a5230b9804217644e71b7865e0b99b162ef836e03480ca720a4b673b86fa0c79d5a0ae84e60a9946192dc01a72b82ca13484720418432403918a3f7a4b5944ce1a19782e6948a5362efa5120db65370b9865e1756523386865e0b9a536944a52194dce1a19782e62ef85d5948dd0a386865e94582e60da83e694d9cee8e3dd3e0069cae11c865e0b9a38e3f591a6401a5220419c828ee9d7e756a38b333a38994ddd767428e1a94bc53694065230069cae911a519945c2e6131a51600f804e0db8bbe178651713182e6945836e01080ca1789c822f284d294865171318bba31a846a75f84d673b4e1b7429cce38684da7564e1b7428e1a4698fd692ddd3e8e3c01a72b82ca122906e7608de68e39d7a2ff82fa0bfa42e01f9d6a912cc2a2868e2d8e3c2e6379a4b60069cae0b29b126c58c1e46182f60bfa42e3028bf68e19d6a75d86661fe80a2286888620d5187307801a72b806601f807675a9c921fe8a1a8e3506f0b28c0618a82f9386dcce7428e1a41b90063fb82e60069cae0b28636945832a30e8b963119d5a00480b275f9c82455843a73b8cee14e812611a86de74f87b21e88ede35a5157006a53272b4e1b7339d0a0b9801a72b8e1a17485da2eb8bca3799d8294c801a72b8c061b782ca4619cee74f862a0be8fde46290664559d7a12b8d15461d0063fb843610c8b960048331455c6de7569d3e1ec8ec61d14e1b74282e60069cae0b2804e00c805e06e81d20729c9201da44a94b85d62eb8bca3768dee3799d8230186320c08fde3f8918a45791563ee918694d9d3e0069cae18c8c0694e9d7a3b18e1a343653b0069cae18c80766c49b1607b89fa27f9d6a244883994dc01a72b846e11c846673b652f0069cae94ba5331229d3d94bc6de0069cae72480760b29d5a74fa42e1eca52a0bd644b0069cae0729c9201d90063fb9cce74282ca2e38b960cc801202c9c8291286de7569d3e90b848a1ec830294acfde462a5274198741946c2ca11c8431912c04e74282e6946a44a75e651b3308cca946a52311a9ced912c01a72b82ca330a51e73b84729128431947c4ae119651b3328cc673b853a75f65170069cae0b286361979cce0dd832d944c04217464b719881ce17664b330586da1988666092a48b2218a863168cb591dcaa62a1645b0069cae2f98c069166463317801a72b82ca0c182f62f9a3f70dc8cad3e0c0d60da4f7f028a3f50c7c2de0069cae74fa42e17d862a7479d8219781eb379a385006c1ea742a48a00683d275d831e36aa4610a4c11205e428f0a4828e018431f07a9d0a922801a0f4831e75d46bf3358d15006e48a07a801a0ff9d767428daa75e84be922a4b6006431f3649d7e36a9d7a335a4f9006c01a74986be07aa4167339cee0b4a48a0dc9d5a190832e3fc8f82402831e91d86e674f4ceb3068ce9165c01210e401b7499cce165a48a0c79cce07a86be9059cee0b4837200680120ca8ff23e09d3e402a44691d401b9228b9674986be07aa41673b82d292c83720069d0a10e90063df904675687ba1ad431f02581ea92282da1098c1a0c7650f473918d942d00e3e2a4315b6ccce75f46bf12982da5b68c1a1af64ff3388d155b6e50a129a4fe749a4b2922801a07a9d76109833e75696da18e9d1e9249d8239b96f1942c4a607a82da04684623388cee8e665073799d8193fe48a0ff9d7607a9d0a93fa5033649d7d93fe48a0ff9d7607a9d0a33b84a636a9d7a93ecc2634564bb33b82da049853a92e64f775e8ec61d364b307a9d0a93b8c2692c9d7993cc4c60b386420cb832a31180b275f853a72064ef11b8ce993ac19a72064e71fea38f24c883924ac2da8e3491324a89122c4648b025a489938d1a640864cf1b98741386ce1a23ca4cd0c6c2da3068319922dd3e9229d8200682da923831a3068c2675d88c275e8ec657898de3269921937cc26936c2da0c664d74018f7e4188741934cc5e32b64cf27e89fe20e9d69932c7fa20e64c74579185930c0ca0d964bf0498d71927cc5e75d4a1730b83130b68311006e49e3e3a49e285801a7609d3e911862e73b9c928e48a1600686de0b6811a119649f285801a1299cee912dd3e911c6e6756515b072a4653e5cf9645664434698fed285c2da0b382d20b59cce73b9d1e91083ca749a446)) (q (ReplayFast.packedGroup 6 0x40282fa2e38fbd284c01a72b837a11b8a1141bc2fa41b82f62ff9d824619d7907ac1ea760506b45790698efc1ca174c2e61744fbf04184f210e443f11b849e73b843e73381ee749801a72b837a284c2ca12e9d7a2ff9d3e18382fa3f591a63fb9006756864294e443f07b9d260069cae74f860e12e9d7a2ff8cc21279cee11b82ca28483060019d5a1eb86e6935843d284dd3e11b8fd646990062848fde46290663f591a640181ee749801a72b9d3e18384ba75e8bba11b82e6040810672080ca14983661649d5a1eba38a1b9874675f8ec28efa4a5284ccc20069cae0b2a44610f491311b81ee749801a72b82ca0c182f62fd837a75da46273348872cb8a251d2c88632a45cf0b2837a142832d139c01a72b851a7339d5a0dea4f107bc5ce1b381ed0c7c12695541ef74f85ce1979cce75681ee1718666198863613982e60069cae0b29b126c5874a724a42e01d8a1273b86fa1bf89120c7846e1258fbe75e811a9148ce211885221479d7e7208c4634680b2303833a75d8fee0e085b34698fd60c0431f2849cee006a42e74f86de72b82ca0c78fd63f791a64628fee41985b2760a4b23ef96ae148a54192cc4a293d45b30069cae0b29b126c585b275d8382310832e1278fbd244c01a72b9b126c58c062fd89110c7c01a72b9c9201da42e0b29b126c5831d284c01a72b9c9201da42e74f82ca6c49b1611fa5764698fd60c7c3060c78c06244dd7616c9d811d2c4e61d284ba1d29d3e07b801a72b9b126c58a1275a891273b847e6c59b1213981ee1d28a1275a891273b82e6173865e7339d5a3ef9d3e18d86de0069cae0b2a5764698fd6954831e75d840a92c65530069cae0b2800610c900a24c91aa41ca551244cc221be86fe33889123484a131d29d3e173865e7339d5a07b85c618d801a72b82ca2018c0a01fa56e73b847e2848fd6469a5773fb900694e4a1374f801a72b82ca0c182fe0c7862a0dc9d767608c0e28465730069cae11f82ca8e2843275f810614b9c8195bc74a07b9b126c586fa1bfa452024a5651d2c74a75e656b2e583391d2dd3e0069cae12585ce1979cce75681ee19886361b784e60b982ca1d2918a403a56a1279cee13ba495284ce2e32b8cba2848c5a22f474b173865e73381ee171866213982e63fd9d3e0069cae1259d5a18d86de0b29b1695a849e73ba53a40191a6418827e1c38eaa1ed87421d2862a3b09d827618f723498e2995ac01a72b84967568fbe95a9d5a6c58b428ec87b650f82c25d3824a2de656b024801a72b849675686de0b2a55241e915e404a49673ba5670468145954c092051811272087b6922c2a61e745b330485b1173c01a72ba48a75e85ce1d3c49674f45cf9229d7a0069cae173a5627608c0607b86de0b29d3e9548ec61d3a48a75e84e6959849e73b8cca173a5627609d3e3b1a5520069cae30181ee1b782ca001843e403900646291a63f790620be87460dc87aa1b665679229d7a173a5627609d3e9548ec65bd655f9208fd5922c1ee957827e92265630b98de6176655f173a55b0b98dee176648b6c49b16914a489428d11642865571478461922c4e612ea489954c2e60069cae18aa506176654f3038d1192fe4423f5431f0069cae2fd82ca0c7474f0c18fde46290661d3431f0c182fe0c7a459922c5ce0b985da919cbae2f28d21173c04e00c81d21739d3e11b81ee0069cae6c49b1611f849673b9d7a1bf8146914c91a24d8b11173c01a0729c9207b85ce06ea42e9149d7a919883a76064670069cae01d82ca301a551914c1ca006a42e72481ba0069cae0b2a4523f8915e3ee8076078645b0e09ccd20ecc1e38945b3102a45907be54e0b9801a72b82ca95586361979d5a73381ee16c883a75d8bf631083820bf8fd64698fee0cd832e02c84c613b850a7209cee92f9d7d20ee556199866213982e66c49b16102883a7608de69198c12072a45b38b8b3e2aaa48a288483b07b801a72b862a74f45b30b9801a72b807672481ca9199d3e18a9d8107be5561979cce7568666198863695384e60b9801a72b82ca6c49b1607b85de9198bae2f58dee7608c0616c83060be806601f80760e09d6a7249d76221829a0a58832172c9162c445b32f2801a72b82ca3f591a63fb85b275d8c420e088ce0cb80b213184ee7209cee049846916ccbbe2eb840a32b41ef955865e7339d5a199866218da54e139801a72b82ca00c805e06e81ca1729c9201d883a76085b238c89fa07b8fba4578fe2916830516cc01a72b82ca2ea8be6304830675d8fd631083824698fee16c483b0069cae01d82e60b28c060c18fd63f891a64578fee3ee81ee27e89fe75a883a2ea8c1675d8c420e085b316c832e13b9ced20ec01a72b82ca6c49b1620e88362219d7631083820cb81423ef655795382e60069cae0b285d61748de606e81ca7609c92301807618ca5530c18fe24578fba078654f13982e60069cae9519cee11f9d3d951dd3e0069cae125a545952c47e1259cee951dd7a0468ce29446543) (ReplayFast.packedGroup 6 0xb285b27338b9607a9d1e756864e3339cee1479c8202c833a3fc91aa4098b9e16545b3146852a5b69ced003dd5a07a9d1e0038c3a16c864e18e9cce749852a0f59d7e30f9d76386cc1232b45b330e9d5a13181ea747801a72b82ca16c9d7e148852a14b9cee7339c821bb8c4202c810675d8442304900e4628ff68fd832916ccb9a75684c607a9d1e0069cae0b28c46733851a1499cee72086ee0418442403918a40a859723385b9003dd5a13181ea747801a72b82ca1659d7a19c9d7e003914641f900240685b273b851e1469c8273380b2193833919cdd5a13181ea747801a72b82ca148852a14b9cee7339c8216c864e02c900e3e28339003c59675e9d5a13181ea747801a72b800e46a8fda402902616c9cee19c874f1b89d3d19cc01a72b874e07a9d1e756851a733864e0069cae19c88cf17d9d3d19cc2ca16d800a0c145b30b286ee120a495003cff2756801a72b800e75d8c1216c9d26173a46273345b3304840a32b84e72ef8e25003c01a72b82ca74f84e6003807e01d8ba275a9c92376a449139dd5a07a9d1e0069cae0b285f6139847e73b851e1469c8273380b21938382233a4be0c045974619d5a13181ea747801a72b82ca74f86e217d84e611f9cee147851a7209cce02c864e0ce8fee3fd91a64628fd641d846e0c08e1a0dc85a5139c1ea747801a72b85f675686e213182ca0c18fd64698fee401843619c9cee733851e193a53e720443f2f28e2507bc33a004844107add5a41c84c616c9cce10f915a45584e63f591a64018fee07b9d260069cae07a9d0a0e782ca190a4f20cb832a73b8b96165507307b9d260069cae07a9d0a0e785b21059072905843e45695a516cdd5a07b9d260069cae07a9d0a0e7843e6c58636945915645682e68e295a610a85b293a515707a9156742638b07a843e45684e63f591a6401a39a73ba472720853e8e2647307a819a742639b10f81ea0b9a3996c5c1ea10f82e66c5a47273ba39b14da39a922cce2046a51d91cdb1607a9d0a10f915a0069cae11c84e63f591a6401a38a14fa4e98e2dd0a0069cae11c9d7e8e29d3d6c5c1ea742907273b81ee74987ba0069cae11c839e10f915a1399b133f691aa41286b541cc11a10f81ea0b98d7211a8ce28e6443f07b9d260069cae07a9d0a1b79d5a1ee9d3e183848a94a843d173c64231185cd16ccc5e93544e707b9d260069cae07a9d0a0e7a4b110fc1ee749801a72b81ea742839e183906104ac12a2c441eb41c81ea0069cae6c49b1609f9d3e125847e75e9cee1bfa45207a843e07b9d260b9801a72b82ca0469d3e051860e12580660269d7a75a8ce2302846214684e67338fee0de85b107ac1ee749801a72ba47207a4e1b1eaa48919cc4c6146a57273b41eb41c81ea92987aa1b79d5a10f81ee74982e60069cae6c5827e74f8742419918a3f7a4b20de83ae7339d7619c906e72082ba0a9943107ae4a641c8e1a0dc87aa1b781ea92c8fde462a52674f41eb07b9d260b9801a07a9cad386c43e38681ee74982e60069cae07a9581386c1ee74982e60069cae0de83ae3869ccd92cd06274f41eb186861e07a9c91929c01a72b9d5a10f81ee74987be5b8a4731839d3d90bcc6a33ba4720db63c32f28d1541cd15a75682e674fa4b28f0907273ba4ce10f81ee74982e60069cae0de83ae7339d76317a42d41cc2e692c81ee74987ae10f801a72b82ca1b9958a0de83ae7339d7641b9c8213e810610c900a46a9072929863692264a756296fe1a997318f0e4a60b99d3e92c81ee7499d5a1eb915a10f837216390623f58fda46991aa3fb900641286b68f086361909cee73386e68e296b675f84fa31a9c82935c0ca0db64a70b99d3e92c81ee7499d5a1eb915a10f971e1b99cee9298372933d0623f58fda46991aa3fb904a8f064a707b9d261eb843e0b9a4b25c786e673b801a72b958e929837a1179cce2eea42d92cc01a9529cad929c7ae0069cae563971e0de86e6733851a73b649f303a463317a4470f78cad411c2ca411904e469915e3fb8fe20cb832a2e280020c0642f146845a00f83658f0d15a756843e07b9d260b99b16139845a117803e00b804e01581262f28cee1789c8275f863608785121ada3c25ad875a50b515b07b9d260069cae186861e7249d82284c2e645649133338502041843910fca12733843e0328526244849e73b846e07b9d260069cae74f860e4188fde462906675687ae933506f1498c5e0f7a4c1244c1ee74982e60069cae0dc83ae927836510fc49e73b9c8210f84fa756443f1279cee04181ee749801a72b9d3e183843e24450630069cae0b2906d244c46e0069cae0b29d5a1b98432403918a3f782fa2ff84ba75e443f07b9d260069cae74f860e2849cce10f849e73b846e0b982ca0eb9d763179d5a1eb86e610c900e401918a4698fde41889121d1807e12e9d6a75e87fa3058ec69418be1284c49e73b81ee2849d252e3c0b213c82ca2e383322e28b960bea55e3ef4b8f0b28fee3fc91a646a8fd6))) (q (q (ReplayFast.packedGroup 6 0x45bcdd6465919a45b41d32d781d195bc3c272e656b094825608786d9957ca7e095655726fa195954ce8634fa53f94f919d43dd12e43d64f32d5a4f13ecd0923ec40cf0338181434d1ce434654b2d38e3e95250770b8907593ac79293a654b3508dd23bba54741c9165950cc9a2a780e2210899221e653f374917345d917194ecb5e170652f2d885c193ac326196501f476917640755a339f91b356891b1421d00a42164cf94c8e7d8fdc8de2c45c832c990e9568d1b6464467f146867b19e8a8219f50eb3a48e3e2798a9238190e9567ce9a382959b1ca8ed1565e3f639d559307f821e2aa8259563cae62ba8709562c9e63818a093fbcb623fb53f7259818544fcaea2b6913d40be52e93a93f62d4902e566821e56295962d58ab22df8f16933958e1b38f66096959e56881da07f9c8238f8e9256489e62a48b2643aca0a43a90f646d912e46491d24708e763b88d7a3b265338f8919194be4ea4fd8b360b0959593acb6240ba4d308ba39d561ce0e39f558319590371bd9036415d1b6415503b3a4902940bd58a5658b362d5958692c93f6083959e93aa4d25668ab22df8f665688e921e5902a475919a40e958240b652b020814540bd58a565a4d22d58b362ac8b7e3d995a292c93f6561a4ea5678e9240a91ca47390e6720959a0a7902e07695922798a922c98a09949e50e19550334739031562e4b20b093f5560c27e5609589947c21675f651b2cf902d354cd5293f651739fa50f9439031560e3aa560650741c918d43ed1ce43e8a4993fce4e3958be193acf1693a959693dcb562cda4f32ac8b7d93ad59a3d0959d91ac9ea91a508f424908d935c1da0a764d3563a4cf92c82be4fd64b32d882168e75c835668df23819c81929d1da437d17643763ab390869e8ea647f2a78c8e3a145c78ff85c5455cb4e1e6915591cc27245164632a589b62da502727c8b11171c70a1c385c6409644b3178cb1720d59227a9c8190de396018641705780618fdca3e21e488727a88853f4d0923f45f6f18a9f6d8f7c6568ecd19a40e639b33fa3798e2d1ce40c8655760cb5e3c18b0e0ab5d7f2d7a39d75acea63a88be1749c50285c5d1f2d78eaa3c45ccf20f8a85289c9ea2895c933038d15287c9ea287512b44b9129720c1fe2895b172138a856c4cc0e32c56db34a8dd1461cd523568be1456ce9a1c88ed1455cd423ba51472d8913f08b82ad43bcb360a7504342490411d3c7361d34fcf3f390e941dcce2118507347391c9418cb4e392876a3b9502f07f829d40acb4e39287963b950271158be1408c1fa07d8061404c846232500b46d91b1401d0ee3b4919a46e500321f90ea46d90ad3fdd19a43b4fef08ba3b13f7cb4e3a48f261d38ee646c8fcf46d91d13e0c2160964d278f791b131cc21e0964ad32b48ed12e7d12e3f34b9344a912e46848cf0878e5a1a0474f3c986733a48ed1170c2168ec45bf2d58d2516cc2860ab42ff01f82fd165caa62cf8a210bcc11a14da43507acc7231b8a85074ceaa3968f05007c2de31c8f81003cbca2f481d2177400b0069cae0029d0a94c800e0029d0a13181ea747801a72b82ca16582f273385b275d83a692c8fd646990064088672170801e94685bd19cc5960029d0a0069cae16c9d760e9a4b23f591a640182f2733800e13182ca2e7843694b9ced16cc5960069cae0b2867216c8be6305830601f9d6916cc5960bc9cce16ca4d274946731659d5a0029d0a74f87b2003a52916fdcee14ca4e916cdd5a0029d0a74f87b216581ea747801a72b863a0e79b12418459707a9d1e00688ce72b42f30029d0a0069cae0dd81ea7479d5a193800e13182ca92c8fd64698fee408832a00585b507bcc5e008cc0e32b400f75681ea1d39d1d002dd5a13181ea747801a72b82ca0039d821818c0637780221b786ee73b82e2147851a1489c827339d7e02c864e311833a3fb8ff246991aa3f5902616f800a9518305008c1ea747800e7608dde0069cae301860613182ca0bc9cee07b9cce14a852616c9d7e7208106110900e4628fde40a913e170800a00883062e8848230f9d7a9279d7507bc2f273b81ea747800e7608dde0069cae1819d5a13182ca19385ba40b915e3fe90121659c8214b9d7e3338c4607b459704180b295a84410bcc1ea747800e7608dde0069cae1819d5a13182ca147851a1489c827339d7e19380b231185ba91f8339003c01a72b85960038be62ff9d7a0bc84a293f42f3165800e75684c607a9d1e0069cae73b86ee19c9c821499cce2e4864e403918a0bc4b9375681ea74786ee131a57274f42f32e48b8a0b28ff640a832e0bc85b919cc6720069cae165800e2fd9d762ff9d7a052a49e1554673165800e2e29d5a13181ea747801a72b82ca148852a14b9cee7339c821bb864e02c81060cea43a110459775684c607a9d1e0069cae0b28cc22e585b2733864e1659d7e148852e19c9cee7209d7a1bb80b20418c1e0ce8ff246a900a10c8c3b11b8d15165c1ea7479d5a1d384c60069cae) (ReplayFast.packedGroup 6 0x5d296e238482a2468974224f8e2a347815233f9e66044814600a817d462c8d625f815233f894a46289055d4d0ce477571f94c8e75441ce9a441570344590b22928e8621e820a1a4a6a9468d43e906974a5d5974e2ac8b322de89ca5d181522c9a5965cf88422d28a8e25f89e690996e24398ff638490d299691ba254894a5d68ace3b48eca5d4872a35e971e4688eaa9609701906d74a5d5974e965973e2ac8b322de89ca5d188422d28a8e25f89e65b88e1250f974e2ac975232391a25c0821e095825a037a41a9a151a31a7820e390a5b243fd0fe46866c3083903a3928a4a47566bf382a2e98edcc12139a3b59aec6f6417d05e47166b73788e259acc21a03f66af1a78e7d9aac0de09866a721189699a8c21e098669f03a821a095661f32486ae3a248ff33fa61e23f669b14ea4099a5c0fa09466932968a82095668f026882d05acc2a20d415f057816a0184b6b0328b695d3d74e0b0943f92c943d9a2cb428fb829d9a1c6923a28e7e3268e4240b86d25c066832548192374654b392a5495b6c14a06496da25e65e742c9116979667f237897999ecc32932667708582b599ccade0a7666f2a0826199ac21609866672b38905998c21a971665f2998b11996d0724348e9234f8ee228f8951909c1da90966572018df2287665329e8979906e41a21e50032028b224008a05993e4ce282664b34a8ee1991ca5e0ab6643288a63f026883198ecdee8e166379678ec998cc9469298ee105bc16e0ad662f044814598aca820ab66272cd8aae2de6623241a61f2b38ec9986ce1228266173968f11982cf3e3a48e3e98266133aa8f056c5c0c66c5660f3508ee9291ca4639f660b34f8ee1981c93a0268835980cace3b865ff8e5814597ece9238f8ee197dc6fe2c465f30a282b997bc13601865eb023882d979ce063239595978cc1e34565df2388b1108cca7e25b422708c8225976c80a281a5d723fa5d343290f1973d0328ea4f9b3e6917996ac222018659b38fa54b3a48ee5944ccfe37364eb30a8831926e5322804e37237896938ace362eb8e29925cb362de642f2fda3818f9cb163d08e062d1a3e628264279668a09903cc6a0db63f33398d6d8eecc1620c5c830cf86890d1c34692651cf39d8a3e21d51b7235894546acd421e48eed455ce9245551a7021808e288519b08c91970308a85089c226018518b43490bd45dcf2a95250eb3ca90e9099c2e20995163392a4e9457cf2a7205153025a3f1450c62e96a42ff30282fd44ec2e29444fbf0b38fbd44dc2e290b50970e2a40d0b5c2d6425512f0e6a425424c2d2925432b0b383292dac2de8ee45bb0b585b916dc2d616d43330b383310cec2ce0ce432f0b3832d10ec2d210e44330b4843110dc2d210d44430b48441203c7f620348131fd8811205c7f620542fb0b282f90c1c2ca0c1494b2d28949282c9e62824a032798a012d1cb462da4ee72d38ee50aacb520aa4eeb2d38ee93b8cb4e3b849532d28951251cb4a251494f2d2894d0c0c2ca0c042f70b282f5417d09241750ff44b90fd42ed12e42e40274628025442d1aa442509b46a90993f6d1aa3f650cb45d90c9292d19a29251174669195440d1b644050c346d90c1441d1ce441507f41f9161444d07e45450a741f90a53ebd1163eb4fa34458fa141ed15e41e504f457904d3eed15e3ee4ba346991362e8510f4508ba1442d13a2e84ad74448ad5441d10a2b551034438ad5292d10229250ff4418a493e1d0fe29240273e18025918cc420cdc2ce0cd46632d1a461073cde6073866217665cb08582ad3bbcb4e3bb45b32d885b1165c9ea16549130b489110c7c2e20c764c30b7a4c10bcc2e20bc64070b8a4058f2cb5e8f263db2d6a3d935dc2e635d4d730b88d7120dc7fa20d41d727d81d50c5c2da0c5436b0b783690dbc2de0db445b0b884592e0cb562e04b7b2d58b792ddcb562dd43670b783650d8c2de0d8435f0b7835d28bc9ea28b4a2327a8a2128ac9ea28a48ef20088ed20bc7fa20b48331fe883125bcb5a25b4b872d58b85216c7fe216446b0b88469117c2e211744670b88465118c2e211849732d6897125acb5a25a497b2d689793c4cb5e3c44f032d78f013c2cb5e3c25caf0069cad177c2e617745e30b985e1176c2e617645d70b985d58e1c2e68e142b72d882b50abcb620ab4f072d78f053c3cb5e3c365972aba595922c2e2922506f0b7906d913c2e291365c701890220848255970cb362dfcb562ab8b7d96cce8a96c97550aecb620ae639f2d8a39d96fcae60a7484b2128a850accb620ac65bb9418e7d934cb5e93465b72ef8cad96cce0a5b865af2d688462a165ab18886327dc4fc74158fc5965cb5696565a715f8dd1968d1c2433d12e433659f43d91c132ccc1a32c659b38496e1965cb322748b79964cb32963c9ca24e45c32d585c142cd19a42c658b3a1918e472d1ce2d391ca3b965873a78b4e1df8e4a3b96583396a57f2d78d2a3c4657b1a98e423a14a072798a0595dcb562df65732108879)) (q (ReplayFast.packedGroup 6 0x1e39601a3dc79a1e494019b4e6d21b14e1792f850d377cc063778e15a3cc7721da875e52e68ef02ba8cda3acc6a0d968e737785b9a38c6420cb68df02b8335a36cf5e3d19af5a35ccce10e450f02c850ea3358131de9811a34d5ae56f878a4fe68cf31183319d7cb5e2d8a75da32c0ca1a268c702c8c420cc68c302e817da2fcc6a93068bb184861a7e968b77ec861e8c468b301ba3814e1c53a11853834e1938201868af38f8f2a3b868ab2ac82597cdc61a17b9f35a29ccd6344659b3c6a599906c8a6305808e20d41c72a3a419048c1c60488061a28ca962c78b45983ce9e983446b0468469a27cc92323964da26c58a35a68971488461810c1fe2885d2b74a9f7e7c0839272c5d2b74a837a0ea9cd174add2a0dfa041a24d172449684f2178ca9573cc8e5735cc373083a60e383be7255cc3a1383b20e09cc1a13e84e727688fa23a0ea7e6847285a688fa2384761229f25a23df4a11fa0ada22ccee9b168871dd832681a688301385d9a1fc3820be687b2a689aaa1a68770e0838e7ce536f4f48c8e4db6873a1ca8767ed84927e46877122848e8a368737cfa182125a15da1bc3820e39f3da1acf569c3686714d8361a18d88632495c1a17d8a21de94ada16c77a1dd9461a15ccee117685303c80ea018684f0e69eeda12c3f291767c352ba7c2535684764599f616b999da10c2c253d5ea37a8a8427da862279d6843187861a7aa5ea38789ea218c9f5d0c4cc260c44b6b31a8b69a0fcb2e2a8a575315cc56398683b2c68b45a0dcbb62f68e25991cbb22f58e25107c2de0b6841d28acaea9918a29a0cd4ae3909491a0bcbaa35b682b0db8e5631a8f11a09cb3e28768232b198f305489495b9d8f23408cfe5b958f363c8d065bd681f0b982e21c092ad251cace251681b201887d9fdc2b62c28a7e25e57532358d3e24197523b86417088a7f68e782720ac820608aa415a05ce2630a8a21a04cae62ba870da03cf1a3a4a80b39fa5063b868072ee8ca9a00c0920268a219ffc72e646663b1c3a63a1c063fb08882b60ac822a8fe67fb93f8f0d9fdcb3e8e7822209c8a5e08a82b2288811202680619cdc0969cd67f31de989d9fbce9a3b467eb04481819f9dd6a354cf063548f099f8cbae17567df3a791c99f6cb0624e67d70a287099f4ca5e29f88c59f3e4be0cc66eb2f28e2d87ac72687a504396190429ba67cb390a6e13f1cfc61bd42230a082220ab67c717f86559f0c5ae53d67bf5b8880d84fc47284f503709b872a3a6903540fc77a083a3aa09b903e2e782a9759e1860699d659eecf161fa67b739f91b23b667b309c829d9ebc96627667ab235894d9e9c5da1c267a32c18f0996ac22a96a503716b877a40da3a9760cf6676066df390a6dd98ac5923475d8398aa5762968a5e76050ff43f8e8598acaea2b9a62a3c1679f32398e19e6ce9a33f8ed59e5c1760ac63ab083a3a99e4c5ae1de872a879678f09d829d9e2c27e0a7641b2c8880a90667873238e898eac77a8ea67833d08b1e9b8677f390a6ed9decea63c467773428ed59dcce4238f99b19b8ce0a9b8676f3828e06641676b11c848e122a0ed9d9c47e120a16d9d8c09e30b8e1d9d7e7569d6e75a1e6878652e675b519878a5fc67579d3877e1e594699d4cc8e45d674f1e387761e494fd9d2c0a293266df3caa6dd9d1cb22282674322a888a2a14c5b3168c562a1673f2c58a099cec9a240065d32c889069748a090b4c2d211c82fd887c47e122a0bd7dbe21e9ce9f6e87e673b17f86067ea621f7fda21e8ba51cb4728b459cdcc2612f8e1d647cf563ca991d9ccd99655887966ba672f6be879655d672b2a4a7273838b2299367232a48b223838e429934a072028a059c7cb262ca9aa59c6c592163a4059c5ce0a96ece9296e8ee59c4d12a2d1670f39f8b922d1670b38f8e426696707381a64d9c0cde68e166ff1c2a4061c066fb12b9075887c5f688766f7111870d9bcc44e2f8504341091e19bbca923818b2699366eb1dfa3a996fcb0e96f66e76218e0662266e3568959d8f7ce4a8f791d59b7e5ba96166db03e86d2087a3e9909c27e9094823208820616566ab9aa88b9472d1ca44666d73818e7d976ca8e97666d342690499b3c56a3508dd19b2c12601864fb338a4f99b1c11a11866ab023a4c99a1c8022c466433849599983c78698357433d5974196cce3e39f559b3a69599960cd62154510f44390a220364273aa87095d6ce9238f8eca39d8d7a3b8575714a8d6d5d3cb422c4574b75a8f055d1cf3e5ed57433d297bd5cfc3065b8d0a63fa4a275d38a26462cf1693d4d4f3558d4e2f84a2746281fe28941630a181620ae4a275d3918a5b88b2e2ac8a222898c2a27a8b569908822051a6b68e556e35d3918a50fcb2e2ac85be2478a21462d18a50f51a346b8ec9462d7565d291a25d08b225d38ab22cd8b7a5b88a322a3973e273918a5d156e35d38ab22cd8b7a25f97565d296e238491a25d08b225d69746273973e2028cfe906ca0297489095d6d756) (ReplayFast.packedGroup 6 0x720ce5a08786d27206997059a3d947ed1fa47f8061a64d23648e8061a63c21a03b8255a62d256a608c2aa008831a61c4521118145810ca9e2c8880a383a041a60c1fe91a66eb2eaa6e9a5fce5a39385d9a5ee4d69bb69772ab89ce2de64cf2ca880a93369732958b79281cb2228141c308a81c201868bb1d4875e537680f38fa80d9e6cb2a9e6673b2a3a739996cf1e99650032a390010d5c2de0d551ab39291a9a1fcbf6a1f6767188a8b99d6c4729d967579d68ede9d551573c791559d3cf329d366372c5a635286cc2a28650633a49061a57cc52008686731aa865a25cceea25684b022a8490bfc2ca0bf513714d9135a54cb4e4575bd32a89bd19d3ce9e1d78ee59c4c6ce087a8a9967cd3e2518ee93b9ce3e3b9659319889b6449a58f45c8dd591dc9ea91d64cf381a0439338a01568ce3e568867179ac7fa2f58bb22cfa95d793de4e3d48f424d35e4f4d48f5e4fa5cd31c8a799699e11a86684768ad52db4b69a66185862a7e05a6788ca2da1879f9d4b6e2727fa860e8b652c369992c238192d9699ce0e38293c1401ce12401539f9678a094e0e712470536b2a28b263818f42401d00628253632caa62149accfe3409269499e64643a9362a5492661fe92562f59cd201782c24ee936a4f48e068c593822ad899e4be877a4c8827e3aaa7a54e0cbc22ec937b32a936e8d8536399190ea49987fa4958bce2f78bd62f08bb287c9cd23b782c24ee936a4d88f6a8de536b3408cfe49c81424e3536338492c94bbcbd62ec8e3149dd1d24028ec9499c2c24f652572cfa04143acbd62ec8e2643a9cd22f38bc22cd926649d925633f8b7e3d98d663d980560a8804a05f93624bb93ae4fb81524da536379982a68c5527701582a201290ea05f87fa2878bce2f093ea4f093b2054a4f63d993f23598d3e4d89e69499d0ea499939a965937a3d9a4f5499cb3601582a201290ea05f8bce2f092764bb92669658b7e4df8f66054939e3598d3e79a527701582a2012817e7348bce2f093924eb8152050927693d8d023d993ee359936b34f9e61499cbb22f08caa01582a201290ea05f9cd24bb936a0509266054936649b8c8e340a361499de667978d0232392654dac0560a8804a05f89d6699937e0549e4d43adcd22f08bb24da8caa4c593824e6a9724bb90e94e0cbb22f0936a32a87fa28792564fa93764f08c8e202a32e4d8ce0e4b653171fe880296450eb3cf87fa287803a01780560128b522cda58e4e093622c98a92323a3728cb8f669d38e3e43a8e76076918e9e290724c5878a966658f1fe880296369731fe88029649391495c7fa2879cd233f92564dc93be202a33238492d1495d2ee495536b2ab89ce92552ef1fe8a1e3818e0a4b052572ec8bc232a8f3e33f8b2a23c87fa2879cd22d4a37a8d8a3323d98c8e324a74e4da92563a481da1b58ecaa2a91ae087907240e92eda5bc6d62cbc5921f74a1f2a88b2e287696b1fe8bd62ec8aa22cba95da59ce068dc69631fe8bd62ec8aaaa57ce26287537b2f08bce35980560a8804a05f8bb232a9379a56ceb62c45cd32ec8bce3458142344537b4fa93f24ec93763239cd14dad36a4de915e4dc6957381a511a54c2c24f8633f8cea196361a33da53ce0e7a8a887a2e85fa88e687b7a89eb217a9e81808cc92a215f0335a8979796c3f20c55cd334f81527965cc32c6a879425dcc280890967c083a2734694b1fe87fea4ecab623161df9f4a3e984fe13e7d8499f2d789ee1ff898b396a1dd260c98a260899e4d9498b4df898a4d860432aaa041808dcc27439f4a0dfa02188dc3f692161f3a4e8f4a2f8a75e4fa61df0878a857d9df668779f8617da235877c5ea1799fa17d9df66877860e87c69473878592936693b2f893d29d7cf563cf93d99d3d39e4de880a4f2513b046913998dca8a2d165132c9a63628263e726ca5116f4cb2e2884a1b2868835418cf264184edb15d9ba13b3cece2af8ed96e8cd023735b932a6a3e54e1c12633b93856d3c83624e5b471e5878a5bf5b3f6d19b4e6e8848a6cf5b4f11d9b4d6d1dbd26d1847e6e464e79d397c5705c02a00f81456dae93a6da848a1259bf16dadb461249b696f5c09a308a4e56d4db52705848a6f55c1f7079b599d3cd3e5e657ff2d78b629d797fea51a74e1e09949a51cb5e2d897fe9d3a75e537694305595556dddc6a71084966dd66fb046a6f96c3c2e60b8871144bc2ce44b5b036c09b0d707dbe21229c1da4fc2e21198bce0185b4f11c9b4da4edc266f4848e6d369370468459a4ccc5e0d86923306840202283156d8c3eaa485b1f10385a53ddcb5e2d58f756c0db026c783a26d85b030e99b01a4bc8b203f43572f083560185b0f6d19b0e0ec9be9a4acc5e0da692704c8061a48cc5ea47c0be0da691b33284396c0c3be6c0691769582c2546691334f9845a43cc6a0d85813032835d5ffcb5e2d8a75e52398125ff690b3c698556e0db4e6f483766e0690702180fda40c0be0d968ff02f835da3ecc5e0d968f7a3d942a)))) (q (q (q (ReplayFast.packedGroup 6 0xae392da126a3920c744a31288d1d5a1ccfe3daa67a2ca88f25a1652717ea525679d9e640d998d5a1e76e38a87de5a199066278e9aa5581daa96aaba620877a8c556871f7a76e38aab8e076aa72164858aae4968661286ae8926b932a4a5125628e9a8f89616464a61d612d9e61e09849a9ccd1ea9ca2d9ae3c252aae92daae2c4b2a126b8702e8179ab6c7de094aadaab86b271a2867a39485dd99ec8f2a9556db07f92561b5825203e808ea7851031b5ab252e7c80a2688c8e2a48b5209b8e9e3b991d247591da477910242c91722e788d221d887e20f8a425b682a945dda826148c8e45d567f5aaa78659f40a7029a6796b2daea9e19ac92b5c1da9e24a4b2928ad5962ce3e3a7878a9626b832ea8bba32b6b7f3418dd5adec8b232e6b77323a30dadccbaa2eb8eb5adbc1ca1776b6b341a9f25ed6b672158a85ad2cc8ead2435f0d7836203481e9ad8cc569d06b5f8b6a1be1229fe993acaa2221a4ea6f45e1789082a67856787054a785ad6c89e4698831ad5cc2a98f51771e69175ad4c84e91d5e5f1229fed242e3120a99e5d240c9022ae8909ad3c626ab96a5f3d9aa5e95d6b4b15a9175ad1c78a1e59939ad0cc925926b0f2eb8eb6ac355cf32495cd8eec89a8ee6b3f35d8b1130ccc3224a6b3b16387dd562ca925626b37303ab1a0086b3309fab2f3aa870d98ac6d61fca62a8de6b2b0699d9d30bc2962c4471330b84a69ad8711ac9c5921fc6b2303795972a78c8e2689595ac7c07e30288124288fe60bf873e0c06b1b2ee8d11ac5c58a1f76b133b1a365ac3cb362d5a5fd10fcbaa10f6b0baac8839ac1cde23ad8baa9ad653394ca61dac0ccba7b7a2da8d89fea32486265736abf3a4aabdabfcf661f96afb12f8d1dabdce4238f9601abcce9a3a49621abbdfd60ea9d89786de1a02eaaeb8999f820ec9d2d786e2460a99e19ab9c57e5766ae3a04a789ab7e76e9179ede8b6a1beaa8eaa27fa6adb020aad7127a565ab4cc2a026a4c9ab3eab2a9f6acb3818e2a8de6ac717e86e26276ac33968f0d468ce9a44191a1856e15a89e8d9289b6abf49da599aaec4ba3476ab72d7a44e0468b123a98465aaccbae2f28d11aabd93e5c395f61cb856e85b6aab2a7a7b5aa9d59e323aa29441cb524415a7f2a48a9e69f6aa312286265bb6a9f40d9615aa6cce21176a973098e1da7fe9fe39f6a932caaa3daa3cd0a1cf8ecdaa2cc2e9366a8738fa715a9cc72aa9c6a8362787825f86a7f3078e21a9ee0f682f848a7cc6a772158979a9cc73e5cb68172cfa46ba05a469675cc9a2c8880a6756a6f05c8061a9acae22c2829da99c4c20516a3f382aa3e5666a633818e0a61f67773a6a77591bca5a91b67771cba7750accd0a24141c309ca39e0ac811207051cb3a491c9a97ca5a9846a5b396821e1b382520968ab6a946a5707faa559abce429ab6a574958b3e2aaa982a58a51a0268c2aa788e26a638bda8fb6a5302087de1a2aa4f0f6aa4b02f80fd23dd00a8f88b2a2a48e0628088f64406a471c0865e1516a4325c897a21189e19dee8a69de8d11a8fd1ae1e2907296648f723d8ec9a8ed00a4308b2a342a621945c69e9456a3737caa332aaa981a8bd1a60956a2b46c8a35a89ce069266a235f7a99e5f46a1f383a499a3cc7661d69949a2ee8f2a2e94fda86c7363828ed1421c7d64218ecda85cd469ea8f9a3736a1326c8d469ea8f9a8f967ab351a7a900bc02a00b8179a83caae27390113a1d16e3a166672afa665a82ce0a33f8ecda81c71a1c8871e5bd6a0338f8b2a3a48e0a33f8e76a7fd1b23b269fb0b8811a01860b37d3a75a82c69f784ca2da11f9fe9a7cceaa779503f5469a4265998c6673815240f62038808e0a38198b9880d8c63839a4d779c27e9bd5dc378a9dc211f9de5831e0c6841a2021baa28d831e9f283b86e283169f31bb86e687b69ef054950da7ac7fe27b8a85107cbb62f18caa10759d72a499d5a79c52a3c45ecb87f9eca182a311a78d2562aaa4eaa606663297a661a77ca4e29a8255075c21207569db8589f42125a191a75ca4e29a8259a74c3560da69cf2ed8bc69d28cae9f4655f2c0a3ee2a18bc621646870b982de1a1614f295a55d1f3c7ce85361538579d360efa2891f3c7c61ef87ce857614f853a1521f2a221853c7c21eda14da72c84e03668bb1d6a8b9232c8ca22f8c1693269c72cf8aaaa6269c302ea9bf02080fda6ed2ca4b19021a6dcf7a98469b32ad825609680fa1b669af09d82e61788bd68fb69ab0b182be55b55872a495856cbc2be0b194a96cadb2e6ca8a85a69cab649581fe2278255a68d1d241586f5954cf6e95d51032798b224404e7b38fa55128dce7a28d8e89a67c9a232390013f7ce3e2ca8e0a1cd8fdd9e1ce3e34f8eee929a7a9926cb222a4a49915ece0e2a4857a324a53f94fa61d65ada8265a9036674649b323880a675e49a3a2510709b910565cce0e2a49972675a517390a5168ea59773838b222a48a0a9c9a3e239091929e19975a66c6d209869572a4a955) (ReplayFast.packedGroup 6 0x2d482a223c8262082821a4a0813259287de162817a2759ede24290220b8924a3839849674c2da9368bb2971528332e8e2a2d488f2347a45e59292824b68d0633f97165cd90425f152836a196e6abbaae92f1c18a6a08b362ac8b7a25fa4f63d98b5623c825a094a9d6084821a17499d2a5d889e22c80f64958e2a43b8b0e97f90eaa7ea3ee2ed8bc60b68bd23448d66130858a492ab8e9498e0e7d9a70a35e9ed9492c2de49292824aba0224aa670ba53a525900ce0e94959d30628ab2096821aa6f8251062da822aca4f63d98b56900818a08d80fa03aa4e66748132164841a40859d303e80de07688f25b68e2a2d48d1e1f7858e0fc840e93796e6674aa227c0a30e8d8878e9b964e72f08bd6398a9e9937d2da4998d0633fa99e5dc418b6a0a4028ef81fa07688f25b68b362ac8b7a25fa4f63d98b560a8826229a818aa5da4de3298b2e939662b2f58bce200a959939ce2a38787de1638706939975363e8b2223c96e697f8e8ea55992a9dc975264064e723c8d1e4b69f663418cfe93964df0868a6a07e90e2a52a7d2408a38b9d28132adca5fd062cab2098821a07ea4f63d98b362de8b568e2a39290390222758132062640f2ed8bc632a418b29f8a6a97f8146adc8112062a3d98e4cbb22f08ca98e2cb2e2ac826229a81fa93d8f668e2842a387a392ac3638b4388ab2098821a29f81fa93d8f662cd8b7a2d5858e275a38a23aa4de051a9460448422903897923ac80223a9021499d96a6668c8e49958fb64498faad1a785949d99a6b28cfe382a315666c2a2ad1a732666903667c64df0868a6a2ecab7240888ea2c4640323c8b362ac8b56094a9d69a780f203e90ee2c3a5fe164841a43aa3ed7c0d912ad1ab766345a8393d8f662cd8ab22de8b5623c86ce08795929c4826238a81fa6a0827e1f7aabaab587021c382e62bf8b063ac9f02937a97603b888e2a18e5e19da40298aa52599ecd7a242662bab5858a98b8555949c59a04c90ea40864dfa70a906275aa5200f80c23978146a2689797c0c6ce1f7aad61c082e609f870e564821e9b685920fc840e9a3aa520518c3639780568ff5a839c481fa07d81da1b3959238a821e2ac82622cd8b7a25fa4f63d98b5223c9f02876ab2602f80fea5d88b29378d1ea12859a149967e6a196e63249a8159fd67e4b68cfe34197c61e29735937c2de04c858a4088bc20d961db1b387dd641ce06644567f6418a92383a7468f89192987967e33faaf294459075a49aca32486ae382a269612d84a5a48a9e1ab990688ba0d61baa1d97c0cab29c481f608786ce0989f021f7638b09ea3ee05e9edd7c0c3daac95edf2f087fe2f388027c05a8757895d645795e55a4d68e5a4aa925845a838c382a6795564b3238c9259296564579659674cc8e9e798d245798dd641d9eea8099f1612da82674aa926a156872ed8bc632b5267a2da241106cbb62f182de0b68caa10644a3128a67a38a92666419ade64696862a48e0e07681fa9d1a3e2464a61e5a686d661287f1641ce2a23ca76e33fa62a8deaab27b781da07ea4de1f986921b3a3867db99069df9881885c6a6620526799e8e2a128a2166b7991a6bd8e0e38f926607681fa9ca86921ab87f26129699885ce2a23ca76e33fa62a8deaab21f986921b3a70a7b781da07ea3869bba4de7db99057b7e2ea7b9aaba9cda1cead39ff57b4ca929935a8f00a8145499c4a299e8e2a6b7991a383a2ea38f9ee6499861217e86ce56199a2463820e1e5a389679c112ae144a399e84a26b78a9238a991a3838f6a5a181da07ea7468f89192987969a1b587de612c8f2164858e34797b66168d06053a62e7995687646a67a6b788f2a9699a2390820e1a79586463919e40c917226ca3aa67ea78a563aada16a86d6195969a1e38c9215f985aada8dd5499ce3e646a67a38a9ade4998ab638f8e0e2a4825203e825a5a6820a08786ae66895869c9a23a1e5a525499dade6468e0e38a88f29a39a8e202a0428aa86127b444a399e88f212886d61b387da38aa76e499827e3da8cfe3aaa4261c39686090a386aacab2a86f56879db8e2a5a184ae12998495a1e76e38a8d1eab7a1be7b7a2da025aaa1499e67a128a76e1f686ce1b586922ca88f23da8cfe49981da5a199066208a92390a7055a1eb9267952671b586ce38aa76e5a1813204ea8ca885824e499827607585d6aac984b86f9ede8b6ab4e7fa526738aa76ea3285d2499a7f2612a77a922a9baa638062a748bb6a298545a6ee9c203f80be150584b9db82a2ae1aa82612ab920a99e32ab19e0da32eafa936a3167b7a2da2ebaac6175a219885e2160b985d21758042017aab29718ab6ac06217499a7f2885a77b7b7a2daab1a219885e6929de8bb6303a6620958ab6a27a2ce7b6aac688567f38619ece7eea206180aae55a1cd1eaabaa729fca31523dcb5209b8e9a23d44a399e88f238aa76e3da8cfe5a1827e1f78eaa1c384a28c582a67998126147ab965f8878e620821ea968e5aa32a9b9ae5c4a2)) (q (ReplayFast.packedGroup 6 0x4648fc240c900aaa38a26a7c9822053878e0aa8ad219547133aa8b5e09f8ab627a92562cf81fea60882230a843e389a4fe37981d61c481326a18062086a4751c4c8f297f46730628e8a6579a5662f9036671827e1a78e0a0838e422698ab62ca9a5a3dc879640ea716aaf91d24758a92342900a8ec9a46289867219581fea6085aa17e85f61c49e853a2c18a62f821e2698ab60628e8a67191063de81d1441c18a4419a462a48e2a2698ab60878e8a6719a563828b2a6968f7238f8e929b696361aba27e9c1aa86a0295a2189879a34a873e7fd982228984b2129aa45441c18a2698ab60878e8a6719256a608c2a9ad8e2637990513a2da563828b2aa8f959a69691ae2d78e5a4348e8a6918e2a27991062359a3a96b8f7a71c4e8b27aa47696b883e2619a39269c18a62f818a6858a9e69588f238289a658da1526578e421a7a4cea719a45269c9a62a786ae0388c9a6758e8a691919e49590b6a0661530629a563829a162698b2a23ca152691a2132028c8e47361ff3969d1d854cb3e2aa81fea7891a609760432c4811e99851cf2a791cd097c21e1b4825d7d9d0327d960239db8e0e6b75f674639585261c8d60548985415ce3e09b878a3a7a58a3b991d247590564458e7618585f21bd5f032ab89ce2dd51cf28090f28f890b646491cd7b2d116799cc9228d5e1b33d88ed291d11629149872618949759d1c243389055f7ce0a38197dd6b2caae21189ce22f5a871ffa4b5641ce0a6415a83430900a9885977607997660a59d3a7c8a2566dc9b215aaa15669c8ca666c09a22f59772c88cfe3818e7ea7f9192430a66565ccb362a8caa2a00a4e965acaae2cda551644c9ce2118aae9aaaa0d63ed11642c8e8a9958875637c9b23418905634d9c2a8999b5625c4727ea584b1cf872e624571790882655a4c6a29bb568f39086a239f567f3038ca9592cb2a9dd52671dc8766669524b3818ed145dce563c4515f2cf8e292b4c5fa2b444e72e984e52f1e23a1899f89128de6aa00a3ed062c4a293d8f662cd8ab22de8b560a888f26a0818a1a486d61f6aa562f1827e9e2a63a07681f607e823a09082e2046a4e6971915ea5da986061a9ca0d789f22bfa7a5457cb5223c8cba4579a86275a98695988561299096032a8660d78afa25e515f2d4964a32e8e2a25f88f259fa9869be915e5a39aea15f9175457ccfe382a3612f1c8f293d818aa958e2a1f686d61a49a822cd8ab22de897e3d98b522f181da8ef8242492a9764999a8663e8c922a4984a33fa6eea55915e3908e9a652526723c967e949ab36499567f2a48b22383a72a282a532abd52675a4999a6b28c92382a311492ce2a2d48cba592924a59f8a92612aa2645798e1492cb52592924a5a4999a854a1fe17fa311492cb52a87997245799752f1c8f293d818aa958e2a1f686d61a49a822cd8ab22de897e3d982a243b827a499a98ea5d817e4928c7a5a188b2acd97528fb813a5c596e663e8a926128e062f157179008a3646490c240298962f19d663419715625ccfe4d8524b2aca98e43b827a09d8b0e2c0924a020809a625524b2cd8b5643aa5fe018a9fa2ed82da49258979f48255499c8f293d818aa958e2a1b586923d98cba49995ce59f8a926128e06a89a312625878a638584b64aa58a629567f64498d26268a9e962526793d8f666a0818a1a488f2a9586d632e90ee09d85d238a967e3839266a87813a02599723478cfeac0526793d8f666a0818a23caa5638a90ee09d85d21b58cba1a4967e3838b362ac8b7a2758b0e2c28b021f68b5643aa5fe499823e03fa9c2030897a2a18c6238e9e1a3988bae936a042ac08cfe65c567f65a999a3239ec9499d0ee09e82762ac8256086a662674a9fa2ed924b2f48b9f34484c1062c8f20628b369e281fa09f9a822e787dd2f1e1be0669e652e7ead698e418b6a08b362ac8b7a25fa4f63d98b560a888f20628bc607681f607f81fa8ef8e2a2e7a976499823603b88b293987deaae967e04c858a018817e1c182da49292da900a67a7d9567f38a8b5223ca45e59f9a865b98c927b69c564a0c1ea0da52672cd8b9e2f181fa07f818a93d8f662ac8b5623c8262a73821a4a09752971813291792655d4cbb22f08cad499c8f293d818a2d58b362ac8f662f18b9e09881fea739282acd9a8229aa97638a81fa0768b7a25f975293d8f664b692663418cfe5c5db465f152830868a6a07e81fea52a7d28e2a5c5499cab2098821a2cd8b7a25fa4f63d992da43a8d0633fa5c69dc9aca04ca72a1a797152e7cbc607f8e2a6a0a3be07e81da062a4f63d98b362ac8b7a2d482a223c8cba4a0984a04c964a1f7858a27580feae180be242aaba12c8b525928e2a4999a867b68cfe64a98a61e28b9d499ce0e4994b9f64a990e6298b9e6375edb7f5a2660dea089786eab23988ba6ac6584b0378cba38a8b5223c8d1e917964a93780fe6a196e67869f028c3a362884863a9b9528393d8f660628bc607f81fa32e8e2a6a0a3be0768b362ac8b7a) (ReplayFast.packedGroup 6 0x979ca8e97968672a6a8699b0cb4e9b0574b3969749734cb2a73466539948f0d992c83e28fa64a25e59eb38499e9610c15205398418c0e3028bf8d7a8be681b0f785a1964cc96964680b30689299fcceca1858ed59f4ce923b5659f27d89f21764eef3bb8a3e96767b73d29a5d9eada623c89a5d9e9cf363d299299e7cf4a3cd9af99e1c8dea9d4a1b3238a199decc623984d0b0258d099ddceaa09f8b5e1c39716a228a66747673366e959e62c672737caa3288067172c7959d9a1ce0e5fa5e6727ba6851acc6b27994c673198d6d9c3c726673670b46680fd25cc8de25c6707383a6ad9b9cd263b566d7a989996383988956cc8de56c8979783ce9a3409e0d8e2e38a61c66ab0508a2599ecaa622e63f72d6a3f599be2c23b1a351999c166a9b66572438b11993c576adf66233818e75975c8de271a6a5409cbe28ff902596bcc9257f52b74ad92ba8fb5d7775d9fc20dfa07995fcc8e964571f5c78a0995ece0e195643729a821a90d48532148a85954c1fe094653f296a66d634cc9295e50e390390e1286c0de21e40a30288a191d9c76663465330629665949c09e9175f673909f668ea65172a48e0e94564ff1dca8f193ae89237464e70e2a8ed937cd4e3c464d70b982e21c064cf4638e7592dcf86464900aa82649b382a6ad91fcd462a850ff39090fd91dcbba3456423475911639d584b6128a25581c6ae581640366e9036654638b567992d884da8244761539668fce56260432c99005417d05e3b560232f48d15590c73e5905e0f1cb8ed5733c0ba0185c732a4a6d568ece0619548ff2ca88fd675cd2a44159c3140844165dc91e9a35847054984563ecbb201858d31db97f14d8d0c24029361607cc0a0c1581734aa1fd590cd023b3563303281790cfc33e58bce5a1a2562709fa519562cb2656256073268a35206c81a49555b32988b11568ca9e323884227990fd565cb26aa9516f3248c8e59051072cc89caa5c8e35435c9ca2de4f9b2ac8b7920ace2a2c18ae69ad882a307893939fcb1e2b4ca9a9c34aa33748f9a2544a471028cb9257cb5e396821e747895e2a1488728e8a4519ccc8e2a7911663e8a3e91f4657268903d062c65606281fe23c8b362a88ab207f88f24958b362de888630aab5a1fe89ea2088ab2095821a2cd8b562b4418b0af8672195818a39f99c262e8ab2693a2022ca9036566995a47091ba08790ba4458f8658ca6da1b49a12ac882613e1c6ae7994e7f06282be19c98ba38aa2020af818a19c9a4e1958ab22cd8b7a25fa4f60a88f866568e421a790d66848a9e39f9192467aa3a45c8f6e2898c8e33fa9f2375856a65d50d76938b2a2cda9769549a3633fa9ee23599b6607a9f228998de968aa8d3e1c2be19c818a69386562ac8b362dea4f62d588f20878f866848f6e2758e5a3238cfe747895e2598d562a1890a59f9c613e1c21e2ac8b362de8b569b6a55258c88f6396857e3249bf69d0a1b12b4e6b63898bda8fba041280d256a7881fe023825123dc5a2a7c85a51c4cc8ead0467319c865693d818a3db467327e818a0afa20223d86720af86562c889e62ac8b362de897e062898633f903e1c48a021a7989262b91a2a5d88d662d4a032c889e664b994e468a97623599551c4c6562ac8b362de897e06282be19c88f640f898633f8b222a489e62d4916e46490d62b48e421a7820e1c48e7662b8f865728c7aa5d883e03e88c662d8806235a5d62804ad31a4987265386ae2b495ed40fcb228844ad33aa8ab22de897ea5d80fa655a3ea05488d62538a8295f4987631869e65948f719c82be1958b222a489fa2798ab22cd8b7a0628e2a23da49a33f89863a691a2a7f88d63909956273994d261e49a33f89862c88a9227e86562cd8ab206282a264b98d26248e42a5da64ea5ea7b666f81da09e827617e8152a63817e1749e0d261c6562cd818a09f916ea5e90d628f8e42653a976261995523dc6720af86562c88a922ac8b362de897e06282a2659a49a3909a1e39fa9764639192690903e43490c205488d69ea98de674982919cc2be1958b222a489fa2ac8b362de897e062821e88086721a4825a09881da0378a0a43ca3e242d90ca46488f633fa666a5548f763186ae565963e9b69a1d19cc18a27e86560afa2020878b222798ab22cd8b7a25f8ad29268cfe568867223d8e9a4689192a5588d628d81da324825a1b4910519cccfe2a489fa63498929b6867258155a39268e5a3aa916e3c4919245a8d2a28da3e63b68c9215a8a26a7c98169b695b145bc27e2a4a3e2935a7452b4c9fa8808e5a0878a922ac8b7a25f8b56631a49a687a6daa5d963e6908ad298781522358d2a463a6164348afe7338949441d626a5d962d3f0c736a8246570af8655280ca922c88a013a2e0229db9919212ce5e2124d0b129a5652b4cc9215fa53d269c46e97f4713390857e32486a63a1467315fa61e324916d195c18a3a2995e0838e422699a562ca934a4d198be382869e40d99c619c871269195869ca918e))) (q (q (ReplayFast.packedGroup 6 0xa2e8f665b540cf2aca5762de897e5b3a59627296ba5b08a9e323884221e90aa41c96d25b3a60a5b58f660338f322894e7b39e96d60338f330af942d39ee6da5ae8a9e0878ab21b4825a07682620378f32160a83e26f8c8e5b1a99e5af8b322de89ca5b096ae1aa8e79a15c1d2117a8563c06aa7aa9a3a78e9a2b235ea2b5aa9e2ba8b28da68b5675baa9a76a9d6a09daa9df3a7e7847a7c66aa388f9faa0dea065aa4c18a60e6a83ac4a371497c3aa0e49ef5450e0560de9f952f1d25e4508bc57d7c62a7d76a7717fa8f1a9cea7217c861e7d86a737dc86068746a573cf9859a6bce5a2338d763c169a32d78e5a2a18afe3c1697b34fa97a98268db34f899a3a4a3e645991b7434907246d8a3e3b8683b3cd8e3ea6b467f1f6867d977cb360a781c302481c1435cb324354d27349a83944fc5aea68a58516ce5de2f841232ac812299d40cf2ac822e2d58e5a451913e99d85b22c08b7a2a1896203340d70358365048c1220ab66bb39090613b4ce9a9ae8ed1925cab2925660398091199eac21a03ba3e99cfe2de7ea848283d43473a48f1e3b8428f9358eaa396870e0d1828d443c7f64435b1714ba7ae2598b729fa87062758efa6c5650b9428fbd7aac532317a4c123ec8fa21a880d2e1cab22e15ea7297866a0075e779eaa8da3d58f2a696401f007836a0348a85793de4e4d293da3d193d142fc8a642f4e7f39f8f4a6158f466084e7f618985a3d79829385ce160c0460b3d08e7d17ec5fa9cf9ea618a85f67aa45fb79d85fa7e9860a7d845fb17e862e7da5e7779d9e7e17f9e817a9e73e7a986067b0673f18c8626180a1f59b0c0ba986e4b205f568b22a8cb959acc0618c80760c056532fd8301508c37a0c050c70cc801210e50bf3058cb522fcab66a1806203b88bd073c1cea9596953bbc1da9cf490341c90d234fa6020a98eed073cab25a88b3693c8b7a92c8f1625f94220af963a0738f665a296a62798b26240966a96589ca594967a2108a8e0548d3e980a6c243995fa9c495de076a619240d6a22cda4f292c94220af963a3d996a6073968a2c98ab22de897e3c58cfea9c967aa5d9652202890242f90c641c8ff640e8a0657e81da9c46a7333f81522358d3e980aa6f42f89059acc25a9ac8251073d256073a4b250882c25a5891e16f41cfa8c925630a81fe2cf8aaaa959696a9185bead68256087821607395fa50895de58996a29e49619a95e4b2a94c2c25086a47a8c925630a81fe2cf8aaa094ab5a16f519b2d78e5a4666537120a535a8fdb2e52682c262f6a37754886e8ab6a2f015803a0516a2701480360516a2301f8fda42682fe341880d9eae7aa3ce8f626bc68db3cca8d99eae7aa6946a1f3aa8f69a85d5e257795e6a5495d5a83d66e59a9662a549671a82e17617ea149a80cf3e66869eb3d5a9e9a7fd42633f9411a7bcf4a55d69eb3d296a1a74d57a3c89575337ccae34488c63378cda29b8b11a6ecf42a6e52fb4c892fa4f493da4b2903648b69cf0d783623179b01a71e48e9368c1a23164b7382a4b5a6ece0a39f601b159a019a6bca9a32386622e48e75a63d1c244aa635048c26209680ba021812163ec2da63ea4d9a61c08a0c66983a60a1b6363a1a5a60cd9e364a345080caaa080aa2d175cde6175697b9298951a5cc26e083877a0aa695b2fc912ea53c80ea52d09a3fc683f3b7a83ea2e8f6da38c386a38694733c8465a3ce8f27daa1f6183a1e1a3ce8f27e985ea88e68f317985f67e268cb0b094dd87ac5ae87a67832d882727996603434907225365071b39591145c3261455eb302c84de0cc5e7b79e860a7e2465b3928659117ccf21174e3327a89f238c494f254894e28fa6017abceaa3c0568f30484e632d443733384fe10d526321b880d10cc10610c525f7ab9eb218a9e7933dccf611850632a6a7810a1c2621f780be0f683650a0cf3e0af942e3818a920a096b63fba53a5ac96d65a3a50641842832a48e062c98f3e0af942e498925e45691ae47091ba41c90f6445a74e56286b25a396d6076902e5ac8e5a45186d20d182820a1825203c8061730cf3e28982be50b96be2ca8cfe73096c6381a8ca464900a4568eca5ad8e9294e96d5730d6bea3c96b2a8d8e4228986a233f8f3e0af942e73096caa0f8f6e94e96b61c887521609085a3cd6be33f8b2a3478f3e28982be50b8fee5ab96b61aa87365678e0a88c91ba1b491161ac902da32cf3e3818a925a386561ac96b25aea6da40b68bb5b396d23c78e922d38ab238fa8ba5b185be25fa8ca96589ca5ae96c23238d3e9828842475a6322b19701a32d6d23c78b665af818a92c942da2ed6d22c98ab2381a9522a481da9c496b2a2e942e94b82165ad825a1a4a6dda2ece3e3c7879640eaabe4758cfe44596be39da59632396b99bfc27e04d81429bf68b705ca785a26c0460148179783cb1e3d29e0da24c27ea6b64ff93fa8b9734cf4e734673f2a2a73d69fca9a69f4a072a38a05a1acab6a6357032a797015d6cf1a5d66683266a681) (ReplayFast.packedGroup 6 0x1f19bf603da4962d790ee07e81f61658b12080828209845978558d7686188ce165519b2aca4f63d980f638a8b363bc86d23cc86926fd8f169258b662d7a17643b81da08ea39e86187b646692ae6979966693951a7d9818a6739a2e3aaa6554abcf161cf872a289814217992ae54599ca658878ea7c98254abd1f29bb8e3a3909d1e64b51f3688818a543519b61c98c662ea77e6304f332ac827209f82760a585d29a79e9e85da14aa828f32465a9fa8fba0ba1ba92ad465c13aa8182be5254f3309f92b6631813a6124ef3012805e2f5803a26785da3cca1563bc82720a59e9ea8291f60af92b53bcc8021ff9bf63bc823a0a74f333cc87be8614f334ae934e1a792e9337ce126a948ef1d594ad079c1e652c484b4b088ed1d9c7561d6d492a0c94b252b969252947571d59576384955d1d5ce0a38395611c4c76632f46731d6867252e875651946731d4876251a45e72d78ef68e586722c441bf00d803a02688c630d89d675aa4dd03dc0f693d8f662ac8b369258b5e95a81fa07d81fe38a81be1b682620a5820235d87ce3eda15685da186165e14a179863a61c420329a9e662398b122ed82da0b88bd22438d12130a5fd06fcab293d8f6603da56a07d81fa06f82da9178202a7181326a1420393d8f662ac80f695a81fa06fa45e0c681fe38a81f6925813263e829605091462758856080898906fe4f606f8ab203d8f6695a81fe07da49638a859632e8f162cd8b662d78296451871286ca1767d59d1632f83b207395ce06285f6255a14a243ab3d1c4d14632e8f663ed884a1c49f4a0af8cbd1c4c62a85a9d020ec81ce3838711212cf663ed914632e8f32573a16a1eda17d165ccba6fd9bce6d09b0a6f9862a57383b257741bf2aca4f63d980f695a81fe38a81fa2cda496965829645181be6fd9bce6d08fb618a82be52c94ae079ce0652941bf2678e5a0878b5e262884a9d0888221381be01481328e58d1e30d9d6906fe5c60518bb60b88cde13040f706f81da43b8ab206f81da92581e6227859638a80f603b888e93d8f662d78b022c3827a09c827e09d98fa262a9b21b685d246592b60af916d465c1da7a89f361809e7945bd1f247d85fd262cb5e262508b0869195255d16e0738c9669b4767062916d1d6c75a1d941e7a70808292580fe08682b606f81da2aca6b293dab7a3d981e61b68e2a46682036f9908a6fd41bf925a4f6ade8f665ae81be08081e638a95920208fb603f821a0ad895609087cd255c9567a5559308096ba06fa496adea1b27a782360ad8cbe0a9a185080e49693dab7a3d980ee03d889e495820209e827663e827238a82967a59e9e79c9e8e3ed862a0af93fe32494ad080cab2925889e495888e5ae81be93d8f662cd90ee38a8236090959208087ce3ed42032d79bf68558ef22a18b063968efa861820287182a61ef851251b56bb925a9c227391a5564c2368e751a7044a6c1422ccbe35cc2be3ed495732f82a67a4485b2e9a475080cf121548c6ea4741bf080a4f63d98ab22cd8b5e06f9e063568d623be8ef677d885a2559e6a07f8256a008d71255e4f63d99df638a9e0a2558fb78809a5e6928e12630485b6c9a4962ac885a2a1823e77b87be08d9daa0798e2a782862288098c135cc21208685fea7e82de150485b22380c221645ff2cd88e5079cb369258ab249591a6227891ea7841bf08084c693d8f662ac8b3692585fe7828e2a27e925607fa81630a8de677a81be247ab5906fddaa06f9c7a95a825201a83720798fb63eea4423f8a8ee77383e60f29dfe76c8bf6180830117fe4f63d985fe9c99df6255c7b677c45ff93d8f6617f82163cc821693d8f665648df2a8ca4f63d98e12692873677c48ef4ef92d238493e917fe4f63d982b637caa3242242036c9a4f63d98ab22cda4962d7820209fa53a3aa895e2c49df2946829e6c39e66047890e38a81fa07da4367828d723cc85fe77aa386a5f8bca2a1895623b4d739c987b677d420393d8f662ac8b369258b5e35c8e5a08056af3818e0a529508b3cc908a564d5760af9a5d422ce1269282be5574f336308e7b0af94ad1dbd7de9a19851080c21e0ad9b2677d820238a9e0a1db8e7a880982539ece7a5f7980a1d6948539ed80e1d694891dbce7a1db875653e94f638194ed39ee20239e4203087a9a656481fe08086d29c2825539ed5161e099c935ce4f63d98ab22cd9df699d9df21ed8f3235c81f607f85d238a9dea78286e217fa2026284d7377d9b260a78b0e0458e7a77384ee1429dda35c9e053ccd80251b877a5fd4e7b2d7a82a9a7835d319c6ee13b864e5fc495f2d7821e396a1fe2578a863398c6523ac2be51848e7084a43519ccce625688ed0a0c1f607e824203e80ea106806223a88e627540cf5b296ce2cd80ce5ac8ab295d8f3228986a23c58b7a25f96d23db9cc20a082be96596c650b96ba19ca53a160908a5ad87221d487d5033cb365b38ab295d8f3228996ae96580ce5ae8e7a038902d5abcab295d8f325b39cc25b44f33)) (q (ReplayFast.packedGroup 6 0x2c88cfe5249d663f0420b085a49693d8f162d9818a25f8b3608295625538cfe2ca88d624194a643291be3f0420b39086a2085820a0ac94b29ca9586076918e40ca3ae9e294f90accb2233f9c723819a82464427b1cd82b292d9086513941a1d8858651f415753394c25368e0640f40f703ca49693d8f663c58b362d98b5e179815696589ce09e828203d9a2a6979a3e692a71e33f88d6279a78a67291a254582720859146a6c40f72d98ab293da4962cd8f6603c815696589ce09e85e63c58e2a1f3818a03da9b208594be52691f22a4951a2ca8e421a7a6e29e294e103dcf162d7821e396a6da095ab7a223a4b22a180f63249c5d1f3cab238a81562d9a4f69258b363d980f296589ce09e85e63c598b268b9a222a48b261f39952087a6da095ab7a58aa4b232491a624295051f3ce421a7a6e29e299b909ec5e6156897e3c581da07f827a1f3886262c9a2e6888c922a4958a58aa3e29b691929ab9951218c18a21898c65469a4e09c914665989869c848630628876235886121dd50a68d8cfe94ea9563a699bd218e4b247c8cfe2a4a5d11f3c1fe07685e66309a2a6979a3e692a71e23582b228987ce56699ca94ea9f25459842a8498251f3c8d646b91c243490f62828a3263ca4b254542b3aa3a5a20ac427b07f85e6156897e3c5a4b209e9a2a6979a3e5459a4a9c78cfe23581522798dd666d91a245a9826672aa3a674427b07f81da47c8a9209e818a9d1951a43c8cfe963427b2a498b268b8b26562971e8f88e424649952987a6da58a41572aca4f63d985e603c855a925897e3c58b362d9815692c827a21d8c8e1f38a9e07681fe47c903e68b8b26562971e43c8ff6390917246e995237498169cc47cf2ac8b3693d8f163d9a49625f827a2d9887632385e603c87ce38a91f22798a9240f9a2e5418b262d491ce2218862037a5e646ea78a9cc48637648252095a56a09788621a4820a43f9951221ccba102840e0944877682818a54047cf2d7828109ec5e668a9a5e6868cfe071a98a69241572aca4f63d985e603c8f162cda4962d789ca05598c26979a1a0a09a4a2c98a8e09e81da2828ff646e87cd09ec27a1bdc2560968406152427b087a78a09e45e737caa323ed427b6589a3e69798c26728e9a1ca85ae92c9516054877aa5c826e3f1415793d8f6692589ca03c8b5e09e897e05585e617fc14216745e7720854b05085a5107c21e1a28262096841b02fa905055e7263c5815663199666879a4221086f692c9519055c55a3c5841a61c994e6558c8e21081565fd854a1078e3a2218e75107c55a2108c8e2a88d2a61c8f127478e8e64b841e179960628da57221d95ee1a480de2018586094925628981da6568d02a55454b052815299d94bd055c15691f441f464919e40290b68e288762c988064959959106c55a390894a62b98b63238e7646790b645ca5423758dd25728d023518a2616197cd09eca922a7828268440f3106827a03ca49625fa4f63d98f162d9a596273a4b2152841e062950a526951a235857615a8cfe2ca8a2651ba9f25389d66567441b09e80f293d8f6617f8419252e6ae221d19240287cf590a6a91bdcb4a390820e9ab918e434a82243e45ff050857628945e742a90ae434900a2528aba567454b63095166979a3e15d856a15f8152289982658ea9f272099ca6588e9a1ca826ea5c877a16b8fc5106c27a03ca4f63d98f1692c841a6309a2a5459a5e15d856a15f8cfe2ca8a26609963aa7c9c8267299623a6872a09b877a16b905e1bd441b93d827a03c8f66106841f62c9a2e15f950615d856a58a8a266069c82a7ca401106cb6693d8f6609e80f23c5818a526951a540857615a857e95e8b2a2a78a2651b940a543a9f2720aa4653894be1a4a7c909ec58203c42033a68e0a1cd86aa16b8e420808ac2a86a6e246b8a3a973420339086f6560888641640f7502963a062962903cc0f22d78282080a4f63d980f60768fb63c5a4b21f386d235c876503ccab22d78282080884a93d8f663ed80f62cda4969a7841a095825a03c80fa0fe84120f886d217985fe10789ca051827a0a7441f0ad8b5e275813610790ee09f8276957a93e19c8efa15245ff925811205189ca98645e72ac841a09680f609583e203e80f29a78b5e0a082022128b36925813205089d69e285e6259829e09c827605ea9fa15145e710682b603d8ab209580fa925a4f605089d62d78282080825a1b483e210483fa3d98fb6107a58219c441f7a49f3e85f82be18ca411106cb361068b0e0a7441b084821e0858a8229a80f62d78282080884a93d8f663ed8e2a2cda496106813a04f8d1e10785e63c445970639d11107c13e025813a09f85d217e96e6465a16d106c2122aca69e2cda9fa2398bb60b68bd2165841a08f841d165ca6a2cda3969658b9e05142832cda4962ac925679a81fea8ca802a05891ead58bda37885fea69420303da4f63d98ab22cd8e2a3bc919a080829631c8f31080cab238a919a855a4f62cd8f663bca176) (ReplayFast.packedGroup 5 0x7f8e2a0768586720a3be1d9875a1aa892604d890e0828b1207e9c0270c83ee17d9b6d09ec27e05088f61679c8209e833f3aa8a669679d1e148871509ec27e3aa8b5e99541fb07d81fa89c826203a9022a648d0247a420b07e823a08d90e2998415706f815603ca4f63d98f162ac8b369258b5e09e820a23d828294e95465288e0a09f8e2a54e833e5318e422b5a6ed0cfc21e1b4833e704895d082c27a2d78282082427b06f815603d86aa19c420b08281be055857a09e867392c94a115ec1be055a4b2539427b06f815693d8f1609ea4b2382953a565952109ece0a06f815693d8f1692c953a2a48b26990a6e246e8e4244594c63e1a6da504420b06f815692c954506fc2be03d4167486921697b41572d7828293d8f162d9818a23c80f603ca4963d98ab22cd820a273827a38a815632ea4b25ab8cbe06f81fa20b816506fd6ae23ca56a97a81678cb8166527880a52941671cda2cd055ce2a156897e3c581661678686221a78a1ac87ce087821205581be17486721a8857a0fb96ae8c4a2067ee8602904457b890857a89247cf095840609646b30858f8210182551a1c55a25f8f16076868692c81bf05586a206f468707d81fa0878e5a26786d21a1826203aa925179c9f217741bf18d8e421d9875a9bb873651f8cfe1d89085059ce2a2ca88f225fa4b2720815633f86a23908166076a6ee1d687665498736aaa41671618d1e358a4b222185e60fb84069a48166853897a2c18f11059e692358896205985263c48c760518ea206f45e7899a27215ece0a904427b925820a273a4f63c58b660628f1692c9532558a57a52c420b93d8f162d9818a23c80f63d9a496275820a15e86361a88e4209ea9b2179a4b255845e70768f161ac85e509ee4f692580f63c5857a39086a225f82b293da4963d980f203d8f162d9818a082857a23c89d625f8636a6c81da09e86b392c876509ecb2a33f86a2156a4b255394a62358279179cb227b4457b93d80f623ca4962758f162d9818a15e85e692c94ce9b694a6506873692d45e7558a4d2665457b2aca4f603d820a23ca4962758f162d9818a2c885e6218a4b23838a9225f8f162d794da396a6da509857a1ac8d2a4648f128f88afe2828a8607687cd218d4b209c914662245e792c8e0633fa4f63d980f203d88f292589d63c58b660628e2a1798736aaea2d91f3c88e85345e7524a6da23d93fe52586b246c9cd1082e49693d8f162d9818a25f8216087820a53294ce53688d6))))) (q (q (ReplayFast.packedGroup 4 0xa62952e071955d1a1d542925897e1618cbe27395520a0c8d6241420b347828238a820919cc736156827e94e954233f8b2a3b391c246f91c64339172423a3e634aa1fe53586961f58762521a9f20cf945623498dd09ac1be17f857a055a4f63c58b369258b5e274827aa8c826a09fa53a050829e54b955e51581da2a38b264e7964109acb5e2ac827aa8ca49627481be03d85fe15e815603ca4f63d98b3609a8b2692c955d09ac7363c5a4b254b955e53d8a8e3a6900607686f60a7821e09aa7c253587523b445ff05580f60afa4b255d457b37caa3205580f692c82be23b454b1c8871a64841fb07e98a10cfcb5e3aa833e2c441fb67a99fd011c0460148181055cb5e06f81fa09c827aa8c81e6055427b0a08e29059c16652c872252541671c6873653e415707e827609c8b0e925815627481be03d80f293d8f662ac8b5e050813e0a585a61bda69e221816645b8c8e09ea2cd07ee4f69258b363d980f203d81be0558f160a781da07f8e2a07e8ef692c81e617f814224985a6720875a1aa827a88e840a082427b1cc8736516420b8b6a2e235ea2cd07ecab293da4962cd8f6603c81560a780f606f89d209e85fe3c581fa15241e71d581e507ee4b22d79e66) (ReplayFast.packedGroup 1 0x15e80f617f873609a8b363c5815606f8672550855a53da79a46f91728f98d2a33fa49625f8dd631e820a47090ce2ca86865218d4655489ce)) (ReplayFast.packedGroup 0 0x157324a5a503cc15603c80f692c8e7903ce4b22d78ab293d80f2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(3,31590016667),(6,14315832778760),(7,2273100658525699920039),(8,31870799016),(9,7154040715702963204),(11,23395376773),(17,27694548623),(40,32935873173),(41,28507736741),(51,11980299590700),(53,15832234676391),(60,130785),(61,66961984),(72,7929840037084822),(74,4511425704497862283),(85,12956661290934313),(87,3500961729889246852),(88,27824827531),(89,12803046144542),(90,16864778488452),(91,27824827527),(97,27694546063),(98,8812358572575),(111,66961951),(112,26080788117),(115,44101672),(116,34426681015),(117,23931201683),(121,14589767248414),(122,8142874722520726),(123,31870767271),(126,14593525082682),(128,1182847682315222281781),(136,81555),(137,6838365632402564),(140,14321487261326),(148,48310408),(151,14868013197448),(153,4006951485453719178),(158,64340702),(160,11688645606022733),(161,4150924769152814742),(163,2355461254855378162308),(164,23395376774),(170,10066995192540174),(171,41759894),(172,1182847685960447072824),(173,41757838),(174,21381065870),(180,10278584881795109),(181,10770410850248213),(188,32123213479),(189,10277415978813956),(190,10280715588489253),(191,20075359784997),(192,10280715587439108),(193,10280715588487684),(195,44124717),(196,31854776485),(197,15691170269828),(198,31316855428),(199,16104159270543),(202,10347922430381574),(203,10351222040580135),(204,10351220965264902),(205,10351222039006726),(206,10351222040579590),(207,2355930157188232076954),(209,26267918593134),(213,8139638313653380),(214,586227236880576253176386692),(215,4006810749039628455),(216,15829952975015),(217,15828877659782),(218,15829951401606),(219,15829952974470),(262,13766487779977),(263,8670225832701608),(268,10488934797694479),(269,10492579215333419),(270,10492233332577802),(271,125675),(272,10492234943714826),(278,12805221734026),(279,17273598859435),(280,16103756617354),(281,16105367230090),(282,31455796395),(296,7755433897440902),(313,125671),(323,20218434833935),(325,2787442124183280833038),(338,16123198011),(357,8315624722817039),(364,310071218169265385156247110810),(365,10770410850248210),(366,10774259678341171),(367,59091664),(368,59078303),(369,2125489689980095513754),(370,4511425704498662042),(371,10351841726713381),(372,25012299410),(373,32932195507),(374,32528492178),(375,32529540754),(376,16655125669522),(377,28368791186),(382,16791486146613),(386,2256065247200976952),(405,4511930275633737),(406,5588936221332884502),(408,24206461155401),(414,24744125606),(415,4636503600351501995),(431,32140282028),(448,49112234),(449,34154060974),(452,1885176697069670552160),(466,2273154984022456765078),(467,6849948454386434613),(475,14591914732078),(499,14867207892116),(515,11406618723912196),(516,11406619797654020),(517,11406619798702596),(518,55941833),(520,55939717),(522,33752981709),(523,14595962014340),(524,15695473642116),(525,15696547383940),(526,64349421),(530,55674485),(532,4439684908055109270),(534,62246572),(552,16383207117454),(559,1922089187256488760452),(560,15970888681608),(562,1996074744839839223940),(563,34273849010),(569,4511425702339882628),(570,11978412419118),(571,14589766986270),(574,5840507096467247620),(575,3510866666515115055684),(576,14539958832373279),(578,8600948797657119),(580,20493313791503),(586,30646815381),(593,11760047558270534),(595,3529349439522477219342),(596,11759150178274318),(597,14045660893772),(602,16383207118022),(603,14321487285390),(604,16383207119502),(605,15489719176334),(606,16383071587470),(608,7262026318266961),(610,17552512748727),(617,4511425704498366509),(640,28641956024),(641,23376050819604),(642,11970670340647444),(644,32932193941),(645,32928518309),(646,5913551296975114822),(647,32808217284),(648,15147331848340),(649,25814925356),(650,8600202433871508),(651,16797136160916),(653,13238136269230136),(657,31325254321),(658,295536007888346133676176406),(692,1182775522677467684920),(693,57767445),(715,25952344745),(721,12393708111573072),(730,32125832847),(733,17622442815696),(734,30256771280),(735,34418833609),(736,34418833616),(737,67224272),(739,938299795181423119),(740,193377),(744,7011619336587609122),(753,8597653223927861),(762,32139233448),(779,8811378329097365),(780,26486065813),(782,31871060013),(789,17487962428086),(790,8213862748890262),(793,3357093644141876775),(812,16042560671909),(814,61182120),(815,13766485398046),(823,3826238701987731509),(825,8425243860378778),(826,61167781),(829,13973452838538),(834,53565093),(839,62232748),(841,13414054901096525),(851,4602202692574348450),(852,4620675243831811746),(861,34291410578),(887,6705727369720653349),(901,1025597568283200200196),(902,32944540840),(903,30646815364),(906,125652),(908,64342227),(909,16383207119558),(927,15418978271790),(929,605581067329868977434672),(930,15421648726624),(948,605617924223379442525210),(950,12956661827805229),(952,13449243308649582),(953,13449243308651070),(954,13449243308645438),(955,23384650990165),(960,17626477227246),(961,34426713334),(962,34426713326),(963,34426711278),(964,34291182830),(989,67485376),(991,32936921749),(994,203559),(995,64313509),(996,207637),(997,208749),(998,59095248),(1000,207625),(1003,207631),(1004,221969),(1005,28504549952),(1006,204565),(1007,10492233063878159),(1008,6849983639425679925),(1011,196437),(1012,221983),(1014,201509),(1015,2292234982623837237),(1019,49114783),(1021,215893),(1024,1876493624525727752),(1025,605618032311560561519124),(1026,213885),(1028,8177645703238280),(1031,196399),(1032,13353360888966),(1033,566865534806481813436712090),(1034,13449243308617247),(1035,23129511976),(1037,4406369501080095),(1038,13449243309403679),(1040,2310319747458951702),(1041,5640410269157969445),(1043,204601),(1044,65631922),(1045,1182883713795790498335),(1048,2256065244640866357),(1050,204605),(1051,31319215759),(1052,211839),(1053,16309915047562),(1054,204607),(1055,208751),(1058,8670640303837831),(1060,10492441102145579),(1061,8174891275718697),(1062,201541),(1063,203589),(1064,207685),(1065,208709),(1068,215881),(1069,217929),(1070,219977),(1071,16042559885449),(1072,213837),(1073,1409978796392204548722727),(1076,211791),(1077,30255718093),(1079,217935),(1082,30250205727),(1083,59061396),(1086,7444104811786046486),(1088,34410420905),(1089,32002907853),(1090,7083676930625537058),(1091,539329297475363698656260),(1092,208745),(1093,215929),(1098,220001),(1099,20217631100425),(1101,16448427742887),(1102,31455797931),(1103,605636477998175472085530),(1104,3752846776486359593),(1105,48053914),(1106,44912805),(1108,51730597),(1109,26267918556703),(1110,6849983638758523451),(1111,125661),(1112,5588935808879710742),(1116,217969),(1117,34291178727),(1119,45174949),(1120,46485157),(1121,4602202692570930850),(1122,115329),(1130,26268053302831),(1132,195449),(1133,3811562971044052508237),(1138,605636534014242895994942),(1150,1681505132091699915806),(1170,3507191623460580272700),(1173,109252),(1175,5851883828957705),(1176,5840366358307803652),(1177,4583551040603061791),(1178,14044990863981),(1181,6904026835098589276),(1184,2051487103507484191878),(1200,28505338485),(1206,8601229325293621),(1211,64334019),(1214,7894724658150496),(1221,16248049867459),(1240,7516516383613558861),(1242,2256100635178203156),(1243,15420057506400),(1246,591072403952642679733540960),(1248,13414054902149200),(1249,32123213455),(1277,16452052139151),(1288,5263726725977360900),(1295,30254930580),(1378,23381431069204),(1379,58029746),(1382,6849983638758520373),(1383,6849983639429609013),(1384,605581066835980888338454),(1388,2310138262135676155022),(1395,13766475698740),(1417,109243),(1419,17548210687126),(1420,11979644804746),(1426,13378874284209709),(1428,10281059184822788),(1434,20081801185813),(1439,31870799048),(1441,61165731),(1442,31329723048),(1443,32944525480),(1451,7469961369152030),(1462,28641952425),(1464,166693),(1465,27425561140),(1472,521695618074285803979493380678),(1477,2309849960699147671194),(1487,11441799867419140),(1488,23119315500),(1489,7893136443752492),(1490,4620673869442281122),(1491,8811376985609370),(1492,61179560),(1493,8425176210956967),(1494,1807455655721070312339544),(1535,15349455608895),(1540,12530342776463),(1543,10278585284708868),(1553,7259954494324239),(1573,4617465059608910379),(1588,13238136261865001),(1601,8951415983895157),(1604,4187377981426866377),(1607,17484845740596),(1626,34150388416),(1628,15490524221588),(1629,28509049029),(1638,7614145052086405),(1641,3898583486015310984),(1648,5372203513187933706),(1653,30253357679),(1657,23395376777),(1678,4512205824629321),(1689,4258728515105497133),(1695,15421669438041),(1699,27425576071),(1714,15489718126728),(1728,8178122433302569),(1732,16317849112744),(1733,2374719880105242485391),(1735,16037454370953),(1738,2272847610314550177806),(1739,30106223156),(1743,15348110280749),(1745,3357093515296004127),(1747,1116585389422719347036292),(1748,15348108655661),(1752,31320526473),(1754,16247773284397),(1757,9023447024861229),(1760,7858231926880297),(1764,4406374609231892),(1768,6633810855836278829),(1780,30254925972),(1781,62236869),(1797,53565575),(1799,7860432292323373),(1820,6777926045398510136),(1828,31871062700),(1835,14311925762056),(1843,3500503231390880388),(1863,34290130107),(1865,4293623424367744527),(1866,4185825808144715817),(1884,201515),(1885,2143575159334322085929),(1887,66928278),(1888,34284602015),(1904,4257390680574286350),(1913,33603542701),(1923,26130203833901),(1925,8175437794537503),(1926,14183645927050),(1939,30115987585),(1942,8034223312409220),(1943,2365440418530687476269),(1945,17209723291290),(1949,34150121601),(1950,2253823206733345220132),(1960,4401999414895340082),(1961,2273100658110023945879),(1962,16034633436815),(1963,17626476174523),(1964,10351221367918095),(1970,14821433013202985),(1972,1182775522676794748948),(1974,2180901626505864466473),(1975,17482581367950),(1984,17622442811081),(2007,1700312796001369877042),(2011,9023990740877365),(2054,6203865254613542),(2056,31869458595),(2064,1182847719083229604372),(2092,4257602202076471341),(2097,16241731885115),(2127,3212766662235806251),(2132,4477021452532756),(2134,4620075866645397560),(2166,50687664),(2167,15969947840648),(2170,3753263213695494701),(2172,4367733418503521409),(2180,3258160578051439632461),(2181,4041637149800687657),(2183,4617890167421950501),(2189,31319218341),(2240,8390129546731582),(2255,4295746327951757392),(2272,10280714513697284),(2273,32528492181),(2275,5840788570236004868),(2276,61182147),(2277,17209723298955),(2278,4620287240226269261),(2279,81558),(2280,30115183736),(2281,16248989605436),(2282,10915478337514015),(2284,215863),(2285,64344776),(2286,16039743163012),(2287,25012299413),(2288,32677152940),(2289,6803318154219550),(2290,34426707131),(2291,15489718391438),(2292,16385488818830),(2293,27836912270),(2294,16383070510219),(2295,6903987312525075478),(2296,213845),(2297,12956661827803696),(2298,27026074760),(2299,13353362459780),(2300,2208537054542600690842),(2301,8811239547181722),(2302,13353363512452),(2303,8847113526539938),(2305,17271987721866),(2306,16454879108267),(2307,61182115),(2309,14663332742303),(2310,31328406153),(2311,32946901716),(2312,6904026559683809368),(2313,66942642),(2314,63530651),(2315,10281058111080964),(2316,10351220562611727),(2318,153383),(2319,7155734524663464994),(2320,199463),(2321,16042568016551),(2322,16042292236455),(2323,27295045803),(2324,8812409389685402),(2325,203557),(2326,1921456566119264700936),(2327,23129574020),(2328,10351428197436934),(2329,32677140652),(2330,16659698002580),(2331,29173575334),(2332,93855),(2334,201523),(2336,199467),(2337,31317905573),(2338,62223531),(2339,51728549),(2340,16860746438821),(2341,115408),(2342,6777926045390630453),(2343,31870771879),(2344,17486887373998),(2345,196431),(2346,8354875116201114),(2347,4277449768890374298),(2348,159),(2350,32122948239),(2351,151333),(2352,15828877659791),(2353,204661),(2354,15696548432516),(2355,7426444116458786904),(2357,95907),(2358,30645766788),(2360,199475),(2361,10351839844781577),(2362,12428894231633968),(2363,59853357),(2364,67224284),(2365,131297),(2366,31854778021),(2367,8949636802314815),(2368,31870775975),(2369,55935671),(2370,1913118077396995599),(2371,193335),(2372,1182847721010469317140),(2373,2310106167325256223),(2374,109210),(2375,130719),(2376,32528492167),(2377,23129574037),(2378,27425576073),(2379,95903),(2380,2069716193338273583135),(2381,6561611423455139365),(2383,64843912),(2384,22556249461289),(2385,196465),(2386,13449243309407287),(2387,31871062732),(2388,55931016),(2389,8177091625390640),(2390,33736451730),(2392,32931145362),(2393,27425592964),(2395,2364142396675182580260),(2396,5912387943879447048),(2397,34418833624),(2398,4511926112784949),(2399,2310107752983204400),(2401,26268053304887),(2402,1182883713795790499871),(2404,2309649599555723305),(2405,59087561),(2406,26267918594622),(2407,55405747),(2410,6836922120737924),(2411,6415117267030582),(2412,6777926182836940856),(2413,32676104360),(2414,605636534121242342489144),(2415,128660),(2416,67224265),(2418,81562),(2421,31998188233),(2422,997784500822728020500),(2423,15487963053722),(2424,32945591468),(2425,3885349876898071613960),(2426,14595962014345),(2428,25140472974),(2429,2051559162478464947866),(2430,13449243309437550),(2431,4511425704498387076),(2432,6363595015633018382),(2433,2180830838716248724680),(2435,26268053304879),(2436,34426711227),(2437,34291178679),(2440,3470298135244042186837),(2441,59089097),(2442,4583483298533962906),(2443,27425578628),(2444,605636479971939107771462),(2445,24206461151824),(2446,12875014419605),(2447,30655221957),(2448,6849983635535459893),(2449,125635),(2450,3527064215588527993927),(2451,12956659001367085),(2452,9024754719495310),(2454,14539889844461070),(2455,8813096587072666),(2456,6836921043587204),(2457,3735818307338051204),(2458,29039345288),(2459,4620003841104210512),(2460,55391380),(2461,81550),(2462,8177439543233732),(2463,16383072373902),(2464,3400222229837473680393),(2466,7226149638835332),(2467,28507738309),(2469,27026084500),(2470,16454879106703),(2471,29035407495),(2472,29039357576),(2473,16383207118025),(2475,6777925769841634869),(2476,7613593006712964),(2477,65923812),(2478,2256063796430794293),(2479,4620279818119051317),(2480,27686409353),(2481,31452649643),(2482,3500820990655270020),(2483,12956662094667823),(2484,11443175870982184),(2485,14592988473910),(2486,52784809),(2487,2292093903012917303),(2489,6363594879812024380),(2490,64345812),(2491,2310249386641485844),(2492,2236207379969595496098),(2493,17205013863066),(2494,62217387),(2495,27563746478),(2496,32931145365),(2497,6777925766082752053),(2499,3465317336850131501),(2500,30249676436),(2501,6849983639430919733),(2502,8844564054758026),(2507,8947704862375479),(2509,121509),(2510,3665026206672904),(2511,4620001234596689965),(2512,4439755275993715350),(2514,15696548432533),(2515,26267917517371),(2516,2292091427099271215),(2517,6556823548657215),(2518,8315629300906029),(2519,30115955321),(2520,32928516757),(2521,16789579000341),(2522,16240626391589),(2523,7895884685961824),(2524,17479207285367),(2525,17553043578028),(2526,17487962431158),(2527,2310249382204698132),(2528,33612203679),(2529,16383072345223),(2530,57767572),(2531,57747603),(2532,6271416099695135),(2533,27829026458),(2534,13378874284210235),(2535,34125181025),(2536,34426707147),(2537,34125169204),(2538,52785287),(2539,16454074603663),(2540,57753236),(2541,13211485127232),(2542,50684033),(2543,10315903189158404),(2544,6556821391173150),(2545,1465024077460194977409558),(2547,10316036593176070),(2548,6849983777409644604),(2549,33603544223),(2550,8847524773337796),(2551,605636407174237379394619),(2552,30784711859),(2553,4620673869442277026),(2554,27694538374),(2555,6849983638758520891),(2556,3507191623458835427893),(2557,16383060293262),(2558,4620674420012319906),(2559,7887904620439597),(2561,31602362568),(2562,31317904021),(2563,2292234987870138424),(2564,58029738),(2566,16037454372007),(2567,42759220),(2569,32805857988),(2571,16454885153966),(2573,125603),(2574,4476745906698313),(2576,12803060580922),(2577,7894105629704243),(2578,23801711241),(2579,31333140553),(2580,6837403558417545),(2581,4620674962908862635),(2582,6132946891992628),(2583,6555167008517684),(2584,12529520897076),(2585,2183901960056381496),(2586,52766855),(2587,6203733590954535),(2588,16241461853229),(2589,6203733590430247),(2590,2253823700426430638612),(2591,10281059185872421),(2592,32528492171),(2593,4401998446355310101),(2594,32123738283),(2595,8174891812573229),(2596,12531010440324),(2597,16447756654218),(2598,23396695183),(2599,7895065823597152),(2600,12393711870976073),(2601,32140282060),(2602,30247300244),(2603,26267917808238),(2604,10280714513697289),(2605,16383072362119),(2607,16447352950415),(2608,14177456166025),(2609,10351427123695119),(2610,8949358694810166),(2611,10351839440555526),(2612,2346093309130715192360),(2613,10492576929961482),(2614,4512343798880816),(2615,10351222039006729),(2616,5299826304731077671),(2617,10774465836771379),(2618,16447352950406),(2619,10351839440555529),(2620,8597655107201077),(2621,4582072343223623208),(2622,16035036089990),(2623,12530342776457),(2624,15828877659785),(2626,4041356228758388782),(2627,16448428265639),(2628,7259954917465646),(2629,15418974074944),(2630,10492439491008010),(2632,31317904009),(2634,16036109831814),(2635,8212343651896452),(2636,16036111405223),(2637,25010198699),(2638,15969948371080),(2640,7258854982958095),(2641,17273598334602),(2642,166695),(2643,10386271933336068),(2644,8744182524436),(2646,969825696179090625028),(2647,32140284584),(2648,57780931),(2649,2365586926258362830933),(2650,59091651),(2651,50682537),(2652,19661703626254),(2653,30256766665),(2654,2292234983030164494),(2655,34290362002),(2656,9023170136834159),(2657,31316855433),(2659,26199325977168),(2660,2851421384130754590),(2661,16383070527115),(2662,14868013198472),(2664,9024751764336278),(2666,30106253377),(2667,17626459893394),(2669,17556542947515),(2670,2256065244646371381),(2671,26887656070),(2672,26887659145),(2673,3898195765886259332),(2674,7083486392946823),(2675,523249332865300922278940713),(2676,8947705533481502),(2677,55406740),(2678,4258306301824622637),(2679,55388296),(2680,28641955972),(2681,8989227815886503),(2682,22582444584),(2683,10875022918174),(2684,34274631341),(2685,4403828452479785005),(2686,13354568060036),(2687,7189178013208606),(2688,7893823638519862),(2691,4583130349633032212),(2693,8951421601861652),(2695,34559869115),(2696,7083500592413560869),(2697,53565603),(2698,13414058129674296),(2699,53577388),(2700,125141),(2701,4618591518413066812),(2702,7516516383606217261),(2703,30115183668),(2704,8389301556581518),(2705,30254930104),(2706,13766487773828),(2707,13767695733380),(2708,11566109999656),(2709,7893273882705966),(2710,34276208276),(2711,17553723327163),(2712,7471610636593718),(2713,4258587777631851652),(2714,104084),(2715,14503395373128266),(2716,6486178573613109),(2717,4401999414872533555),(2718,4617890172271352362),(2719,32946903764),(2720,2365587074143080468541),(2721,1182883855701510746165),(2722,32927468164),(2724,2069716404444506119199),(2725,31854774916),(2726,16311526185131),(2727,542478679135733543054102559),(2728,4618171372370163753),(2729,16386971770940),(2732,63822540),(2733,4601426637877237402),(2734,62232753),(2736,34426707127),(2738,2365442107382845200469),(2739,32945580236),(2740,32939022533),(2741,27426903684),(2744,49108116),(2751,34284602040),(2753,34157226682),(2754,64346828),(2757,25952345773),(2759,2254760258020069413),(2761,6556962197679250),(2763,34274628762),(2764,66942634),(2766,25952345769),(2770,4476741068553263),(2772,8670639898832007),(2773,32936923333),(2775,4403828864796645421),(2776,1201717347862051247451286),(2777,4439367835583327367),(2779,32529540757),(2780,34157218490),(2782,31327604873),(2784,61723304),(2785,11978432910473),(2786,46484105)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32883,get4 s32883 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32883 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27b805e1ff80560129256489a636448912644590b245c98d247e81569508d3e486898a490515b1fe9256489803a0178056012a6da47ea706456529717ba4b248b89963d58a9a48e8b1e2d1911e402a71647d52230508d1547ccf2a4e7495348892960af895292c922d254c9522cd89862df515b92c91f5437caa6a09498b2ad89893cec152790495325485ee2f38bd62f78bc22ec86ca87c8f3a4f493ea4ef89964ad92d13cecbd62f78bb22548bce2f08f7a1b2a1f2388a3923ce936e4f6a9664ee4f3b2f58bde2ec89522f38bc23de86ca87c8e228e48f3a4dd8c8e212a3713cec5ee48889521b2899669f8bd62f78bb22f38bc287c8b1e2d1911e402884a45649532d586de27b8b3603c8952326c27298a495303c922217b91f24dc93ee48c88422638f3a3268d3e47690de054895147cc0f248885ee3d692be48692429d38d3e47591da42c90de45c91f14afc2be48852970b1922149be0f685e847a8b7522392c92120b0934a06f9221496ce064d0522317b899a4d387fa4d78e9e3ca8d3ea2b91de44a925a4d2a636488525b17b934e4d78f2a34f8e9ea2b91d642c91da437917247c996a4cd51f32668a9e323884247c52234959341470c53e06050635199ea217c860679e5007a3c8eea7d7aa713bae8f2185aa71326c75e3a78d3e3ba4b3b1fe88022d08939288cb562cd827e79945ef17b933e0afa4b248849832aa8a2117bc5ee4ec46cb1fe925517bc7fa49585ee09f86ca4ea93ae26081da0a78b424df93a23818bd62ec8e222f38d1226a8cfe276a34d260d3ae4e886ca4ea89c26e446cb17b93ae1fe8bd62ec8b36a97a78a4ed81da3898a1ea5493a117bd2be4c685ee4e88bd62ec90064bc8e264eb87fa28793aa2a693b21ca8e0a3d0a7162c791c246e912a4458b4625f86ca88e86ae496a962087826a2ce89811b2d3ae1fe87fe1a486ca28d925a31e8c9a99e9365401e6464eb869e39087fa28793aa41893b117bc05e2f585de4c693ae00e8bc22ec804a27e8e0e4bb85ee4bc869e16ba1e21b5925a0daa4da80d9f6a0c983760bb9296852858a49b45ef4eb8a920178bd6177931a4ec8b263a6872a1b385ee076936a401918a4ea45ef27e92ee4eb8e0e88e9ec217ba1f5519dea2a21a879516c402a61539f3d5969d4bae4aa72452bb2478d71352ccce35252b72c7a98e99052af12da235498cf3e68e52172a38c8e98851f39a0a57147add02473c19a71f51c70449a8e9fa51bf3c6aa8546dd1b63cb8f4261a51b76198f226184ac33c68ac1469e7e2936438b729838a7bd4b972658d3e2e551a33928e425f04947210898e34f8946a2b50cf2c4890e97f4a4329090ce5ed4ad71b3a6a1290c99e5bd8ab2290827a26f97be3238a9e2d987aa42380f692c97c65168e3e415818a5cd978a58989ca5ea979a38389029334a435ef827a4238b7a16f8b325eaa57a5e2494f2d08ad50aac52e167427b09e82aa96580f22cda78a589a97607691a25e2978e5e1a9525df42ab09ea5962cda976925897e03c908e46897265e2978e5de978692c9446054878a09b894ea5e8a420aa51a32d9908e46891a623597be92c818a51651a703c8b6642397c292c818a51748d73a488d5468cb66423979692c818a51248d72ca8cfe26c88d634f91b6a9b427b5db8b6642380f22cda4965dd897e4678a2692c9772510818a5d789ca09e97625d9894e054a952076a7129e29706a5c9721467c7aa267519b92fa8b1465ca5a3c051775158c8e510516f22c89e145ac21a098514f1e4877e5ad50ff2ef8e5e17786811d8c0721d850f73c587e5438d25e73150cb0c990c9433c2c292c9459423d18a42350cb1dda031431cbbe32d50af024829d423d7425d197b1421cfae3ff505f247a3b9416cc1698f503f14aa8e940cca8619b9281172c09a172a5fd3f2c6de1784fc70208112a70852e9b0a5d60514fa721b8072341a95901ec07a8e34f872278d713e0c3de9124f334298ef33e980e53b3d14e39ecfa20394e770229e5938ecdee1774de30afa4b25524d73a78882d31dc52658c494f3f491e23f290de0548d3e2534813302881231cd6e20bf4b9f1b3962d2e6c84226489512e5e60298d4b532c58b1e6434ac33818e3e96e4abb6f29bc618f9b7d2a8dbee6f38ec66fd4a331bea5f5279e7a2994499f93d898703c8f6d258c6921f9495f09ca5dd09eea322d58279252e66209848f72598705234c8d21e0878650a48d3501879a58841230858121221ca86224826121dd5b60b0a4b24fe486321887861e68792501a47257a486356f969e58882c21dd942a91c96011d9c2e60b786791d8cbf2498475b0a2ab2d1d5cb9a0cd47233118cce13d90c51c6e442920a4322e58fbd1bde0ea81684f278946b31ac9efe0e69d751acc2ea0ec9d751a8e10a21b9ced1a5c362a4391751a1e2e683d84f681946732d68b4256c45ff05d8f122c18b0e25e8a7e0ae457b967a38637b8b1109ac0fa8fa420b3d5a7b505bc21a05b41c79138ce204a8465) (ReplayFast.packedGroup 6 0xabc2ae0a880026de9ba60a993b66c842af34a94220ab80026de89422988afa25e906e6ec83ae4f88b022bf8a6660491463c49429508c2ae250942251a9b060ea946634a8afe2998f1151ac2ae5088d2a25080026de8afe299a9023179bb20eb8f12519d68235195bd508c0026de93e30f686924ecca6a29382611b1d04e1b142af6e98d2a2508b022bf8a6a1c382ae4ec87864f88d3e51e53e30009b7a2be8a6225e93b70448c754eccd4251a49430009b7a2c08afe2be8a622998a6a14aa9e6149897a6c89ba60ae870e25082a653a93b653f49430009b7a1499ba66c882a60009b7a27c8b022bf870e27d9b9e6e986e26e585e20d393b21628a6a14982ba2988afa14a897a250944a1cb9555250d3b21638a6a0009b7a1498b020ae9b2214a9bba2998afea7989426eb93b650a83ae0ea9bb26c193bb22ca9bd4edc0026de852a34f9bb94ecdb9e0009b7a6e987ae2c08afe29a85260ae9b222988afa14a897a6ee8a66a7982a64ebd50a34f951d1a0dba61eb86922998a6a6e586821b8863a64b53ab217886e21c9baa65d9bad4e8c0026de8d920649bba14f9b2138cc18e6c84c071839b9d2e2cc1238c47570699b0516dc1ae6eb43232f98c0638c9bbd000c9ea0008c0a2ff9baa005dbd66ed40030008ff23f68a661a48a6a0c8868a16d837a27a94220be807e6ea9bd64dc9b9d000ca661a48a6a0c8868a16d9ba6190837a27a80169388fd6000a4620cd9bb22e2942201f806e6eaa41a6c140030de89ea00080ae50896526c18c0a6eca41a6ea45bb02c85060ca45b717aa59e6e540176e79ba61908a661a48a6a0c8868a0de8b022bf89f227d860e1c385e26e586e216d85ba00587554e7c08227b89f60449ccd4dfd3726d984866ce5373125847e6ed4de33789a314dbcba62ea8d694a9e09a8dc839a769417b012805605e52a326c89c269a529f12e84b230d52933a299152f1cbc64a4a76679f861e7b05007401aa72a3c529b010804e05e5007a9d90054a4cbc69d9860e1859e81480c3da480528b05398453f2c0f63f2928a4a4928f2728b323e6528b3f280f64a992a22cda96aa5d929a498928d47bc86e75e4fcb4a782c292c91ed1d1c58215a92891aec6ba1d186363f251c3044896603291c14dacf1ea3653672a09ea5080cf46080535f01ca9594cfcc0aa88521301f9211204c07e2044b9f0878b9d377ce5aa1548fb2fe88f9181c606377532f3d0a7154c8c69e9ae531b2ffa53548bcc0a48b44ab12aa4f9300ccd6724407b30080794c5cf1a97e52f37b780f54b9c4b288d431312f831104bc12e7864cf704b8cf54b2d31603d435b1d983594b0cf3e97952b326ca64d4a5cf5695f4fc33cf8fc12c8cb2297652732a4a705490cb26990522f01f8815489cee29298b99487c18a52d43530d48689486cb422cfa4c9484cc0a9ef82fd480c0be40f51f78d99fee0ec9da114fc53ea2f51e72ffa381399df8e7df8e667e250db9e9991e645504741190da7d1838e7f050db0e08376865504781ea01e0e99efd2d8cb622c48a6a0ab4cdf3828cdd288cbfea2c498b41186b517fc22eac945ef2eba5b506fcd6217f417f26293d9055e3468d48d7a8d540f743680f6288815606f8bce2f58bde2f08bb20b0938e87c818903dcbd606f8bb203d96263888a2205582a217b8056012814205f92c20549e320b093da49c873e4b24a2303d81562888eaa480a4f5436c0f605582a206f85ee2f580562ec804a43691e64d4934a288a96a3aa8e224d0935e3818f1a05f81523db9e6d456cc9215b8dd103dc15645691f603d920343a8f6903dd1f64568f1606f80f617b8f664c889962a6932e2c78b4644891164cb92964b9a49a4ac51f703d930e479c2be055515b05580f693d82c24c850db0b081551d3ce06a03428343691d6251415792c85ee1d3922e26581be9d780f648087fa49592262c5a63644790c2055895248792f20a041579d7922e26587fa495922698d9122445911a41c90d22a692422518156486915a479474f48ea96a06f931a48480f648092263818b263d18a223aa924238f933e71c9192402874e47d533f1aa91f54c6c0f648081bea5a8b36489a78aa97923a076a95249052fb1e69e39235cf1e23552f34878cfe48e52ef34f8e4a3b852bf325a571254ceaa2d7880227b827e5d341bf254923206f895248c82be43a934d254c0f694b932506fc2c24f440f706f80f64f482c292c923103dc1be25487aa1b78bce2f58b3603d8eb69e090ea48c498b38193b906fc7fa495898a25485ee2f38bd62f08bb206f8d6643a82c24f893ba4f68e223daa75e34f8e068df41bf1b781be4a582a21b782c24be52972f5805e1b385de23351fb1b3a9ad326e0f282d848a7cb4b7f839a0aa1229f21262c9521b789ee4a58b562cd898a7608c99262c9524a5a96a17b8bce2f58bc22ec922648e8e223cf8e06262921a8e48c8e8dc8f66359924234fa369262d23a3cf8b362dfa5963d9921e2359241055c9963d58a9a1fe803a)) (q (ReplayFast.packedGroup 6 0x4234c333a88ea6461a7f9250e85a2509491301e5e23458c264014be31dd94812e2cc429424a172f1ab6e40149f37539d523ae9d4527be0f613ba065218e29a218a1f9250c77a1e097c9218c6ee83d468b26a8d269e646031809cc50d2c34a1a248373cf959d1fbeb0a9af47af1ebaac11f2e6e62d147c727092b51ebc6ce2e791fa23387ee0729202094475700c80fd180c60281646c72aaa4691aece0a3849991180c3b27bd45e727d85e5178c9ca237a605138d5be1e593f905ac4e205a44db227a5e910ad5f25a0879650543377159c6239b9c090c8c3220e983a26c643236bf83be6d742d74138ff907cc4daa38416b311832d01ac4d6a3540170ff8319000c0166e387560059b8e0009b3a9cd9bb65168daa6ec40170009b3a12c80026ce816a28580166c180026ce816a9d89b3601a83720f183ee0fd9b7a6e69bb202b8c4207c9baa21b80e63e7a4420cd863618fa4926e541f300091526ce416b00580026ce9bbe05a81f20dc83c60fb83f66de9b9a6ec8bee39b8c326ec8c426c180ae6ea807221b8ece32741f3000a5266ce416ba7780170009b3aa12800212c9b39000c0026e6842a1b181f26c880160669b8d005cb0229a81f20ae9b220059bbe10a816a0009b9a2bf8afa27d8a6229983226de92026ee897a1ae858aa799ba60a982d6958871693f93ad0b5dba601d85e26ec8bf605a846e0009b9a18d865e6e586020c18fd693882d61b89b9d1aec0be10189f227a86ba0d9432307c9b2201d85e26ec838231080b20c88fd691087ad1aecba638b41f30059bbe10a89f227a87c638b401705a846e01d85e26ec8bf618c83063f5a44210a80026e681f26ea86ba6de87ca10180151f2c5e26ec8c420e0842a0238fd691089ea6e39eb26c887c620d889e3709bad1f1cbb64e740171789bb231083820059b2202c87af0cc85066e9401710a808e1789bb227a80ba03f889e6eb8da600546bb27b89f610a808e0b780be018813205a41f305a846e01d85e26ec8bf607c45e310a816a11b89ea9069baa01f8c0a1789b362e29bbe07cc9fe18c83063f98f9207c45e310a80020909b9916dcb0299c442b16d9b8e0009b9a10a840a1eb9b0601b8b022bf8a661ae906e6de9ba60df83223f5a44217885a21f68f061c3886221d46bb6c8818e6c1442b6c19bb21ae9bb216d9b8e05a87ca6eb87c66ee8d7a10a47cb16d9b8e1f281691f1db0638c9bb26c183b21eb89429eb45b76c185b66c187c60649b211f1c7c62f8885e1eb89662774be36c187c61ae9bb2217806e0e883223f5a4420009b9a6ee87b26de83e63179b123619bb51f1db060e8806e0c881926c88fd691087ae0009b9a1f19bb2250a7ae6ee87b23619b7a9409bb5250c16a11b89411f1c3a201b83220649b223f5a4423649bba4709b7a15a912d1ebc7ae1f19b05250c8f224792126ea47c70699b8d1ecc4e293947af6c1816a0009b9a1ec87ae10285866ec87c66eb87cb36984291f1c16a12e9bb62c08afe2be8ade35e818e6ee9b222598b6206147b32b78a4e1f6a5751ebdb0616887ae0ec837e6ec9b7a41b8e311ebc06e0c88fd691085e238c432305a846e0c8a381178c4c614b85266eea8ee6de442b12e9bb505ac42a0dc85e2169816910ac0026e6842a01b80766c186c70909b3510ac5e210a816a0009b9a1b19bb2169859e10183d61319b066de912e3fc8fda594862a6e746c710285a51aec9ea4ea460721b935d178c42a05a80026e68b022bf8afa2998ade1f69ba63c1870e2d89bc26e78ebe18a94b264a878a629442b6ef89ea38a416b05a9b8d0abc2ae3848e0a5e942af5bc8e065ba416b05a9bb20e99b9e12280026e6902e1b587ca289416b6e7848a0009b9a05a9b7a0dd902e1b58a261ec9ba505adb9e12280026e68b022bf83e640b83a26c19b621979ba61c39b9617d86e25b740030009b7a05a82ae6e382de10a9b22069939e6c1442b06481a26c19bae0bac08202f83eaa4b42af05a9b8e0009b7a0b782ae6c1939e0669b210abdbb205a9b8e1a482ea037842a4e8416b30180026de82de27c89ee0ab9bba31a92026c1806e0ea87c61ea816a3358be22f98c0e30783026ec9bbe3f88e6e1b1416b1f187aa0009b7a0ab9bba4809b060ea806e2509b9e30193720bd8fe2413816a0f793b6a4c416b0009b7a0ab9bba4809b0601b83aa1f19b9e4dc8c060bd8fe2931906a4139bb61ea85e227c89f66ec87ae6ea816a6ef8e6e3b186061ae9b9505ac9ea293aad2026891e40481691ebc0026de82ae6ee92026c1806e30183aa6e793720bd8fe64289bb623e87ad1f1db9e1f180026de82ae6ee92026c18c6a0b789f227b8a6229391463358be23038c1e3089bb26ef9baa2318e6e21b9a19451c0026de82ae6ee92026c189426eda81a6ec8da61ebdbae4708e311a0ccd635b45e30009b7a0ab9bba4809b060ea806e31a89426e78c062c08afe27c89f635b8cd66e9870e4dc87ae0bd8fe241391461a085e24edc6361ad51471a48a6a2938285) (ReplayFast.packedGroup 6 0x2a7cf6a1f949478ff9539210d1d68ec9161145c56614542833238a9e26f8e3e4898282210894642c819221e4ac738f8d3e2d388422b14b4f38f8b4e323828221097015aae79605da7f554dd57e552926254d434b39783495a7c0ea094569383aa28a13ba059178d36e1785683263894732389454b0c9be4b04dd33028301251cd3e37491664349072251553b9bc870d4aec09a4ae48ef07988ed3bac6923ba4ac32a48ac14d9ca6a4d947173aa87153e4c06e3e448fb01c88f9417c09a41753f714b93f50accf3e0ac521704c8d1d221cab622148e729d88e51d4cf3e48546b303786b1080c75208048532d68e5e2144d531ff880254e4c3330c8d5116ce3fe16c446b11a8d25572ccfe57256630b782e2150565792a8d15590c80a60c56338ac9f960e0a05500fc03e0db45e32cc85e158bc9ca38d40d72a181ea035562b0a2a6f53f3cfce281487f325887d527cd063409abd1eee29a1eea23d395e6128f28e5690241bf06f822203d949d06fc1be05d8a820ad5623314a82e2fa561777c9d26827560f9848a8297c47170a2871518fc63e570560b24389222c4560756484c1461cd6203d9185353cd4e06155f3874a03a193a22157be05a368a05d574cf623d3956d572c9aa37355bf0dd9f9540accfe40a55bb1b388cd56dcd0629055b3a9089d956acb062c28709569cd8e85a522734f92254f2c9bead247cb2c78e9a1ca87c94f1d3ca4f1806154ec97a03d513f1b5ab392b2caca54e4e9f1e2826e3a7913d2b2caca0b09aa12b2caca54ee4b254e4acb93d8aca0af9a226a98f666ab9aaa6398e2a38295a656aa1da65e95af1e5a18556adaae13987da16286ae60d879a89255a7156857e598959f1b587dd44fc72a44f4acb6aa977e3478d026a99aaa6398e2a382873e8b64ac72b28ac547cd1f25a855970f083ae72d4ac72b1a63140ace92392820e1e5902a47491d6402a3b23b28ed69fca7c5351d5966b58d4661a5597350a91131ccc7248b55930258319561c2e60b685f9555c38280e554f7549faa0eca2d12dfcb7e555847e55355575559f95431cbae431558311fa0a513ae0f213a9ddd555cb7e11d9f45553e0e611ca16554bea7a54b989685e552f88784767d6496b1ff880225a80f5548e75a548952e11d84927ca552f7d384867c455239d6a76a125a0b1542c3fe92154cb0468465530deea7bb84767bd54a3528a00211ca015528c48a11f9ff9527c15e8fe546b2a68b45519c77e1e5949532dcc5a32d5423022a45d4fec4e61f753e3139902d4ebcc5ea4093ad465d1960d753b799288794ebc21e8fa8cb94eac49ea0453a32bfa6154e0c9c2375498b190898949dc1eaa4051f33239655451d42a509a95250650ff4ff82c293d95d93f4d1f207344e716484e63f490fe94b93fd43fc5923f490fe3c581424e095d13f4cfd213990fe451858a164814209f927650482c2599aa4643baafe076aa0d49dd3a23c58b2a49d96264ea82c2270a9fe5068e12884a6354eacf16478941d49dcb2a3c58b66abf81ce0628e0a4fea9fe50a8e923509276a2b53a33c5966e50993830b091e306281cd3f4c4e6088828a3fb887712787871c0a55a1c345bb13b843290e85b917fca9a9ab44e743f9146162859217f84b213947770b095f517fd5a657185fe570877692c93fd1ddcf160538776a5c95e63f491e246a45ff17f93fe1dd82c2576a71294181daa8547773d982c257644e7164858a45190fe13981ce1dda4b23c587863d988761e094265078b1e2a6932e4dcc9c24e0477756b877617f87865018f660b096151ddd5ea1dd869e3908f66587961617dce0a175c9c218244e743f91461628592139906a073937208885fe17485d657a869e7dd85f687545d741a872a1755373451859241a858a15681ce3b78f163da8b664dc95ba509818a925966e25f89d29d496554dccb661ca95ae501818a583a596925960a25fa75141ae2227e49372187861a8a58a127ae44e707384e65aa8f665a685d617f82c250945d758795fe1a785ae7dda222875862618aa3be1759ecd139ce0a139906a3d99602588869e1caa22141ae4b241a53738889f9217aa1e541ad06a4dc93224d7c2c250044e717f935e3d993721caa29638a84e60878b9e2aa82854dcd6160b094054d7d6221caa2964ade50638a50ff45187e5234cf1e3ca96a117fc22208b82b617f90fe9304787234a8d11ddd2b61e1877658052b757a879258851471b3a4b21a4859245194024ffa3c6390921a50789c2a6e9425486c7da93d51fb47ea9ea5a551471f68592073914693d91fba7a8f3e5a6514716481ce1f6a4f60b0818a0509665138e8f613895a944bcba62eea7f92e0cf6e2e0506b57d969aaa7941d404c6d6a1482510d1c3469518dc9060c9ca2cc8b81049c53a02e896604981813e7c9662754f932fd83b28e04ecf3409a713aecb5e2d687051d2cc161d24ea7026921938cce323d68f3e60a4e336098f4e6184e2f03d8d6e9f98d651a2cf4a1a24d27130a75a))) (q (q (ReplayFast.packedGroup 6 0x406a4564278f960c18d824c6a2c2247a2ae48b880e384885e5a3a2e90facbfe004849e0faa0660dfa8b240b8fd6102a44288f85ce8a643eb0468012127802e0f7851a40b845aa4c83aa88f865e9bf401300491010c6c46e30042d33389c91004c10a00441af0fa9ea9004c012279410f11ba45d004c01251696c102dc0ba03f406b22c8959004e17a405a2de85e96c200b88f2247a2ae3159faa01fa2de85e848e70d9c3e31e82ea8198376479921231c8fd62a3a4429208d868b9810e83d84c2132902ea4680b6104801201aa23d043c97e0379c3670f812678d84de02c9eb202d832a312887a42a90fa194a299042c92600b406b3328bfa3f58fe63faa44292090a23e5832aa4690922058d0e1928646042810e2c98e9a292402f00b831a0b4806a02081ad0b4e73601a86367eaa17a3478b6645ba2d20e9897e33e846e12ba0f61eba2e69eb89e278d885e22784d2041a2ae0b488124848fd62c5a636920911e10e90c233489051ebd16e364a2d106bc4ba485814501aeaba9cd9d5285e81ae754a17a2d9806a8b481923649e369eba2e501adfaa85e8c0e01a846e1eb406b417a2ae3028b66278885e25f83a233ea8b220492123f58b1698da442920911e06490c278d89069eb88da8b9806a1eca0f681985329be431b00b831a222ab8a3579fa940cc66e2a14d5f8b78b6618d8082ab5a0f6120916e8b489e2227a2ae3578d7a8b94e7b08f80fe22388ae40c488b8b7a17a0c6802e2228e7a440e17a405c1b28b04e7b22c8c5736aa2d1222cc5618dc9c28b0431b18d80960c684b22228372917488b754a2de4b9a2d212c8096ab5814683d81123329e36222918281984f23e991528ab4b8b0f1a45d222d02e0f18b8a819431b18d8096754802e85e888a0dc83be0c6a2d133ac46e33a488b22289e78b7a2d236aa179222e17a75481ae85e9d522798b6675489e222a888a217905e8ab8072025a7ae8b98e7a81983d2a714e7b02b87b239e8ffd18ddd5200b86365c049e70649e3506bc1ae8b046377ea9d528b79c3a710863611b848283d811a2798372553837e0eaa06688f8c5e146a9360998362197958d279e2de7ea8636120a0f6046846ea25a2e6279901641fcd7a8b45017ab5809a8ab885e046a8968b99016166859e10287e5405c51e1469e36819850e4cf8ff1279cb6627989e28b049e7046a8968b98d828b746377ea9d522d989c28b089e6405905e18da2d1315cb6627849e77ea9d5270e9c420dc954e0df83aa819a23e27689e241b8c5e5a293662118a8619b85ee0d78c5614a89e518dcd7a8b9a7ae18d50178aba2c22d99d52278885e2768846a4e82fe3f98fa201b9016819906e18d501702b80e53ebc46e4544e7730984b639d4f8311ba849357e7ae4809e368198d4b0e08d1b1c68cb33f582fd313c46eaa54b77219880d256cc5225649a33848a41256c40232c487711b8d1d1eecc2298f47af3468ce254b46d37549faa553837e3038f828194667190a46100be4f600b46370639e3516ec3f20fd96d1112ceaa3c2a6122568a5a2dd402f1eba52e00b40b731380b60cc44331b387e50cec9669a6402f1eb96de00ba9f20cea17a10c843616ea29a11286d21ee96c916ec5825444437160857e58d44331fa833b5b7802e111a0f613196d624f846e1b7858a8a6833a14b85268b9a0663118436406907e35284321dc96c910cd56e5ae84ba8b7433b5b79de62c184461c0a29a162858683da9f213196d624f846e1b79e36a90810610c852a357900e405a0663e28fae02c815a112863616e833a310a2d232e821e70e9c422118ab62a18cae1998c1aaa8444b4999a5a1e5995d00bc87600ba17a160856a608402f21d85a25b596de09fa51a44091ae78d802e4a689a22118ab69b680fa23287868a6a7ae112a2e631d850a81949a327889a28b051af21d85a2067818e8b09d5203e89e1440d4820af982121dd6de440887685e91ae15f96e121dd6de5c7972278d929a09f87e61b388755c8e29a1f982a61b39482534879255c571f09f8eaa5b79707127870d5c0c1a685e56f711b8145169c46e16956d3a8da2d11ebe4b21eb49a35b489a24a856d7276a2c226c96d55badaba0629af15b8e5320735087421815946bc56a52047ef0038b111ebc7ee5b891ae93d87ae5ba818a67d999e1dea2995bac7ae6ad99da6ac997e40d98e946bd6e293d96ea0629af267d9aee1e2a79a33f91ae8b79072aaea54a1fc86ce66756eb6ae99da1e2a2995b8d6e21fbe4f655b96ba8b787ee55a56e393d96e2062a3a15b8c2be68956df34795b68b756d72769a9a266a2c15b4c9e269a89be8b047ef1fb94a95b3ce06a8a56cb689818a694553754d95655b1cb2a9f455075418cfe54656c385e81a675456bf88f9faaaa883aa4809d515aeccfe54f55b75ae95b66ad56bb3408cfe5e04c6784ca21a8c58c66824553754d957956acbae8f0553b33c8eb5508d5aa9135227508a45e02782510d4ce5e0d451631e4a5492d3df9e17aa1ed) (ReplayFast.packedGroup 6 0x3658dae8b54cc73318375343e05683984ee8a14cd31128e7d180c6028b29e26144a289315cc568a8887274e4c57219886a7504c333158c31332de260e09db5331c19e1f84a23288a2c531ce2b27e583b274f4c573159dd213b9ddd315c50613ea001312dca675184827384c33787a04e13ca0dd0ddc3768ad4bff2ff9f9a72983c27dc4bff2ff83aa0eb9d412ffe22e0ec9d21140e2ca83a85027894bfb063819e0024b878379f92120a28d180c6020ec9d4a71f851274d46037e89db61449f9114dc5361804b773c09eae1174a4bab0912e0da4193064a05d288df9a120a0e914dc5360e0839a72949fb4a29489241cae22c290ae05147e378a87d376d848277745377e69d420dfa059112c536112a06213ba0f114de0de8a484f681344d71f88b5eab08f0e296835d11ace2a30d444b14284fe8004437a518f090dde0e61209f95064def6120a00100bc192004837600b43a70df9d010ddc7ea85b83a679d8da285a9e4e0dd8a4a30683d230ca01639f890682784ee857437785b8da285a8c5279d9e4e36ba1660e98d267ce833a77c8376358853630ca01627788b23299d020df84d50ddcd2679d837639fa88a583814205395d254143a70b682e234943773498cee11a430b0c283760e39f990c2def60e9a059064c01206481420c24193064802e004a4f611287ea10d820b3d88209112c9fa314844a30683fe32aa5c21fc8db288c87d20829a52279cf3e695444b3148d260b88cee1fa89e61128d6238b8ca62758b85112cb363498cee314a40a11a827e3aa8b5e112a65e98449e736c8dc68ad89da15a8d6238c419300b8012279819228889fa292cc1a2fa4a233498cee14d8a222cd89fa3148cba7c08d65288cdb247e9f9e0dda05d064c1920c2c57642341932798a22130830a06489fa314a5c232a419336c8dc627ea2b6516a7ae0649d45288c53a36c8305279e4f627949fb36c8dbe8b149e715a86d1256e5aa0ad4907129a8890aee5aa0ae48db58d82c2502488b377913520cd09e01e44d71359636135963e3d09639204c096050a45d1f8ca662bf8f011eccf2e55f47af08f87f11b4d1b6617a90a61644d713596963d496a11a1e4821c844eb06991cd135cf463d79699134c4ea13584d278b4653408a689192c48e8b14647a9a897918dc0be0208e7916ec5ba72983be7e645bb0e983a2750438b0e283a20dd9cc5132c1b28ad443b0f887e10c1c19a78a41e32d08265077c85e20c41bb06e81e1064c19278a410b0639df100bc01200ba16e35fa17100bc01236c8d9a8b540270bfa2a5004c01207780260428e7612d8c26754a2368b4802e0dc839a0c5a06600a903d00bc012009810a00b8e7675488f224c92e60c4a2ae8b483c616e80721d8a06642980ae3bc410b0778012009802e7ea810a0dc830675492028198382a57a2d10c1dfaa33580de0df954e1b4a066314906e8f59755042c026077801200b810a754830683d92028199faa12e84ca78d8c028b48c4210ea94a90c44cb12e852e0aa859a10187e5042c10a06aa2c10c1c0260778012148a6f9042c10a009c1de004802e8b780268b483067ea84b2132a84a75444cb0c19faa12c863681984ca0faa0f623c891e8ab860613c9e3608ac52e25993f623da7ea08a9d7d18dc52a0f185990c1c3ea83d84820c19d52480a0660e092028198c420faa0f61208cca9429e3614b80ba9fa8966132cda68b0430723c8f923f990a21d8a2ae369891e8b04027077801200b83068198c528b788f24b99faa0faa0f6332848218d83725af837e754864678d80b20418fbe40384ca01f8025191c52e02ea9c267993ba9fa88a697288de2ba893918dd2e67ea83ea83d8482314863678d871a3f58a220bf9d528ab840e42f463714b86368b081aa754840e4f885a118dc52e4b99faa31488f224789668ab8d6e4848baaa1343eb1488cee1374307077801200b852a0f7814216641df00ba2e60fa830600483ea4ab81dd0c1c3068b4443b2fd88f224989328b0a2ae01f8b75077e2e6077a2d20fa802e0c1c926363a2c1077dfaa10e83ea8b9801200b88f2927a066077868624989328b0a2ae0c19d5210382d10c1cc0a01f837e02b886aa53a8cd0b4c59a3f18555077c3ea10e82d1009d09e91582ca1fd8c0a48b80260c181de0909ec510ec3ea12e80110fae2e600483ea8b7843a41f44cb42fa2ad0fae2e68b780120fa92e641f43eb754a2e68b79faa18da06641fa2e6311837e8b783ea120a0f601b8bfe11b802e1919e36385850e3fc864a8ab891e132464b426a2de2ff82ca33188f21fd922e44289fa37f8dda907a2e9191c01214786461028599191c51e1f9859d18de2de7eaa2e641f83ea11ba2de120a0f6046801214684622ee8baa91143eb8b9a2de0fa907d137c49e9b143eb0fa92e600443eb8b7a2e600483ea754843b10e84cb360a2c110ec40eade43eb7ea8bfe8b9801200b83ea83d843a819868602b837e311919a0cc443b01b8bfe23c906e0f79e36244900e)) (q (ReplayFast.packedGroup 6 0x34f89024599ba111acd3e2668ed9112ccfe5b1443b6a7a59669e44331e5869e46f43e733798ed0e9c21ea66438b2ca8ac90dbcb368e78a5e2de42d32c99249004c02e00441a30b586b500fc03e8a1402f00b820900fe2ba13fa0e500bc1a200f87ae149802e14f9812ab088a900bc1a200f87ae14980ca00b859222a885a0dbaac20448469042cc560e2403f06882d200f810a0f692020e984d679d43a700f81a20b4810a0f68432a3f410b068803e0b4843aa408c6aa3f802eab083a500fc2d2068803e04284d622a43a70e986d1042c03e0b4802e04284ba166410ba57854647e403f0f981a204283de0b4802e3bc88aa0828592ab0a3ca347803e140892611243e7068810a0f782d200b8cd631a868235a8ef20828592347888a8f584d20f98dba8399e2213ea2850f9de2675081968ac42d308281a21eb852a35482de16382d202f8a4a22a42d31eb858e16281a214a83e600b8d1e0c4892647e82d231c47af1fa820919ac66a40c443b08281a210e8109151c31213a43e70f9802e07b81a10f9c20a06883de0f944d324989e1112c2d2362a2b90e9e6fa13441a3082802e06883a61fa83ea12eaaba30089263bc969236e8d0d0e9c8aa00b81a23588d5a0e987ea163852e1628c0211291fa22b88c9112c02e1fa858a2498d1d0e9ccd60b68c2638b438b8ac9d3e21ba29d068c02e06888aa8f2a4890d9c032174430b046a529068c02e9cd81a21fa8cd215181a306884490b4cdba365a2c9068c36647e82d20e2820a00b87ae0c2838a6e09686ade89060e9939e6cc81a26f349070088cba22d8c590b4c02e12e82d27248bba00842d30b48535194c13619443a785995be815430b0c2a016a1da1690e2c3a60e2a015232ccca77448af067963116ec0be08f86ce093928100fc03e2dd44d3134961513ac5ba7ce9d020eca1690f9c3e61fc43d30f488b2022aa49042d1ea13a8109214c85e27847e306aa2b51bdcc52259a409180c24e08f8c590e9c38a0e99f3910dcce63188efe3594193277a786278403f31b803e11640d30fa843500bc02e06480d2050860216683ee00487e6082460300b80120348192082858e20441930348142004802e064860214683ea16683de1f8460300b80120348142064908e04d8602480846a38c460300480d2050908e00b81921f88d2641b82ea38c446b31da4722da419303481360508b42004802e11a81920faa93690186f609f97167088d7e70a419300b80d2050846a00488ae42381921668ef2214840e2888d5e368822a1804853214908d22bc01211a844b1128ef122ac8aa9e79af23c79aed22acf2a3d58f3e6bd485338c822a37747e319b87e11bddc2635f9c2d11ac9e600b858e004846a1bd83ea47e95ee33187e38b18d7e8b246f700b8012279846a36c858e3578c1647e446b279802e16380121bd83ea11a44378f284351bdc9e600b858e00480d2050908e1bd852e47e87e23058e791bdc58e11acd26ade8d6e47e40d300b80d212c80962e2802e034846a12c80964b98d0a051811200495ee3bc86f6368860383b84f278a446b034809600b84b2004a45e0d9c58e08240d3004802e2fa89e62328906180a7ae0fa8c6a03485920f783d64239c162888dbe1f8836e39ca4723bc814ea7b9569034c9062fa860223289da2d689e221189e631a8366034804aa43802e48082de004846a31aa90e4db8fd232b86ce2ff46032798dc6180466f3628da28b54603241802e23289da2d689e22fa8012166813204e8f4656c8d522b88afa2c1866e21486023bc48530b7a8fea4088ae239885119beac246546033f48602317a8faa4c88aa38680d2035866e19d9006436446b396974aa68ab5222588aa11a490700b88ca27689e221189e62fa858a14a852656ca9962414f47604a47231d4f0f020aa493c1e05e0dea2313c0d14288a4e7f21a92a137fc092a9a4dbf832a2321209f712fac9e6004802e2328bea3bc8dbe371c6d61f94dbf36f859a45b849e37f8d6e1394beb27889da211858e47e858a2fa822a0fa8c17162908e16381921f88c16ade8a22331cda20e09f9d305c18e3124beba65a52a35b48cb279801200b8d2635783ea23285921038dde42348cb0048cc635797525a1802e279859a04c813a39f8dc60048d5e32e8d262fa8c163148e1a43796222118ab62324ef33bc98563d2986139fc0123578cba3498bea3058c5238690de58888464db896e2b88b062c28e7e1f982420a74ef33d5aa5539fc8ca2968f05331c012349802e0fa89e6162852e331908d39ec19e0dd4e33312818e1f84dff9eb8c3136fc59a1278dbd377c37606a8c49371c0baae1a3ee9724dbf166813247e8c3214da4b2ae14db3163858a3f1853647e49e7004820b08289e66948f4e6bb49e73d689e5187c61e8af4d9b26f92a1361cd86438a039361cd860df925e7dc4d87729837a7484d6f35b8d7e7e7a05e0df9d4535be0627e8837e7524d5f357a2b6368a2b1357cdae36ea2c5349cd268ae8d7e8ad4d27) (ReplayFast.packedGroup 6 0xc8857e50043231e2857e58042b30ac8322079956255f8a929b74323083a5164109ae90acce421ca90361d3890655941fb38a82b2586994207e94f61b49a010acce2a0ac95ea652a6d665194ba64e8c9215f8322062a1b234a8d3e64c8cba97599350acc2b258794fa67b9a0615f8e0e56b42b33908e0a10c940653f94ee324857e0c882b286c8d2a34f94e632ea5d653a4433382818a10c961267c86d315f95ad10cca9210c8142678426f1b8826d0b4c5ae38a872a9e488ee87d426f04b87c60b49aee667a84655a9ada1ca826e1de8b263848afa3b442d31b586923a282d22be86d21ca8e425a6956e6b78c928ea8a929438e810b4c6922818842668998e3248e9a1ca82d1281ca0655ba5166b74a07390872a40d890655647c767e94f267d8a0605099d91b8c6d61a48a3a1dd87c62be872a1b847c71f182c255d47c70b087c655747771758f421b8c2c233945d72b4a6d61b889c257f99962c585d51b8c6e21dd94012b4d32239082c207995622708b16a194a3b04b8cc6a1086d604b869228e95ea6518b1e28dc9c228d4a3b04b869228e8aa30b094f928ece4217d49afa0d95850d9c366469478326b94d21e097f926bc77a2f848d31b395c1210c6d61b395f51ecc2c252b47872708ad11d3c77e4108a3a46f470b3b09d9d1b8d32e3829eca46e46d3357999d1a5e18685d86e285245d72b48e4228d412f04b844616ae81209f829e1b3a6390c8ca921d3412f94b83222d986d62cd8142486812e16a94265a8966e0628f1693c45ab2cd827e0a781da2cdaa5e15885aa8f1962645145ab2cdaa5e2d99626a8388d247845632d9942a5a98a0659c44e338f8f1a9bb412f1b383222cdaa5e04c827e0a781422d586d69258ab207d823a0908d361e1a4d6129902204b870a2bf8eae0d79096ad88cb9113d8e263d9262649432394b86ce1ec86ce0c88b4213886d611389ae139a7b9113c4e20c8958e16a8562175844e1fa45d72cf86923c587da175948255c884255b45d72d08b3e1b496ea1e68aa235b999e2b0998d158c3222d08b3e2b984e21b5869615885d61fa45631a48f163568b92520956e534953e55685623908a923248cfe26c8e852e4c18a2e48c1660e46d361586d2aa44b93667997e35781890c8c6ce138827e1b581429e2a63a12784ae12987ea3c589ae0c8956e2a8dab60629aed26bd6e250743235898e2a092824226ba93235a83222a849af090909626b8f69210c842534412f092823a967a38615e8deaad9812d26be42617ba385138c6ce13887b3111a8121c09de63ab860b8e1a789138e52e1b384e21b5869218295fe050962666099aa2c6a6d61ec8c6a9dc89ad1eccb1a589869217587ea3c589aa28d460b138860a1ec860a1a482c255f96263929576050956223b95462c589af26b8ad1182e4262e48f169848e4e8e1860a1fa4b933aa86d61a582c2522942655d832658981e63688e2a1f6a099138c4e2113c27e182844e98e460b4eaa789175c27e3aa870e113c44e13744e31758ede1b5869258981422e484e21828dc657e460b3c8a54a4759116a948a9a1824b931a48db22e48dc73c88b1e38faa622b489ae0b094c536ccf221a48dc636c884338a8692210879215888ee8614dc73928f222c78a9a371876e96c8ad246389ae41c903a51d4dc721087922b091be52945d71b5869258985d62c781ce2a68f422708b4644891164d7860b390a49a71c95d5175c142175860aa3247b30b087b1182c60a0b09579182d906390860a26b82c255245d72c78eaa1a587ea3c585d62708a362e4c2c25354a372a6a6d63248b462e48a35175c5d63688db30b09485175ce42368876e1754da338a832615882c223ba02935bc20e1e5a3de40e4843083884240e4d6ba3fa9cd356d69655a999e6158c171e383263058d59357ccaea804d5b1e383268064d3705e92f1035c21e2d78e5a0358b9d34bd5ce5778c966364d273358d651d5c0421d54d0f3908751332c57e3324d0b1a99c711ece9d23d087b1339cf5655d4cdf96b99a9334c0e24af487f038887d145c51646a4ccb19889b6325a4e9331cf563d299fd32bcf4a3d599a931acc6a3d08c6a3c899ad31ccd7a8674c6f3d28f566484c6b66c8f2e66a4c634c5975a34d8d2e3808df690f4c171f6a06d18de262190a30911acf1e11a45bb1b585b90f8c3e218d4c030238f852e5cf362e540d312780d11bdc53a1bd4beb3ca96812eec3da3c347bb24c87b92e2d3aea4c43473c783452ddd4a2530415f05d80f60574b4b15a93812c8cf4a5724517407851500bc02e85e4afb3c5802d27fde9a86489fe86f4acf2d0a3f68fc4a4b3d28b1e4dc9e0d034c11a03443e72b28e060f94a073cf8189112cf1e11249e70e09cd9241ce062c99c7246ca7ed0a0cf2a0a0438b2c98389240cc9640041b705281b5232e65a45948af2ca8a062c88ff62b391ba3b5488b2aca6a11ebcab299a42d35b382d1165e5aa8e745471659e01140cbaaa0144ff2d295a1135ccbe89a44d3)))) (q (q (q (ReplayFast.packedGroup 6 0x55a8f4a03582b202da47255a89c291c956a941955e98d911e8f88366941a472a9688ee3bb414f09f870d035c2c20ac812eac59856053836602d812eac582b23968b9e233aa5a87685d607d859235d80d61068b8a3c49a8a14f80e23259c850acc2b204b90f50acc14204b82b227883263da87f210c85923248cba366a3450c9c1420ac812e1f785d61648c9232e80b6278a47204e8d729418b9e38aaa4a0c98e8a8d0a32e39f9d910c9ce2a27087968d042b30d980b604bab161f7859203540b792c83260ac813204b80b666a930a4c1813a2ac844e40881fe6228e2a9b5a7aa03a95fe3378cba1aba26902dc2b2462812e0ac832604c835e4c094d64bf813a2ac844e0e2894a07fa7aa03a80b638a988665b95fa32e86ba32589090d7c2b20c9812e03c8b66050835e04eaa46135a952076844e43a91fd135caca06294cd113e8aa08690ee8fba83656192a90d7d4de06299850c9e4b20ac918a0c982b204c812e0d793e64fa813a2aca496050894a25faa466af80de6b8838a9ea821a03a9a92a2a96a232581da400438b40884e50d7c3260ac812e0e2923648e8142551aa46558835e54c88ee195435f03c8b3604c812e0d7438b0c982b22d9818a0e28b66062812eabfab1605086d260f9ac64f29a710e2cb3604c812e970a5963d9939a4e5835f9ea835e408a7890d8d21e63d43270ac918a0ac814203c813204b8b5604e8ab2a91a49625f844e1358516275856207681f638a832663b83626428fce63643271db85d29a3838a04e812e1ba82da1e18062252821a03a885603780ba02fa4da0738ba62eb83261a68e621629b2a422819a2ae47874e4902a48c476f6b09ae66809a966498cfe1ca88ad158e8aa08684e64b492324fb8e9e4c945172cda9769ea80f613981f640885d238a82da40192cd139d0ee8fb89ae4b344d711382b2925897e050812ea918ab204e80f22cd8132ac5a78a9358d3607681f638a894a01880de13680be9ea80ea13581ce0c9c4e60c998ee6368d2e40044e7613851655743271a68cba384a04a89aa2520c9964225544d76b09ae66a589025a9444f05082b204baa4603c8b66158835e11384e60768e2a17583721a984d5139c12e0ac814203c813a158835e2aca96e9ac444fa918b6654d818a6788aca40d844d0d7c12ea91813a2cd8132a5da7aa03d87860d781f640885d238a8bb60b782da0b88bd234490061309466162876e139435f04baa462ac813a43ba9d609da3eea7e8bb60b68bd2a0d8d120d7858a13047871e181f640893c64cc923e94592dd1e1d0ee8fba8920b6a83641892dd158c12ea918ab22cd81322d9ab169e28d360768e2a93590229ea80ea15884d61a784e31a9aa15135ccba1388aca06296ae1354563390838a2d99536641856206286a67b48ac90d7cb5604b87de9d58592139835e1db477715a8d422c841e7079a519175c12e4fe443304b84e61fc436704b8a9d0d8d92252b988640e99250acc12e2cb812e2a78782139858a1e1812e050879238aa51e0ac84320d899166b69aeea1186ea3848366878436310c869638a8e8a89242b3947812e05087921e084e6162878604e82b21ec8e2a1baa4da0d98ba60d882c252194d69f090ca53d42b30ac85d63318cae31b869e1dd45d720886ae0b085d653e42b32a682b238a8f3e21089c22d1912244598d21f1484312c86e91dbc6a6892a03e0c9876d208c2c252c47c70b094911e5c2c223b4793a8c8a02946a83699181e51e1c12e1e08a9e09f8eaa5c1478304b87dd10cc432645869a667474f369a1691bad0068ef8bc51b8c6127b940eb03a91691b4c78e1e598691a5c78253c8782601878e64f45170538515196dfe289b83aa76545171e48d4214540d72e7a7aa2ada8ea4e880d516bc88632e44331aba2150f9ca5629f82610b4ce3e381a42296642b32c68b162b241e707f8822079412f92c86ce04b426fa83818a45141fb554936a55e412f04baa32495a51a07fa8369918c2a050813a98f81e7a1aa3ed04bc1fa09b812e3c5a4f66468f3e645412f09b81fa1b5812e1a481e6620986ea189492621987e03c8a92962988d079c26e07e8e2a1b5812e1a481e662895de64594ae648a85e15f8b3692580f293d820e0c8897e64987da1a5a58635ba15e47591da1ba8ec68ec9172828a1821968dd612aa86d079c26e07e8e2a04b86920ac81e61f6858a93da85a3a2a319079ce2a1b586920b48b3603c83220f981e64ff857e1a543e71de818a38a83e6578990e64a8c922a4a5890f9c3e65758ac257943e715f8c921a5a17e0f9a59632e42d31b595da52a8e8a15f877a86142b362687c652598a603c98aa1e58ac109bc1fa1b58c6e2d4869209b95c228d988509bc7b231b869239082c22d481e61e141fb1b5812e1a4826e2d98b3692580f293d897e3c587da0c88e2a07e82b20b495fa66a86ba15f872a85d42d316b82d25a8a72e15fa1410c8e3be9e385d10acc2b29b583221caa5ae536999666c8a92415432385da296) (ReplayFast.packedGroup 6 0x2f58bb2388a37a00e8bb205080ce15da1ce167832684e84823879ff5017c04a7938bd62ec8e224f493da05f82b23de84fe050805e8de44ff0129e4e4d285824f4817e2f58bb23888f7a8738bce12e8d150acd38e4f4817e4f6804a09ede4e2f58bb23888bce3448f7a8e6404b012827a4f4817e02d8bd62ec8e2203d8bce2f0855e3458b3a271937909ed3da02d805f34080cd012c0b601284fe033827a3da8bce2ec8d162f58e22340805d09ec0b62f38bb2345804a13f80ce03d855e2ce895225f89c634082b24ef827a4c942b32c78a9a2d1911e4029e0e0ac9311017c84a8de404b01293f24f08b164fa80b603d8bce2ec8d161578b3a2719376212a839012c03a017805601282c2947a991157c0b6a8b44ff2f58bb22f38bde2f0a1f105ec0f62f58bde1ff8bb258b89764618179060c18203d42d3744886e86442af2199d5d0a0c4967d6427b2a28a49083c59249ba0be121a1c106dcfca1d180b615780cd038c8e292a8939033c20e06d80e2033a4720a0971a94b973a09e97c10a0e51e083c0ce0b0820d09ed322290420f515820e50d8e4206d869e03385f6290420f03382c62899456038945e941828229089c26e481daa9641b703896fa03382c29479431052c2729e580f690540e30528a260388282033908e92ca50658982c250d943a96191d2477900a44a81b6511881a174944106dea3237c80ce4238b1a50c959a29040e30388a26052c2c603341170d485c5038c116052a47203880ce2a28b1642394422708b46447a3e291c80ce2a28b161b3821e2ad825a07681b650c414b09e911a41c820e42382ae052827a448911644690720838e4a4238a42458942e44f902e3429455052e52e05242af40e8a4109ed08e033a63627080cd083c14a033a52e0b441b72688a09052c0ce2a28b1642381b65bf89c20b08b4650d911a09c9072983814a5ac41b72908e9206d8e4a0338a8a2c5908e27082c22d186ba50e911a453827241ca7964bb972906dce4a0338a8a2c5908e1df89c29f740e3083902e03881b60338b164238662446907209e91aa961913e5ad427b42396fe983913e5ac420f03881b60338b164238662449917244890b226d8a8a325820e9b38cca33482c25ac8d2a5c296aa50d420f0338b164238662448911644690722a298d29619731038c1b60338b1642386624469072290820e09e913e40b82ae40ea52e03842af03381b60ab82d30b094350abc0ce2c5908e198911a41c81b6290820e09e827e052e6769e5814a2e59709083e52e083427b42396b240ea52e50b41b704580ce2c5908e198a472449917226d885e038902e1b587de163942e45da6cd038c0ce2c5908e19891323ec912242c89b62a2857e325887e3348cca038880a5128d2a21e944620f88de06d8979083d08e45591aa50d41170b080cf0338a420ab86b204581daa5480ce0ab86b22908116076958a8f8919243c90b61f18782289827a1db89be34387525c68a3e2ac8a1a2b541171db82d21e08a2603382ae4238b360a78272517818a5e3927a49f811609d86b209e8ab29c49012435971a40b979e468820e1a984fd0b4c0ce1e08a262cd829e09ca78a0ab86b21f1827a2178a42423865650ea71245d94361df82d1195c0ce1f182ae1e08a262908b369e286b209e908e9c49b4632382d10abc0ce1e08a261db8b36290908e5f0a4b251582ae9c4a78a5c497323a796f10abc0ce2aca4b25158a4219582822c9876e5f08e921f1827a42381da0aba5122828cfe439978643490d65e5815234f8b99195c65603347c7033827a2a386b11ecc73688f4787088815e99d478346780cd1dbc0f2033c0ce289a4b21db40cf033a4b251440cf033972e42396ee5ec8a4240d8e9a1ca970e1b3a50608782822a4924281091ba076825209680de2ad92c25da40cf033970e94b945258982825bb8a421e197b1033c78287686ce1f980ce1e4851a1e6eb323da47932e78f69033c0ce94b945258982824238a425ec818a5e08b429e2a77607697ba1e6a1511e1d08e062869e5e0894e9df4783289a52e1dbc2be514470f0dea0591aecb1e47246b30a0865709e885e175c1fe50f99710a0c5d61ac97ae19597a25e9827a2908e92423818a2b282824a397911acc65603c97a1195c2c2175e4b251345d326ea8a229044331568432113459349b8476124a135162e73e1629fee1219f31162c47e125a135158de127898e6e78c453f07fa7b1145dd960dfa08d139cd7a360a345136e982872a36e370a355135c4d6865a1aa360a1ad135c4d63698d8e86e44d731ca199113e33e3678db68d744333648dc28d2441f1ac9d769169cad0e2c48676b436714785990d7e9365484327148851e35442b315d929505ee89a05e8d4d04bcc966a440d76be818a6b140b71e0814216480d604c80b604bab1691ca7120878ab203ca496941888a07d8d3638a84daade8766408a7aa02f841eac98e5e394827e4a78945035c0b6035832691c82b255d432703582b202da472)) (q (ReplayFast.packedGroup 6 0x24e47fb2be9c3911bc46e1fe4a4b11b94c91f1c46e1f146bf11b86bd290c46e919453b11b8539051c46e051404b11b80490d9c46e0d940cf11b922502dc0b60334a3f11ba62d216c46e2164a3b11b9c150c2c46e0c24a3711b9421289c46e56d4a1b11b95a9078c46e0784a0b11b9655281d62a0334a0311b907527bd60603349d711b9509273c46e3e341c711b81c5271c46e72449bb11ba93526bc46e30149a311b92e9261c46e949497711b91c525ac46e433495f11b8fc5172c46e17242ab11b82a9256c46ea51445f11b845d255c46e33d495311baa25253c46e978494b11ba775251c46eaa6492b11ba565242c46eaad490711ba921240c46e6c748e711ba485238c46ea2248cf11ba89522fc46e4e148af11b96e5221c46e9d8487f11b89290c7c46e0c742f311b82f121ec46e913486311ba40512fc4be03344b712d80cd212c46e38744a712980cd12cc4b203344af12b80cd04ec13a033449b12680cd127c49e033431711b8315166c46e166445b11b8459167c46e167484311b8d21119c46e119446311b8461099c46e099458716180cd111c446033483f1d18259208c726004481b0a6a395202c99e3de465304f8651200c0f61ac47ffa8c925607f81e650fab5511cc0021ff847611c9b491ffdbce11f9b411fec0920a5a45297f47f388c8e6e8b147d71fc87d686a47f311d849284847ef8c3a102121a2891f5c48682b468791086851f1c11a0789c151e0cafa8b7477f0a68c2d045e2b67e5848e859403b00e8115079c03a079477300ea665194c03a194476f00e89590aec03a0ae45b300e85b11dac03a404475f00e8949048c03a048475300e895d1d1c03a239428f00e828d1c5c03a22f470f00e9025070c03a07046ef00ea661089c03a08946cb00ea3f91aec03a9a246b300e9021171c03a17146a700ea3ed1a7c03a8ff406300e8061198d1f204bcc9204b465b1cf872e57146577269eea0e49f150eac4960ea9d2e0de9cd50eac3aa0dfa04515fc47e15f464b1929fd611fa121192c4961219f2518fc63e0eb955518fdef60e59f7118ee22e1c39f99187e33a81f839689745f702d8d1d17ac65a17a83ae0ec9d3117ae56e7e345e71799f9a192a169179c5e6122849686a45e77f584927d245d302d917d165dfa67fa84927d5435f02d835e0334593164861e7e5459318386167f3457f0ea9cf1157c13604f84c113fcc0a01f83ae219a7be59444c300e8595109c5e61fb441717a863d08bcd0208b435b3588f690c9cd0634099810acc79e41e8fa9051c5e6051a5fe0138e3909ecd0634099dd08bcd06551420326689b22709a9903de4b2014820248282c203d414305080cd080c2c603dc2e20b980f60ac827a4b193d60af922a1c5822e4c792f608093cd08bce5a0b782e608b868d0acc0524d1827b03c80f703d80523dba4f503dc0524d193de0ac93de03d855a4b180524d1827a4f587363c98e921f5908241c8ee64f342b31dc876a1d7922a4bd8fee4c740f703d93de4f580524d192c60b882e60c9938a0ac875e1c0931d0c9c2da0b8805a2f48bb648842b33f793cd03dc2e20b6805a2cd8ab22f48bb603d8b7909ec6aa4f340f72498d11016c4c254880cd014c05293d84fe09e8bda0b68bb60b987da3899005014c0b6033827a0b882e61c0855e2f482da2ed84fe01483261059f621208d16831405300e82e20b987022f68bd20b6805a00d80520b78bb60ac84264a180f61f6906a0d692e218e95f103dcafa0b882de27b80f5157c73e1c9932914ecbb680844ff02d80ce2f482e20b68bb6345952112ec9c24c744270ac82e20b9870202d80ce0b682de163924e0bb9f927bd864e4b886ce1d942b30b882e61c080b603382da0b7a1e6830a02e7d884ee0ac82ee4a1858e49344170c9827a02d80ce1c982e20b987020b686ee41a87da93d80f50c9c27a02d80ce1c982e20b682e68309f1a17aa0ca1f6886293d8af90acc2da0b9a13d09ee81e02d80ce2f482e22ed82e64b58d16340a0c504cc13203341b72cda7b1060e9f2033417f2b9a7d905ec03a0b8a6c903dcafa8a6405f0d89925015d87a621988e2b19875012c426a02841500ec6ca012a4f6012803a1ea898500ec03a4d480b6015804a2f38bb234592c9015c03a157935100ec03a01280b62f38bb234592caa8b403b00e925a4d3403b00e8056017855e4ce405f01280f62f38bb22cc92ca2728d1602d8b81015c04a2f58bb238880f62f387fe015817a4b2897605d9d82345a6fa06d84ba1d6a176861a0ba1b9930d015c05600e804a2f58bb23888bce4ce8d1202d8f6649aa379015c03a3c580563cf9391015c182012403b23c817e00e855e017403b2ec8bce344804a03d87fa00e88020159aca273a3ce644896a14b853a5d48402a99417f2ec88f22f38d120128bd638880f61fe855e0178cfe6b299121d19752103a1bd017d34e4d092624cd404b012805e4d4934e4d08e0605f827a4ce405f0b1805d05fcbce2ec9222212804a3de9e4e) (ReplayFast.packedGroup 6 0x4ac33604a858e02d8d2e1cf866104ac33604a8bba07641ef309809e0c541dbaae893624689261ee87da09493b20b7858e02d885a076801e29481f6194829611b8f6a35d834e0cf80e226b865904ac52614a851a16387da02d82623d9887607b812a09b8bba0f9a53e15fa67ea7989de33686be72c9dbe0659fc1098c2620cdc7da09bc2deaae82679ea8651098c0b621687da16381da3da401f4ec826294f8ad629d801d076cb562ac841a4eca53e222801d06dc58e174412b835a22e11f83127df403b035803a015c926925403b03583ea44187da04da5963d98b3202d8b5604a803a16384de0998baa2f2850238983363408d467168e6e71b403b04a80d60fa910609b803a27a943e0a581b500ec0d60fa910604a826e02d859a146a59632e82e21f6813604f8b322d580562aca4961d192ba1d78e2a9ac890e1d58c360a5857a00eab25015c0d60fa910604a80b616687da04f867e035a5963d98f162aca49638aa6b225f9006076805509bc0b63d9859a03587da9658f162cc8b0e2ce829e19f81da1758ab29258e2a25f9006015c4e2015412b03587da04da5962cc80b62d5812a16385d609b412b0fa84de099850204a426f03582e215783ea1f681369658f6602d8cba0d9812a09b81b62ce895a3ab836238a8c36247a4950d8ce2640195ce78588ee89a426f04fa5962cc827e0a58b922dca6b106dc13e2cc80b62d5896a925412b7029c0e35e9c05035c0b601780d693d87da21d83de2d140d71fa80b62d98f163d98876016892a0468b3602680922f69bd29e281b61198bca9ba87de1b5a42aa1cab8217e85e60d88c9251988d1017c6921f780b62cd86922548a3a017829e25186a5017c0b62588f66254864a04a8b36035858e2d988763c58b560768092ab596f627ca3963a3826e32486ae1168cba2ab8b7a25f915a4599072a2b805d09bcb661ff826d192e67606d809228f412b02d89521d480b61a4812a144c94628f412b02d869228e812a0f7c94624a412b2cd80d616380b625888763c58b6604aa97632e8712116412b2588f6602d812a3418d026b18d3e6a7412b035896234a855602d88762cd858e2d98f663c586927708c060a9812a324845a32ea92a2ab8b7a22c888904acbc234f9429035c9623d980b621d80d604a8b36a5d870628ea7ea99d814611683de7708c060a9864a351851252394762359479192e12e8b5847e7f943df1c18d063408d7a08b9ac660f928a4be414726e827e2f6412b03580b62588f661668ca63288b562cd864a0518bda2c08129051c59a3288ca62cd864aa5d83de21d869228ea7ea99d89462d589f2269ab06051867a401878e22b8c05192e4d609f869e2f540d702d89623d9859a3c586921928c7a903840e0f785022cd8a3a41684de8ed8a1e2ef87529e28292076888a21d8b660359dc21b48a22301cbe28a34a230a9818e51c947e9ce94751b4ddc230c8be213e818e73d40d708b8d063408a220c980d61b493ca60f4bbf21d850213789f21a48b563058caa2ef8eb63014c172d5ab72301c946269464b19280b621d8b369e2827e2f6845a1c08c8e39b8a22a7d92b69c04a233418ecd192c0b626e80b616688761a4845a39b80b62cd8b5625196da38a8146a7d900622b445b1928a2104ac956117812a1164beb9898cb9106c0be106a7120da403301380325bd4be32f8848611f9fb52f8df1e125a105250d59e0c3478f0d18942525878e61b49470208092094460b1378bca02d89baab5a6fe2d0860921fc87e2eba3850d7c0b6251835d2f7e7fe627465b19695e12eccbb293d98bd2f5cbda0534bd392c94b12eccb6692caa3d23ae4b26cb471f1ce871e62943470d180b65f38bb223a43470d18bd12eccbb22f543472f58b660af97ce15d8bde3c58f665fb97e65fa8e3e340818a5f5a5965f489be2fa8c8e5f699d60d14bdf93d8bd72f597e12f6c29e02489292f5c2c22f4e4b251844170de8415199c39619944e735f84e52f3ca3602d4b3b37b8b392f1c07e607453f2cf853d171e4d61714acf3ae8acd134cf1e1344bc3505967a062965d2ecc1b6070c0f60704b9b0e09cc927ecb9a27e4b9f71f848671d4b9b4a2a9412e5c0da0184b93292887a2ea9b4d2e2e04689986068934b5374b84867374b4736f8b467c584968364b4711f84867e04b3b1bf95392cbcb2e6d09b661249b492cbcb2e12284966fb4b2f708848e6f349f34df800270884826d2470b27c8b2e1c29da52cbcebe3b19da12c9cb2686643c374a863e2cb83aa0e683c27bc4b2f0ea9d2a72883967254b232cb8b3a2c89c9d2cec48e1249ca52cbdd1272d848a7514b271259f452c8c4967404b1710385a1041ccce04199c12b4dbe66fa8b11210c43e2104ac710f894d2b0dfd28d686327b5415f057876d232c51e99d46c707f86c511ac99a23284692aec0f6157478b1de878a6234a9f37caa321e54a9337caa3223b4a8f33b84651afcc2630e44d733b8461113cc261af4433135843236a844d2a2cfae))) (q (q (ReplayFast.packedGroup 6 0x47c0b6174809e0fc87da28f96f604781722d5a4eeadc93b2206417302d810200781724dba4ed05cc02256ca0fe8bf84868a1404f02d80960138a3e99d404f2d981021e6809602d85d25bd804e2d983c60fc83f6040801e1f689ce93b8fae2eb85de2a7a1de05c8d9a278a30505cc67a2d9878e2a7a1de3198d9a278832687a8279054ca2a28b410300780b613780db2eaa4ed008c97e08088a2366401f008897e0078152036810226689b226f8439040c02225f801e054820226689c24e9855d036c0da008801e02d8d02040415305da7960ad8b0a08c410399d88ca05d820215782e693584ba14ea0c5036c01e008897e0db401f008897e925802216387da0078052036826626f812d036c9c226c9665007c1b60368022007858e1f680b61e481023608d0205c81920bb869a05441932709919054cb461489f85040c1027e09fb67c18152190817327099a1040cf060bb80f625f83aa11f81722d18522147810225c826601741730bb80f60dea00e040895e1488266194a78601741537e79f827ed9f061cf86422709881036c01e1e480b621d8a1a14e802225f87da09980da246865201085da401805e04ac85605c896d036cac602d405f017898e26d98fd017d8d626598cd00ecce230e4023163803a02d885a1f6805221d82660078926925879224c92561948042286805ea9f8022176900634b9fc2896a07a105a20d033c85a008405f39d81ee094403b06d805e04a803a14785220b8858e1f680b604fa67603380da0998cba03fa8b606481ce0548cbeaa99fc2125a339054c2c259da89e3ce412f59382c250340db017851e04a813e04682e200787da036801e01782e2147811a04a813e08b803a02d87da04b8b421a986ba05481222568b1108bca6a29889f62e5415304f811a0b88bce0728062036c75e2958a5e036412f294875d048c27ea878b11033c12a017801e16387da04b80ce18f863aade8f01033c7da163801e017852204a812e02d80ce0488496897a046ade83827b641237de9f867e0ab7a35e8121033c7da163801e017812a04b80b603384960eb837a7b6ab7a81f40cf1f6858e007805e148803a04a82e20338652a2da7aa2778cba7f0412f0b880b60f0826632e412b01787da040c946ab5403b0178102163803a07341030178522007858e1f680b60408beaaa9841e187830a1258d02965812e7f0410302d801e1f6858e0178b6e04a83c22dc8f6614782e215681027b6863a0208496340811a00e876e7ec9dbe0a9957504accbaae0a5962f6827e44e41237b6863a1259f7d040c2e231e8c9632483c2046830a020a596435876e32f86626a584d269d40cf0e583ae7c18d7a7c2405f007858e1f680b62d181da07e80ce0178122257ab7a056a67611682a632483960eb95763409f05017c7da2518f662dc80b62d1858e073805e96590d632e845a1988c8e494965a591878611a815232f40cf02d87da00781da04a815a07e82a62d1858e99d822e03384861258d027ba942604083960c440cf02d87da0078b46076822e3c5858e033891e04a815a07e82a699d855a1558d2a373917a44a826e04080de42e916641c890e4958052194a7aa2778d620ac952a3258313ade84590ace63655995269648a963258abe4ed426f507925698d941908bc7da007812a99d80b605681fa0a98b46163822e7e7a05e0de86421e4940108bc01e16387da02d8d025098d8618fab7a18e41fb2f88b85056ddc21f4849607e412b02d858e044895e251825207d80521bb87728fa89dd048c1222d140cf1f680b6276893e14480cd048cd86040c3aa08d86560e484867c140cf02d87da2d1801e16384c625196f604080ce048812a83784827e4412b99d812a76d82a608b412b1209dde80082a60de8d0650441233019dc27e7a05e0a9837a19080b24218329033c7da02d8b4600784c61ea8be2033860e11f8496803837a26240cf02d8be21f689465bd810299d8b4600784c61ea81fa0a9822e7c19f2a19080b21b982b2056401f1f680b6146852a149801e048812a03389465bd811ea9095b2098c202076c37607684861259f21076e11a11f9fc504ac01e14680ce14a812a2d7858e1f681da94f9d1e94f894602d89f20b78136194a5521bba7aa0d38e2a16b86ea34b8459033c58e1f680cd076c2de0764237726848672d41fb0e29dc104acf6a048c01e149851a0b7858e1f680b604aa59632e81b611686623408c0677082a60488cbd04ac01e1f68f6604a851a16380b607e8cba06d8b46035845a073949e56541fb02d852699d852a146858e156a3d20c381eb02d80d607a949e30182a677041eb55081fa55d412b2d5851a0b7858e02d80be2eea5962ab80ce27c80d602096f69258b361ff86a622c889e223a39638a829e30d823607a92822a1869e394867628598a222ba0c5033c0ce02d401f02d887602d885a249a49e09887da04a858e0c48bfe149893602d801e09493b2294846e073882a2fe8561098c3362ee41db02f8651) (ReplayFast.packedGroup 6 0x1249bf9048d4b63cd94a9040ce660409ff639c9fdd040ce6e39a9fe1035cafa8ba40cf54b8b7e36ea88d031c05e1f9403f3138a89006c01a38a803d006c00602d801a00f84726cf80c6307883a9ada45229040c700180b6006803e11c9b3e2ba8b0e11b80c624c8981031cc1e21080b5011cdc23638045017c0061f7403f001803e1f74047326a17211f9f5100fc0b6006803e17d89263e6801a17d86d600180b600689262df813e04d891a24c80cea2380f600f84726cf81221b386520c880421c5866234b85fa1cf82420118c5604b404f2a899f9011c0b6a2384726cf84eaa1d85ba2dd403f24d8875007c13e011401b0168007001801e1f680b6035801a00f804e040805e99da39e2978a7e03181da0518a3e366808266641478e78a7e09c8b422378e363bd8b61031eaba14e855d017cb5a0178146aae853a2d088de04f897225b8ef6298885611b86b9017c59a2d681120a499e631d80c628e88561088b422378e36314831a3be89f21d28939013c0d63da804e02d801e166803e0068b5a03580061f6805e05d8186355819204daaba27889f2206a695064c0b6166819224989f22b3829609d80f61da419325196f5061cf1229ea3da99f897a37f96f505dd9e608aa53e3c4405f99da39e08a8a823c4404f2b98b0e0a781c22c1801e013803e00680d600187da3da8ef6017811204daa41017cea22c38ae60a7809202d96f6249ab6e02d81fa2d1805e056cb0e9468e29017ceea56e878d013c03e0358799011c136018403f00780b626ea52e02d811a00788620068b5a25589ba09f83ea03587da00f829267993b21f1403f19caa41006c0b60078102166803e0fa89ba006894a2968a820a687cd00fc0b6007804699d810216680d600187da00f81fa05682a627e805e04d8a920678d02013969e014404f03d804e07f89de38aa34d017c9da098403f02d8046166aaba216892604d813e1a080b6286853aacca67620e8a160d18176adb804e56e805e1e3803e7eb847e83f41771ae80421da417326698fd051c14607640470118975051c19e05641033da80d7001801e3d9810202d81721668b36a5d817628e80d6051864a52781fa0a4815a0a9948606384fa1419cf60f6a00d05dc9ca44185be1784173aae885a9289105040cf66001801e1f68101011c186011855d040c0b6166855a2518ab203aa7ea99d810205c8766087a7120d2828619e81ca018811a01481e905ce7ea99d855a014860a07a40530148651047de621259dc5040eaba2cc89262de404f9ea86b1006cf12747845d001c7da02d810217483f29cd811e0018b52748400702d801e04085d20fc87da01388f29cd819204783c605c800673d9ce673881760d18da635e85060069cfa08a8b9d05dc6162739cfd001c8f206480b60fc83c605c8c420dc80067519d3619084ee0cb80963fe904e05da4ee2738bae753862217c9c8e7468d7aadb81ca1769d4a0a3936d001c0b605c8c421ea8486758864213b86e60cb8ffa41e879e0a882a672281862d088de3eb86421b984ee310832e3fe907a1e782a672287a23b7904e3fc909a75c88f275b893a2fc88f67668cce11080062038c8e1b041737359cc61219cbd047c7da04085d201388f29cd81920f183f60dc82da00780b604781ee121822e068817281d807206380aa0809dd5068c0b612188f202b817208c84ee068860618589ce8cc423301ca2f5068c7aa068422f12188f2811a24613b8fae2e241ef04787da04085d201388f29cd81920f180b607ba232888a03a13b8fa6889891e369a22907be73604087da174804e23c81920f183720b6801e07b8172814807206380aa7748203157829107bc8f202d80ae01c8fae02d87aa8a086421998ffa273904e8aa8e6e1b0411f1f68102174804e23ca73606483c602d811e832a00283780ae1998ff23eb909a1d8a0e1047e73604087da174804e23c81920f183720479ffe02b88f206aa0d22478072833411f9cd81021f685d201388f2064837207b80ae04781aa83f891e83e807321b876201c8f3107be73604087da174804e23c81920f1837202d87aa3eb89ce801a0121d8861639ba6d1047c0b61ea8c4202b8642a37811e3fc8612185909a3eb87627a2888684441930f183f20fd837202d87aa1fb81b607ba12283aa00a835864208081921ad8506142904a778a126426822a84588fa3eba10d080c616273a12907bc0b61ea81ee88ba05a19080ae13b832a06480963fc8ffa426904e3eb884a27386c28a88be68b38072383881507bc0b61ea8486899a08a13b819218589ce8d841b77629d421219cf1068c4ee064c0ae19086b60b5832905dc7aa1ad41733eb80b5047c6420688665013e73617483f21f6825217483c60fc87da013a46e2b5404f04080b6013887e1c0404f02d888601385d20f18102007a3be0478f66289a0c631999fa67d8e0a627411f02d809e0b6811e28f86c9047c0b600785d201383f21f6811e1a597fe027829a0a5a4ee92593b2adc8969)) (q (ReplayFast.packedGroup 6 0x229866a8a98e1a4b68bc503acd2a155403334a80de75182ae1698032103aaa500cc0de7519e2a7e782ca24085a60cfa2c60dc83da88c8bf630fa05e1438ff275c80ea0c2803283b8c0233381068a986de1fd807e4428e1637685de2d340eb0dc9e2a817a2320209f9e04d891e8a9807e38592da1868b4e03d9ebe072a562018a46e03a40df0379e2a0639d450cbe4f61e0431316982af001814a1e042970289ebd09ac8a6291424b143a05d08dc8e612941fb0ef83a28b188e67e741ef7f4a2c211fa11d07ac00e3de41e307681cf06a8235068d1f6125821d065d0521b3a385064dff2125a37505cd60e2daa3c9048c0820448191027c222a3040170278015047e166569a17102cc52202c812205c811e02d8006275819635fa2c21259fd1047c51a147852204741978ae84967f2417314880b20488d8236b8172146851e047c11e169849d05cc0b600189d68b984967fc4123146851e148811e1278122169814a00889722708171048c49e146851e148811e169849e1479e46148a2fe05280068d481fa0a988ca04840b3127851a147852204781a202c81ce8d28d8a065a351073cd8e36e81968dd40b3148aaa602c84960c3832d02cc522369851e35e9e4a146a08202c8c42131849a0cb83829f3a87d068c522aa9851a147811e068849e0c381cd068c51a1478522047849e8d7a33a365a366065c006169411f0dc840a10183ee161aaa604781a2073a33a0659e55047c32e1258bf60479d7a0a1a34a07a9e45047c496363811e0659d99073c4960cd41a3762800a3609d8d054cc1e00e414b003a4f5043e27e18b9eb503cc1ee624872e631407301c9d5a8bb886e8be407301c9d5621ca2f101cc86a0ab40670038f71017c07e594401b6da8b2e078400f02d80060068376003811a0c2810e6da8b2e07887de2d080b609080529e28311003c3960dd801a001810e04680b62c8800e094805e01c8786019809202680f217e8296054a52e2928cc2ae081a217981ce49195d62fb8c8e31f81a627f8dfaa768d0644340f3001805e0dd810e003801a04680720948786024a5be001805e0dd810e003801a046807209480b69f58a4a052a6e901cc0b60d788629f5405f0dd801a001810e04680b6003805e28d80f22568eae0db886233c8b0e2b98b2e6da8b2209486ce056a78a2f6813e092823a07d86b223c80aa06981aa045891ea76834e1a7826a31685e642580710d3cba630d8e629d08cb903cc05e02d801a001810e2c88376094834e03c839a1ff8e290e6c00602d9b6a2cb86cea1c800e0a590521df8a9229285fa068878a571434f006800602d800e0d382962cb9b6a1dfaa322a785fa4a4434f0dd800e02d90520d341a315b81a2ae085e60ec9f4e35e9f51043c10e01743971b5805d0e4c0ba194438b82a8486859437700187de001801a04380590d5c2921f584921218da682a42930a48db61d342938ac8daa85941b306ca16d015e16e8b18d928b5401b17d8aba015a736006405792285f62498936015a42604bcf9a3da410f025810e02d40cb0328291015e736003c00e00180560038de690a915e0a74057876a701010e48a1bfa451003c00e17d8b42003835601585f60b9800602d89322498376922a6fa046a5ca1bf838a914a3f62d79b52707a1da194829e04f87de44f80428e182421c590c66c0812e26484290e2c006876a59d0ddc35697280190d5c0b6071827200641c72c38af62c08aea0714057003805617d41c71be81c50a5c356ad7400f02d805e001805a04683760d5800e03c836e0a58b422cf8a2692c87950ddc0b6001805e016811a00383760a5836f3aa89590a5c0b66da805a0db82969e243772b98b4200c830aa5f85763c488be151400f003805d0dbc87a1098a49003c0060168b3a02d82963da8b360a7a78a0038a490a5cb2e6da80920a5829a090896a2c881aa045436318b86327e743571658496123a1750d3c43e292434b2b88b4256c433f10185a50cddfc23609fd90cbc32e3698d8e7f9432f7f18d7a7f2432b09f8b4216c432710285a50c8cf4e1ec431790989090c4c0ba02f85422a385510bbc2261a342d74629e75094c2da0b8805908bc25208b42b767182c253841170458b26124848a7f1420726689be683402b2cf802a08182b1079ea3249581e6ad542b3128829d08dcc4a08d849611f9cf50a3c7fa6dc849671942877bf849681f427b0e69ee909bc4967f49dca0659cb909ac2de0d5870d099c73207b4263098a00a0df9cf1098c3b20e09cbd094c25281a837e75742530ec8b9908bc22e7ec42330af82c6507422f7be839a72a422b52f82c2657421f7f89f0e0e69cb9080e2c6181a2a507ec11a3c2a3ca256410f1b5810d07bc73e9c341eb01b8e15068ccee3358059064c0ba018418712c8f824ec84b20fb8ade2c089860a740ef03b8fae03b89ea029c14202941470519c6505dc13201840ef16d8a6229a8a4e03b80fa09a83fe23140ef02582da2988a4e0c3a9c604c80ee1ac4147) (ReplayFast.packedGroup 6 0x15807a00c89669eb89de23c885e01a9f9e01691c21bd812622f891e14d807501ac0268b5a4ba01580268b5807a9eb803224791c2817811285ba28e83b84ce25988f2094806a0809d46027812101ac056009a2d600ca16e01a806d01ec03285b830600c82521d48056009a2d6259803285b8112a30806d015c08e00cc05600c4077484a2a5017c2760184033009a2d60faa0ee00ca05e0b3855a01785a60dc807678a819e06384f27518902020833e0fc859e8b1a2327e78c422fda28e90c82a61ef86423fc8ffa41e879e1e9842e83186f23b782e61e1920e4428e4601e8f16373a5463b8407b0b5a2dd01dc05e00982aa8b5405f00ca05e009a2d60179d4601da2b60679e2a021a2c631084b27e78bf614b807a168840688c82f6a1f8fea444808a8a989be8b1a2b632789c21fca2da30a8ea603e8f9a635408b26c84fd021c52e2c5407b0dc85a101dc4b27e780268b583ea83b807678a807a02192ba8a98106346408722c889e8b18d4a8a9407b7e78372101871a2e3a2323f592da18682fe7afa2a622780a101dc0ba14b89669fa405f009a2d67089c2606a818e8ad9e2a050a7ae3e79b169704033009a2d64809d4600c91c20374033009a2d648087e27514027009a2b600c807a06a9d4500ce16e13280270099d4600c81a685b4057003832d009c02600c8d2a0178402015405f01780ba00c8d2a4ee8055017c032022802685b805e81783d201d405f78aa16e83b8cce01780263118086942408b00984a6009803285b80872418077364a2c500cc02600c849a01d9d460fc831101dc2ae009803201d851e0374077167849900ce0ee0098032009809601e9d460fd83c681784f60639e2a04484b25bd807623c820101ec0260fc8031017c05e0dc8032009405f0dc802685b805e75183be07ea2c612989ed017c0260dc914a01ea232093837208fa16e0178d2a7089c2683b80868b1838e817854e49d408701ea2320909ebe0938372009809608faa8a8b6805e78a9c227098c1a239860224490be32d900e8a9885e20c407b009a16e017837234a83ba0ed83868b19d468178236317854ea40405f009805e751837201e803285b407b0dc83be564a2c5017c0260dc803285b81120b6812201e805e8b1407b0dc808a08480ba03f8ab67089c260ee838e88ca05e4a0822219a8846a30405f564802500cc2ae16984b1009df9e00c8026017807a75180ba0dc9c2270993ba8b183820eb80ea817407b0ec83a20df8085017c05e01e8032094a16e0699d460488222679407b01e805e016a16e094802600c9f9e34a8532111a05e8a381a6751812208880ae3fc8fda0bfa2a6417805502be16e1f081a67518c4602d8d2a05a81f288c80ae502841201540af0b0877a26799c501ec032017805a85b825201b80ba194830901bc1a6751405f01b805e751802600c9f9e34a807a02d824a1278fd683b8686817906e032a2c616883d619ba2de1eb8f7901ec2ae167406f7e7805e751806e00980320b284c6149851e817a0ee311a8ee33381123fc8fda09280768a987f6302910a0c08dda03d82ae01e92da169a2321088b4e1868c127af80928e18a1290a82260d485c501edf9e131805e7518032149a05ea3b8ff23f6802609280760ab8ffe3e8807a8b78d8a0c9a2c501ee2a602b806e00183268b1886e0394077247809a28f405f00c80ba009805e8b1840e4ee405f00c807688c82f60ab80267e7807a16983da8a3a05e173811202096f63fc891e3f6805e8a9407b7e78bf600c807688c82f60ab82fa3f5807a16883da81786860ba407b149851e817868683b40770ab802600c9f9e09084060cf9ebe01d85a2149851e817a0ee1a1ab7a3f5a42e8b1402700c8d2a1f89d46009808e101807aaa9408f06ca2b501edf9e0909ebe01d82ae0cf9c22709826a8a98c0aa7086022178e1a8b683625cf8079009c0327e7a232009839e0eb837a021e16e8b1906e817402700c87e2751a2320bd80ba7e780267af80f601d80868e981ae59a83028b68c0a8a9a41a0238a0e05e821209641af1f89d4600c9f9e7af80760bd8fe23ee812206e9ebd021df9e0099ebe01d87e27518d2aaa9805a0ab834e1038fd61698295009c0321f89d4602e9f9e02183368b181ae3f5835e01682ae10380fe16988a6009435f1f89d4600ca2b60d78d9e85b435f0ab851e2c541af0cda2c61f89d4600ca2327e7a4420d381ae81785ce8a3434f920a44200ca0ee01682ae41b840e81785a61c84337363a2b50bddf9e2d3861a03d9ebe07281210a5e2327e782fe90b82f68a9a2c64b6861a22982950bac49e83b424b3e482fe8b1905e8a940eb0f8a23100cc0320c1a16d00cde2a7e79c2270980de751808200c849e83b8912403a4563e280ea8ad824a0cda05e0baaa4e0f8a2c6227a2322fda2a60eb807e8e0424b0dc83da092433714381070e0ab7a8b140eb0379d4600c849e83b9e2a2448d8e8b1840e403a4560ab80827e79c2270985a203a8c5e6d8aa4e22488b6))))) (q (q (q (ReplayFast.packedGroup 6 0x86c04e024837a0508646276407b01383660df82de024807a095409305081fe0868372008804e0e0837e0298f7e9d281ea17a80920c9421b008804e0e0837e02981ea087404f086804e30aaa310acc62a044404f026804d086c09a0508385047c21a0478dc2367a2c9029e48e0b682b2029430b07a84d9089cc2230e421b047a2b2364a2b9084c226041410b89da26e35ea27901cc07204240c77929e4235e9e4501ec21a08480c501cc10601c89be0d5807906dc1b60c78309089c9be0cd41f707d873a1cf822507dc1f61cc99010d5c6e60adeb3206e40b302c8065024cbae2e9809109dc0f20d28b79077c8de09d41bb07780b606e41df2d982c692c82b5001c006004404f05081dd00ac0f607f8aaa2cf82b2946802a0138b0e20f41bb06ea4b253c41bb0af81b905bc16e20042770bd896d006ca0200640db0369e21015c2760154193064a2e5010c04212b432f33e83550a1c286815403f2b6803d0c0cae60c04173026832d00dc1d205c402b00d80290e1c85e20b40d322e80d10e0c89a034437f22780d10dec882034437720780d10dac826034436722580d10d8caa6034435f21380d10cdc336761421f08785160ec89e50d4cc7e34e8dc90d2c9d203442930a48025081c7d6009a16a11ea0e903bc57695540032418a6203b80024e7896e034834a15c84760819c190d2cb022bf9bda6f788662b4430723080d20d283520c19d090d4c86621c9d050d2c8c20d280d10d3c86621b80090d2e196743886a863433f2dfa88e21982665609f410cde34621ba3250c7c31e004432f247a4c90c4e366768886e8cd430b845a33a121a2b106dc0120c281b60c4886a121a10d028c38a6994087a6a800d014c022014808602842eb3c48f0a2968a7a07a82ea59f43277db8111066de52066a1a500bc06622a802d0c7c6a212191ee8c74313762886a8ca430b21c886675b848673a407301c81050b4c2d286a4307862886e865401302d80110bfc6deadb41e324782fe07843032bf8af22c38a090bfc93221d403f2bb803d0bae59616f99a508cc2320ba42fb889a22a219a22d099e16685a8866858410b230810a034400700182661c742f721180d10accb3e07f8aaa9a782b103ccaae034400700180f1099c00609942eb00188d9081c00608142b700182b508ac00608a42e700188090b5c00654142cf0018de10b2c0063ed42af001a9b50aac0063dd429b001920d0a5c006481428f00193590a0c0064d5426f001920909ac006169425b00185a1093c006167424b00198b108fc00668a423b001995108dc006689422700198b5082c00665542030019a4507ec00669241f70019a4107cc00669541d70019a5d071c00668b41bb00199c506cc00663041af00197f506ac00660941a30019515067c0065444197001950d05ec00651b4177001951905ac006547415f0019499056c006698414b00198c9051c006694413b001982d049e66e8d6405b3eb8059044e4f623a80062ec410f33a8059041c8c203440fb03e80d103fce561d640eb96580d1039c8de9a980d102cc00602c40d704c84c1034c0d202d80d5022c1422498089034c00602d80d292c82c254040df1cb8025035c2c6034c006685a4b20af9529031c13a05d40130018f7a00440b7001899d02ccb322e040a37b1863203540870218051024c65e9488369023c10e18586e1021c62a1899ee5014dff67ea862e7a1404f00186d9008c006082400fa458007003805202d814a001802201384521fa88ce8f288a9013c022052800601480b622aa6128f281d29098e4ea2084d5008c14a001805203180b694b802217d8ce22868b421fa84de9e2804e0654023031814a001962638aa52e1b5805202380b600b9b760a383ea166836602180b20248b420a680222b04093014808e05280b600b80d203180065898e2a1b5859a94b9b760a3808602c9f6e2ce836604686ce09f82e29e285ca02481f6090a3861c5801217b873e09b86628d9408701483ea052800609f80c602d80862f6804e582408701480c602d834a1b58365014c0c616a814a001402f00b80520289fa9014c086797402f00b8086870404f00184521bf8af22d08afe3aa88aa3ab8eb209f808e02da78a1fa83ea0c7851a9c68052249894e26889727db82421b190fe107804e4a940532d080069e28eaa22a805202d808e090815a0049f6e06890fd014cb42001a78a32e824208ea9ca01440db76e8496791408f02385d1032c1461fe40af6ff9c421249c69027c11a0368461023c6d6031404f26689c26b4a76e6b3400702d804e0238afa001809e0039faa54b802e92280a31238025027c0b62508007001804e02d8012023cbde1cf872667e404f003804e02d808e1cb8011023c04e02d82c292c94961cf8011013c08e92c804d023c00e0b08bd220880b5022cd020094087124828101ec6a284540778aca11611f9fc101bc13604f815d01ac92601640430718041015c6b207540330038f6d009c03285b8306009a2d6) (ReplayFast.packedGroup 6 0x1181da037808224d853a07b812e06f804a021872e0ad404b006801200f834e00089be01181da14e839209a83da101880613183720019f9681582fa01f804a3748fd6910a8c6788404b0068a1a20e8591011c00209a801a004803e0d383da101880632289be0dc800614785220119f968159e22aa9a2ba0be807e3858152164404700080120b8826a006803e0d383da32089be13183720378b4201b865202180aa1cb873e012804e01f8dd23f5a4420cc9b8a8219b860118285013c0120b8806e00680863408b427f19b566d69fd2011c0420c5812d00fc9be00f804600080121488006006a29e015aaa5011c9be00f804e01140573388225013c002004852214782e232389be001801a02689321e180da8c082a61ed81a1011c002004803e146851e131826a0dc801a7ef9c467129e3e8bba072125a8c68c78ff23388152060804291ea322882862a193a8e500fc01a07689327efa10a11fa29d004c24e000c57600489be00680020458096028811a001843207488e222f80c6061a199004c01a001800210c8012026803e04688e222f81d2031818600f801a001800210c811a0748012026804a22f81de0bc891624b82520a485766fca19a6fba026860820e2c4899a851843619382ee662873a082403f000805a004c01a00180020a4857600f8206028832e36e899a87080120bd81f500fc00200685760018306020817e10c825204688be07481fe00f806207286b900fc01a001830603080f2004802286da1c23698199000c576001801a21689322468306000809e9be803e030812a01180d20048a5a01380ca3494047006857600189320c1803e02f80ba000a6fa131815212a89be03b82668689f468629dfa411a01e18a807ea31a4be374403f006857600189320c18082000811a12a853a01889f600f89be7078042015403f0008ce202789322168006006803e0348012296804e03288be0778d6500fc00600689f6000809e33889362168a6e0bd80420598d6604b827600884d9000c01a15d800624c8306020893614e885a00080ce0cf9b3e11c8b7ea238046004835e0bd8d263bda396017a451004c00600680f207a4003006857600189320c180822468936286853a21686be1138c2600f8002038811e086827205c400b873a17a3b1a1c1001c142001814200289be2668066004801a01a88be07781f501ac01a03981f5019c066043826a0fd840e0734067303853a216806a053400b006814215d800a6f89bde0198b7e02882da3068a1a2168219019c1420198c0e00e4067050801a0028cea045400b006826a0fd800a06e80de07b400b006824e09a840e00283f6019851e271818e03641bb09a840e0fd801a0768c0e216831a0c082ea02c40f303c80d1006c01a05040c703181b9001c6de001421b0ca81b9083ca3206e403700d81b907fd05206e41d728181b9053c14e06e41d31b78a8d060c6de292416790981b903fc0fe06e413f8f281b904de52e06e41331d681b9048c18206e40cb98481b902be81206e409f1b7a489022c1d206e406b1a781b9019c45606e404b09f81b900cea828b4402f023a2e9007c54a06c872a075401b00180b609f801a00782ae09f801a0088926022802e582806602b402f00889260228066032401f2998131006c08a2498eaa059801a022892604d803200b804a3aa8b3a094801e01a88123aa8b3a3ab83ce0fe867a9de855101ac12202e8055007caf22bf81364228056007404b091a5bd00bc27e022892600b403309f8926022804a00bdb6a2cb960a3aa802e170803201a404b04f808a2498252006878633a808a2498252248801a0c3804a0f2809d012c27e0a7830e0128342194409f248808a249891e00684c607f834a02741ff15d82d2061cd02021409f008827e0a7888607a820d022c01a131826a02282da06183c63e083f6247892224980de01b81fe09f809e0a7888608382aa0198eaa582420f00488f20218d02aa0870a8cd860682541ff00481ba05cc72e021406f088806d027c5c2021808a09f8b56061960a3aa834a03789262478f8209a83f634080320c4408b249808a037858a00cab3206e809e2ae8085037d18a008409f34080dd022c08a02782aa006852200c827e00684520db9d1e2999609022c1ba00688ca021872e022409f00688ca01ac08601a8111021c0b6021406b1cf8089006c24e006809e025801b01a811a006409f0278c4e02d802207a820d059c022019820d04cca72582401b0068069013c0f201340d758381b9031c28a59882b9024c6de059815e1ca817501ecbfa031404f008830900ac0b601e809200a853e08c402b024804e0df836607f825e00a4093035809201e8231035c1722ed8bae04c809a38a8022013837e0d980a61bb82560e9a38607a8325024c04e05c836a2ed80d501ec02201383820df80a60dc807a425821e0968092247835a276409301383820df80a601e90960dc825a14d8092086851e08b82621b9aae206e42630989c9a09e9f25)) (q (ReplayFast.packedGroup 5 0x4440272ca89aa002946a447900a00980929e640272ca89aa002946a44991724489116447900a44690722a6801600081ea00782c62ca82960a6817a048816a1128c625d690663828741007ccfe02092b2a8e8e6e89d400b005802600081ea0b189aa2ca8cfe06c81aa0028032447900a00781d63a381c23b28df200b401726a81ea00580260b1802a00ce63614f81f900ac2c615a89aa33f911e449900a45c8dce1dd8d2a056813e007c01e9e640270b181a1005ccfe26a8b2a51a912645c80160d4911e00081ea15aa3e62d287764a58d2a34c8c7a321802604f82c633f802a37c936100ac2820a3900a4308b2a33f802aa8e88fe3b2a1ce8de8e9612d8ba232c810100ace0a052402731e8b2a26a946a447900a2a68cfe3a6868a5928eca37c8e0639b810a856a26212d802a040ab1e89540171598c9237540030b98001002c0821cf8025000c0de016800202080261cf8111000c05a00e800a00080660054003002805a00e8002005c0268de82b27fb400300e800a000806e09081127db805290a90ed000c016002803a000a17a87382b27d640030008c2200a80621364003160803a084800206982ca769400b005803a00284be00c400b00e805a12c80a69cda37a0028dc216081260b28003a098a1e0008361005c016016ccfe00e8112016872a1cd813601f82c293d8045016e2ea384aa320164017044803a005a37a8ba80723388cda023401700e801601b80723038ce2336808e7109c3a9cd9f6e7eaa42a18c80767b182fe02b408f1ca814d005c02618a862e7fb80167b8403b03d809638a402f023802e00ea23d000c002214409b00089d9025c0020794083000887501fc0020b5407b00082cd01dc00292b4073000a54d01bc002aac406b000aacd019c002aae4063000a8a5017c002092405b0008ac9015c00254f404f000823d012c00208e40470008235010c002071403f085816205b403b1889ec5006c19e001c002008800608d40130009ab5001c18a0514003050800200f826a03e803e0008012001801a04183760108046148803a03780ea07a815606484e6363a365011c04200f801a00181e20414043006803e0018fae041403f000801209a800600689be00f83f2010851e14884aa01e4043000826a00f83f2001801a0108fae06d4043006800209a803e0fc80de001893224d821201c812d00fc9be001801a00f9c4e8ac9c5201d9fc203784968d1a33a02c8042027816500fc01226f801a00f834e) (ReplayFast.packedGroup 3 0x2800602d82be92c8055002c2c6001c0b601189c22c7802201381ea2a6946a446911e448907240291160178e0a17f88365d6804a0228079000c00a00081ea33f8006006814626c801614faaca0804017006814607a853e080806a381a35a026811200f802d001c00200181ea04486aa0c84007002800692c9569001c2be001400b0b0800207a8016002802600a80322ca89aa51a911e4028cfe3b28e8e44690722a69122445975a449917200781d600d8fc20d1403704e813e03f80d600d808a04c8d560cea08618d81ad00cc00a07a8e0a044402b26a800a2a68cfe1f281ea))) (q (ReplayFast.packedGroup 2 0x292c8085000c0b6001800a3d38001002c0b6001802200081f292c80062c689b2002802208a82c2068826e51a809644881964459272057400b001800a0018022000a47205d400b0a88022000800d001c006010800602d82c60044007) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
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
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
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
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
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
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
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
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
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
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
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
  intro h8 h16 h56 h70 h76 h78 h90 h94 h95 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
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
  have good : Claims4 f s32883 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1031,(zp true [14,19,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z194,(zb 42 2 (by decide)),(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),Z194⟩,⟨Z1164,(zp true [14,31,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z1966 u6 6),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2749 56),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u76 Z500 76),(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R u76 Z500 76)⟩,⟨Z1315,(zp true [19,26,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2176,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨Z2957,(zp false [6,23,53] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨Z907,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (zp false [30,39,54] [] 0 0 (by decide)) u95 95),Z907⟩,⟨(R (R Z1513 u94 94) u95 95),(zp true [21,26,31] [] 0 0 (by decide)),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3258,(zp false [17,18,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 5 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1068,(zp true [14,21,35] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 48 4 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u95 95),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1195 u95 95),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2006,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z2006,Z2006⟩,⟨(R u56 Z2796 56),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u76 Z605 76),(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),(R u76 Z605 76)⟩,⟨Z1365,(zp true [19,35,37] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z968,(zp true [31,41] [32] 0 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z968⟩,⟨(R Z1540 u14 14),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,23] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3276,(zp false [17,23,33] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 31 0 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1102,(zp true [14,22,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1864,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1864,Z1864⟩,⟨(R u56 Z2634 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z349 u72 72),(zb 57 1 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),(R Z349 u72 72)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2051,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨(R u56 Z2843 56),(zp false [3,39,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.1.1.2.1⟩,⟨(R Z1409 u95 95),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3076,(zp false [9,17,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z993,(zp true [37,41] [16] 1 0 (by decide)),Z993,Z993⟩,⟨Z1586,(zp true [21,37,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R Z2485 u80 80),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3320,(zp false [17,27,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 37 1 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨(R Z1143 u94 94),(zp true [14,26,35] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1886,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1886,Z1886⟩,⟨Z2681,(zp false [3,18,23] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 61 4 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1279,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1279,Z1279⟩,⟨(R u56 (R u8 Z2069 8) 56),(zp true [28,31,41] [] 0 0 (by decide)),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2859 56),(zp false [6,17,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1438 u12 12),(zp true [21,22,38] [] 0 0 (by decide)),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3173,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z3173,Z3173⟩⟩,⟨⟨Z1009,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1009,Z1009⟩,⟨(R u16 Z1633 16),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3460,(zp false [17,39,51] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 3 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1035,(zp true [14,19,37] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1755,(zp true [22,28,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 44 2 (by decide)),(zp false [20,33,57] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1168,(zp true [14,31,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1975,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1975,Z1975⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [3,23,53] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(zp true [14,31] [32] 0 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1319,(zp true [19,28,41] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2197,(zp true [31,35,41] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z2965,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z931 u90 90),(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),(R Z931 u90 90)⟩,⟨(R Z1517 u94 94),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),(zp false [3,39] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3263 u95 95),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 27 4 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1082,(zp true [14,21,47] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [39,51] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z309 8),(zb 51 5 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),(R u8 Z309 8)⟩,⟨(R Z1199 u95 95),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2021,(zp true [26,31,37] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2828,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(zp true [19,35] [16] 1 0 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),(R (R u76 Z612 76) u80 80)⟩,⟨Z1377,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1377,Z1377⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,39,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z980,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(zp false [39,53,63] [] 0 0 (by decide)),Z980⟩,⟨Z1573,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3280,(zp false [17,23,54] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(m.conC 11 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1110,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨Z1873,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1873,Z1873⟩,⟨(R u56 Z2646 56),(zp false [3,9,39] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u8 Z359 8),(zb 59 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R u8 Z359 8)⟩,⟨Z1238,(zp true [19,21,41] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u8 Z2056 8),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2847 56),(zp false [3,51,57] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [22,37] [32] 0 1 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.1.1.2.2.1⟩,⟨Z1413,(zp true [19,41,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z997,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z997,Z997⟩,⟨Z1590,(zp true [21,38,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3326,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 0 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1151,(zp true [14,26,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1890,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1890,Z1890⟩,⟨bk49.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 62 1 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨(R Z1301 u90 90),(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2086,(zp true [28,35,41] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u56 Z2865 56),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u76 Z1447 76),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3181,(zp false [9,33,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z1019,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1019,Z1019⟩,⟨Z1643,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1643,Z1643⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3467,(zp false [17,39,63] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 24 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1039,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1039,Z1039⟩,⟨Z1772,(zp true [22,31,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 47 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1178,(zp true [14,35,37] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u70 Z1984 70),(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2785 u126 126),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk107.1.1.2.1.1⟩,⟨Z1323,(zp true [19,28,62] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2203,(zp true [31,37,41] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z936,(zp true [28,47] [32] 0 1 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z936⟩,⟨Z1523,(zp true [21,28,35] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk45.2.1.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3267,(zp false [17,20,39] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 29 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z1091,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1091,Z1091⟩,⟨Z1841,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1841,Z1841⟩,⟨bk113.2.1.1.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 54 5 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z341⟩,⟨(R u8 Z1207 8),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2029,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z2029,Z2029⟩,⟨Z2833,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),Z2833,Z2833⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(zp true [21,22] [32] 0 1 (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),(R (R u76 Z616 76) u80 80)⟩,⟨Z1389,(zp true [19,37,41] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3047 u124 124),(zp false [6,53,54] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z984,(zp true [35,37] [32] 0 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z984⟩,⟨Z1577,(zp true [21,35,38] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u56 Z3284 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 4 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),bk65.1.2.2.2.1.1⟩,⟨Z1125,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1125,Z1125⟩,⟨Z1877,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z1877,Z1877⟩,⟨Z2664,(zp false [3,17,27] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z363 8),(zb 59 4 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R u8 Z363 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [19,21,62] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u56 Z2061 56),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2851 56),(zp false [3,53,63] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z724,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z724⟩,⟨Z1420,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1001,(zp true [38,41] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1594,(zp true [21,41,47] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R u49 Z2505 49),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 38 4 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u8 Z160 8)⟩,⟨Z1155,(zp true [14,28,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk109.1.1.2.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(zb 62 5 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),(R (R Z480 u12 12) u14 14)⟩,⟨Z1306,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1306,Z1306⟩,⟨(R (R Z2101 u72 72) u120 120),(zp true [28,37,62] [] 0 0 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,28] [16] 1 0 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1467,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3232,(zp false [9,53,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1023,(zp true [47,62] [32] 0 1 (by decide)),Z1023,Z1023⟩,⟨(R (R Z1673 u94 94) u95 95),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(zp false [23,39] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,(zp false [17,51,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 0 (by decide)),(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.2.1⟩,⟨Z1063,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1063,Z1063⟩,⟨Z1780,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 47 5 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1186,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨(R u70 Z1988 70),(zp true [26,28,37] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2791 56),(zp false [3,27,63] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨Z1327,(zp true [19,31,41] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.1.2.2.2.1.2,(zp true [31,37,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z959,(zp true [28,62] [16] 1 0 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z959⟩,⟨Z1530,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1530,Z1530⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3271,(zp false [17,20,63] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 30 1 (by decide)),(zp false [18,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1096,(zp true [14,22,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1856,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z345,(zb 55 3 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z345⟩,⟨(R u8 Z1215 8),(zp true [14,47,62] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2046,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨(R Z2837 u120 120),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [21,47] [32] 0 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1400,(zp true [19,37,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3070,(zp false [9,17,23] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z989,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(zp false [51,57,63] [] 0 0 (by decide)),Z989⟩,⟨Z1582,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1582,Z1582⟩,⟨Z2478,(zp false [17,63] [40] 1 0 (by decide)),Z2478,Z2478⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u70 Z1133 70),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1882,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1882,Z1882⟩,⟨(R Z2677 u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 61 1 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1258,(zp true [19,22,31] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨(R u56 (R u8 Z2065 8) 56),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2855 56),(zp false [6,17,23] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R (R Z774 u80 80) u95 95)⟩,⟨Z1431,(zp true [21,22,26] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨bk109.2.2.1.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1005,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1627,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3399,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(zb 41 3 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u76 Z181 76)⟩,⟨Z1160,(zp true [14,28,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1943,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R (R Z485 u12 12) u14 14)⟩,⟨Z1311,(zp true [19,26,38] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2946,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z898,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),Z898⟩,⟨Z1481,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1481,Z1481⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3238,(zp false [17,18,27] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z1027,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1027,Z1027⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3500,(zp false [17,54,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 0 (by decide)),(zp false [18,20,33] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1032,(zp true [14,19,28] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1731,(zp true [22,28,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(zp false [27,51] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 4 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk1.2.2.1.2.2.2⟩,⟨Z1165,(zp true [14,31,37] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z1967 u6 6),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2750 56),(zp false [3,23,33] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [14,31] [16] 0 0 (by decide)),(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),(R u78 Z503 78)⟩,⟨Z1316,(zp true [19,28,31] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2177,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨Z2958,(zp false [6,23,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z908,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R (zp false [30,39,57] [] 0 0 (by decide)) u95 95),Z908⟩,⟨(R (R Z1514 u94 94) u95 95),(zp true [21,26,35] [] 0 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3260 u95 95),(zp false [17,18,53] [] 0 0 (by decide)),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 27 0 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1070,(zp true [14,21,37] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 48 5 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1196 u95 95),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2017,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨(R u56 Z2797 56),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u76 Z606 76),(R (zp true [19,25] [16] 0 0 (by decide)) u90 90),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),(R u76 Z606 76)⟩,⟨Z1368,(zp true [19,35,38] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk43.2.1.1.2.1.2,(zp true [31,41,47] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.1,(zp false [6,39,53] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z970,(zp true [31,47] [16] 1 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),Z970⟩,⟨Z1541,(zp true [21,31,38] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3277,(zp false [17,23,39] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 31 1 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1104,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨Z1866,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1866,Z1866⟩,⟨(R u56 Z2639 56),(zp false [3,6,51] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R Z350 u72 72),(zb 57 3 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R Z350 u72 72)⟩,⟨Z1228,(zp true [19,21,26] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u8 Z2053 8),(zp true [26,37,62] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2844 56),(zp false [3,39,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [22,28] [16] 1 0 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.1.1.1.2⟩,⟨Z1410,(zp true [19,41,47] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u107 Z2241 107),(zp true [35,41,62] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,(zp false [9,17,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z994,(zp true [37,41] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1587,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨(R Z2486 u80 80),(zp false [18,39] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,(zp false [17,27,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 37 2 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1148,(zp true [14,26,37] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1887,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1887,Z1887⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 61 5 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1293,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1293,Z1293⟩,⟨Z2076,(zp true [28,31,47] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u56 Z2860 56),(zp false [6,17,54] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1439 u12 12),(zp true [21,22,41] [] 0 0 (by decide)),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk45.1.2.2.1.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3176,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z1016,(zp true [41,62] [16] 1 0 (by decide)),Z1016,Z1016⟩,⟨(R u16 Z1637 16),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3462,(zp false [17,39,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 4 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1036,(zp true [14,19,38] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1756,(zp true [22,31,35] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 4 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1173,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1173,Z1173⟩,⟨(R u70 Z1976 70),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [3,23,57] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zp true [14,35] [16] 1 0 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1320,(zp true [19,28,47] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2200,(zp true [31,35,47] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z2968,(zp false [6,27,51] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z932,(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),Z932⟩,⟨(R Z1518 u95 95),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3264,(zp false [17,20,27] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 1 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1083,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1083,Z1083⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z310 8),(zb 53 2 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨(R Z1200 u95 95),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2023,(zp true [26,31,38] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2830,(R (zp false [3,30,33] [] 0 0 (by decide)) u95 95),Z2830,Z2830⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(zp true [19,35] [32] 0 1 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),(R (R u76 Z613 76) u80 80)⟩,⟨Z1383,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z981,(zp true [31,62] [16] 0 0 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z981⟩,⟨Z1574,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1574,Z1574⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u56 Z3281 56),(zp false [17,23,57] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 33 0 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1113,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1113,Z1113⟩,⟨Z1874,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1874,Z1874⟩,⟨(R u56 Z2647 56),(zp false [3,17,18] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z360 8),(zb 59 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u8 Z360 8)⟩,⟨(R Z1249 u120 120),(zp true [19,21,47] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2057 56),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2848 56),(zp false [3,51,63] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [22,38] [32] 0 1 (by decide)),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1414,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1414,Z1414⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.2.1.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z998,(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),Z998,Z998⟩,⟨Z1591,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1591,Z1591⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3328,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 38 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1152,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨bk45.1.1.2.2.1,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z455,(zb 62 2 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u95 95),Z455⟩,⟨(R Z1302 u90 90),(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R (R Z2098 u72 72) u120 120),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2866 56),(zp false [6,18,53] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u76 Z1456 76),(zp true [21,22,62] [] 0 0 (by decide)),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2312 45),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,(zp false [9,39,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1020,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1020,Z1020⟩,⟨Z1647,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1647,Z1647⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3488,(zp false [17,51,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 1 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1040,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1040,Z1040⟩,⟨Z1773,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1773,Z1773⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 47 3 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1180,(zp true [14,35,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u70 Z1985 70),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [3,27,39] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.1⟩,⟨Z1324,(zp true [19,31,35] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2204,(zp true [31,37,47] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z941,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(zp false [33,39,63] [] 0 0 (by decide)),Z941⟩,⟨Z1524,(zp true [21,28,37] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3268,(zp false [17,20,51] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,(zb 29 2 (by decide)),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1093,(zp true [14,22,26] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1849,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1849,Z1849⟩,⟨bk113.2.1.1.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z342,(zb 55 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z342⟩,⟨(R u56 Z1208 56),(zp true [14,41,62] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨(R Z2834 u120 120),(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(zp true [21,35] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R (R u76 Z617 76) u80 80)⟩,⟨Z1390,(zp true [19,37,47] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.1.2.2.1.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3063,(zp false [6,53,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z985,(zp true [35,38] [32] 0 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z985⟩,⟨Z1578,(zp true [21,35,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2435,(zp false [17,53] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3300,(zp false [17,24,54] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 5 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u70 Z1127 70),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1879,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1879,Z1879⟩,⟨Z2670,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(m.conC 0 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u8 Z2062 8),(zp true [26,47,62] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2852 56),(zp false [3,57,63] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u16 Z732 16)⟩,⟨Z1422,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1002,(zp true [38,47] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1597,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1597,Z1597⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3359,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 41 0 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z165 u12 12)⟩,⟨Z1156,(zp true [14,28,37] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk109.1.1.2.1.2,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(zp true [14,19] [32] 0 1 (by decide)),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R (R Z481 u12 12) u14 14)⟩,⟨Z1308,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1308,Z1308⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,41,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [26,28] [32] 0 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1468,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1468,Z1468⟩,⟨bk109.2.1.1.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3234,(zp false [9,57,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1024,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z1024,Z1024⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨Z2522,(zp false [23,51] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3495,(zp false [17,53,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1064,(zp true [14,21,26] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1781,(zp true [22,37,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2574,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 48 0 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1187,(zp true [14,35,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R u70 Z1989 70),(zp true [26,28,38] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u56 Z2792 56),(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u76 Z593 76),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u76 Z593 76)⟩,⟨Z1360,(zp true [19,31,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.1.1.1,(zp true [31,38,41] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z960,(zp true [31,35] [32] 0 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z960⟩,⟨Z1532,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1532,Z1532⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u56 Z3272 56),(zp false [17,23,24] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 30 2 (by decide)),(zp false [18,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1097,(zp true [14,22,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1858,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1858,Z1858⟩,⟨Z2626,(zp false [3,6,20] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z346,(m.conC 9 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z346⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2047,(zp true [26,35,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R Z2838 u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(zp false [27,53,63] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1401,(zp true [19,38,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3073,(zp false [9,17,24] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z990,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(zp false [53,54,63] [] 0 0 (by decide)),Z990⟩,⟨Z1583,(zp true [21,35,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2482,(zp false [17,63] [46] 0 1 (by decide)),Z2482,Z2482⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 35 3 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1134,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1134,Z1134⟩,⟨Z1883,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1883,Z1883⟩,⟨(R Z2678 u124 124),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(m.conC 7 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1275,(zp true [19,22,47] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R u56 Z2066 56),(zp true [28,31,35] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2856 56),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R (R Z775 u80 80) u95 95)⟩,⟨(R Z1434 u12 12),(zp true [21,22,28] [] 0 0 (by decide)),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3153 u126 126),(zp false [9,27,63] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1006,(zp true [38,62] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨(R u16 Z1628 16),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3412,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(zb 41 4 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u76 Z182 76)⟩,⟨Z1161,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨Z1949,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1949,Z1949⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1312,(zp true [19,26,47] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2947,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z2947,Z2947⟩⟩,⟨⟨Z904,(zp true [26,47] [16] 1 0 (by decide)),(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),Z904⟩,⟨Z1489,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1489,Z1489⟩,⟨bk109.2.1.1.1.2,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3239,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z1028,(zp true [14,19,21] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,26,31] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3501,(zp false [17,57,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 1 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1033,(zp true [14,19,31] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1742,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 44 0 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk1.2.1.2.2.2.2⟩,⟨Z1166,(zp true [14,31,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R Z1969 u6 6),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2754,(zp false [3,23,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z512,(zp true [14,31] [16] 1 0 (by decide)),(zp false [24,33,39] [] 0 0 (by decide)),Z512⟩,⟨Z1317,(zp true [19,28,35] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2178,(zp true [31,35,37] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2959,(zp false [6,23,57] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z922,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R (zp false [30,39,63] [] 0 0 (by decide)) u95 95),Z922⟩,⟨(R (R Z1515 u94 94) u95 95),(zp true [21,26,38] [] 0 0 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.1.2.1.1.2,(zp false [3,23] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3261 u95 95),(zp false [17,18,54] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 27 1 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1076,(zp true [14,21,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z300,(zb 51 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z300⟩,⟨Z1197,(zp true [14,37,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2018,(zp true [26,28,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2813,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u76 Z607 76),(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),(R u76 Z607 76)⟩,⟨Z1369,(zp true [19,35,41] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z971,(zp true [31,47] [32] 0 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z971⟩,⟨(R Z1543 u14 14),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u56 Z3278 56),(zp false [17,23,51] [] 0 0 (by decide)),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 2 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1106,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1106,Z1106⟩,⟨Z1869,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1869,Z1869⟩,⟨(R u56 Z2640 56),(zp false [3,6,53] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z351 u72 72),(m.conC 2 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R Z351 u72 72)⟩,⟨Z1229,(zp true [19,21,28] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2054,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨(R u56 Z2845 56),(zp false [3,51,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [22,31] [32] 0 1 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.1.1.1.1⟩,⟨(R Z1411 u95 95),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3078,(zp false [9,20,33] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z995,(zp true [37,47] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1588,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,39] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3322,(zp false [17,27,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 3 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1149,(zp true [14,26,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1888,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1888,Z1888⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 62 0 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1296,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1296,Z1296⟩,⟨Z2077,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z2077,Z2077⟩,⟨(R u56 Z2861 56),(zp false [6,17,63] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1444,(zp true [21,22,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3179,(R (zp false [9,30,51] [] 0 0 (by decide)) u95 95),Z3179,Z3179⟩⟩,⟨⟨Z1017,(zp true [41,62] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨(R u16 Z1639 16),(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.1,(zp false [23,27] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3464,(zp false [17,39,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 20 5 (by decide)),(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),bk1.1.1.2.1.1⟩,⟨Z1037,(zp true [14,19,41] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1768,(zp true [22,31,37] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 47 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1175,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1175,Z1175⟩,⟨(R u70 Z1979 70),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2783 u120 120),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [14,35] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1321,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1321,Z1321⟩,⟨Z2201,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2201,Z2201⟩,⟨Z2971,(zp false [6,27,53] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R Z933 u90 90),(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),(R Z933 u90 90)⟩,⟨Z1520,(zp true [21,26,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk45.2.2.1.1.1,(zp false [3,51] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3265,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 28 2 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z1089,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1089,Z1089⟩,⟨Z1833,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z326,(zb 53 5 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),Z326⟩,⟨Z1201,(zp true [14,41,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2025,(zp true [26,31,41] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2831,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2831,Z2831⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(zp true [19,38] [32] 0 1 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R (R u76 Z614 76) u80 80)⟩,⟨Z1385,(zp true [19,35,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z982,(zp true [31,62] [32] 0 0 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z982⟩,⟨Z1575,(zp true [21,31,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,39] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u56 Z3282 56),(zp false [17,23,63] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 33 1 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1122,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1122,Z1122⟩,⟨Z1875,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1875,Z1875⟩,⟨Z2648,(zp false [3,17,20] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(m.conC 8 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2059 8) 56),(zp true [26,41,62] [] 0 0 (by decide)),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2849 56),(zp false [3,53,54] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [22,41] [32] 0 1 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1415,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1415,Z1415⟩,⟨bk43.2.1.2.2.2.2,(zp true [37,38,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z999,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z999,Z999⟩,⟨Z1592,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,27] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3337,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,(zb 38 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z139⟩,⟨Z1153,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z459,(zb 62 3 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),Z459⟩,⟨(R Z1304 u90 90),(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp true [28,37,47] [] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2893,(zp false [6,20,23] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3184,(zp false [9,51,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1021,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1021,Z1021⟩,⟨Z1669,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1669,Z1669⟩,⟨bk113.1.2.1.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3489,(zp false [17,51,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 2 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1041,(zp true [14,19,62] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1774,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 4 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1181,(zp true [14,35,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1986,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1986,Z1986⟩,⟨Z2787,(zp false [3,27,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,47] [16] 1 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.2⟩,⟨Z1325,(zp true [19,31,37] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2205,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2205,Z2205⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z957,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(zp false [33,51,53] [] 0 0 (by decide)),Z957⟩,⟨Z1526,(zp true [21,28,38] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,27] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u56 Z3269 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 29 3 (by decide)),(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.2.1⟩,⟨Z1094,(zp true [14,22,28] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1850,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z343,(zb 55 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z343⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2043,(zp true [26,35,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2835 u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z618,(zp true [21,37] [32] 0 1 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),Z618⟩,⟨Z1394,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1394,Z1394⟩,⟨bk107.1.2.2.1.1,(zp true [35,37,47] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3065,(zp false [6,54,57] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z986,(zp true [35,41] [32] 0 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z986⟩,⟨Z1579,(zp true [21,35,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨Z2456,(zp false [17,53] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,(zb 35 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z88⟩,⟨Z1128,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1128,Z1128⟩,⟨Z1880,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1880,Z1880⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(m.conC 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1254,(zp true [19,22,26] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2063 56),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2853 56),(zp false [6,9,23] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z750,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z750⟩,⟨Z1426,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1426,Z1426⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨bk109.2.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1003,(zp true [38,47] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1625,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3386,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(zb 41 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u76 Z175 76)⟩,⟨Z1158,(zp true [14,28,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z483 u12 12),(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R Z483 u12 12)⟩,⟨Z1309,(zp true [19,26,28] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,23,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z883,(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z883⟩,⟨Z1471,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨bk109.1.2.2.1.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3235,(zp false [17,18,20] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1025,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z1025,Z1025⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.1.2.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3496,(zp false [17,53,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 2 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1065,(zp true [14,21,28] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1782,(zp true [22,37,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2575,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 48 1 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1190,(zp true [14,37,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1990,(zp true [26,28,41] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2794 56),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u76 Z594 76),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u76 Z594 76)⟩,⟨Z1361,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1361,Z1361⟩,⟨bk43.1.2.2.2.1.1,(zp true [31,38,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2999,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),Z2999,Z2999⟩⟩,⟨⟨Z962,(zp true [31,37] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z962⟩,⟨Z1534,(zp true [21,28,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.2.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 30 3 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1099,(zp true [14,22,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1862,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z1862,Z1862⟩,⟨Z2628,(zp false [3,6,23] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u72 72),(zb 55 4 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R Z347 u72 72)⟩,⟨(R u56 Z1219 56),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,(zp true [26,37,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2841 56),(zp false [3,39,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [21,62] [16] 1 0 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1407 u95 95),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3074,(zp false [9,17,27] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z991,(zp true [35,62] [32] 0 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z991⟩,⟨Z1584,(zp true [21,37,38] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R Z2483 u80 80),(zp false [18,20] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [17,27,39] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 4 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u70 Z1137 70),(zp true [14,26,28] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1884,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [3,17,63] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z406,(zb 61 2 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z406⟩,⟨Z1276,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨(R u8 Z2067 8),(zp true [28,31,37] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u56 Z2857 56),(zp false [6,17,39] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z776 u95 95),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z776 u95 95)⟩,⟨Z1435,(zp true [21,22,35] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk45.1.2.2.2.1,(zp true [37,47,62] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3169,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1007,(zp true [41,47] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1630,(zp true [21,47,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3417,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(zb 42 0 (by decide)),(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),(R u76 Z187 76)⟩,⟨Z1162,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨Z1955,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1955,Z1955⟩,⟨Z2734,(zp false [3,20,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1313,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1313,Z1313⟩,⟨Z2155,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z2155,Z2155⟩,⟨Z2949,(zp false [6,23,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z905,(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),Z905⟩,⟨Z1509,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1509,Z1509⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3242,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z3242,Z3242⟩⟩,⟨⟨Z1029,(zp true [14,19,22] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,26,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,63] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3503,(zp false [18,20,23] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 20 2 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1034,(zp true [14,19,35] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1754,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk113.1.2.2.1.1,(zp false [27,54] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 44 1 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1167,(zp true [14,31,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u70 Z1973 70),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2759,(zp false [3,23,51] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,31] [32] 0 0 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1318,(zp true [19,28,37] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2195,(zp true [31,35,38] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z2962,(zp false [6,24,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z930 u90 90),(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),(R Z930 u90 90)⟩,⟨(R (R Z1516 u94 94) u95 95),(zp true [21,26,47] [] 0 0 (by decide)),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.2.1.2.1.1,(zp false [3,23] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3262 u95 95),(zp false [17,18,63] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 27 3 (by decide)),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.2.2.2.1⟩,⟨Z1077,(zp true [14,21,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 51 4 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u8 Z308 8)⟩,⟨(R Z1198 u95 95),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2020,(zp true [26,31,35] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2827,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z611 76),(zp true [19,28] [16] 1 0 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R u76 Z611 76)⟩,⟨Z1371,(zp true [19,35,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [6,39,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z979,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(zp false [39,53,57] [] 0 0 (by decide)),Z979⟩,⟨(R Z1544 u14 14),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u56 Z3279 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 5 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1108,(zp true [14,22,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1870,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1870,Z1870⟩,⟨(R u56 Z2645 56),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 59 0 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1232,(zp true [19,21,31] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u56 Z2055 56),(zp true [26,41,47] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2846 56),(zp false [3,51,54] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [22,35] [32] 0 1 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.1.1.2.2.2⟩,⟨(R Z1412 u95 95),(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3105,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z996,(zp true [37,47] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1589,(zp true [21,37,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3324,(zp false [17,27,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 4 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1150,(zp true [14,26,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1889,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨bk49.2.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 6 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1299,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1299,Z1299⟩,⟨Z2080,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨(R u56 Z2864 56),(zp false [6,18,23] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u76 Z1445 76),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3180,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),Z3180,Z3180⟩⟩,⟨⟨Z1018,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z1018,Z1018⟩,⟨(R u16 Z1642 16),(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3465,(zp false [17,39,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 22 3 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1038,(zp true [14,19,47] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1769,(zp true [22,31,41] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 47 1 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1177,(zp true [14,31,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u70 Z1982 70),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(zp true [14,37] [32] 0 1 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1322,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1322,Z1322⟩,⟨Z2202,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2202,Z2202⟩,⟨Z2972,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2972,Z2972⟩⟩,⟨⟨(R Z934 u90 90),(zp true [28,47] [16] 1 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z934 u90 90)⟩,⟨Z1521,(zp true [21,28,31] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u56 Z3266 56),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z1090,(zp true [14,21,62] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1837,(zp true [22,47,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z340,(m.conC 3 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z340⟩,⟨(R u8 Z1204 8),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2028,(zp true [26,31,47] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2832,(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z615 76),(zp true [21,22] [16] 1 0 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),(R u76 Z615 76)⟩,⟨Z1388,(zp true [19,37,38] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z983,(zp true [31,62] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z983⟩,⟨Z1576,(zp true [21,35,37] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3283,(zp false [17,24,27] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 2 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨(R u70 Z1124 70),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1876,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨Z2652,(zp false [3,17,23] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 59 3 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2060,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2060,Z2060⟩,⟨(R u56 Z2850 56),(zp false [3,53,57] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [22,47] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1417,(zp true [19,47,62] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,23,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1000,(zp true [37,62] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1593,(zp true [21,38,62] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3351,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,(zb 38 3 (by decide)),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z141⟩,⟨Z1154,(zp true [14,26,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z469,(zb 62 4 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),Z469⟩,⟨(R Z1305 u90 90),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1466,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1466,Z1466⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3211,(zp false [9,53,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1022,(zp true [47,62] [16] 1 0 (by decide)),Z1022,Z1022⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk113.1.1.1.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3491,(zp false [17,51,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 3 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1051,(zp true [14,21,22] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1779,(zp true [22,31,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 10 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1184,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1184,Z1184⟩,⟨(R u70 Z1987 70),(zp true [26,28,31] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u56 Z2789 56),(zp false [3,27,53] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.1⟩,⟨Z1326,(zp true [19,31,38] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2206,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2206,Z2206⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z958,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(zp false [33,51,57] [] 0 0 (by decide)),Z958⟩,⟨Z1528,(zp true [21,28,47] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.2.1.1.1,(zp false [6,27] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3270,(zp false [17,20,54] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 30 0 (by decide)),(R (zp false [18,30,63] [] 0 0 (by decide)) u95 95),bk1.1.2.1.1.2.2⟩,⟨Z1095,(zp true [14,22,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1853,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(zp false [54,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z344,(zb 55 2 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z344⟩,⟨(R u56 Z1214 56),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2044,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z2044,Z2044⟩,⟨(R Z2836 u120 120),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [21,38] [32] 0 1 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1395,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1395,Z1395⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3067,(zp false [6,57,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z988,(zp true [35,47] [32] 0 1 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z988⟩,⟨Z1580,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,⟨Z2475,(zp false [17,57] [40] 1 0 (by decide)),Z2475,Z2475⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [17,24,63] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 35 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u70 Z1131 70),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1881,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1881,Z1881⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [3,17,39] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z372 8),(zb 61 0 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u8 Z372 8)⟩,⟨Z1255,(zp true [19,22,28] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u8 Z2064 8),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2854 56),(zp false [6,17,20] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R (R Z773 u80 80) u95 95)⟩,⟨Z1428,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1428,Z1428⟩,⟨bk107.2.1.2.2.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1004,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1626,(zp true [21,41,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3388,(R (zp false [17,30,39] [] 0 0 (by decide)) u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(zb 41 2 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u76 Z176 76)⟩,⟨Z1159,(zp true [14,28,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1939,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z484 u14 14),(zp true [14,22] [32] 0 1 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z484 u14 14)⟩,⟨Z1310,(zp true [19,26,31] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z894,(zp true [26,35] [32] 0 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u95 95),Z894⟩,⟨Z1477,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨bk109.2.1.1.2.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3236,(zp false [17,18,23] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z1026,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1026,Z1026⟩,⟨(R (R Z1676 u80 80) u95 95),(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk49.1.2.2.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3498,(zp false [17,53,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 4 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.1⟩,⟨Z1067,(zp true [14,21,31] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1784,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 48 2 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1193,(zp true [14,37,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1996,(zp true [26,28,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2795 56),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u76 Z599 76),(zp true [14,62] [16] 1 0 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u76 Z599 76)⟩,⟨Z1362,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,33,39] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z967,(zp true [31,38] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z967⟩,⟨Z1537,(zp true [21,31,35] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,20] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u56 Z3275 56),(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 5 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1100,(zp true [14,22,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1863,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1863,Z1863⟩,⟨(R u56 Z2633 56),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z348 u72 72),(zb 57 0 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),(R Z348 u72 72)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2049,(zp true [26,37,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u56 Z2842 56),(zp false [3,39,54] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [21,62] [32] 0 1 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1408 u95 95),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk107.1.2.1.2.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3075,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z992,(zp true [37,38] [32] 0 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z992⟩,⟨Z1585,(zp true [21,37,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R Z2484 u80 80),(zp false [18,23] [40] 1 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,(zp false [17,27,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 0 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u70 Z1140 70),(zp true [14,26,31] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1885,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [3,18,20] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 61 3 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1278,(zp true [19,22,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp true [28,31,38] [] 0 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2858 56),(zp false [6,17,51] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1437 u12 12),(zp true [21,22,37] [] 0 0 (by decide)),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3171,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1008,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z1008,Z1008⟩,⟨(R u16 Z1631 16),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3418,(zp false [17,33,39] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 42 1 (by decide)),(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),(R Z190 u72 72)⟩,⟨Z1163,(zp true [14,28,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1964,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1964,Z1964⟩,⟨(R u56 Z2748 56),(zp false [3,20,57] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [24,30,51] [] 0 0 (by decide)) u95 95),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1314,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1314,Z1314⟩,⟨Z2175,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2175,Z2175⟩,⟨Z2956,(zp false [6,23,51] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z906,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),Z906⟩,⟨Z1510,(zp true [21,26,28] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3248,(zp false [17,18,39] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨Z1030,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1030,Z1030⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,63] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3505,(zp false [18,20,27] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
