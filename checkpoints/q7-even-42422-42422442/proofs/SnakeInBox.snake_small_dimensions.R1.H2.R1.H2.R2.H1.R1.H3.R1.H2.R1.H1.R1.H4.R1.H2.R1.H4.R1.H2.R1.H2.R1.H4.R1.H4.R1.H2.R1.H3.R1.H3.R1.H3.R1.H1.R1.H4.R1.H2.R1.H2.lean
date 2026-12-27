import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s20357 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9371729694952907980816) (lf 90119) (lf 90119)) (node (lf 1053944579064422562) (lf 950352988990685192) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130306155323595) (lf 114360349753382) (lf 130306155323595) (lf 130306155323595)) (lf 17114816747)) (node (node (lf 7379382255801213173892) (lf 92361929850908) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622121) (lf 1071972720797663268) (lf 35737416622121) (lf 35737416622121)) (lf 2023635) (lf 3326247)) (node (node (lf 114908697043081) (lf 7600923336363444011038) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115755) (lf 936826796945555464) (lf 34638576115755) (lf 34638576115755)) (lf 15369543845) (lf 3309929)) (node (node (lf 253969) (lf 837765196256067630) (lf 253969) (lf 253969)) (node (lf 9371806279240076607646) (lf 1062926485121531916) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 140203907735783) (lf 107215269134380))) (node (node (node (lf 7158066364012550996100) (lf 83565836730392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 116007872364556) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 882798990016774186) (lf 61028197523471) (lf 61028197523471)) (lf 140204578824383)) (node (node (lf 1155085) (lf 864786790262095900) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 122606955397162) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1810635) (lf 3277107)) (node (node (lf 14295441557) (lf 8855220874082240544808) (lf 14295441557) (lf 14295441557)) (node (lf 35738222026781) (lf 8781415865796572561416) (lf 35738222026781) (lf 35738222026781)) (lf 66528037642281) (lf 3375481)) (node (node (lf 1351717) (lf 7527136373262611120182) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 936852086116024334) (lf 46734412161093) (lf 46734412161093)) (lf 62129856946225) (lf 927847087293972544))) (node (node (node (lf 10000375941) (lf 6420223625954293252120) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 1044951121556996110) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858284177) (lf 114361826246704) (lf 114912858284177) (lf 114912858284177)) (lf 3187075)) (node (node (lf 43432789811215) (lf 105561169854492) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548437) (lf 129757338239024) (lf 1548437) (lf 1548437)) (lf 1826975) (lf 3293509)) (node (node (lf 14563877001) (lf 9371810772940340330536) (lf 14563877001) (lf 14563877001)) (node (lf 69823216705583) (lf 1062963870396416008) (lf 69823216705583) (lf 69823216705583)) (lf 7449960491) (lf 878307490117713936)) (node (node (lf 8486322021408760414342) (lf 7822320309438543102010) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 6936723459416915230756) (lf 40136939708425) (lf 40136939708425)) (lf 132506990739664) (lf 5829855753602429288464))) (node (node (node (lf 13356032135) (lf 864774699392434200) (lf 13356032135) (lf 13356032135)) (node (lf 105015105904783) (lf 950352990869733412) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 8781532987974186729532) (lf 1728659) (lf 1728659)) (lf 3227925)) (node (node (lf 7600842271574581174410) (lf 783713199668428830) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577388711) (lf 1062972120223285308) (lf 16577388711) (lf 16577388711)) (lf 7047258181) (lf 3424597)) (node (node (lf 2080563215) (lf 918836583665713196) (lf 2080563215) (lf 2080563215)) (node (lf 140200686117039) (lf 8707601870102859120652) (lf 140200686117039) (lf 140200686117039)) (lf 16175177957) (lf 13087211548)) (node (node (lf 11342766217) (lf 954868682172563520) (lf 11342766217) (lf 11342766217)) (node (lf 8560226109437932765320) (lf 1071946878650023972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147447) (lf 711647908914774032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855301925681393827856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 950363984107126792) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 7231970444888118886438) (lf 114912724033677) (lf 114912724033677)) (lf 16846332141)) (node (node (lf 7379454317793767399556) (lf 1080956277062172700) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62126769446959) (lf 122606686961702) (lf 62126769446959) (lf 62126769446959)) (lf 2023623) (lf 3326251)) (node (node (lf 114358941237384) (lf 9371810767442782191646) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550665770) (lf 738665108900970504) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7449927719) (lf 3244397)) (node (node (lf 532509) (lf 7822284274044454305838) (lf 532509) (lf 532509)) (node (lf 4362592305) (lf 8560136003903971360780) (lf 4362592305) (lf 4362592305)) (lf 132507191861423) (lf 95668451344430))) (node (node (node (lf 2483101701) (lf 1080947480969052184) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 1004407179904008204) (lf 33538124849165) (lf 33538124849165)) (node (lf 1504262753983447054) (lf 1098971775351783466) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 1148555359906676926)) (node (node (lf 80999653353768227677749252) (lf 837769590141796380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11289920815357025861650) (lf 950363986388828202) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1826971) (lf 3424567)) (node (node (lf 3691175943) (lf 9371765736944066543656) (lf 3691175943) (lf 3691175943)) (node (lf 1548475) (lf 1044909887320358920) (lf 1548475) (lf 1548475)) (lf 108807456308923179341512744) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 864791192066850870) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 8781713106670514438158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7584194665) (lf 1080971125838446656))) (node (node (node (lf 13221798021) (lf 864774695634173976) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743847) (lf 950350790772703252) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178579089) (lf 1098981670956531760) (lf 132505178579089) (lf 132505178579089)) (lf 3285391)) (node (node (lf 87420906365067) (lf 1080980466318344220) (lf 87420906365067) (lf 87420906365067)) (node (lf 2007189) (lf 1004407182454145074) (lf 2007189) (lf 2007189)) (lf 1892581) (lf 3375437)) (node (node (lf 3959676955) (lf 8855392010868080934952) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 6936615359831718608908) (lf 69823216672799) (lf 69823216672799)) (lf 16846282987) (lf 864780748853870616)) (node (node (lf 22542605918217) (lf 7600959383852160712768) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477237857281687560) (lf 6936741473815424745508) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16577880243) (lf 9371630615761105649680))) (node (node (node (lf 79791760533807327459983364) (lf 9372026936926361485336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131404458746023) (lf 950357388916310052) (lf 131404458746023) (lf 131404458746023)) (node (lf 1531270608053633044) (lf 8707908141265799938108) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440927)) (node (node (lf 1140973581) (lf 1080950779504066590) (lf 1140973581) (lf 1140973581)) (node (lf 1581239) (lf 1099000917376532542) (lf 1581239) (lf 1581239)) (lf 7852564549) (lf 3424599)) (node (node (lf 105014031999119) (lf 954868679756480556) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911243935) (lf 8560036924712169029644) (lf 105015911243935) (lf 105015911243935)) (lf 1957999) (lf 878304192522305566)) (node (node (lf 15637749925) (lf 1144019866925072448) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 936852087592419364) (lf 1663051) (lf 1663051)) (lf 17114783975) (lf 6420223621556246741008)))) (node (node (node (node (lf 1335429) (lf 9371864802941729341456) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 1062965519663857672) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886822541) (lf 8781496947082539794470) (lf 130305886822541) (lf 130305886822541)) (lf 137455329968316)) (node (node (lf 2885804043) (lf 100059182366748) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 950367284655325222) (lf 35737416605713) (lf 35737416605713)) (lf 14564368537) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 8855392005370522796062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 747672308155727880) (lf 105015911276715) (lf 105015911276715)) (lf 15638257831) (lf 3285391)) (node (node (lf 303139) (lf 918829989548884014) (lf 303139) (lf 303139)) (node (lf 532529) (lf 6272631653468280750094) (lf 532529) (lf 532529)) (lf 140203773255855) (lf 864793393975787578))) (node (node (node (lf 4630618117) (lf 711652306961285144) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1004392886386851854) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 8560136020396645777450) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1040505)) (node (node (lf 112709673787525) (lf 864793387331960860) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308986035) (lf 1062965521945559082) (lf 16308986035) (lf 16308986035)) (lf 2056395) (lf 3277117)) (node (node (lf 12282175639) (lf 7822257249148155150376) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 936852085713371144) (lf 35738356244511) (lf 35738356244511)) (lf 132506789159081) (lf 3408255)) (node (node (lf 30239724216359) (lf 1144014369366933558) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 6936723450620822208532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192107241) (lf 107215269593152))) (node (node (node (lf 2617368583) (lf 783709906099617816) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 950362885400789012) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080978823360118928) (lf 1044942872669356080) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178761)) (node (node (lf 113810124972175) (lf 1144046255204073500) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 950363987596787772) (lf 34638307680295) (lf 34638307680295)) (lf 1892547) (lf 3490125)) (node (node (lf 12550627475) (lf 1144006672785539112) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 6272559594774731063308) (lf 106115691405495) (lf 106115691405495)) (lf 9224444023324234301610) (lf 107212987154460)) (node (node (lf 57727112241161) (lf 7600977398250670227520) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 8707628904894762926116) (lf 128107132035269) (lf 128107132035269)) (lf 13724918087124272316500) (lf 783705503086903312))) (node (node (node (lf 84122371432581) (lf 837756396002066460) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260774) (lf 1004407181514620964) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 974871) (lf 1044949475913433156) (lf 974871) (lf 974871)) (lf 3260709)) (node (node (lf 3288473615) (lf 6863008537417445982238) (lf 3288473615) (lf 3288473615)) (node (lf 1581225) (lf 1099005866588143720) (lf 1581225) (lf 1581225)) (lf 16443580645) (lf 3318163)) (node (node (lf 999903581552427150) (lf 1144024264971190316) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833775) (lf 7231889365801174908940) (lf 140200551833775) (lf 140200551833775)) (lf 61029808201775) (lf 107212987891742)) (node (node (lf 32438747504683) (lf 1144030862041350228) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772262603) (lf 9002857874867945439268) (lf 15772262603) (lf 15772262603)) (lf 8523833403) (lf 8855193839290336739344)))) (node (node (node (node (lf 1597575) (lf 9372026932528314974224) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 950349690724188172) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854109071898132620) (lf 1098992669428711462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134156258083004)) (node (node (lf 13624254603) (lf 116553870049308) (lf 13624254603) (lf 13624254603)) (node (lf 91880723694654925561987088) (lf 1062965521677123622) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1007643) (lf 3326257)) (node (node (lf 10182981046450943836164) (lf 1144001175227400222) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 765686706665242632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15503777959) (lf 3277173)) (node (node (lf 1351843) (lf 7084387493895012302902) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8707610878401625505806) (lf 1614019) (lf 1614019)) (lf 9372022478413690945710) (lf 900825489529700416))) (node (node (node (lf 9463472261) (lf 8855148807692109463576) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349391) (lf 950357387439915022) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858317001) (lf 936856486041649194) (lf 114912858317001) (lf 114912858317001)) (lf 991345)) (node (node (lf 112159850864778) (lf 918839882200645660) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466533) (lf 122608163455024) (lf 1466533) (lf 1466533)) (lf 1810645) (lf 3547567)) (node (node (lf 1253401) (lf 7600923341861002149928) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 936853185225015304) (lf 69823350956063) (lf 69823350956063)) (lf 1080992019110232232) (lf 878288798419763216)) (node (node (lf 127005875364007) (lf 7822284280641524072506) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181639) (lf 6936777493816350752788) (lf 13893181639) (lf 13893181639)) (lf 132507124990184) (lf 1144027568137027662))) (node (node (node (lf 10134610055) (lf 7527136356769936703512) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1044951121959649300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 696403) (lf 8707718990081450033212) (lf 696403) (lf 696403)) (lf 3260685)) (node (node (lf 113811198828687) (lf 7084306415907579953182) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512784544503480342) (lf 1044951124644003900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 4093878293) (lf 837769590141796396) (lf 4093878293) (lf 4093878293)) (node (lf 106115691372719) (lf 738667307924226060) (lf 106115691372719) (lf 106115691372719)) (lf 13429734148749317144620) (lf 105564055535644)) (node (node (lf 57727649128457) (lf 7822347334334842257472) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 882795691481890852) (lf 128107132035209) (lf 128107132035209)) (lf 16443547861) (lf 1080943082922541072))) (node (node (node (lf 110511187435657) (lf 954849988058529820) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 1044951123033391140) (lf 26941189365801) (lf 26941189365801)) (lf 1777863) (lf 3211559)) (node (node (lf 3288473609) (lf 7084387480700872769566) (lf 3288473609) (lf 3288473609)) (node (lf 105565331456152) (lf 6936606350433440595976) (lf 105565331456152) (lf 105565331456152)) (lf 15906676933) (lf 3309923)) (node (node (lf 4362330141) (lf 1144046255204073516) (lf 4362330141) (lf 4362330141)) (node (lf 9371810785588751548590) (lf 846753699786522636) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 110621361578709332567638062) (lf 878307491728326696)) (node (node (lf 102816082649227) (lf 950349690455752712) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 6936741474914936373286) (lf 59928551661581) (lf 59928551661581)) (lf 2056435) (lf 1143993478645383184))))) (node (node (node (node (node (lf 155655) (lf 7084387473004291375120) (lf 155655) (lf 155655)) (node (lf 1053937981793255562) (lf 122604673695752) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912724082829) (lf 1044926379994775590) (lf 114912724082829) (lf 114912724082829)) (lf 17114816699)) (node (node (lf 7379454313395251101828) (lf 783718697226534940) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189333009) (lf 1098994318561935396) (lf 26941189333009) (lf 26941189333009)) (lf 1728663) (lf 3162411)) (node (node (lf 79724123619464) (lf 7822284265248361283614) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638576115739) (lf 936830095480487944) (lf 34638576115739) (lf 34638576115739)) (lf 1892455) (lf 3342697)) (node (node (lf 532511) (lf 7379562416274619760686) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 1098955282677366796) (lf 1581121) (lf 1581121)) (lf 132507192058031) (lf 131948912074796))) (node (node (node (lf 1089541) (lf 837753097467166744) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 122604942131212) (lf 33538393350157) (lf 33538393350157)) (node (lf 1504262753983479878) (lf 114360618188842) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 140204310388927)) (node (node (lf 24740957921293) (lf 1080959575597105180) (lf 24740957921293) (lf 24740957921293)) (node (lf 91882494649641645356941328) (lf 950357389318963242) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 2056413) (lf 3309875)) (node (node (lf 954846693886673028) (lf 783718702192640040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064438813) (lf 846751500763267080) (lf 33539064438813) (lf 33539064438813)) (lf 66527500509225) (lf 3408249)) (node (node (lf 10773096719422698307588) (lf 7600923349557583544374) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681079912863791333380) (lf 8560136005003482988558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211049) (lf 927848738507571264))) (node (node (node (lf 11074117765) (lf 7379454317788934766616) (lf 11074117765) (lf 11074117765)) (node (lf 34637904994319) (lf 1071972719321268238) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 1044938474622779440) (lf 132505178595473) (lf 132505178595473)) (lf 3195139)) (node (node (lf 43433863536651) (lf 1144019866924613660) (lf 43433863536651) (lf 43433863536651)) (node (lf 2007229) (lf 130856849883184) (lf 2007229) (lf 2007229)) (lf 876647) (lf 3375433)) (node (node (lf 972861642219094152) (lf 7527172394363048755240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705567) (lf 1071971069651173384) (lf 69823216705567) (lf 69823216705567)) (lf 16040960235) (lf 107212584484888)) (node (node (lf 8486322024707295297670) (lf 1080966173204283450) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 936839992964333604) (lf 57729259970569) (lf 57729259970569)) (lf 7852679219) (lf 7084234350616960499728))) (node (node (node (lf 7305658333200028598407) (lf 9371810764144247308312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746027) (lf 1004396186398179364) (lf 131404458746027) (lf 131404458746027)) (node (lf 1744981) (lf 1044949475376562236) (lf 1744981) (lf 1744981)) (lf 3277077)) (node (node (lf 7600842271574581174406) (lf 864777994169057310) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015642742935) (lf 1098994320172548156) (lf 105015642742935) (lf 105015642742935)) (lf 7047258149) (lf 3473749)) (node (node (lf 4228112399) (lf 900825483422728236) (lf 4228112399) (lf 4228112399)) (node (lf 140200686117023) (lf 9002749775282748817420) (lf 140200686117023) (lf 140200686117023)) (lf 16175177933) (lf 139651063988252)) (node (node (lf 15637749927) (lf 9371900858127027437632) (lf 15637749927) (lf 15637749927)) (node (lf 8560262138234951729288) (lf 1098968476816900132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523800631) (lf 7084261372214724771856)))) (node (node (node (node (lf 1106053) (lf 864770301345923088) (lf 1106053) (lf 1106053)) (node (lf 33538393350187) (lf 950367282642059272) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306960662733) (lf 936852087726637094) (lf 130306960662733) (lf 130306960662733)) (lf 16443613405)) (node (node (lf 1138699) (lf 92367030124572) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 950357389050527782) (lf 62125695688721) (lf 62125695688721)) (lf 1630359) (lf 3375405)) (node (node (lf 114358941221000) (lf 7822320294045380313118) (lf 114358941221000) (lf 114358941221000)) (node (lf 94905178124558541550600218) (lf 6936714436824497684488) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040927463) (lf 3309933)) (node (node (lf 204817) (lf 8855301942174068244526) (lf 204817) (lf 204817)) (node (lf 532543) (lf 8707709956493916209164) (lf 532543) (lf 532543)) (lf 140203773485231) (lf 107214061633582))) (node (node (node (lf 4630585349) (lf 83570937004056) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 1062972117002059788) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967751) (lf 7010609518202224869418) (lf 131405666967751) (lf 131405666967751)) (lf 1148553160883421374)) (node (node (lf 81000834017446539126980612) (lf 864791188308672540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 1004407181917274154) (lf 12550856883) (lf 12550856883)) (lf 1728715) (lf 3359035)) (node (node (lf 10268893331) (lf 7379535391378320605224) (lf 10268893331) (lf 10268893331)) (node (lf 1581245) (lf 1071931485487235080) (lf 1581245) (lf 1581245)) (lf 108807751456828358694338600) (lf 3219847)) (node (node (lf 11342749829) (lf 9371810780636921724982) (lf 11342749829) (lf 11342749829)) (node (lf 7822338331541218279556) (lf 6272631656766815633428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129722695729) (lf 105561169854499))) (node (node (node (lf 1105927) (lf 83570937135128) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 950352989795991572) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178546321) (lf 882809985133166640) (lf 132505178546321) (lf 132505178546321)) (lf 3293443)) (node (node (lf 87420906365063) (lf 116556286296092) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443023509) (lf 1044951123972915250) (lf 16443023509) (lf 16443023509)) (lf 1925349) (lf 3391821)) (node (node (lf 10671579283) (lf 954855488033030184) (lf 10671579283) (lf 10671579283)) (node (lf 69823216607263) (lf 8781289767206029213708) (lf 69823216607263) (lf 69823216607263)) (lf 16040943787) (lf 878307490654584856)) (node (node (lf 57727112241189) (lf 8855337980866691924032) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237857281671176) (lf 7231889378995314442276) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 9224480056519836713138) (lf 711647907975233552))) (node (node (node (lf 79791760605864921497911300) (lf 1143997876692516888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 950362886474530852) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287650685304852) (lf 8781695117560772362300) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3178789)) (node (node (lf 26939175854093) (lf 86869472018462) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499305) (lf 1044951125180874820) (lf 1499305) (lf 1499305)) (lf 7852564517) (lf 3473751)) (node (node (lf 999886538786652302) (lf 1080969471201902636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551866543) (lf 8781397853597086302220) (lf 140200551866543) (lf 140200551866543)) (lf 69826572574799) (lf 864780749256523806)) (node (node (lf 128104447385737) (lf 1080977168320561230) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 8560136017098110894116) (lf 5302231115) (lf 5302231115)) (lf 17114783927) (lf 7084306408210998558736)))) (node (node (node (node (lf 1597573) (lf 954842293893496848) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1071972718918615048) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 9002857875967457067046) (lf 130306960629901) (lf 130306960629901)) (lf 137455329837244)) (node (node (lf 9597722763) (lf 102258474057756) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 116012436733990) (lf 62126769446957) (lf 62126769446957)) (lf 14564270233) (lf 3211569)) (node (node (lf 46731190509573) (lf 954849990474891294) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911211163) (lf 6936723444023752441864) (lf 105015911211163) (lf 105015911211163)) (lf 16577847527) (lf 3342703)) (node (node (lf 319523) (lf 1080959576134516782) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 738668407435853838) (lf 12953575613) (lf 12953575613)) (lf 9372026984762366017742) (lf 878307492936286266))) (node (node (node (lf 2483200005) (lf 6862900447727854010392) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 950350790370050062) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 8707709972986590625834) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523817025)) (node (node (lf 79174300680324) (lf 102262634922012) (lf 79174300680324) (lf 79174300680324)) (node (lf 133603213631667) (lf 1098994318964588586) (lf 133603213631667) (lf 133603213631667)) (lf 1663131) (lf 3309885)) (node (node (lf 10671546515) (lf 837761897721184296) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 8560136001704948105224) (lf 69823350956091) (lf 69823350956091)) (lf 1080992019110461640) (lf 3441023)) (node (node (lf 88859811120685952419553314) (lf 7379562422871689527354) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 765693303735009300) (lf 1630279) (lf 1630279)) (lf 132507192107217) (lf 1144019869408149568))) (node (node (node (lf 9597689991) (lf 9371729699350954491928) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585063) (lf 950363984912433172) (lf 61027123585063) (lf 61027123585063)) (node (lf 1080978823360086160) (lf 127557308317744) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3293449)) (node (node (lf 113811198713999) (lf 139646433427484) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307680279) (lf 1004407183125233724) (lf 34638307680279) (lf 34638307680279)) (lf 1925315) (lf 3359055)) (node (node (lf 12550627467) (lf 837765192095219756) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405487) (lf 666609713886167052) (lf 106115691405487) (lf 106115691405487)) (lf 1941613) (lf 10939105308)) (node (node (lf 26940786647049) (lf 8855355995265201438784) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 801730896981262372) (lf 114912455598217) (lf 114912455598217)) (lf 1675403390463279188) (lf 837748699420655632))) (node (node (node (lf 92918464454789) (lf 864777994168942620) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071952929991475342) (lf 950367284521107492) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1540295949250248726) (lf 3309861)) (node (node (lf 1140957193) (lf 7084369466302363254814) (lf 1140957193) (lf 1140957193)) (node (lf 1581209) (lf 1099008065611399276) (lf 1581209) (lf 1581209)) (lf 15638241477) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 954875276826345516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 8560054939110678544396) (lf 140200551833759) (lf 140200551833759)) (lf 69826438094895) (lf 1144021518340046878)) (node (node (lf 90067113590792198824411146) (lf 1144046255204139120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 8707718976887310499876) (lf 13758980235) (lf 13758980235)) (lf 8255332411) (lf 756683910288834576)))) (node (node (node (node (lf 1204363) (lf 1143993478646005776) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 1004392886252634124) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 8781713119864653971494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089087)) (node (node (lf 11476787339) (lf 131948911886364) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491191848) (lf 1071972720931880998) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1558312546783019034) (lf 3162419)) (node (node (lf 10268876947) (lf 864783491727196200) (lf 10268876947) (lf 10268876947)) (node (lf 9224218816401005428890) (lf 6936741458422261956616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076870068535266164902) (lf 3309941)) (node (node (lf 1368227) (lf 837769594302578742) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 6936741461720796839950) (lf 1630403) (lf 1630403)) (lf 1974385) (lf 900827140743299136))) (node (node (node (lf 10000343173) (lf 711652312061558808) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 950362884998135822) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178595533) (lf 882803388063301680) (lf 132505178595533) (lf 132505178595533)) (lf 991297)) (node (node (lf 112159649513604) (lf 927847081589604380) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466517) (lf 122608297689136) (lf 1466517) (lf 1466517)) (lf 1810637) (lf 3178821)) (node (node (lf 1677893641) (lf 7822284270745919422504) (lf 1677893641) (lf 1677893641)) (node (lf 34638576148527) (lf 8781505937789120135176) (lf 34638576148527) (lf 34638576148527)) (lf 1080992018976014504) (lf 79169333854224)) (node (node (lf 6715398561535624495238) (lf 8855301948771138011194) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 8707709960891962720276) (lf 13490512007) (lf 13490512007)) (lf 1085498367919587536) (lf 131954482544752))) (node (node (node (lf 11208351879) (lf 7600923333064909127704) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904807) (lf 1062965520469164052) (lf 105015105904807) (lf 105015105904807)) (node (lf 1745107) (lf 8781505966376422457404) (lf 1745107) (lf 1745107)) (lf 3293453)) (node (node (lf 6420178585566483398790) (lf 7379454321087469649950) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282388647) (lf 1044957721713770556) (lf 12282388647) (lf 12282388647)) (lf 1876069) (lf 3539279)) (node (node (lf 4093878285) (lf 864791188308672556) (lf 4093878285) (lf 4093878285)) (node (lf 106115691372703) (lf 6936714439023520940044) (lf 106115691372703) (lf 106115691372703)) (lf 110016382146554406048989228) (lf 107215269134364)) (node (node (lf 11342766245) (lf 927847084408291392) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906121) (lf 114360215535652) (lf 128107668906121) (lf 128107668906121)) (lf 2007269) (lf 79172890492944))) (node (node (node (lf 110512261177481) (lf 1080950779503951900) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622125) (lf 1044957720103157796) (lf 35737416622125) (lf 35737416622125)) (lf 2023641) (lf 3227943)) (node (node (lf 79724190736521) (lf 9371783745845017919518) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 936825697433911304) (lf 1531963) (lf 1531963)) (lf 15906676901) (lf 3178857)) (node (node (lf 253981) (lf 139646433427500) (lf 253981) (lf 253981)) (node (lf 9371810785588751548574) (lf 855760899175481356) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 110621361578709332299202606) (lf 92369916461096)) (node (node (lf 129205167055019) (lf 1004392885984198664) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495254455082893380) (lf 7010528451209908797478) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 2056427) (lf 7084333429808762830864))))) (node (node (node (node (node (lf 548871) (lf 7527136352371890192400) (lf 548871) (lf 548871)) (node (lf 1053944578863022218) (lf 950357387037261832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 1071947978161651750) (lf 130305886871693) (lf 130305886871693)) (lf 16846315707)) (node (node (lf 7379454317793297612932) (lf 837761893560287260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 1099000915631702052) (lf 62125695688745) (lf 62125695688745)) (lf 1827015) (lf 3195179)) (node (node (lf 936828446616682632) (lf 8855301933377975222302) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 67624193450035) (lf 6125057697579801018376) (lf 67624193450035) (lf 67624193450035)) (lf 7449944167) (lf 3178861)) (node (node (lf 237593) (lf 7527136368864564609070) (lf 237593) (lf 237593)) (node (lf 35738356260913) (lf 7231970430594467725324) (lf 35738356260913) (lf 35738356260913)) (lf 140203907735759) (lf 864786796906020910))) (node (node (node (lf 872488965) (lf 864774695634042904) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 950362884863918092) (lf 59927477755949) (lf 59927477755949)) (node (lf 1504245711217672206) (lf 1044928579018031146) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1148555360443678942)) (node (node (lf 42334217707533) (lf 95665565057052) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289668611578869858322) (lf 950362886877184042) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1810587) (lf 3326259)) (node (node (lf 3691192343) (lf 9371729708147047514152) (lf 3691192343) (lf 3691192343)) (node (lf 11658630518499585654812) (lf 855758700152225800) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 108807751488355205487820872) (lf 3424633)) (node (node (lf 88255274378863047984037892) (lf 7822284278442500816950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 8707709957593427836942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856913457) (lf 954868685058244672))) (node (node (node (lf 13221601413) (lf 8855193843688383250456) (lf 13221601413) (lf 13221601413)) (node (lf 61027123601455) (lf 1098994317085540366) (lf 61027123601455) (lf 61027123601455)) (node (lf 132505178579145) (lf 1062952873400696880) (lf 132505178579145) (lf 132505178579145)) (lf 3219847)) (node (node (lf 43433863667727) (lf 112158239719452) (lf 43433863667727) (lf 43433863667727)) (node (lf 1351829) (lf 134155384815664) (lf 1351829) (lf 1351829)) (lf 942187) (lf 3408201)) (node (node (lf 1269787) (lf 7600959370658021179432) (lf 1269787) (lf 1269787)) (node (lf 34638307647519) (lf 1098992667415445512) (lf 34638307647519) (lf 34638307647519)) (lf 15906726091) (lf 878288798956634136)) (node (node (lf 1384489) (lf 9372026955618059157562) (lf 1384489) (lf 1384489)) (node (lf 1477237857281687620) (lf 8560036937906308562980) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 16577896691) (lf 8855121781696298680336))) (node (node (node (lf 1122313) (lf 9371846792941266337816) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 116009482977316) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1062963873886076988) (lf 64327135043605) (lf 64327135043605)) (lf 3293461)) (node (node (lf 7600842271574514024582) (lf 900806791724892190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802505322663) (lf 1044951124778221630) (lf 135802505322663) (lf 135802505322663)) (lf 7315693637) (lf 3359063)) (node (node (lf 10551816850382935736334) (lf 918839882200645676) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911309487) (lf 747674507178983436) (lf 105015911309487) (lf 105015911309487)) (lf 15906676941) (lf 107212987269150)) (node (node (lf 128104447402121) (lf 1080969471739166784) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 7010609514903689986084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114783987) (lf 7822131135164449013776)))) (node (node (node (node (lf 1138821) (lf 9371810759746200797200) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1044951121154342920) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 8560136018197622521894) (lf 121510062301325) (lf 121510062301325)) (lf 16443613373)) (node (node (lf 1006739467) (lf 1144006672784883740) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605737) (lf 950362886608748582) (lf 35737416605737) (lf 35737416605737)) (lf 2023575) (lf 3506477)) (node (node (lf 3422724115) (lf 9371846796239801221150) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559979) (lf 936838891573641224) (lf 105016045559979) (lf 105016045559979)) (lf 16577798375) (lf 3342701)) (node (node (lf 532505) (lf 864786794020339758) (lf 532505) (lf 532505)) (node (lf 4362575921) (lf 8781496932788888633356) (lf 4362575921) (lf 4362575921)) (lf 140203773452495) (lf 878307492667850806))) (node (node (node (lf 1409392645) (lf 1143997876691763224) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 950340894765252622) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 7231970447087142141994) (lf 131405666967695) (lf 131405666967695)) (lf 9408965512754617893054)) (node (node (lf 81000834017453136398098436) (lf 1080963973643681820) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308953267) (lf 950367284923760682) (lf 16308953267) (lf 16308953267)) (lf 2056403) (lf 3391803)) (node (node (lf 10671562903) (lf 7527109343968265453608) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 936846588155150344) (lf 1564735) (lf 1564735)) (lf 132506789404841) (lf 3416479)) (node (node (lf 1026913085091496068) (lf 1080963974181027894) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 738671705970737172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584194609) (lf 105564055994432))) (node (node (node (lf 1006706695) (lf 1143997876691894296) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 122605479002132) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080978823360118984) (lf 1062953972912341040) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3318163)) (node (node (lf 113809185431687) (lf 1144030862041055260) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675118133396) (lf 1062965522482430002) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 1876163) (lf 3440973)) (node (node (lf 10671579275) (lf 1080956277599633448) (lf 10671579275) (lf 10671579275)) (node (lf 96114251527134608856891438) (lf 6051198665889813790732) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16846250155) (lf 107212585238552)) (node (node (lf 26940786663433) (lf 900825486644019264) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 936842191987621924) (lf 128107132035271) (lf 128107132035271)) (lf 2007157) (lf 756683904920027152))) (node (node (node (lf 84122371432583) (lf 756691601501437980) (lf 84122371432583) (lf 84122371432583)) (node (lf 131404458745999) (lf 1004406082002976804) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 8781713131959281877052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195173)) (node (node (lf 1140973577) (lf 1144001175226777630) (lf 1140973577) (lf 1140973577)) (node (lf 1499289) (lf 1062965523690389572) (lf 1499289) (lf 1499289)) (lf 6778560549) (lf 3359067)) (node (node (lf 999903581552459926) (lf 105561169854508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551866527) (lf 765688905688498188) (lf 140200551866527) (lf 140200551866527)) (lf 62129856700463) (lf 878307491057238046)) (node (node (lf 15637749897) (lf 1080980466855444564) (lf 15637749897) (lf 15637749897)) (node (lf 7181295691) (lf 8707709969688055742500) (lf 7181295691) (lf 7181295691)) (lf 8121131113) (lf 7379454313390888255504)))) (node (node (node (node (lf 1138823) (lf 9371900831738748370960) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 1098994316682887176) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 8560172046994641551398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 137454792966332)) (node (node (lf 10403029131) (lf 105557411594268) (lf 10403029131) (lf 10403029131)) (node (lf 35737416572945) (lf 1044951123167608870) (lf 35737416572945) (lf 35737416572945)) (lf 1007699) (lf 3244337)) (node (node (lf 10182728842672787832836) (lf 1080950780041494558) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001528610987) (lf 936839991085285384) (lf 138001528610987) (lf 138001528610987)) (lf 16040911015) (lf 3482023)) (node (node (lf 352291) (lf 9372026949020989390894) (lf 352291) (lf 352291)) (node (lf 12953567420) (lf 6936714440123032567822) (lf 12953567420) (lf 12953567420)) (lf 9372026984762366017710) (lf 107214866939962))) (node (node (node (lf 4630683653) (lf 7084261376612771282968) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 950352989393338382) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 8781496949281563050026) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1040497)) (node (node (lf 918813498284261508) (lf 1144016568389681180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 122607492284464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2056347) (lf 3277119)) (node (node (lf 10671546503) (lf 7379562412976084877352) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 8707709954294892953608) (lf 35738356211743) (lf 35738356211743)) (lf 1080992019110461608) (lf 89619861569552)) (node (node (lf 88859811084653856798556166) (lf 7527136375461634375738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302198343) (lf 6936741465019331723284) (lf 5302198343) (lf 5302198343)) (lf 132507192074449) (lf 1144021520621748288))) (node (node (node (lf 10134560903) (lf 7084387477402337886232) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 1004407180440879124) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080978823225868432) (lf 7231970451485188653106) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195149)) (node (node (lf 96217938911371) (lf 6420223629252828135454) (lf 96217938911371) (lf 96217938911371)) (node (lf 65425170161715) (lf 950367286131720252) (lf 65425170161715) (lf 65425170161715)) (lf 1990851) (lf 3408207)) (node (node (lf 837756402512576650) (lf 864786790262095916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 6936642381429482881036) (lf 106115691405471) (lf 106115691405471)) (lf 62129722466349) (lf 107214061027356)) (node (node (lf 57727649128485) (lf 918839885153534016) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 846766893926055972) (lf 128106595131529) (lf 128106595131529)) (lf 16443662549) (lf 864770297587531792))) (node (node (node (lf 110511187370117) (lf 900806791724777500) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664260750) (lf 116012436717604) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1777875) (lf 3326245)) (node (node (lf 26939175837705) (lf 8855256897381701435422) (lf 26939175837705) (lf 26939175837705)) (node (lf 1384601) (lf 6124949611188743929864) (lf 1384601) (lf 1384601)) (lf 15638241445) (lf 3162467)) (node (node (lf 2080612377) (lf 1144026463994478636) (lf 2080612377) (lf 2080612377)) (node (lf 140200551768223) (lf 8707628891700623392780) (lf 140200551768223) (lf 140200551768223)) (lf 110621361578709332567834670) (lf 783718705078321192)) (node (node (lf 90068884532267570048622626) (lf 950337595827666952) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634004080183119200394) (lf 1044949473765949476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8255266875) (lf 9371702673355143708688)))) (node (node (node (node (lf 1335435) (lf 711652306021744664) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 950352989259120652) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 801734195516145706) (lf 1695823) (lf 1695823)) (lf 8523735103)) (node (node (lf 11476885643) (lf 8053424156) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 1099000915765919782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1827037) (lf 3195187)) (node (node (lf 10268876933) (lf 6715398561528040243240) (lf 10268876933) (lf 10268876933)) (node (lf 1548349) (lf 7010528434717234380808) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3342709)) (node (node (lf 1400995) (lf 9371783759039157452854) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 846754799298150414) (lf 1663171) (lf 1663171)) (lf 62129856946281) (lf 918839888039215168))) (node (node (node (lf 11074084997) (lf 9371657641756916432920) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994343) (lf 950363984509779982) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 855787287454646320) (lf 114912858316945) (lf 114912858316945)) (lf 925761)) (node (node (lf 112159850864772) (lf 954868679756480540) (lf 112159850864772) (lf 112159850864772)) (node (lf 2007219) (lf 14966980656) (lf 2007219) (lf 2007219)) (lf 1827023) (lf 3195205)) (node (node (lf 10268893321) (lf 8855301938875533361192) (lf 10268893321) (lf 10268893321)) (node (lf 34638576148511) (lf 936856483759947784) (lf 34638576148511) (lf 34638576148511)) (lf 1925227) (lf 878297594512916496)) (node (node (lf 8486322024707362447522) (lf 864793391090106426) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165191) (lf 6272640672762163413028) (lf 13893165191) (lf 13893165191)) (lf 132507124990160) (lf 139651063988344))) (node (node (node (lf 13355835527) (lf 7822284261949826400280) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 950350791846445092) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 936856487249608764) (lf 1728707) (lf 1728707)) (lf 3326221)) (node (node (lf 7600770206283894702214) (lf 8855193846986918133790) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 1062952873400885308) (lf 12819292327) (lf 12819292327)) (lf 7315726437) (lf 3375445)) (node (node (lf 33537050976269) (lf 100063611633708) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200686117047) (lf 7231862344203410636812) (lf 140200686117047) (lf 140200686117047)) (lf 16175177963) (lf 113262784528412)) (node (node (lf 92919941079177) (lf 9371873836529263165504) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1044925280483147812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2007253) (lf 1143993478645252112))) (node (node (node (lf 110512261243017) (lf 86869471903772) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189365777) (lf 1062965521542905892) (lf 26941189365777) (lf 26941189365777)) (lf 1777815) (lf 3260711)) (node (node (lf 114908697059469) (lf 7379562407478526738462) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638710399027) (lf 8559919828922833928200) (lf 34638710399027) (lf 34638710399027)) (lf 16443547845) (lf 3211625)) (node (node (lf 4362330137) (lf 6863008546213539004462) (lf 4362330137) (lf 4362330137)) (node (lf 9371810785588751483038) (lf 882782497342357516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140203907735787) (lf 107213658980392)) (node (node (lf 129204361715851) (lf 950350789967396872) (lf 129204361715851) (lf 129204361715851)) (node (lf 1495237412451287052) (lf 846767993437683750) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2056379) (lf 8855220860888101011472))))) (node (node (node (node (node (lf 155659) (lf 7822284257551779889168) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 950362884595482632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323589) (lf 7010609516003201613862) (lf 130306155323589) (lf 130306155323589)) (lf 16846250171)) (node (node (lf 7379454317793767399558) (lf 864783491727163420) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622097) (lf 950352991003951142) (lf 35737416622097) (lf 35737416622097)) (lf 1826967) (lf 3244331)) (node (node (lf 114358941237388) (lf 864777997927317534) (lf 114358941237388) (lf 114358941237388)) (node (lf 94902964506261946789871642) (lf 6272631650169745866760) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7047274535) (lf 3195245)) (node (node (lf 237585) (lf 7600923345159537033262) (lf 237585) (lf 237585)) (node (lf 4362592305) (lf 936852085981806604) (lf 4362592305) (lf 4362592305)) (lf 140203907735727) (lf 878307492130979886))) (node (node (node (lf 1409359877) (lf 954846689523630104) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 1004406080392364044) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262753983479822) (lf 1062942977795948586) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 1148555360443547838)) (node (node (lf 42334217805837) (lf 1144009971319816220) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920813158002606098) (lf 1004406082405629994) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2056415) (lf 3359031)) (node (node (lf 3691241495) (lf 7379517376979811090472) (lf 3691241495) (lf 3691241495)) (node (lf 12953559227) (lf 114358336487432) (lf 12953559227) (lf 12953559227)) (lf 108807751488355205487820840) (lf 3449251)) (node (node (lf 10773348921001831055364) (lf 8855301946572114755638) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115943859833552900) (lf 8781496933888400261134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584210993) (lf 954870336271843392))) (node (node (node (lf 11074183301) (lf 756688308335345688) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 950349691261059092) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724066449) (lf 1071960072789655600) (lf 114912724066449) (lf 114912724066449)) (lf 3252619)) (node (node (lf 81604190059559036492267526) (lf 1144026463994478620) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2007205) (lf 950362887414054962) (lf 2007205) (lf 2007205)) (lf 106994141370981130044981282) (lf 3424585)) (node (node (lf 3959660571) (lf 9371846801737359360040) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672815) (lf 6124958620587021942796) (lf 69823216672815) (lf 69823216672815)) (lf 15906726059) (lf 878297595049787416)) (node (node (lf 26940786663461) (lf 1144016568390189114) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477220814650114056) (lf 765702099828031524) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16443662515) (lf 684626316250775568))) (node (node (node (lf 79790579942186610048679940) (lf 1080947481506611224) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015105872015) (lf 122606552743972) (lf 105015105872015) (lf 105015105872015)) (node (lf 1531287650685304900) (lf 1071971073140834364) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3391773)) (node (node (lf 1187857) (lf 918821190502809630) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1062972120357503038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693605) (lf 3408215)) (node (node (lf 105014032031887) (lf 927847081589604396) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866551) (lf 6936723446222775697420) (lf 140200551866551) (lf 140200551866551)) (lf 1080994218402152652) (lf 878297595452440606)) (node (node (lf 11342749833) (lf 9372026958916594040896) (lf 11342749833) (lf 11342749833)) (node (lf 8560262142083443753096) (lf 7231970443788607258660) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577880247) (lf 711647914015047696)))) (node (node (node (node (lf 1204357) (lf 918813496874467344) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 1044957718224109576) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 8707709970787567370278) (lf 130306155323533) (lf 130306155323533)) (lf 137455329968348)) (node (node (lf 2885787659) (lf 95660598984732) (lf 2885787659) (lf 2885787659)) (node (lf 26941055115281) (lf 950363986120392742) (lf 26941055115281) (lf 26941055115281)) (lf 9076798002143725928598) (lf 3522863)) (node (node (lf 3422740499) (lf 9371873817837565493278) (lf 3422740499) (lf 3422740499)) (node (lf 103916399648939) (lf 8560027915313891016712) (lf 103916399648939) (lf 103916399648939)) (lf 15638257863) (lf 3244399)) (node (node (lf 532497) (lf 9371810776238875213870) (lf 532497) (lf 532497)) (node (lf 532541) (lf 9002857861673805905932) (lf 532541) (lf 532541)) (lf 140203773452463) (lf 107214598504502))) (node (node (node (lf 2483134469) (lf 6198817661073102192664) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 950349690858405902) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297862) (lf 936852087995072554) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523817073)) (node (node (lf 112709673787531) (lf 100063611633692) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824083) (lf 1044951123436044330) (lf 12550824083) (lf 12550824083)) (lf 1728667) (lf 3178813)) (node (node (lf 10268893319) (lf 7600896320263237877800) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 7231970428395444469768) (lf 35738356244535) (lf 35738356244535)) (lf 132506789388457) (lf 3383707)) (node (node (lf 1368103) (lf 9372026953419035902006) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 6936714443421567451156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584161841) (lf 105561169879104))) (node (node (node (lf 2617319431) (lf 8855220865286147522584) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 950357387842568212) (lf 61027123585067) (lf 61027123585067)) (node (lf 941365585509941392) (lf 114362363183152) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 96217938927759) (lf 131949449314332) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 1098994319501459506) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 3457357)) (node (node (lf 12550660251) (lf 9372026945722454507560) (lf 12550660251) (lf 12550660251)) (node (lf 96114251527134608856825886) (lf 6124985642184786214924) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15772246187) (lf 1144021517937393688)) (node (node (lf 57727649128487) (lf 9371846814931498893376) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 8560054952304818077732) (lf 128106595147913) (lf 128106595147913)) (lf 1675405039932162148) (lf 79167790219280))) (node (node (node (lf 92918464454791) (lf 86864371630108) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 950363985986175012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 9003074060844199149628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227941)) (node (node (lf 26939175854089) (lf 783713204634501150) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953510041) (lf 1071972722945146948) (lf 12953510041) (lf 12953510041)) (lf 15906709733) (lf 3440987)) (node (node (lf 999903581552459918) (lf 1144019866924613676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015642808479) (lf 6936741460621285212172) (lf 105015642808479) (lf 105015642808479)) (lf 69826438324303) (lf 927848736225869854)) (node (node (lf 1044928033423917192) (lf 9372026969911710318676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 8781496945983028166692) (lf 13893214411) (lf 13893214411)) (lf 1693419988264583272) (lf 7600815242275805528080)))) (node (node (node (node (lf 1204359) (lf 1080943083460100112) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 1004380791624548364) (lf 33538124898317) (lf 33538124898317)) (node (lf 8117504253868195217548) (lf 1044949473900167206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1126034063100707004)) (node (node (lf 11476770955) (lf 113254932512796) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 1044957720237375526) (lf 62126769446929) (lf 62126769446929)) (lf 1007691) (lf 3309873)) (node (node (lf 10182981044251920580612) (lf 9372026940224896368670) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 8560036922513145774088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781927) (lf 3178869)) (node (node (lf 417827) (lf 1144009971320422446) (lf 417827) (lf 417827)) (node (lf 565315) (lf 6936723447322287325198) (lf 565315) (lf 565315)) (lf 8855513644349823500462) (lf 1144021520219095098))) (node (node (node (lf 4630814725) (lf 7822131139562495524888) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994347) (lf 122605076348942) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 9002857878166480322602) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1040449)) (node (node (lf 918813498284261508) (lf 900825483422728220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1548467) (lf 116011093688368) (lf 1548467) (lf 1548467)) (lf 9224371956932425629850) (lf 3350935)) (node (node (lf 12282224791) (lf 7527136365566029725736) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 8781496930589865377800) (lf 69823350956087) (lf 69823350956087)) (lf 1049465172316979368) (lf 107212047613968)) (node (node (lf 127005338443943) (lf 7600923351756606799930) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302181895) (lf 846758097833033748) (lf 5302181895) (lf 5302181895)) (lf 132507057856721) (lf 113262784872526))) (node (node (node (lf 11208302727) (lf 7379562404179991855128) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585039) (lf 950367283447365652) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728595) (lf 7231979464182001549372) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 96217938911367) (lf 6715371534432717832222) (lf 96217938911367) (lf 96217938911367)) (node (lf 65425170161703) (lf 122609506680892) (lf 65425170161703) (lf 65425170161703)) (lf 1597603) (lf 3440975)) (node (node (lf 1946329101) (lf 1144009971319816236) (lf 1946329101) (lf 1946329101)) (node (lf 140200686117051) (lf 6272631652368769122316) (lf 140200686117051) (lf 140200686117051)) (lf 13429734148749317144652) (lf 102265520603164)) (node (node (lf 57727112224777) (lf 9371864829330008408128) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 855774093315014692) (lf 128107668971721) (lf 128107668971721)) (lf 2007283) (lf 954842291477118992))) (node (node (node (lf 92919001391241) (lf 918821190502694940) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 122609506484260) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827033) (lf 3162407)) (node (node (lf 3288473613) (lf 9371765731446508404766) (lf 3288473613) (lf 3288473613)) (node (lf 12953395353) (lf 630578717843881992) (lf 12953395353) (lf 12953395353)) (lf 16443613413) (lf 3260771)) (node (node (lf 2080612369) (lf 131949449314348) (lf 2080612369) (lf 2080612369)) (node (lf 7084410014100092207262) (lf 9002776796880513089548) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 110620845065368920025317422) (lf 864783498371137576)) (node (node (lf 90068884478223274941366282) (lf 950340894362599432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 765703199339659302) (lf 1679437) (lf 1679437)) (lf 2089211) (lf 864770297587662864)))) (node (node (node (node (lf 1597579) (lf 756688302966538264) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1004396184787566604) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 846770192460939306) (lf 61028197556239) (lf 61028197556239)) (lf 14093884496544902529086)) (node (node (lf 13624500363) (lf 139646432804892) (lf 13624500363) (lf 13624500363)) (node (lf 91882494649641645491191824) (lf 116009885630506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1810643) (lf 3227955)) (node (node (lf 117108257235077) (lf 7084333443002902364200) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738222026797) (lf 936842190108573704) (lf 35738222026797) (lf 35738222026797)) (lf 66528037642313) (lf 3252619)) (node (node (lf 1466531) (lf 7379562420672666271798) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 7231970431693979353102) (lf 1613893) (lf 1613893)) (lf 7584211053) (lf 918841539252813888))) (node (node (node (lf 13221568645) (lf 756688303235072024) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 950367283044712462) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 882808885621522480) (lf 132505178595529) (lf 132505178595529)) (lf 3162371)) (node (node (lf 1171471) (lf 1080969471201902620) (lf 1171471) (lf 1171471)) (node (lf 1548453) (lf 127558314950704) (lf 1548453) (lf 1548453)) (lf 2089183) (lf 3260741)) (node (node (lf 10268876937) (lf 864783495485456424) (lf 10268876937) (lf 10268876937)) (node (lf 69823216705591) (lf 1044949471886901256) (lf 69823216705591) (lf 69823216705591)) (lf 7449976939) (lf 864780748316999696)) (node (node (lf 8486285992611741450374) (lf 9371810782835944980538) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 747687701318516772) (lf 1646665) (lf 1646665)) (lf 132507124957392) (lf 684626310076760080))) (node (node (node (lf 11208417415) (lf 8855301930079440338968) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 1004393987374891044) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 8707746011679214305340) (lf 1990867) (lf 1990867)) (lf 3162383)) (node (node (lf 7600842263877932630150) (lf 9371702681051725103134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282290327) (lf 1062965523153518652) (lf 12282290327) (lf 12282290327)) (lf 7852597349) (lf 3391829)) (node (node (lf 10478020865789331144716) (lf 1144014369366392876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691307167) (lf 8560027917512914272268) (lf 106115691307167) (lf 106115691307167)) (lf 15906726093) (lf 131954482479132)) (node (node (lf 128104447402149) (lf 8855392024062220468288) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1062939679261065252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023543) (lf 6198817656675055681552))) (node (node (node (lf 6198790635083801870468) (lf 1144001175226662940) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62125695688749) (lf 1062972118612672548) (lf 62125695688749) (lf 62125695688749)) (lf 1728711) (lf 3309863)) (node (node (lf 114908697059465) (lf 7527136360068471586846) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 6936615357632695353352) (lf 33539064487979) (lf 33539064487979)) (lf 16443547813) (lf 3228009)) (node (node (lf 253977) (lf 819750797746552878) (lf 253977) (lf 253977)) (node (lf 9371810785588483047582) (lf 1044912086343614476) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 132507192090799) (lf 105564055535660)) (node (node (lf 837765199679471754) (lf 1004393985495842824) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495254455082893324) (lf 882796790993518630) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 17114816755) (lf 783705508053106704))))))
set_option maxRecDepth 524288 in
private def p20357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20fc25284bb097205ac4b28969017e032c06880c912ce33644b1849300f2050c08e8ca299b30fac29183a1076a0f142128cd10d85335e058802088d31164234464b8c6225b2004c0090de2192a090c5dd0241335627784d887e7054c1f984b686cf12fc1b34cd3892601e40858109012602ec022804107be122c0a14cd18e5e1b4a667c03901652c760ce8b1c999b0d1c6624ccb897e161c3144cc98976158c3074cc78976183a3fbc1870fed2c061b684bf1601026626080988243116c25c81208d7312ec30a468f8d721a3a662c1b105b121260c28848998704740104cb18bd6238e25f8cb08947128c252831686cf0d9c4714cc1885a038265fcc850e4532f6038806d00411ab639686ac997711641d08466997300e405b46a78e5e1a9a65bc58b196532d61da86e58e5e1b942394cb38bca17a426c46d98e2a1b62658c5f70c4d246e2ee84b90c2522061ab8327072920fe440891b030a0bcc41f491b9102062448d446d89820db404c4121824211b2159c479056532be22f84b685670d9418b8319056607ea21ac4430869325e1938c96995315742fd860e994b13041aa80989947046c01046a98e4e1aa264bc5fd0c25321e30085ff09b12d1600d80ba9687117c2ff85ca968309446234b3d88b611b259cc43d07de105a044c5430b621b02043c08700160222596c58b0b1e1362155c2ab062d2c9e2be858109b12c7e0a680c902d52c762a38202962b17f4587c4bb0ac618520fdc1fb09b10f2e1e586df8dbe1cb436246e18e4e1b82581c50b0c49199e3968666960304b404c41a5806e069233bc09704be2c3a328c06b0cee1ca432845198a32145c2474afb8a961652471c6030f0717ac313473b89be17b429341f5833614640fa471d808202ea38bc09701651c3e653866a8dff144417f46f789e214d2360c4ef0acd14ee0ce853a8cf719ec30e871f0e1e15d2358c5470a751abe64b866c8d43027425b40bd89ee184a05cc0b9001a02f234ec5150a96321c0e1469b8e221ac2343c18710491a160c3881e8d070e5c1fc83a68c9f05ec47146498de21b02323cc950cd519162778567099e14d2209c405082612da321c1cb16290eee1dd80208c830e5c23283a48b770574231453b812e0812231c08d01d602a217fc4ef0a6907d603081c0800b32940ed800483e7193c38e41b38e3e1bfa003c15302a20082002c2b9165a001c34386470d3e001429d81b30c8616ea0d9cb15194a07140028b1f032a14ec0f48b3f0a0e001c34286450cf206cc1688b3901c62c0434186410d22118c593826d1686169414d838d1951001e58a8ca503d22cfc28380050a762c7c23181c505fe06540fa81f3098a000400381b519120aa217fc2ff1951190e17d86488c7f0d742ca46078c7e00222ddc005163e2c9c15f82b91662181c596429981d60a62002c5bb0a9600122ddcca503b62c540c981e9167e118c5938b430b4a0b1c15c8b45165a137c2e180050a8e2d042dd87830d5d001615f8b31000a0ae459682fd16720b14581810d194a0bec0f48b3f03b62c54283819308c6071459381990402081438b82610116025c33c8b01020a2bec322805101d61cec01686430011001665180050c9332940ed8b1503260b1c1628b451606170c08682a8800b32940e281db162a07a459f85070d3a191433c8717164e066458e80050d3505a60b480da800b32940ed8b150d3a191433c8193038a07a459f8507036a0144580809b000a1c5c35086490dee066426f85c3098e14f41014717832608cc0d981b505a2014459c82611601118e231869b858e2d12231c2bf16622c9c1128b4104162c7c2a3819904462bec04b820505f632bc59e8ca509d2076c0f482b9058a2c541f08b2d1606064c23185c3021a0aa434d86410e2e174a657c043082202ea656c54d096d324664882a087630e6420883b099570e5c2748465074d32a615f8b30994b0afc59882c7168a3284011804315f6012459e8047194a2c0a653c7290d35329623284e902ba329464f810d194532962e18ca385722cb2650c2bf058e1bd43084c9f8ba6046438dc64d0e351bd60cc84fb03591abe29f85050ab2131c38287290de91866357869a8c2318442518618993b03dc0544c9b87320ec235fc397074e174c35f87198e221c62357c7290d5d326602d81be8cab0a7c32a8c978e561a4a103c1bb037a005426782068e1b193c3864c958e5219da649c6470cf5324633b87290d21323e3958684991b002c00681bf099e080a152c10d0549118e2318465167a19961cc80490a020eba326c64d0cc9322e3948682991319e4025c72b0d39000e0cb800300960a9c16781c0990f0054101465b8de2196a59dc199009214040d64b2b808602ca384c7090cdf1c7c3374b2589ce00cc0d44b218a9e027c1024b1d847e09045808b4301362c3e2a5820281c70654028824b03690386070801501c5254e0278507036908de4a98237164a093c5954237847608dc59d495396322c841228b1c8c0f082c17f89528a772c545938235163d14e629d84c90a7118160e781c7161d11e6303860509b10f9e0a6802087c30f9c23c83e0990b1cb436f4c8387d60ff2640c4bd07720fbc21c843098ff180c3144c7d8a96081a63dc5eb06f931e613581c298ef13c42994c758abe159426c4099829e05b204ac095013212da639c1910349) (ReplayFast.packedGroup 6 0x34560cd819903dd0f9e30a83e70c25238e2fb862991c618a42be8cb29a27080c2a585470b792cf625c8cef08f62cf2390cb1902762eca1f3c5f712aa1c820b7c4ef03dd04d6099817102de04d41f34d11996618aa687c07300de0082686c09301bd342e6438cb78c4e32dc3144d098c060d5c3134d0780f60422678c32719e134161d083b50d9e320c36686df8d8e17b41e246c5876a1b7c1e286c5077b1b2c0ab8c82819b0ef406684309a0706043df4133829604cc0b64d018896042a67fc35707291cbe0a5872e99fb14a40358cfb8ca61c021f0c44b07c11cb615184e70e5a1a5267cc42d08a133de04b8cb8884f0fac2134cf584fa2de2434c6310c7221a2679c4b10c51254e09a895299e30d541ca4cef8bee33ba3bfc5690c4911ae3bf846a99df184c1c988e299db03145ce466f8cde195a614cc290bda30924bfc97f19de33b460f822916d933be104821f043a2dba676c21104262de24bfc97f17aa2d6410b8bc692ff25fc5ab82231791266e1048221043a30ca4c0c211042a31124bfc20d04162d6a477cc491706085c614450f8a1e266c4d8834112fd143e2878981067a23ba287c34506760d1c47d43d781a604221e6c3d7079a123a286c50f0a1a123a671c5fb09e313c467149178c72245a62ac563016d1f9e62a87e699d70e842344c558316060441d47e78f8e05fc3f34bb99772119462a4c8f991e1a4a674c6270c5217944aa8b2719cf176c3084ce58976158c20a4ce389de1842670c54b04be080a66fc0970405171e2e3831699bb16142174cdb8136080a66cc4f719a7150c26c43ad89f20eb2367cc830d9e119a666c0930165332e1dc842e998731d42fd860e892f125c1ff49558ac22552375c3eb0dd532fe2b184490b810eae02283aa912b0ed438f40d7875e13e420c40d581aa035c01042a980b60aa2424c89501620bd442445018a02326a658c5430acd32ae244843699470dcc0b643cb87420f2c2344c99808a0eb2646c093016d31fe2f583730c5931f61b685e78c06189a156c5e7055a172a040c039016e00540404c79876a10921f0c07b0a62042c08483e1008a2c9604980ba92b7011405d46cf8d9e1b8a36fc3a10dbe11a24a9c13300411abe63986af0545212642488948e5f04cc088472d8cde31ca395c5f70c51131e00484c68e1f1c3c153472989e60eb2393c5850e4b17dc312472192b6189238fc3eb08451c5620084b687f70fec2118cd10d91032665180c88d7f13a435f40038336000a389c4930e411c462f18ccc886b12f421a41a589da0692103c19d040d1a0e27286828d3b067434e4605839a1812152c19705491c1e0e889528e07067464646f983222c92154c19b18f10a9e0cb82a683ef065c15441b5832606d20cac19503ed0e8e1cb83a2874b0e5c1d243a7872e0e9a0d4c191035111ae22c846a88cf116423341a78322069a0d1c1910345198638f86608d7b1cac35e466d8e5619b2378c72b0e0d1b3e38a86ce8dd31c9c37446ef8e4e1c92365c72d0d951bae39786ea8d571cbc35546b78d6e1c4a376c6b70e05194e37886528d6b1c4435a46638e22198a303c7290c0d197e394865e898f1be4263449b8dde126a375c6ed093511ce37584728dd31ba423946e78dce11ca4b1c4bf12c5193e249864e968717dc6654b21806a32aa58fc19b193119de0ce8676961b12fc63f4b03833a31f21d4c39907510ebe1cc83ae8b97117c2e5411188c204420d6c199035907060cd81c08387066c0e141ff833a07fa0dfc19b037d06f60cd81bc8377066c0dd446f88b611ba1fac39d07e90eae1cc83aa875b0e641d64431897a10c2100c19d040108160ce8204840706741014433897a10ca217c4bd085d10de25e84368c5b12fc3164625897e1892314c4bf0c5125be0028b0c856b067c15a4171898205c20b5c4c102d505b6260816c8c4f12fc313462b897e18aa4b6c35d196125ae2f28b428d6306743584969833a2c820b9c4c102e5259e067814f06d205be260816e92cb00e403f49638bd22c0a4adc5d90baa2c9a4aac55d19651fde28685368f0712f41dc848e8f032be45b381d117111bce2608b1e8da31bcc36846df8dbe0f123bfccbf0bdd1c8622580790286122c1f245fb8bf617e426c46c78e4e1b1a369c5610aba136234fc44b19a5193e0968079028502c60c480b08c9717dc1ba8cca8bbb0b040a143c98bae176c59342c98e3e1a7a036c12d0982033c084816b00da01c40a583e681632124058864e819312fc2c286250c5212242f5837701a610d2058c96d0c72192c4b7896b0fee17dc09680c90162124c03c814305920b0430940b18bee328c4b380c912da0fa441f812d09821dfc3c089630a460ed4058844912ca0fac1e4872f0da6109421180bf0ad205c40b5862506ea052c0a6847b091217a40de8cbd0286018c66143c98d860f141d089690243124409040b18bee328c4b3896d07d2256c2f080b107910fa626083730f050f262fb8ca312ce258c1da896d107e148c4aa856908461b4c39787210d861b242f783c90b9a019430785530ac6259408580a107fd02c63c083e907d625942b18419082a183c05885dd0bb60eba4aac96d107e258c29185f709821dfc31286290bd617a41ba895b12aa06f40d88c170a6e15842ed860e994713042c280d10c4a122421a40c9825a13044b6877f0f02)) (q (ReplayFast.packedGroup 6 0x24140bd88be95af058c4844ac9801600340724ac59afe18c431a8992957b1f040c3881c956b05ec0bf8d02955727a42b989da94ab0bd452a4a859236048a52ac1f71b3a365c6bb4a4d812e2c720cfc4a9094e067c0ce831a8e0f154426c419383261c1a24ec4a7093a185c163838c9453015c03f49fb93f63652513c4cf0405288e25484a7097e130418b831b05ba36c2478cabd043a2b5a1c6c83d11e20e3250fc101016523c6112821d14fd07de0fb832911e1286e1048a6c942f004405d41f783ee23c61c78d56907b2b8455c822114d9173e02186f4871b129c24e8ac10c2e08ac6c04387812e07fa1bfc4f5008606b20fbc38303ee19bc176818d030612fc2608833066620f20fbc383097e13040fb837f06f60bb450f437f83ee0b0c15b82c1057e29c452a8ac915d200cc08684eb035219c43318189070d07de15f81f706fe29c455d822104122b9c3588aaa86ff0e0c25f84c106f60bac16e82cf056e0b0415f88f1051a2a145338a4d156a13ac08685c3054e1a940f9863b0b9d07de50d8a17144624b415c82c5058e0dfc55c8a4d156a2b140ad831f005a04342e181f70d4619341c3c18d02290dfe50d8a17144624b46ba8383097e13041c68387051a08345698d5b11e22a9c1bf81e704c2040a511ca23071a289a50fc183031a20c250dc4c10312060c4374a1787060afc6ba8a1b143e299c116821315822a842a38a1707162aea50bc2bf097e130450b830d017e0df41bd8205020e040c12d82eb05da356c00a800d11ae0f640424a1f857e0e0c25f84c1070e087c146820d14e2356c6da8a6294370afc1c184bf0982288c50d8387051a08245148d5b143e36d6186837a9b670b74518c511037928ae2e181f6942f285c4968a2b1462299c113820d14fe36cc5314a2b845a087c1098ac1146e36cc5504a17942e288c50d821d044208245138a2b143e36ce2a38261061a0802499c92d1446289c10e8a1a925b24b4533822314d924c60ea821f107d24b610f8229157124ae01780b101512216442892d125624cc69289309b5f13d46d74db184b60dfa6d7c1eb1b5b00f40d64d8983ca36226d5c6530ce536a6267856682fb05f44374da7858e184a14ec20d053929ee26087e302f61f52507c25b072927ee4fd8a0f03a629ea4fdc1d513f536963a1817f0ea1368e02b8da18a2a07022ddc02d0b75367e1ec80829b3b13040bd89989b371db40bd875a9b33230431888c2815302a40d44d6b9ad605ec6cbc17f104936565338a0303ae2afa6c9c5110381364624284770a2216dc1ef85369ad713044398999830a20d247cc903074223f2337c4bf098219bc4cc88f91ad624224ccc66f097e130447989ab068626626c7c2b705cd3636016865b153b055c2314a8585862a1456281c71539362e2e1810d054d3626288805703811c3e2e1810d0e1e06a26c3c17f105136164c78631131927ee0ec89fa9b0714540de4d81858e299a6bfc9971afb18e44ca46b38cb61aca52fc05b037527fe4ff8a891406072453349ff93fe071c0e689fa93ff27fc0e98a5e9af714fc2ad42ab8952129c1554d7980ae06fa54bc057037524a628881be91af235c4948a5f03aa2a5a494c1cf038e29ea46bca67157e072c544434b8a1606fa1a3c34711be0d14494434786960d1c46b484191aa05fc4204d519aa235dc0bd817f05ea20926bbc4c110e6061417a88349aeb06240c184c11adf063c3e548f18982060c6b7466f898219bc19bc339066e0ccc478466f897e1304337899d066223da337c4bf09820cbc19a88fa815319bc0544d73837e006426c4d7182f623626b7c18910d923e61a4833f11f135b60bd89069abf013c6af4d6b867a26fa6b4c5410329359e2d28d658a0a14a26b1c05104aa357a6b0c0570041113e1ec844e9abf14240da4d5d82f6230a6a9c2f105e6354a0bac7e302ea1f526adc2eb05da354a6acc09b16051bb637686809aaf0e4455c4d539aae05ec6a94d57898221b4260882f830a20ba6aac17b103d354e0bf881e9aa3130446c817b110d353e28a8b1e9a9b21bc6a5c17f1041352604d825d0405351e030805b08610a76047829c991f00bc639429d8a8208ec14e8c8f0329351613282029a87123431286270a2a09a417181c2991b00e407d8c8c8bdf0f54279803f075d124609b835b02e1047e2f085230bdd01c62488071023e050a6a0cb7917aa08b46224d3f8a8e34f627d85669a77010c05d4d2190fe061441e4839830a20e241dcd2110fa061441d4d23897212ec64d4b1189f213f43084b05962207540e781d916092c4669181d703962c42691cd23161134e611481cb16c934de5f1822917052f3e5e78c3117d608246214bcf9a6e082c10e8bce9a6f2f741088c2499bf152c66f4b5f96be2fac5c4821f18852d7e69b8b7f043a2d7a69bc22904462f7269ac4bb0aca185201dc03b0109252e2f6894a9a6717b4232894a98b3072c0e78bd4989b16c417f4bf3989a31645f9822517c9316610e822118b131365eb8c4d045630f2698c03d0de9211644488dd02ea2112697c25f037934b627885349a570cac1ca4d298a9614ea693c54b040134960538d049a4707445df4d2182f605fc4154d1f82f622b268ec84b030a2272475c89d02f623aa154c5150551346e1ee81ed07bd176625c85610bb2183a68ccb8f0bda2e2268bc0970169) (q (ReplayFast.packedGroup 6 0x3736405863d102d27ae4ed863d13d5372e1138b5a90d727a431a89e490cf21ac31a88669b8b10f408243658032007c1cd80db08610ace1b28dc5056537260218d169b8f034c21e83ef086510162078405085d37160dc827699971af437e443987de10e46654caf89b211e4657435d8bd60d743154cdd87de10ec66e4bf58886337259fcb3f17ea072460b4cc98bee33226e1c17b0eb137064b58b269b7f0c8c4244dbd8256046c0a14dbb8bee2c3a1e4c5f71ae60f24312433981420ce26dcc9b9067a2692064c5f7019136de04a80ba9b6b13e464d4db18052139c0d34d9d92c614cc63b860e9b2b1adc34041118236044219cc103017e1092198c339066136462c38d818ac611242de4d7f85d60aa26bbc1cd1abd35d616e8626999333241618b0e9ae717dc6644d6f81a6162421a43c7876a0f1a662c05b03810d160938345198935ae22583e490ab061442a4d5b82f622da0a8c053004104460a8811081af035c20b4d5789c606a26a9c05b01b5354617581be8dc70e8437188949a9b112c2e0429591060a543e846e38dc6119a6a2c4f90751350e2fb836906ee189a69dc5db0bae1362697cc930cad0fd62a783f49a0713242cb43bb87360eea680c5eb0c4914ce27785328ca3064c027865099cb176c2eb8b2c8013002433f43cd879a14da5a1c37116851b8e36c86e2958716145614ca58a320702651c50d0a65140603c8d00809301242804c4d8b66189224dc6e909352c4658883a897bb258c6964bc587b214e25c1c09301b52ca60dd81bd00be146258bc54704091ca61e887288c3318641924b0589fa011464d4ae98bd618aa569c54704012b0e2218432958317dc30a4abf8b12034c2194abb813609da553c357161926762c285f70c4a255430a48fb80ae020a3f6c433086e0ee422a451f86c234aa19bc1f106150cd628f85210fd90cc619a833113390cce19b833311f52a86005800d01b51dfe2ef877e95132f7c4c08c26855f060c6b74111855e044253fcb8308ca2d4a53dc4cb099e14da088c12b02210f5e22183d693ff30fc6248465176d14d603c853513fd0cce198833291ef014c01c808286d317dc2c3862481330da404c416187d60ed41e286c319a21b940b0842486df04dc1b7817086670cbc19988f694ef060c0c787c094e3066c6b9498184122602533c50b1899298e28a8d2e94ab017c6a14683812e34ea0d2c137194506460c881a4806300c4341469d84be1a7251bc12d1949288e158896a88470ed421143fb87d60fea50dc14f02d5280e1f58c788ad701ec226453589a2133429b856b0a691d9630287648e8712d430a460585e61d0a2b5c44b0ad5126658284990c0a2f140e98b1693ff0e641cd849307c51cde0bd81810e6d1d0e0bf817b0e8527ee2db8101160a2f3a3cfc4490f3d23c618984b691af0d641ca483d833e0e523dac5fd0c2904c62f581308f4f10ec3cfc399073a33922b5c399073601e424983de8953110c24e44a7894e18ec31b87bc894f1ec431887b4893b0e741cd8cdc89332c145948bdd0392300a243c17b0ec1121631e84d90c7212143d841318262123a242c4850ec234ac1b1817b0ee1121631a87bc88ef1d2c227c1850eb510561a9839486131e7c1d087a6860f0c2424c830687bb026c2a58d4485570ebc20a41f783ee0aac553821d14c50aae1058a1a83ef2ae453382111541067e04b8b1d06a61ac2040c0811aa60302040c0c1033e0bcc46b89ff03ee24cc1c688f107b20404207808083ef030417981f6833f0304179819f03ef13040fb817b030a20c20fbc4c11a99067e06082e9071a24cc0e281f7055627ec28881c1033e0dee0058015016d0aae0e280c10072015c179807e83ef0e3449981c50182121423b81f70072040402b8d8903821324267851505e602141ee84110b7e159a0fbc1c513f614440e0805b021216dc17f419f8a2213bc17f84111b21030606081f710921274499848708ee35ac0cf84a70285067e09f819f03ee212424e82ab06f627fc15d8a22818307dc42480c1033e0a3c53d419f83ee3542060c1f7109212744998a55097a12fc55c8a67042208ac5508ac1012e2c74119819f04b609841318a89146e2b0c28480510182280c4ff8029128224e40da856b0cf224f4478866d0b6e069c2718abe818307dc424849d1266299c55c82111542025c1158ac1163a067c1308a3714aa12f4260844f11b224e406087eb094f0404478444f83ee212424e893314ce2ae41088aa1012e08ac5608b1d033e096c25e88d711e2103c080844e833f07dc424849d1266299c55c82111542025c155837b033e12a4253831714e20abc53b883d1ad6121c23b8cbd0576050a41ec1f710921274155837b094e12a418b893314ce2ae41088aa1012e20f21d8c04509f20ec241ec1f71092127455d8933090e11dc15d8ccf02850aae0fb8849093a24cc41e8ab914ce08441158aa105562b0241ec1f710921274499883d14da082c1128a63055629fa41ec1f710921274499821d041220f455382ab812e2c74358836505552aee2608abb0fc6062c41a4abb82fe19be0c087c286f712fc260837b0cde29c253bc4bf09821ed43b683490f1929c65388ad3043a2aea478c8f114ed2b9e2c1857f09b1127652a81f710922b9c0d684fb09392b9e16281f7007a121c23b81431ad50f561ea841695c3) (ReplayFast.packedGroup 6 0xc223a8c1870fad1d0617885368e7306c413c8bf68dcf30bc611821d179914d631886e68263124c098447788ee18ec3dd447789a6135426b84d1099a1212227c0cf18750c26184863b03121d82184c3090eba1d02184c4a70f62113c39c8d9b06121e6c29a84768613133426883bf0a6e1de43d88523073200643cf8dcb0c961e340e0878703623054184812105f1113e22782f50e951ce631c87a887d30dcc1f4813714ed1cde39b8739030e1d423aec1870eb51d0e3a187a303121d723a1c7b70c0a1dbc6f086310f7115ee2a38d488af312943a144c38af2130c2bd484d830e2032408cce30c291b9e31c894e8db3029c05188108d872c8c239c0f115fd0ce61da845907421b9c37284730d961b0c36c8338909718c46be483185e60d7c1b188310c62214c0c288a6906321440c288a48ff3229c31888a48fcb2c2c0e68bc08fc30ca458a47658bee3672156c5d705591d4e1ba80cf1ba502660968098878f01045a2812286730f1c03283388e13150c6818cb08dbf269c24c445587b211520fdc1fb04e919a63848190868b1b7c36b424b97fa2e741258c1e866709a46c1428585ba360a0a4c327082903160628979113903163188149018a255c46282f30656212c40388ec818b23d441f884d0292257c0d882330c62031429189710bda231c28e8285089616fc6c18c01183207541638bc2850b18c43fc818712ed05260a488c505e605ec6a54149918a34ac1c98de10bee03140a488f5107e148c31c88e911ca2c3c4378185030e20c434f87e0829323146f088ea818b25e406288490c762272062c97912ee25e4426889112f621346f083331a560e4c47a89a7050a25e43b287531bc221bc41f81b111021f94250889d11260d143548669029206043e780bf018a2b0c44b47e59582255439287e514ce305a142c84d12ba231c4bd897911ea20fc6958de107260ccc29589a70362300c142889a92bb257431c8572934f06f46c185e90e4925ee4bc851f12ed25e60c2897b11ea02c44bc884a92f723d417980b092f33784179817b106123b60bf863111d921364bd896d12ee25ec177896d12f2061442649798c6225e24bdc9790c7621224bcc8f512f202c444e497985de3472307c6150586183a425c84b0c6221324afc95d0c62257a4bbc89d0c62227a47ac2f11189231e463897b0c6a25da463c6390c6225e2462c8490c7621240c4889c87cf12e42fb83e68e5318ec4c946ed88121ca2071c5070a521bb40714641806a190202ac055027a01fa456c10d14551bf66a086fc901f141c293477f8efe028c05288c48eff203c05387da8e3f119401a810d0b86327a315c189118d12d63158cea834b069425a8c7e86df033c1b74339876a0fac19c8c828db7024c62a468f8d1e1b6a156c5f9055918be38f877f0dd118ae36e8cd11129187e679862a8ae726b42b98631135d15ce2b9861f1bc2269a30fc189115915ce68f88f486830d042b985f10c3d0ee61f78c810772105c07d83de8c071fc43fa862f108d0c660a7860306da0c62000c5090a82093400041a183422f0c0e88b3e834306840eb8b3e8a4f06d437685269897016c12e81ba8d4325a42a386a1040930ee096816a97ff202c4f2828b13192f764c98287102d04c625f81308603308461d8c4b06022ffa054c22d09ce02a250dc21b178d25f60cd819d04e50c06180824905a225f24c0c3671baa349c3124815902a266c4c08c1e902b2f545f6820f179114ae2fb8bdc874b15846734027804e137c1e18465074a332c2954577848215da409c12d1435201e1af83948fcb17dc62686148faf1f5c3f288131bd2201c6f0863110291f5e0bd87d6866f051c19183369bd306243eb4ddb99661c926dfc20306a60812190c3211b7d27ce2d4873a8e0f09742888b1e88fb117422f84ab095a1c1a1d4c4f3075d0b7e1e883a880bf11f416f805e8fc727cc31c8dda80bf07d40e0805f091d0abe157818302f606043ea42af855e06240c387e2855f0abc4394b4f969e37a40ab815916ce071c5bc4b4f969e2d340ad8bae969f2d3c0ad8bb7038e2ec25a7cb53038e2d3a6f4c15702b22d6a6f3c015001a01fa6bdc5a11af517262e285c9059937960a083db010d046605381189bc7170c1534b0d80562c340354195801a06b2000c1b50002065253bc4b502e5211e53b8847030a222a53bc2f314ee24fa6f0c3631a55377e0298d0c94ef06244454835825e032c0b5471b830e06243e14117821a11942e181170e36174a35fc4650b861afa08ac10d022919be53b866f106902de00f8013016d377600e8011016d13f627e8c9893e721ac31e863713e5376e31d863113cd36ae0bd88dc961b36ac0c848df8c62237a2f3c36d029e179c586848d07ba05ca0b2c09b03fd05260a48127067a05926e5c5f707d13506276866d034d2aee6a08dca91c3080455d820486670ccc470454d8a9a0812647c1d5191d3766028823f036935066ec8d41043a087c5c54d419bb22e041148d409bb308ac116822116f1372e6ec8dcb16b208bc6a04dcb844a372a6eccbdf16c2088c5f64dd78bc60b626eac54d04010d162f083448917122c0b54dc78b12371a6e9c12d02e1374630186249a730b7413381db0375153e2a7820299b7151c66d433382f6223a198c331066523de07d88f69957087469c462b995618aa6e7c3f10aa1)))) (q (q (ReplayFast.packedGroup 6 0x2b417383250ee62972192c51504be338434e80151aa10b9e11e802f0c3202b40ce80a10956116c24f82e7038e07340e78a6b14f227e416187bb0bde2a0c31585bb14f90b9e2a5819d05ce0c9453585ab14750c9605084ab08be117422d849f05860c942d58a8314f2142c3dd84d90c5629f427985bb88361dc453945ab80a208fc075808d043e068c41f866b0ce60bc432f865b1092031c0bc8462864b1dcc51742e78a0e0b9c15b82c3064a28bc51c8a45043e068c498810d0cd60bc46538849115a378c17d832f1a4e098c51e432590a2141c6ec86790cda012c3d18a6915060434456865705f629bc1318d2685cf29ac51d821f0346191c6ec423d8c3202b42a5819d0b760ae416382bf047a098c1738317158e2b8c5288ad9151a073c28383dd1476376433c804b115a0bec693431784460312173c1db050908f615f82c705721864056819d0a9616ec25784ad0902120c18b874511260b9c32e8223047a2a3c5248a8b14660e14016815d05fa1acc231423d844612b42578317064a08f452782fd05a22562192ca3d15ca16ac0e78d2f0f7d08f60ae823d14720bf416888a8847b08f41c2815d005a088c23186590cb61a6c34b832505320bf40e78aca8cbb2b1c5718a5115b22b4451d865d1519224e12f8d268cbb043432bc2d1039e1efc6448de28b77117c22e850b09ea13622d5cad114a616ec51e44c5802a2c0a164ca5b07f2295a153c02f148e28bc53e8a6914f229cc075810d0b560fe405586570cba0b2438682a7098a156a429c21f044629aa275cd57035213ac578402f805e00b4523485189c6137c541481d8a8634f2403c2bf058629a456784eb03511f1e16e826714bd0f9613583e48d671acc19247c58a2a09a40e1474388be117466c468983ba35e208ac541022a169428286890d6e15d2331c4ad09021892330c1cf14f1186610680c487cb14546bf8b1e873f0afc50341518142127c1cf84ab0836116c508877113ed045611d8d68815b054453082bf02a22984162815114c202b424f84ad058e185a056c115149602b4552815114c212bc256845b0b9e0ec455682b9058e079c0f48aa306362acc5008aaf07ca1c7c23283c306422702152c61905490456056815114c212b424f82c705e2173c30b40ad954a05445308a1d015a0b1415c82c714962a8c559815d0e3e2cec55640ad85e22a7c5528a1d0446054453080ad001600f40d5883f109228040ec81cd070a2abc5438aa905ba364a056c45b08c2198c0918aa5143a292c0ae815114c20ae41638aa315661c7c55680ad03ce2cea056c45b02a229845528a4b143a057415c8aa3058e2acc38f8aad00920fdc0168a9f0446280407a80ad0cae198409d81148cc72a7c5528a1d04460544530848308ea04e43e28a4b005a057415c8aa3022a198c32c8463146a050c0168a9f02a229840cc845d08c2014c010808b0e851f160a882c514c10f9622d847f08ea0f8c1f2840900911efe2838dd88a53138c0e585070a511ef61208d768f77142c3de477188ca0fe44b9471985ba2a5a338c2fb1159069e31888b482a32a7c3df8151156618343b88ab082a32a7c062821f0442287455881a7038a07540e381d3155e2a1c500819b0a2236246bc81510f7a174e16e8274834f1eec27587bf034e19c438c845b07622ab415b82c11546292c2e184650ba51efe552821d01891ef622f845d09de334a3ddc45b006e00bc55683b114391ee602680ef00d5054601c845d08c2024c0a8422f84162e2a10dc7b904362db410c8b78843708bc10d8c1e8f732e04613821718891e1e3c3821f044e08345e847878f0e2d841048b748f0f083c1108b568c57087c1138a7c86fb18ac4eb40db8032007c06d437786ee34041be476798f60dda3aac31511e11c6e0c6871b031e1efa39eca7f16f91c46388878703121d52388c7110ece05ec3aa47118e7a121c068883102e21d5409687108e7b1cf40c3875480bf123402f40a9805e02a23dbc02d15390f263cb83c88e3f13a438f47a78bd626023d1c21f191d0a1613482848f3f07b46f2464189d219023cdc1e31b650d961ce836487eb027c1fa454f813e153a24ec49d090d12a625484868f2f1e9c2434795850e09f4424478f84ba2c7c2678d48856725f4159436586ca121a3c6c03919991e2e01c8097143d1df61358d4e8edb1db43e2818710511db60c5876c8ee7087c06247718442031209ac19d001a007c04d81348edf18c43e3476d830a1f623b4ca7b0b711d7629a894c80eb124c03a81428d0b062c342474f8e9e306c1238b988e9f090411f8ba88e9b1d34120823f16951d365b58247168d1d161328d588e87055c64e461f8c3e05ec0c18d968c3f187c439818d1039187e0c489988c0b0dd42c880d90c3d121e30284868e672d545a9821d1699181630287328d53112c29b44878e86121c354863b0e8a1e4c253874798fa12342364745890e18c43548cf11bc21e5a3a1c4870d521da43a187730c7622043b647438c62121a399c17b03061d6a388c1850e8d121e3548795090e1dc43b08189030a1ec451b874c8d530c2430283090e8a1dc4179874506121d3435482e90f1d1aa63a28743061237843de832b0bc60494403878b06821ccc354871105e21df23a2c75d06121dbc0bd81850e8a3784318874e8edf1d741848da51bc218c43b1475d85e6) (q (ReplayFast.packedGroup 6 0x87c0168a790c3202b43158547148e214c017800303460674257845f08ba11fc2408483006229a417582f505e20b0c5418851001213e426c851b036e15ec569830d02e6187a004c10d032e29cc232803f0d4622b417d800915a500fe324864d02320e9a004ca73072e2a0458b808b013628bc01f8a5d1ac60144004403f94e6116c1788a79095e12b423f8481090611d40f0825b13f20f8c3168a6f02e60f0c1988db9121500c622f8461061e0bac15a402d857e12b424f8da6800703141118227000618ac15f8ade8007088c00181cd038e071430c80ad08b600b40178a47062e27e442982b7058629a454185ef14e607cc35f402d9a620e7a001c003005a031411182bf151900b60018a49005a068c54d81c508b6297410f81d503a62a544fe85ef152213b40d486750e1a00c454c8a930b6e2f12018c5a10a7e0fe42ad4003838a068c30c80ad08b60b24016803102a200fc383851103fa18ac05881d3000636242f782cf02f21be4054867314862bbc32d808d01d60fe4055417995da0adc16184ed159a1c3c57940a988b617bc27386f90b4214fc33986750cb61c342ad83f90f6e28fa001ca1313ea284404680eb048e0adc16186f90b4202a45028a150cd619b42e1865f194e1a4c00180c702f20a7a058c51103fa18ac0e28707005a116c5408a2f01d6091c058870b0ce61a5c3518a7d0b4214fc14f823d14e617bc15b82c3100e2a0c08688ad1bc60bec19782cf02fa096c103423d83e613942ad41fd833a117c22e823c816303ac046802d033a117c22e865b0c9202c453981f3164202ac541862b09ee151c26c41f387ee0fe453a8a7d0b6e151c36040b18cb603ac046819d08be117422d84f309b2151c31580ab14ea0fdc16f403f82a200c416481c50346186405683250162087c315878f14f20adc1618a691506214408685c303fa378c35186a50c9207cc1228a7309f200fa0fec5c308fe12ac21b8a2f1502015c0e284af095a120424182cf152e070412d84c90c5a29bc0b981fd115a1a8c352864903e600fc53982458c82119429185d0807f116c01f83af07a629d20fec2d305aa115c19e8303060a0cfc487841f0842126a058c031064a015c0a882c9005a071430c80ad033a117c22e82451af2070412e82cf0162136426d81fd145e0adc1618a69150604346f18d8d0d4507f60ea81a90cd60adc1618ca71596362c57840b180620c9402b81c5048a07040a882c90c3202b40fe82fd05d202c20fec031064a117423080570c3202b40ce81c51af207f4010803f0a8e0704167825d02a229e45178a7d011a137415b82a6848b00c41928151059207140d18619015a0a9417e8a81068606e416e8a6f048a223a1a1c4af095a12042418c4b152e096c3168a6f02e60d0a17ec02d038a075415b82c3159613ac578810d0cd619cc653865b1bc6118c1678c4b14810a960ab82c882a300c416481a30c3202b442981510a220b6c0ae8325005a07142568481054a312c54b823304b618b417e8a8114f228bc53785a501d6118c1c2865485fb120c0e28c4b095e2a5c12d817303aa0d0c57242db94d6075456c42a5859e0bf416d82dd14d20a9453742fd859e075416d82dd15962b94152c2fd070a0a92192c32503aa074c506432593f2076453c415180620b240e281a302a235e40de832502ba0f4416e817c87a30e1420c83d1150110660e98a1307a30ba412288a082a300c442984af059207140d18619015a12b4240848304ba096c316817302a2070402b817d06860574192c32514d50d0e448889f069221ba0beca6f03a628220a8c4830c3202b412e84af04b605cc01882c905da0ba40a8822302ba05f20a8ca6b02a20c960e98a0682fb20840be884882a3071422d8a6b1476087c0ea808d01d62b642f78ad509da24aa018c2c9038a1864056819d014212ac22d849f064a0d0c20c80310b56065459d84ff08360afc56f8ae315aa089c3b840318c3202b41928343038a0b1c0188a11142a089c59d8151141500c620c82c70c3202b41928343059207140ec82bf005a028456f8ae315b20ae438383d1158e28ec56a8197021a0234026839708ca181c35d8030883318640568325083116ae22e8461007a358220cc343058e127c256831d0c2d0f46255845b093e012433283d108310d0e0ce845f08ba151c27d84d8864b0b240e2845b0a220c940ec82c7057e2bc456c822302ba2cec44c846515d50c9616481c5064a0e7c111815d058e285422d8b3b113211945054325838a0b9e2648dac8593071430c80ad05ce0b24264851114b207646d689f68593186405682e7034607140ce84ad08be117424f82c913ee076452c82c7057e13d426c85470c2d0b260ce80a1095e12b4255845d08c21204241849f007a1a2402b802104ba096c0fc81950c5a05cc5298b3b09f6296c164841b044e2584473834312e90b9e0e2819d08be117422d802f148e087c0ea81d314b227dc38385110bde28b452b808d01d613b40d486730cb602ac164823d8a8e33520d1c619015a08f41738a47034607140e381d3149227dc28a829984be35e20d1c619015a08f401782e7148e087c2d58a2d034619ac339866d0cbe196c3498299064a29222ddc63111190b9e17385ab8c320f740564317838e1982173c31705cd0a6604680eb047e014423180c702f20a62173c23d0c32) (ReplayFast.packedGroup 6 0xf0c3738101160d00de0b2822b0012031410c8561179e32fc0d3821d041200dc1df8c99185a0f0c3738101163500de152822b00120bc406281a7041208740b28bcf0b3600dc22585bf044e0b7c1998394844f075427180e70a521bec64a87bf173603ec58d8029044d00de1158165054a002417880c5179e069c0ea8209043a138c10c8561197e166c0738c99108630b401b82b50b7e0cfc16f82270a522c6c37d80fb192a1efc5cd433f866634aa15ac5b301fa009c1ca821b906205fc46d41a784560594152800905e203145e784e3043215842a980a1197e166c07381a7043605bc01482b50896110c2d98c99072a0cb419f83c3044e0b6219fcc3f0422308216cc9451086250c49383eb024a0ffc36486a705b2375c2ef8725128d0ad60b282a50456002417880c5043605bc0148bcf034e138c10c8561197e166c07385bf056a089c16f851503820c06005801501750ad61df83c31932313a113c04f0a0e33f210dc16502021b9c0e8c211068d069e0e581d705be05bc0808a97072a09a42df416f9646084458c404b89be17b4025416d834e22ca0aecb9517aa08e45e44047976e08245da400982ca00240354027986a091c5cd400985e20022012c39d056900261d281ad007a00241638611002716cc0854009874a06b401e800b00120e5469c8102801308ac1d281ad008e00f4009800d00162cec06283a50332059407382c7057208541178009046609c44188027067e05bc012402782ba20ea004c21502ca08bc65f80e70012140c012815d108e089c13c88a5014e2642012c22f067e074401380250e7a252a004c165045e08542df8443089616e465f82a501ce17ec36986130b9625ac252848d063600240b6883106020cfc0b781d1004e07c4442892e804f2c646108bb31852009a0e8c33f0436009458c81d117ed00960128217187d0cfe6128b7f004a3142180c279108e05762f6815d041a088c618415d9a32082c5b9400981ca00240ae82270e9a21020aec381041a088c6158c310bda143a004c381060200240128c1f176630740ae871e804b085c5918c4717fa310c1e180248013086c0048b7a845708ac1ad833e87272c6c61a83858f7a2fe21bfcaf9171a1ef45b3434983be0d221adcdaf067a042a1a4c51119890d1e617820918810cfe0b280c504560cfc5f48c4104121b9a19fc22b018a0cfc0b2834397b6082c373433f82ca0844373433187360e742178486845705942db8331067a08960628219902a08ac10c820b044a2f4210ccbdf04322f1a115c815133608ac544433d83d20dfa198c5b702ca083e10780c4862f0e6c1ce848708860c5a197c0970d62153430a41498406052410242d3812e0b4a18bc42f07ba16242a7843082cb05941ca8317065e16f41ee826319be041a197c39508960c9404b8dbf0996133c2a587410b710c9630880c5058e2aea18bc3950aba067c6df809b020e112c178831682cb0e4c19382f102c90c3e2fe830e862f36fc0cf8015001a026c0428102856317f415885d70b92172a187c2c70572128c309430d864e1ed2182c0971b7d0c0e0c2817f10d90bf625c85f90baa184a175cbbd177e082c5e042df85be2fe41048bfc85bf08741088bf6856b0e6c15a848685ab16242438ae6803b007450b422f91de08bc5c7820d186d08be111820b16ed089e11381cf039a2bf2113caf503b22da210dcaf716ca07445bf420f8436083c113820d045d089e1078c3304462dd2107c225044e083c5b7400f8036003c05d42d3807202ea167c23f17f10a96695835b05490b260c2817b106d07f60fe88cc854b25b413bc83b048b18c4690817b054905960b2853b1a521ac412241658592059408382770896003458b82050afe1da2164c09b0e8a2c5c122820484ef059408381030896021400a8057040a15fc13b4165870e07fc0b2810702060054006844b01090ad62218430854f269c39c42a582fe20b2122c5bd0b72112c53d41978f0e065a116c1ff02ca02740b54215897211ba0cbc197042a08b450d421596b208545b6423d8ac602e2059c01b001e02ca109c4bb017107f631888ca83e7060446e41a98a6a211a0d1c1a903461f7a0d4c17b03021f32004c347001224720d1c181030e21b20cbc78717be309c1098b8082eb19bc0c5817482a7080c2a7820102a612da0bec51f110208020bcc0950e3905d6337818d02e9037e1328053085a03fc06f416f8a0e141460240df8136037a033c13b00cd05a62648da8804b0744126802482a3356c47e4025804a194202cc05902d1046608c81438e52262a08cc6390c7a2632086c4bb082d036e30a84bb016902c624385971a16164a055c815018902a62ff8601165a3442046cccd00163432045c39b090e12a406d8585086d01ae4bf80c480970144283823f0a4d00fe65e8142806313ec0b7402f96460744621402d84ba0592004c92506922352001c0c5005a00bc00181a30c3202b42568481043e18ac4298a47150200240fe803f14e600c4296832b0c4a1f8a01fc1fd0a22297422d85ef13f203d43de804f0cf219fc025865300d60efc1d482b7001a0b0c5348b170ce22a0a018ca8108b600c43068a830b4e11944a440318b6e29d2004c619015a00b4315821f148e214c0018009006229cc53c845b0c1a34cc541403188b613e453a8407193600341948b168013))) (q (ReplayFast.packedGroup 6 0x2ac29380970a3615540198beb09e62e54015895b17cd00ce06285270156088463484e30a0a00cc5d280ef048e00ac62f839105421a540d98d670e760efc27e8c6e80570f0c015403389c6088407e8d17008201145dd8c5f078600cc6b3459984ba354a2c9c4fd187d140e29385031882149c2818577818a15d6632822117d1156e0f188888a7703bc5d0452795760312281c0ab012e140c027852717aa311c014853a8a4f149c281455598da08845f7453b89e62e74298cd630cfe019e32980b90e3a039c0338bb68a53142411982611abe19ec5f94479833a11e42a645278a3613cc0d7c1af0a4e2e943a78c6d01de14946b14527818a08845f78b950f7a09040778525992a1a441c882a089870314055852518da1ef412081170d0214f435b82030986098430e8bf28a4b08845f7853f022d0a6614c8bc08a3716b42d38c6c8a1f17ec06d45078fb2228c14388be8a0702ac062850317aa2fbc5e081e30f1e2e54123888304b62fcc1c48395110d140e062838d01560a640f185110f1e13fc281825b17e6017c1ca817102c60e2c46c45038a220c040df44ff973a08845d244f381fa02e214ccbfd0442303a0f2c50b03ca0a62275c4fb007a1372159c4ef033a293402b8d8909d600e43588007056513ae0f28706895f014c257403b827e00ea263c05703ca131a274c2690161138628a854b085a1d1415483670b3113760f381ac88ab16dc22a402b805613843dc8cfb1acd131e01c81011b3d045e3de8d95022d13162ce8d64895f03fc04144ad8a2214da255c4f91931127e27a8536892f228424b88b0893713143e242978936228414b87d089370a2c14487d4892f07c4424449586c20e52245c8f911fd12064e583a113a504be0c480a3014e2012057c12f015d108609b83730bd6363a066c3ef087a0334210447580f235aa237c541009e142412681b5836a36542ba44638a460e843624461856e1cba1a2c6e3068a22521d3c3a717fd045e2848576806b00d408b42b186520ac222ec3830e35017e241805e8193031c064445781f61e3221bc05b1a7110d60fe88bc8867011437644318b0215f42c2848709b110be2fb8ce8806700cc37e411789d2045a0d0c06503410ee622083b8884302bc082403f825a1bcc01f441f8ea61f8a20dc39b073a0d6a054c0a9196d10662438443066107ee16a81fa882f097c2cc4407840202aa1ffc431090d0fe60518b7887e3034440943d38976330a1e8c4bb16710f262988d4c876f176c2b28cc6875f12ec2fb8d350c2a184c2af8ce51bb50ea62eb8a22874f2f7414482970ffd06560ca8202872f2e745a08c1e87030dd413a408b873a022a1a3c591090e2cb2099c37502650d0e257816a819706244f040638196018a196c1fd06590bae0f782bf1b4d0b260e38be883fb0b2417581fd10f10bae1a180c705d50d0e16488c90c72232a19bc443157d08c605383230aaa07c413f82310d161a3435586d1092e0cda18dc7ed08a107f66f081fc826704cc06a8170825312542fa84c702520edc37242c985920c6c6f0817b122218e448942c986360b220ffc5fb161d002600481ff06850cb61c0832c83ff07fc164c2c90c7218d44f842c993de18c44f641ff9bc20b22004c009068505366b985d70bb617dc25f87970ac612ec1e48629164e1204659876707e2373c25b814d03fd0cfe1a38397067d0cde19d8336801300243a8439f865636ea036c44900d90e5e31889e0870318ec31e89ec86b710dc24343478c6e0cfa057c0af19ad0d0e0c288270312217218cc5e706310cfe4f1863b13e10cb64ef863913c10c6e063875085d706043eb42df92fe20fa16cc1090072041a128c8470c76094215ac63b0c6e265a152c58501a2110c21984350966122a128c93f0c622502115c9bf0c6226f2113c2df038e07240b741d18bfa325c252831a834f069c0e8821d043e2e3a0e8cd371891069e5f88be304462d8a0b2cdc11bb5057606280e38dce07441a18be8818f0bcc004403794be2a5c08140098656002401b8043074a024617881ac80d30bc42e7403782ca00dc0ae8bd50456002417880c5197e2f3c071834302ca2f1c10c8561054a166c073844b0b6603f408089fb19322f841ca8b9316122f64048825109c20f0c015883100d2147c4d340698a0a01a4292863110ca05fc4864069809a1bec380865f0ca6031c0bf806881c7059401b815d178e0a94115800905e2031410c85610aa62f3c0508cbf0b36069c58482270896110c2d980fd19320e545c98bd9065a13841e180e305b1089e0ae8037018a05941a18bd4834f05945ea81010685057601b822b02ca0a9400482f1018a2f3c1c1859b01ce05740d3810101f60e542df8b9106660bac0e7821b847e089a0d3c15d02ca08ac00480c5179e00dc1c1859b01ce2c1c0d3821b047e2e4407e86e6843707641a341a784560594152800905e203145e7815d006e2c1c0ec8cbf043215840d382eb067e154c05082a50896110c2d98395065a0b620aec165045632fc00482a505e203145e782190ac200dc0d383830b36039c10582b5161607641ad82eb067e112c07e8843072a057410d433f867e16fa1adc1d9046a0d1e6488192856b2f3c1c1859b01ce040407d83950b7e05745ca828505d63164113cc910f7d069e1df8c99034e082c5f383c317d2040458541a79796) (q (ReplayFast.packedGroup 6 0x14ec015840711020d3c0638b15016a002c01c8b2303ae0724621834b17f9156e0218ccc8ab30bc429dc02b0c22141414b853a8a4b03a45ce40ef81de1394292861100560a3428388810a3e0b1c2034557910e18dc44645498a4e04040f745258c220a5c01585250a7715f42c285810a53121c69d45258a0a031c1d182f1069e146614780c48513007c3cb80b481df03bc278802b0c220a5c14485d7068d0a26015850b0512184437b850d85e21f8a283c8d10c62233a282cd99078718ec31b88d285130a5c077828900550a5e0cc819d01550a262c484870afe142c143cd3b0c2103be077802b0a16184437b82f1051a0a5c14482818c722302077c0ef00560a1c063850b0c220a5c1e1857d09520f2414087591a750f26445863b110d0f0e1a782811b310a1e07780c70c221734015856907920a1c6dd85f70b0a185425c8391116e22e421a86e311750a5e452863b11410a1e07780c7078503be015850b050e34b414382970a0a2b0425d802b1102101c0ef81eb080e141c077820f0a3214264518639114903be3a28cdf01dd141e28687d88a0b00ac143850b0b2a2bec2a4820f052b084c30a42878056142c30885b5050e0a542be8881093a101c0cc8d3a852b0a541d1834f05061fe21a7c5bb11150a561788287805616d4278850b052a0a1c2be8585093a0d3c28280ab041e06640f58043082e024c287450589e2142c0ce8cb3059e105c0f58527012e0ad601c850e850f14146cc82870569101e055854b080d0a5e14b8506810b00540068084852b142414a828705021f3228cc04319be02d404982388a1b18e43ed40f181e207f2002c49f00091426450888705061f52282c7db0fba18cc3ea45038a06071c0e78bea8a072f040ea8c0c89ff0ad46c244fd985e08d460544f38156152c67f840689db16b463244e58b5a16bc634417392a605ca271c2b9058e3702262c0150405130e3d3869c859f038463e8744847308e45cd8235172d08e611c82ce893f03d45c344738a16127a21cc2630729105e29d8b30881b2f045ca8beb00962fc2204c54b0a2a105a201c03d14510fb600f8419016906d628481b4879b2e341208b6686e30dc457443c387223662001c00314490a3614688be87831c943f143a38fb60e3631887dc87171fcc31887f48713304c604846517610d6e29587e2869f1f6c31d87d481df03bc57c80eb15fd03be07780f516910b8607a8b3685af212c4c9429f8c622342146c63b119d00ae015823b858e18420d9c1d9039a30320b1c8170c622062078cae315aa1194528400196362cdc589823505361a543488c9319160002041c0f908e5017e288805f05c20f32013c027047608e45d34055986208ec635402b8a4e00ac0e280f102c606cc0418bfd18b2310c6208ab715721e7c01c80550a1a0f6427885368367058c078812b8a4e02360808c408107058c02b81b30a4e00e40788ab7157200ac0e280ab012e067403f8083092610e42438021025614646bc825d04b602320d9c0f11882058c0558527012e0d3a0b1c0f1164603c40558bd5005607245fe81d71886019c0e28ab90a22017c383808d973a30f40b8839507160232078c02b0a4e031407881630532071c0d981d382022fa20d9c52700721c5c055416380560314078828d0aaa146c0e285270156074c080816303662fa20e9c0390e2d06ce0ea822118d1058e29381010b7a36242888d7904b62fcc1ca8ae90c3a279a078c0c5015600ac0208191069a074c03381c5071a144402f878f051a2fcc5ca817102c5011629383f70a3610240228bed17de2e545f382d709ca03c46bd40458a36071c6088c0f172e0b5c02280f18e1a03c41c88699053d06460c88b0b03b22faa0c8c1d503a62cca0b1c395011b058c43940418fca074c0e38b12805700ac0208b231882149c3c580aa808302345f480c500820236293802b01560314046878b1615023629380ab04421e2c59a403387ee149c204835b0a3616e422284c7071202340d984e7008a00cc3828191192a358c5cf438983da23da1adcb35165e19a4022434f8072040405a434d9616088459a42d78482091c5cb41b3974a317c6b18647032102366048b970322091c336869307220a6a033c25b0f3501363128517038500ce29f86750e1a1562015c02b188215dc015c03300560fdc5ea8c45188e14fc2cf84e71b6219d43868556805b0e6c1ad402b8066149c206840308120fdc02680c5005a15540338beb17ce00ac5ca4067844213fc634802b18bd013628d80330a4e1034201840907ee03142aa802d00ce2fb45f38b950a7e1394077804d17821ef433c86f10aad0136046804c80cf031411084ff01de091c0338c0f0a4a1ef2033c067011b11242ad406781de01360f187cc805b03142aa838d0a3602ac293809701fa01345358bed005a14fc5e0852909861074046404d818a15541c6851b0156149c04b802904422b7c56e8c5f09da00b460787bd098619e420e86bd07460f0404687bd0cfa1ad412080bf018a149c04b82610a522fcc29e83ed0ade0e241028c7905f61b5c1a7834d024e0b5c374402d805a35242cc814f195901162738d7a8067140c06280330aea3102020c22118c900ce0558527012e00cc5ea8c45188e310c01484e7017203f45ce804d0082019c38040418a0a13144f983bf0786164c6244033818a) (ReplayFast.packedGroup 6 0x4c430f40ed85de2a5a06dc5eb134d01f639587e2805312ec186400f80520bc401480f3001e079c293400f81e6003c6078bfd0b5a00ac0c4802901b61f8c2fb86110c2a12ec25c832d160a30246058481020201f43b640db81e600a407685c10202079c06d40ed81da03ce01480f3001e2c4c6078bfd0b5a00ac0c48029038a07a407c81d2836b1ffc318880081e708ec0f740ed83da00a204bc0971655003e01482f1001d020e25b8755013a2c0a007c00f0649013e04186c2801f003c015857901da013c07d810103fe03ca027c6110052013c16381ee809f03b400787e30bee185425c84bb0c222c142bc8297005207144b184f118ee013c34181b5025607fc07e8441016a121c08c858b050d06d62fb861509761a0c3088043005612840c482970f5234ec2eb8b250aa20d1c0b9c0b50285013e14b802b0156013c095854b090a1714313826319bd013e02780fd01e706240bd8185120a30ec42f404f877e039c6208b3118ca2fa462e804f04422c32076c00f0fc617dc14a40df879a324457c87bd1719003e0078324817706143e1403381e62c8a011c04f0369003e11d80df0052003c2a485c0801f037c0558317012e0a5c014852d0a5e153400780bb1a1e16f407e80ab012e03140e2823f0066008c5ce40bb812e11e42a58cdf040a136413186110af2171a011c04f0176008c2988c4681bf03b411d80db8b72170401480ab03de025c01c8cb901be10ec24380ab052e15e406d826302e60aba076c02903d203b2125c6251b9e32ca076c0ab012e153405c4083810603b45ce423f869a2c8a11cc28d031227920e7c255101d021e3fd81890fa101163ec8189101100a60438029008a073c14c823e839f2f140e781ff89da310205ac2390495021e04385b9016a15f42c08585090e07fa05ac0870b7200a402282510c22031c05a82c701b5094e49186311249036e29380ab080e00e404b85fd01b502d630882970b1215fc2c18528810f021c05a85b5093a15f428581ff852e0a1a05ac029010e142c0228251018e184416382970a4e02ac01c80b51a2d021e01485bd07b216ec01485bd07b2011412880c705e6021a014c0450052094c0ff829989ca0d2c6224289927a147c3ae40f381e62de2129c0290b82094c2b48045052e00ac0c486110b9a0a246a680c70892110c49a877904a224dc49c83e70dc624ea144c045005618442e482c7095d094e01485b90b5208fe02281ff8056062449e86070eb9074e5fe8c0f053217545e04029805208ec3144029808a00a40e7812b0a1634b2095c51b025631120e7c52b0eb906be3928250805308ec0228029018e074a019c5270b3616f407e81ae805301140e785270c1a00cc0ff80290b6a3192014cbed005216f463684330f7a317c6a0867883ff07fc1ca80ab0a96098c07c820106ae0e2a0ffc04f0b36170c062855504a62fca05ac4f1051207fa019c045039e183429380ab012e166c0158189166a2c2c1a684e7006602d401186af18e619b4349829b046608fc1208aff166e2a843a28a370d0900ce02281cf069a00cc2da8b30839f073c06384af815612bc29342538a7e187412981b48c1b149c1288dbb01711756014872c8b87149c05580970b7a02e46df844514f500ce58585bd00662cda257c5d50171074e29380ab012e0a5c01581890ef2094427885f711c6258c29b81870fd6112c2de82631a25073e015818904a213c42fb89630a6e310422585c2808b074c5fe860d03a6073c0228bc51815074e0e984af0c1b08ec28144af988608ec62c41d38476073c02281d3038e2f145f441d3978a31020e7c4af03a500be01781cf039a2cca2cfc60d176d04ae2cf8c46808b00ac022812b17fa186431585c10a0604045b38157058a2ec2315c619025636bc314c2990189186609581d397fa08ec020412b84760114257812b038e074c293412b847604aa30bcdbf072918360ab8b78895f08ec0e440458476149c0558097095e2ff414c8041007202d43068527008200e402285028c1b302c257c5270156025c66781c8808b111425785b50089072602081c917a916662cc8b4901da2be2303cde11b55180629a863512a117fe30e89948bf3062441445f593ae18c44ea45ef901618c440645db8312061c3fd45d589760c3419745d186ea0aba1e4c3c9031224f431c893e8a9b2c3c58a854c8b97155c2e4c1890b87061c3f545bb8e4a13c43fb43678a2a298c0df801506ce2c0a2d4c5a918d2167c63545a98b4616a463645ab8c721ffa2d2cc0b185e093463345a187de351a2accb1b0ab22cda2cec91f0c6e24922ccc0e901e62bfa2c9cb8d16ce09345b7457797de2e5412b8be48aeb06ec0de8015144d15be3128dd11ba915661268b12849f15641278c11049230d22accc2b18b60934603453b892605d221fc8f7087e377a127c253049e2fe2283c263015110e6119825f17fa3164028880e80571844163802a839715cc31c88ae81df07a4295402b805603bc0e580ab0ab210e40558c45080e2204283853b15f51566308802b0156152c07781cb188a0a5c14685a91886142c27885d7090907260e48b228a77142c1a5c5a918850ad62438286839708ec2ac853b01de0a5c01580ab0a4e2f5404b834b0b0616242c3825f090e0d3c5fe80c7039607246218b2309e20ad21a5c0ab0a4e025c0778bd50ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc00e80d901aa03146d78241052a07ac0da827106be091214ac38b069e00141fc424585e609143f34283816a09cc12981eb0369036606a800f00d2007206ac00f003a066406a80d908320a1a011c20d0a7a2fe461a8023163508165c68b6716de11bc57c40d9801e007406a8205052e066439280c512aa0904243871101b21cda102c0d5083608120f5c4fb018a06b4147803d17fa00bc2db8c4081ab0074007828301aa039c0d581c5039a09ec0f580ff0b7d09060ef8593041a090213dc0c50b361414146818901bf2de406f8b66839b158c0218b248357003c06284fb0b9e06b4128803d051a2de45b381cd15f105d61068bfc81ab031406a84ff03be09ec3ca85ee81ab00741418295094e035207cc0f915f103560cc81ab05ea0b1415c81750e5e035214cc0c50a0a0a340c48b7915f2127c2f7429780861b6a14ac00f0b9e09440628505051a06245bc828f0bdd0a3628285630312029c2fa42858bde01760c48504803b0174178801c849f02d41398ac484832fe41208c34803b093c035805d001e007410787e301fa03ec25f86630bee1c940f7803108f612342448ca307be246c1d8401d849e0a146c0841900d6003c392801d12a9081600780b504e60812142c24f00d6031414180fd01c50a0e05a827309fd093e110800f00d6103c0ae424d8b561ff2113c36104e103b611e806a817b0c6c07684a1096202f2076c5670a8a0c6a02ec24d00d6017411380ed04ae02d407e85a481db089c12680ed070609c41b0825480bb01ac12680ed001e0a141418257016a093c0ef8257051a0d8c5c180e100ba10141bd428d8c060a2c3ae428994d62adc10480ac850b01ac12680ed050603141428de1050a003c0458289016a024c5508c5485131dd4143c9550e490a16129838b04fa077a141c0ed049a09c4119c23310620d841c588470302237a12bc9210c72248a12ac60105110936113819100822f140e4424b909e0614451423f978a0f5211dc86910cd058e0b186350c72206a113c0ed001e158c0638221817201aa076c0ed079203b41ad8190841f02d41398118825702d408c40ed81da0b7c1078419001e15742b080ab825602ac3bb4207840e0312107c00f0ac615742b080b71bba04aa103c79504f61faa095c251196606ba076c00f032216dc198812b01da02d427f82058e4a25543c2863b0f11077e5fe8c1f049a311a095c27302560b7c0ef81e581fa05720efc12b05be077611e800e839331041648c0a8323140c5fe8c59188501060e4804117f904ae007827301db158c062897f012603b407d8cb881db07241138bc0815718ec3bd402b80ae04f417781411949006612d849a801f08ec0158019001e02ac0c8812b01da097c2794191815600ac00781dd05e212540c841dd815600ac00c800f05e21d740798061072a096c38c40f38a2234b2015c019001e00ac14c80f303be0d6a079c00f005604ac14c8019015603b40f180f2805708ec01541d782f62412015c5270156075c00c802b001e15e433b81890bee295403e83c11a02096c28b81c300b605ec0b5890483af00643f1419181e62a9c1ae820681e7097c1b340ed8a2a097c57d4027804e0e5a04bc2d70eba058c141839680cf015c076896480c306445ea8b2303ae310a00cc06700c20064007809703b602ac12f81e30b82110c279840880cf003c03381db012f003c0308019050a0e52033c00f00c2006429380ab00ce1704178825f0a2a06fc1b3837b08761022033c5b503c6097c494836706f616842044061801e16e42de851100ce077c27a86a9001e16e400c80610b72019c27a800f03be14442de8019041e0ba46c98537088a0dea033c5b90032003c055806180ce0e5202fc2571879006602f80190b0e003c26182048033018400c85c1001e017c04b8443081203ca04bc0190b82003c02f820503ca1384030802b031208fc0ee8097044108fe007805f0cee149a102c00f01e601820f2c06100be003c12f80f383b602aa030c00f00be14540cd80610b0a15f415a4061801e017c3be80190b821454015818900c2083c12f84091af2110c110406180321704007805f0a2a018412f8409037e10ec221837a80c308ec05540198032078c007401980be16d40158189001e1df400c820f04be07941b3810504410066007805f0efa066c00c8587125228c41b3806107d202ac27a843108be03cc239401980be16d400785150336081412f84091252351c00c84a110210816007805f0efa16d428a82051af2042400782051252006400a805f0a2a02ac02184f10336143a102c4f1001e017c0cd82d50bae1842060c4171881017e00785b90b7a144402f820f0a4e077c27a82050d52003c107852703be1c1c0158189018208862cc85ee8183077c1ec803d11f5017e00785b903c616e427885bd00be112c256800e80bf003c2dc81e30182017c00785b909e20816383841b0a22066c64388e31a02096c51840c1801e16e40f1805f001e00ac0c485b90b7a1c1c263820480bf003c2dc85bd0a2202ac0ef84f50d5216e400780ab03be010c27a805f01820e6c2438cdd07d90306288819b190e092c680837b1b25017e2dc800f0156077c060819b0a2213d423e85bd0442017c1a442218b72003c2de84c700560624102c04f0bdd07fe1b38afa83a7095c2ff41318992132c26281be81e7) (ReplayFast.packedGroup 6 0x3aa07ccc410b5e318a075c0050002003c53381a901ab0644698802e800f2e1c0758c40800b001c007800501aa13ec01e809080972d7c4bf81910096069c07c85ed09be10e45ce40d5801e000406a85b10322001c17880c7001e16cc0d980c481df158c06380b881b330c41068b88800b036400780010b6616c40038069000a00bc17880c707150366000800f0b6207bc01780070b66031c06a81150715035600380c703b9001e003800f00020f7406a84eb01b1037e0528cf481b301ac04980fb0072315206ac00f0002001c06a800f039a16cc002810b050903562d8802f03de094200fc0f507420cfa003c0070356079c003800f000216cc084800f050a08f40024007801e00042d9801f000d012e0c880df16bd00ce1048c2c803f0e6c1ce83fe800f003c06280010b6206442cd8007003e293449980dd16be0354028401f816a13fa003c00f0ac6158400085b1003e16cc2a185890b0600cc0ce83f505aa117c2b0819d0bf603142b181ef0322166c025807300de0b4c4998b5f000e0356305828d01bd001e0ce86a1000e32ba025c0f5018a0a1467b80a5170d00ce000800f0b66057200fc001001e16c406c40018002003c2a38033003e2a9c47083610401007e0198663097e0004007804b003e1cac69f84bb0bee01441b586a0809700cc00780010e56012c04d80d4809700cc007800101de071420d8547033a1c942f285e91966031463a803109e213dc169804b16bd03be00f835b03220f22025c04b0bda069a00fc00f0002007c019402d8b6e041a00fc19d050e1cac00f839d005a03561308b1c808301dc30f4033801e000402084fb01aa00cc69f84bb05e203ba020c0d505e20102028c547022e2b4a020c041032200cc0d4404b96be008c26d84f7034e012c07c8bfd188e2e7402881ce81f3087c20640df8096069a06ac7e30067003c020859b01be00cc07385bf0892031c06a81e7001e0004020859b01be00cc07385bf0892031c06a81c50d0609ea06ac4fb018a173c0d6803d005e03542ab403383920bc406f8001001e07240f3803281eb17d431b837c80670a142b18dc9006603d407c41c98002003c06f84fb0a8e06b40068b17039236fc18741c98082037c00784fb035a00f401785ca81ef03dc292404b96f22d9c0258b4881bf010406f85bf001e0bc40f78191018a166c0e480e7020203fc5af8505051a06245bc8b6704362d220e4c285030e141206fc00f0082037c0638001107a03140c8838b03920d3c0518b79079a105412941c9801e00042a388e10466080206fc04101b3064412840d58312035449b40418002003c02084ef01b2037c25d87e303d203be0d6800d162e0b1c64b40df8ac6003a06cc001001e01046d78d3f0b6e0364341810a81b3003c00080411a7e13bc2db8dc901b20e0c6d781150b36031407781c501be0e8c0e3c77f0c621b62077c00f0a8e06b40068dbf061e2c5a06cc5b71b5e0362020c04103da071c00784ef0002151c2b384bb008203bc41e81c9013e08fc29c40eb81d62e820e3c04103da071a0efc35106b208020e4c5470c2d071e007856301de0104000800f018a031c67b85b7039206ce1a7838b01462e1a077c04103da003c3f180c50ac60104000825105a60a345bc8b67038e2d6a06eca6b156e087c512404181ba03bc0208240822f17f40a940ef81ba0bc407741159882127c59840f581ee00ca077c00f0082037400080c707160e542a3819f1b7e026c2cc40dd801e1f8c2db804104a214b406e80e70fc600040ce800f094e1b4c17e804104a2158c17a827b078e0ac435840dd801e03663f1856301720a62011c1df004500be017811517f9035605380de811f00f437a800e803b121423b87a880030074000803d001e13ec26e4023988e168c621400380062ada000c01d001e03bc06c861b022e04540ef808f01ce008c1c1806901ba0002011c08f01de036430d811703be045406a801d001e083c39285e50bd203d410281eb0e4a186c007801d09f6066408c80d3090e32cc01180c481eb13ec0cc804301fa0b1c19883d31649023e04782f101b2023c11380ef0c36045c08a80d5003a003c2e781eb04ad023e07780d90c36045c0ef811501aa0074107855b008a08140d980f50ab22c6c0478b32822f2ff460f8c471646310c01785a308dd036607780d50fc6036408b811504830bc40d441df8b4e16bc6354001822a000406f4115805e045208bc24f0fc62ff40ef802f158a06a406782f704ed036606a87e3001e007417880d881df035400e80ef022d037606e85a7186a08345c6411781aa007408b81e90351045e007801d01aa045c19e81c50a72042c223864483d7090406241b385c22e320c9c20d1635045e00e81e901aa003c00e852b01b3173c0b187e30706036429a875d04aa248c14581de81b3058c28c803281ab003c00e819901aa03641138116822b06cc589408f811e083408a41179bc2022c14340d981aa031c06c40018546000434a8c93022e304461a8c6b046a064a0bacb55170a11945c74117853a0e1206ec24105421a54649837f041a0e4a06cc0d905e2035206cc1eb001e007414180d901aa166c27d80c5035a0904005800d007a05d41c58253069e09c41af80a301ba2de420e811682eb00bc3c0817517f1045e5c68b6716de2be42a08116800b001462041eb801e)) (q (ReplayFast.packedGroup 6 0x45400980050b0e150c01887e9032a02d2018c0050002000c00785b3022a004c2c382f1010e012c05a4013800a00040018587001e16c401880130082173c52680fb032202d404680c70722247a020c013000a000400185850b0e0104029806f00b201aa037c003000a003c00085b3093a066427d84e28097150c2c38201033a16cc24e858107521b4a009c031000a00040018587001e16cc00985cf149a0572018c0050002000c2c3800f0b66012c526815d001e0004001800503ce16cc24e85b103de00c468a84e28097001400080030b0a161c00785b10082012c0f7806b00de01663a2809b0e8e0392025c1e70027000c007801300010106001800f000216cc0834007800e0f642cc400380060214007835b01aa0f22001c0050bee021400780010a86000c020850b0b1a163c5268119016a012c0f780831a79012e07d8dde8083012c00180050bee021400780010a8601cc0208a4d00b203e40f7845701ed016606b84bb0006001425f85f7001e03140008543010a01cc0208a4d0512025420985970166042c299811901e21e545fe8c1f049230f4311805902ce14ec3c1410b8822034430f853309260ee2059c00f0002150c2cb8c810a65010600780010a86021400285f7000601cc05981ef08ae003c0008543010a00142fb8073016607bc06b8565021609bc1ba80410ba102ce00180d7001e00142fb80010822012c059826d0c4e14cc23d84891a3502ce06b84bb0006001425f85f7001e03140008543010a01cc2b2810b05120254209826f06d60dd4059800f0096341c299410b8b22121c0ce850681ef02140b940d781ae000c042804b0232003c526807a81af035c00780010a86021400285f7000601cc0a081ef191a000c0f78cf7010a00142e8826e81af003c0008543010a00142fb800300e6012c06b814101f207bc07d810b0285035e073800f0002150c04280050bee01cc02581c5028203e40f781ab1882302c6318ba10722086a039c19909f634f425d86131a76175c00e404b801e000c2078085000a0004025845119f21644526812a8097003c00085430006103c69e8101011207ba001c04b00d600041ee800300e6021400380f08097000c039804b000a021400780010a86066427d80d7090e165c659850b01f203dc167807b028503de003804481af003c0cc8003000a17dc00085430b1a035c25d83ef0c26073408640d7801e000c02580851a7e01ec08c400380e6012c00285f7010a12fc00780010a86000c0aa8cf901e2166422a80d70c2613dc65840d781e2182c07b8b791a320e9a001c073009600142fb8085097e003c0008543033213ec65884bb0802035c2438cb30c4e000c08c80f1016a1e540708ab702ce12da06bc0050bee00040078cb10976184c04284bf0a861634216874302a604aa039c00100e601ac0e483dd020d01ce0e4804b010a046400285f7001e000403983dd00f713f46204073820a02d4039807b1a7e12ec2a7891b01ad07361cc8d3a8393012c00285f7097e003c00085430392165c28581cd02aa15ac0f741cd800a17dc000800f0a86012c0e485970a26189c28580850232000c05a80ff0e12020e25d82ea800717dc69f84bb0802184c04182cb000507260258085023200142fb800f0002163421e842d088202d42998d3f03de01dc03981c90c4e12340b8861e8393003c0428119016a34fc00285f70002150c6588d27040613dc188801b150a0b320d1c4d50039055603584bb018a03740a9404b810a0014000800f0b22163c02580f102aa11440e4800704da06ca0aac58f0b22150c2b28155036602c40ce806a82ab1644243826300d606641d740f1808a18e46e6404b800200142c8858f001e150c0788155036601ac0ce8265016213c427b80c501f2012a0aac26d020d03c600080050b1e1644007854301e201ac0ce8263016215942b5803081e300040028591090e003c0cc84fb075e32c2042c2f101e202140e68005001e00042a185f7097605f40628613039e068c07140b3816605520d1c54302fa37842e781a2839f0014078800f018a00042a1817d1bc20bc404281cd01c615942e78b3b035a0f4401e8ac90209068e0cc83650a86068c070858d1a7503c6042800f00020bc453380f901e200146f081eb032207cc3f841a3816a001c12640f1810a07340028001001e0bc453380f901e20644695836305e62112085c0b5149a041a078c00f09f6173c69f85f702160b14163803d0c262cf469181fd05e603c41254141801e022400040f193fe0e2411a8c2d176a119461b4085839a00140078001010a0bc40788395081e07a42a18363198205040c8817d05bd050627d817d035a02d401e802f04ad03c61788085001e000400281e903d6064469583630345020e25f8621010502160078001000a07340f48543010a10f420785970a26342417880f10322080416f40f18002003c2a181cd010a10f42cb8513081600141638cee810b003c00081cd0e12003c0008005039a07a425f858d085a10ac22082f103d6064469581cf04ae188c1ab80b5149a2c0c00a800d075a040c042803b027a0504247845b0e8603c20f5c00f103a00020f4c50b05e20bfa0e7c19d016a1dd20e6c495000907260358265000d06ce2a1819909f602c20d5c26501f601aa08bc63711a103ae22e818b0d0d001600287e305e2) (q (ReplayFast.packedGroup 6 0x4c0428284802b0014007800b0ac6001c0018001002a29342e7837b125206fc0dd80610a2a25b40138252802b0014007800b018a15742b08007000600042cc8013010a0e2c0da8279004e2e74623803300bd004e28a8d83055a29c2002c00b0006077400580030002066c007859905e20a14020859900060bc414280c5000e000426180048017003c00180070026000407980150b32005c0058d83035225b41e4401581e2058c4b689a68027004c0018017002a013c0784017800e003c5268003004e005c1264015800e003c00980030002150c28a85970b2a25b469587c506f6103c2d04013800e000c0078599049a03c40b1888100262b4c01340138002000c2cc80f102c625b44408d2b0032076c0354007800e003c00a802b0b9e00040cd801300a60184001823d0075014e1288053079100ae00780010336000c009802b0b32005401d856300a6031412880f5051e02945bc403b801e1f8c698803a80570a1402980f08027005400380030002003c009802b00ae01644b2806f0b7e103c05c4059800200ac00a800300ba0bcc201402b800e003c00a802b0b9e0184001851f009e0e2a015c013002a001c0018599001e147c2b1838b018a01841628b3b058e08541d181fd038e05d2009c383002a001c0018001001e147c12a81630016015c02c85cf12ca004c01582db156d01be1778da080b300040078007002a0e0c28f82550006058c005808f00b9005600081e10002000c0cd800f002a0bc4029804f0509014e2c3804188360a1a00ac003001e00543f180f10182166420784510b2202f200ac0030a3e013c0b1401395b62ae40ea8a6c801716642e78060800f000c000819b001e14442778013008216c42db841b001614dc01680070182173c1598d8907b60f3c13a82e305ca1b4c062845f03ee123a005c041001e004c00080030ac6002c1bd88d71b25002e46b84ef0aba364c0058015035a052403540418026003c37f8000805b0a1c14240178182103c05e401383c60002001c00f0006005c2e780010336004c012802d00a6293401380410b7e04040308287018e1672020c00300a60004009800f0b6e14440204053805a004c012800f0006005c2e780010336014c2df810100c20a1c01b4053805a004c012800f002e000402c80530566174a02cc5b71b120422016c013001e000c00085150b6600b4020cd79021100de0638250805b000412f8013001e16cc00180170b9e0572009c0030002010401b80850082003c00180170b9e00042a185151af200b403083c9002634aa020c00f0006005c2e78037007712fc000851f0bee295401d866306e21c941e4835b08f6018402b8ca4807717dc28f8001001e150c13480410c4e13c41e485eb1b46018201bc00f0006005c2e7800101e606a4030810100dd00b628a82fe802f00dc00b841b0002066c0078287006e005c01685bf0896031404380030002003c02c8b5f04a2018402b803b0a0a0a3403d859e80b300dc007856100060162046c0d903b2064c57c402d806e00b40074087818e00da02eca0f00d500de00b80030002017401b808581b61c9202ec0170006000401b872b06e2096c0358ca10e4a002c28b81c0806f1f8c00b800300020174042835d006d021602e80170006000400781a9158a009c04180f30079020e2a384fb032900f60118061152e0b742bb803d173a07545d1405d8002283c02e407b83aa2d6a037cc4117d20754631405d8006003c03584fb00b336b4081403383be15d200bc0030002003c28a80170b6604146bc825f1a6201aa00bc001000600cc007854300d613ec00b805d00b214542cb8d791b890176019881d00d5016602087e28067145412f81fe802f0004001800f0a860e54009c515066609a431f4003802e004c00081e30b7e112c224800f000612ac02c8025033615841438033149a1ac40db825b03f6259c17e805d00dd01ce0c483c280df31845cf8c3f18ae0e4430e8ad68067003c000819b002e0094009828703c616fc2258449000612ac02c80c503b6009c01984ff036e1b4c17e805d80ba007a02cc0c7002d014e2db810880672f9c0198c3e803f007c025c9cf0c622732009c0170002003c2d98012802f143400b8001001e17dc392872b1a02145c025805304b60e040f18023047218ec57040538232070c01380151639012e00780010a1a005c553851f05ee2b4c01381e30046092a020c5150336164427440178002003c286804103c2005c5268102802f00040f081db001e150c28a850d05e201042cb85f7033601ac02580170c4e17ac2f281c318ea0c0200bc0010336003c2a18515009601ac16e87c5002e0334180404b899a068a020c5f70002145400785430336164412f8269016206cc31384f909e2159423d8489018a07841f1844d01c500f601e8c4703a630f201ec2470486316a017c1db0001004e0f08108800b076c4bf4003800207840814001801e000c0008013047900060078001000600bc035804b000900c62ed88a0805f003c27d802f007a06b40f3802f8006003c00085b30b620454017803103de01ac1ee80050002000c2c380130fd216143f7800f0a86349c18c817d040e33b43ef4031801e000400185b3000a161c0cc8543093a13ec65980130b0a00c4167811511c603841b1807b010d00c600784fb0002000c2d8802f0b66) (ReplayFast.packedGroup 6 0x4840bd800b0062242406489071202053447f8d25000e003c176848d1a8500c61958631120d00b6195806f065600240bd8905002318e4483400f892601e42ee4009865621240028329025a08b40078031001207c4008805d005a1d643ea814d04fa02e445c80a516d900b61958329001e0024008800500ba00c442481f1025a08b40c3873f029a02e409782f50fd609e45b64011801e0cac037818701e1003e01f8005025a0cac0908329005e019c00780110eb61d6421a88b7002a03240a688bb117200642b4872508f60b04016401586561412008c005024204b401f802f00ce003c1958849065200443c889b3137208ac064814d136e34944da4011800a0484096803f005e019c007807b065208b4195884903e218c400a803502d61294259801100b601843d280490f31018625485f7056e0b0c3078ca90ac2059202dc32901920cac42489a305ea0a9c49c40118bee0ca41958563029a11241db8011055500d6002803f024204b4017806700f6003c318803500290126692879c806b0ca4096822d065621240f8805b005e012405f8147024204e418e8061014e349450183eb134a1b5436b833b0cce1ab436586ef05ea057c18383fd127600d408f4061865204b4116832b109207c466489a105ea297c39c893680b70ca4096822d005e0cac42481f1133e0bd452f87391269012619480c90656212409087a113b227240a689d1014e0e8402d8d4500920eac0cb405b96e203f461c4015865621240f88329025a08b41bc812d02e226ac17a833b1282297c030400f80f60cac4248329063a23044de87ab0f5a1ebc4f089a9139a07c40a384590676003c2fb80c9029a276c4ea83b507d6029c1d083fd002a1b3c36486cd0be61aac66886c70dc218bc1838423084a0f142348471021e15c406184df022604a2007c9bd13520cec1bc89e902e2178c00780d10d5a016c4ed407b865621241948785114226344c4898300f603240a689871a4a261203dc631131d019e195832900de019c4dd80778c7226f2037c281117d019e002803f00ce0cac42481f1065204b411687e300de18e42b982f5054e0f22037c067065621240f887e3005e08e44d489cd04fe0cec11889d500ee02fc06889eb076a15b40374077805e12ec3b2832b0f621eb409686f302d6052c65e82f5057e1b7c49f406f84b21a3c21440678656046202ec05d109a230a02ec05d00bf18c4460405d830e0a1201fc2ed000b00140c4818d0c7620aa002c32b065200ac02f805d000a0614461875b0eb2230445585f7024a178401f80c9029a22ec45c82b705860be41f088b7067201bc21a403f865600ac02f805d000a06144608639007d001619588490652218c3a58749104a21842fb80670192053442d8859014e0adc16182f907c2215c682800500df176425c8ca902c9019e195804f90c218e4027406183622fea02fc32b0c3e04dc02e805f030a230c0d2837308420f940b8405f8656372c431405d8656186c02681850a09016e398834080b30f5c19b8d6f01a6162403b896903ea09ca02bc87f0312242202ac18d1045014e029818503161f72029c82d030e1f2201fc18d007d013e2fc885e809b18c443040418082361c43d404182f620e201fc185117d00f605080148077370c3b54039957a062c0c287ca806700e40bf80328073208c0bd883280670614438402f8582193a016c461007d00264588187001100ae07580bb0fa9009e693822d091a15ba011c127067100661d083b50689004e1d08012802f0a4c14887d8802b1bac3648c8280270ed41fd400f8be20c2a005c903031221e2004c80303121f4a003c8fd031221d2002c0090869000e555898c800300040018005000e003c009805b12521df400585bf01fe1e3c21f806a8017000400280030efa003c042800b0fc5004e1738b1e801f001c0008003000a1df4007825d04ce002c009806b0072024c07d8c5500f9004e002800f1a62001e00080050006005458f851700b624a4009877d001e001c2e78016800f000400280030efa0054042805b1252004c00780190af610dc162825109fe08dc28280070b3d00662bd806a802b000400180050efa00641b8800f002a173c133825d0026094403e80610b6e057200cc00f000a00542e780010006004c3be805b198a364c28b801780c206ba00ac001000600143be801703720dc400984a70002066c0078015055a1b4a00bc003000209740358005001e13ec02d8d93198a13440cd826701520b1426780130efa03140558505011a167a00ac7e300270004001800500171f1c1ca400783b20152002c0010006003c0178005000e15ec0764007800600bc00780010af60794035400585e21f8c00280010006016c2fb800705520132003c5eb1ae9001600380010006099c135825d001e001403e81e303b616fc035840f0441001600080050005001e000800304ce09ac12e800503c6076c03580fd0b7e01f2002c2670729000e000800500ae001c001819b001e002c6bc892909a2145404280150ac603140098d79099236b454b805700ce01ac38182ef00fd005601181a9012e2b14041803c802700b407a84ff004e293406f400b80020784002c005001e002c2ae85630ac2001c0018001002a004c2e780b706f624a40df80610a2a02aa009c015000a003c005855d0ac2001c00180010b32)))) (q (q (ReplayFast.packedGroup 6 0x624468404185e6010201ec2f1008601aa01cc0ad0072082c1048a6a80732adc1088a64801f003c0628005008602844bf8abb0a8e05f41a780a30061003e0628005008602844bf8abb0a8e003c0ef8394801f001406280430142003c0228229044625fc55d854702fa00f424c804900b604fc09e8395169e36fc04e809b172605ac074803880b7012406280050086028455d897f0a8e379c30b4049800a031402180a1008a25fc55d854702fa031c024403d8086031400280a112fe283c2ba400f818a010c00280a112fe003c2888a0f0379003e06280450452010c111800501422aec00785b717b5003e0028043018a028455d897f0a8e13bc2b384bb008a08a41118bbf02fa24b402d800f1b7e325c5eb82bd17a60b4401e405b94ca03144bf8abb0a8e13bc2b384bb00a205f40fc803680b320ec2908040808b00140004009818a00040048323003d010e1638ca1008a010c002800d162e1842021c043000a0ae42518c96808b00143088005058a2cec10a81fd018a173c15c8044808700141628b3b018a328416382b9001a010c10a861103fa01f458b8045845e011402c805b0e7901f61a98b1d0021011611789ff02ea2ee41068bb5185a055c38f403180620e2a00ec01d008901ee00e8286805f00740174077803a34ea03ac01d133900de00f8037001101c61058b0680df096c098405380a60312036c8ff031221da015c45d0055019e0c48d7080c7000c3ac404d8bfa375200ec01d009a0c246f08062809b129c02680670c621d82033c007094d018e28f808a803b134c26a84d709a21334242801d000e1d7a030c38f0001007626984d509ae1344266801c80bf068459f864312dd017655d821904260cba02dc20b16a211945b840598446085c5d984651841014e55d8387043100560b1801f02ee0052026c0070ec5008e2fb802280970d7c01a404982b6007a01cc38d007100fe003888a80731f6c0c0887c806b2ad401c4021804220bc43640218606355200fc01f11a618d4467401f8c720a7a00ac015122e2462003c187000d005631886351229001e0bd801505e6031c003401585e6000c02086391075001e00181850f81000e0c380150006013401f80350312001c01084871602007a003c015000e013401f81890f221e4c115800507cd00560c38003009a00fc01a8189002a2c040298189006a00fc00180150096053c00387b313c6277402487e1139e275c692884880972c044f44015800a0004003804d007e00d40c487910f2608ac4de89b910061d4c02282a5002a26cc4db89b502b63412010c12d08da014a00fc7b300b1001e0278035025a11b4026803f031226ec026803f031201da001c189006a00fc026861b0c62000c0c389bd050a129c3d680208007061c30d804d007e016c00186310c3600d401f8189050a129c3d680990089000e01a803f009a186c02d8631031201741fb82850096278400f881301320fc405f8003000e109c25a83bd0da9017602e803f0312013430d805b0c621f844ea405d8c62186c01f818910d5016e0c4822a80b32034010c14f025a1bcc038883502220082029c9bf07e22032026c03f0099013e01f87e2809b0014190800080930a14253844f008b01e43278493025a1bcc17a811d02360bb402280210776018a022c4c114be0d0c594403f85e600d201ec5730c6a18e44d84009801218d431c89c6806f0cac01b4035800a00f418c8189006a212400280010646215201ec03503120614430863110c500d601a803d1bc2031c029403d830a00f40c3876e807b031c01a403b8e6608742328b5c806f0c8c00040359bc2061411d40278bce009a018c037035100be002842e805b124c23a400b83fa002a012c0050749008e002891a802f00140404015873e0532008c32703a1003e4bf8b17157500264e286311385001e4ee863113b5001600380050312060c00440058656001c30f8121055e00146cd803b002221cc21a8017117e005400788bb116e14141b48b431b22177c45580231171005e008832b05010046003832b0076366c424861f02420abc002817b00160044482800f11fa005448089070c6234944848d9111fd005625e8dc71ade110c19b80d308fe1284258810705b236da007c493001e1a7c28080791b7a02ba008c32b000e05ec0084007800a00543258073000d0056003818f031200141958015025a00943028753090e1f3c39a8017008a1f6c099811d05ea01d429c833508a6314a012c007031218f408b4015800e06340c488290c7a001e0038005004a192c00a40258656001c45f832b0502001e1958005030e00b43258285000a00b4325800702420cac4248329005e033c1b7802500b2012c115833f08b200c431887b313ba01b469289d68063113c0a58145019e009409686f313b627a43d685f1197a01b408189d5003e00f2016c187065603c400380050656107a003c1850656001400388630c96013a003c18506560132002c0070312060c00280098c7621f2002c00703120ca400480070c760ca40028007005a04b46e5822d0312229444e88af03e20bd4153888a805b062400a40098c7622ca003c00502420ca41958009055e00ec0168007086a00c446180c9118222ec0a688b9006a15a400c869f116d00d62fb83770e5500c6195805e800f00b41958329001200ec1578849000a) (q (ReplayFast.packedGroup 5 0x542010c021031218ec4454021800200d200ec7530039005e00080031141005600080668023000400188b8801f000417c400d80020aba004c04700020204000803b0c720142003c0010101001630f800180220014695800106a60d44007800d01ce00240258305099e0bc42ba803100520b4c0638007093100266958015000100160008d2b06a6005c00680c500c200140278313062a336c0108008802b17f406280090abe016c25d83051b7e001401983f2801b003469583530001003600080531102010c58e803d001a0052021c053008600440274043809a293402180b880a7014c004801100b5014e008804a801f0d5c0004005800a003a021c0050d7101060028578807f00145884037800a01d2019c0051265001e0028d2c8003000400380328003001400082f10086031401b803d018e0172000c2f11bc2010c0008041000a147c01e80528003001400080c506460bc4021896d0a3e269c695859b00d2072c0f88639000a031401f808b0e7101a60028001018a0c8c01b83610a11019e00188b680c30014035405b818a00140358225081e038a02cc0050c2100ae17a802a80a3062402d404f800a149a025c0050449011e002806080670bcc0b68de1006500f62b18008807718e445f40398c76032c4654035910e020c0334021809e041a00fc12f0faa029445c401b88f612241ef87f6801f003c06e822304522992007c0dd1442087450c400d86aa04d2004c2f10042151c0068567000a34fc004854702fa13bc00f80c5072a003c5af806f035200042d78086801b00842a38149018e1584006809b013e0274048801705e6006c304860b096e120c0b5803480370bcc0108547029200342b08091002e0014178801b018e00240628395001e069c01c81fd1b6a048c01d403988b612e4025805080430014004803c80230bc402140098172002408082d3000a031403480e2801303bc1788005107a191406280b900b203f40b48069000a0c040fb80390012182430581790041002600280690c8a02e402c80fd02d20bcc1808021078e0aec0118011001100860628bcf05e6011c0388491004101c60e08499000e207a02cc005072a01a40628005033e038a023c047011a016409d80711611011e04780930276011a049c16f04122c6a047cbaf02762c2a046c21d04221c8202ccbad04162eaa010c0590041022e5698052810f32ac5ac40858b0a01ea009c553002500ee39e803b02e9020e0018886810323040368d6c80ff000c455407d80061f52036c0031181016e00181d6809f102c38a404980da05ec0c188b8803f007c024804f0081012602488bf009e075a024c63713ce) (ReplayFast.packedGroup 4 0x116401683a100261b7465d85cd0bda01640b080850051004e011843508b200b43728cb5076600a45fa84a1006d003e009801f005e006c00e800e805f00bc004401f803e03141b68189007e1d5c00e8054807f0c7c022402f99920f8200fc0470012006c01740018002007a01ec00100f900ee00080568073000424b403380021412018c001045500b600087588053000445d4025800222aa010c00110e5006e000806280170084000861f0052000430f8121000200540038523038a0044439800b08c62404000848b0016001c008801510e60abc00480450c62110c0ac8909079600fc012872700ca006c63840218002187c090800b10e61dac15782ed11e60bd401080070bc218c40048045121200b40ac851d08d6173402c808900f500b6225807905da0714389802d058a07d402f402b80023572008c00100220122003c047000d004e00480010026011c0364013804600040018031002a00ac0098039086900ae664863b0021004e31d82fb0002000c3ac802b0ad216042be858500ee00cc00980588057000400187591b9601fc1d0807b0e4a0164020848d0b9a119c36e8c8519a21c8c0b5811f017e020c50188bb019200aa01ac04506460312018c04700021d1c01840338002000c45d4031800622c2014c2f5004100560238001002a))) (q (ReplayFast.packedGroup 2 0x1c002c63b0009000e3188003005600ea007c03300e600d4018400b801a011c01e40058012003c002800302f6332400540058bd6002400280151992008c3928727002210d42b48019005100166e5800900360012007c009001e0014664800b002205ec01285e1024e004c00a801b99921a7a009c023086a) (q (ReplayFast.packedGroup 1 0x1c00180328003000400380050e8e0032000c0110016003c0628007030e002431d8cc9000202e400581810042192c00b803904fa009c5b64011801e) (ReplayFast.packedGroup 0 0x100e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20357 : (runProg 6 (evenMask 217) (s20357,get4 s20357 0) p20357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h86 h88 h90 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20357 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4825,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1090 u86 86),Z5978,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1972,(R (R Z7506 u40 40) u88 88),Z1972,Z1972⟩,(R u109 Z3145 109)⟩,⟨⟨Z189,(R (R Z5073 u78 78) u86 86),Z189,Z189⟩,⟨Z1206,Z6338,Z1206,Z1206⟩,(R u107 Z2233 107),Z3506⟩,⟨⟨Z392,Z5270,Z392,Z392⟩,⟨Z1477,(R Z6742 u40 40),Z1477,Z1477⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z5539 u124 124),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1624,(R Z6978 u88 88),Z1624,Z1624⟩,Z2818,(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4906 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z6054 u88 88),Z1108,Z1108⟩,⟨Z2015,(R Z7571 u88 88),Z2015,Z2015⟩,Z3252⟩,⟨⟨Z247,(R Z5105 u78 78),Z247,Z247⟩,⟨Z1226,(R Z6404 u88 88),Z1226,Z1226⟩,(R u109 Z2315 109),Z3559⟩,⟨⟨(R u90 Z501 90),Z5336,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1522,Z6815,Z1522,Z1522⟩,Z2646,Z3858⟩,⟨⟨Z883,Z5664,Z883,Z883⟩,⟨Z1742,(R Z7139 u40 40),Z1742,Z1742⟩,Z2844,Z4562⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4938,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,Z6150,Z1155,Z1155⟩,⟨Z2082,(R (R Z7654 u40 40) u88 88),Z2082,Z2082⟩,Z3318⟩,⟨⟨Z309,(R (R Z5154 u78 78) u124 124),Z309,Z309⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z6480 u88 88),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3639⟩,⟨⟨(R u92 Z611 92),Z5381,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1587,(R Z6870 u40 40),Z1587,Z1587⟩,(R u49 Z2694 49),Z4012⟩,⟨⟨Z986,Z5719,Z986,Z986⟩,⟨Z1841,Z7402,Z1841,Z1841⟩,(R (R Z2892 u88 88) u128 128),Z4734⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5018 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,Z6298,Z1188,Z1188⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7779,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3415⟩,⟨⟨Z350,(R Z5208 u86 86),Z350,Z350⟩,⟨(R u92 Z1395 92),Z6588,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u49 Z2525 49),Z3710⟩,⟨⟨(R u16 Z729 16),(R Z5456 u86 86),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1607,Z6942,Z1607,Z1607⟩,(R u126 Z2771 126),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u92 Z1023 92),(R Z5776 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1886,(R Z7431 u88 88),Z1886,Z1886⟩,(R u43 Z3009 43),(R Z4769 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,Z5998,Z1096,Z1096⟩,⟨Z1982,Z7532,Z1982,Z1982⟩,(R u126 Z3189 126)⟩,⟨⟨Z193,(R Z5084 u78 78),Z193,Z193⟩,⟨Z1210,(R Z6356 u88 88),Z1210,Z1210⟩,(R u107 Z2238 107),Z3525⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5276,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1488,(R Z6781 u88 88),Z1488,Z1488⟩,(R u49 Z2588 49),Z3813⟩,⟨⟨(R u48 (R u16 Z793 16) 48),Z5545,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨(R u64 Z1634 64),Z7004,(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2823,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4917 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,Z6072,Z1112,Z1112⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z7576 u88 88),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,(R Z3261 u128 128)⟩,⟨⟨Z268,(R Z5127 u78 78),Z268,Z268⟩,⟨(R Z1279 u26 26),Z6418,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2321 109),Z3575⟩,⟨⟨(R u43 Z532 43),Z5362,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u126 (R u90 Z1552 90) 126),(R Z6824 u88 88),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,Z2651,Z3866⟩,⟨⟨(R Z908 u26 26),(R Z5669 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1778,Z7167,Z1778,Z1778⟩,(R u64 Z2851 64),Z4576⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4956 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1159,Z6178,Z1159,Z1159⟩,⟨Z2091,(R Z7658 u88 88),Z2091,Z2091⟩,Z3324⟩,⟨⟨Z328,(R Z5179 u78 78),Z328,Z328⟩,⟨(R u92 (R u90 Z1349 90) 92),Z6504,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u113 Z2506 113),Z3671⟩,⟨⟨(R u45 Z634 45),Z5404,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,Z6892,Z1591,Z1591⟩,(R u113 Z2718 113),Z4082⟩,⟨⟨Z992,Z5754,Z992,Z992⟩,⟨(R (R Z1862 u40 40) u44 44),Z7414,(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,(R u113 Z2934 113),Z4750⟩⟩,⟨⟨⟨Z163,Z5053,Z163,Z163⟩,⟨Z1192,Z6306,Z1192,Z1192⟩,⟨(R (R Z2177 u44 44) u46 46),Z7787,(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,Z3463⟩,⟨⟨(R u16 Z355 16),(R Z5218 u86 86),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z6624,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,(R u49 Z2530 49),Z3719⟩,⟨⟨Z767,(R Z5467 u86 86),Z767,Z767⟩,⟨Z1612,Z6954,Z1612,Z1612⟩,Z2787,Z4212⟩,⟨⟨(R u92 Z1030 92),(R Z5787 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1890,(R Z7455 u40 40),Z1890,Z1890⟩,(R u107 Z3042 107),Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,Z6014,Z1100,Z1100⟩,⟨Z1988,Z7536,Z1988,Z1988⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u1 Z206 1),(R (R Z5090 u78 78) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,Z6374,Z1215,Z1215⟩,(R u107 Z2272 107),Z3545⟩,⟨⟨Z455,Z5299,Z455,Z455⟩,⟨Z1503,(R Z6794 u88 88),Z1503,Z1503⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5563 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 (R u16 Z1645 16) 64),Z7069,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,Z2833,Z4514⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4922 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z6112,Z1119,Z1119⟩,⟨Z2044,Z7600,Z2044,Z2044⟩,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z286,(R Z5138 u78 78),Z286,Z286⟩,⟨(R u90 Z1287 90),Z6434,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2325 109),Z3602⟩,⟨⟨(R u107 Z548 107),Z5367,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,(R Z6850 u40 40),Z1575,Z1575⟩,Z2673,Z3882⟩,⟨⟨Z941,(R Z5706 u124 124),Z941,Z941⟩,⟨Z1782,Z7206,Z1782,Z1782⟩,Z2867,(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4976 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,Z6198,Z1164,Z1164⟩,⟨(R Z2099 u112 112),(R Z7668 u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z3351⟩,⟨⟨Z335,(R Z5189 u78 78),Z335,Z335⟩,⟨Z1371,Z6570,Z1371,Z1371⟩,(R u113 Z2513 113),Z3677⟩,⟨⟨(R u109 Z663 109),(R Z5416 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,Z6904,Z1599,Z1599⟩,Z2731,(R Z4124 u78 78)⟩,⟨⟨Z999,Z5761,Z999,Z999⟩,⟨Z1875,Z7419,Z1875,Z1875⟩,(R Z2970 u26 26),(R Z4754 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5062 u78 78),Z178,Z178⟩,⟨(R Z1196 u88 88),Z6320,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u43 Z2224 43),(R Z7818 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3493⟩,⟨⟨(R u16 Z361 16),Z5247,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z6682,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨(R Z775 u80 80),(R Z5480 u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1616,Z6964,Z1616,Z1616⟩,Z2806,(R Z4244 u124 124)⟩,⟨⟨Z1044,(R Z5861 u124 124),Z1044,Z1044⟩,⟨(R u109 Z1924 109),Z7459,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u45 Z3121 45),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4900,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z6042,Z1104,Z1104⟩,⟨Z1993,(R Z7555 u40 40),Z1993,Z1993⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z5096 u78 78) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1222,Z6386,Z1222,Z1222⟩,(R u45 Z2311 45),Z3551⟩,⟨⟨(R Z484 u26 26),(R Z5311 u124 124),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,(R Z6806 u88 88),Z1516,Z1516⟩,(R u113 Z2617 113),Z3847⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5653,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7091,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2839,Z4554⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4933,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1151,Z6126,Z1151,Z1151⟩,⟨Z2076,(R Z7612 u40 40),Z2076,Z2076⟩,(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5149 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z6460 u88 88),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u126 (R u109 Z2361 109) 126),Z3620⟩,⟨⟨Z565,Z5375,Z565,Z565⟩,⟨Z1582,(R Z6857 u40 40),Z1582,Z1582⟩,(R Z2679 u124 124),Z3984⟩,⟨⟨Z980,Z5711,Z980,Z980⟩,⟨(R u107 Z1815 107),Z7239,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2888 u88 88) u128 128),Z4672⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5013,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,Z6214,Z1172,Z1172⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7772,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3376⟩,⟨⟨Z346,Z5198,Z346,Z346⟩,⟨(R Z1385 u28 28),Z6582,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2521 113),Z3684⟩,⟨⟨(R u16 Z683 16),(R Z5443 u86 86),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1603,(R Z6934 u88 88),Z1603,Z1603⟩,(R Z2756 u62 62),(R Z4150 u78 78)⟩,⟨⟨Z1008,Z5768,Z1008,Z1008⟩,⟨Z1882,(R Z7427 u88 88),Z1882,Z1882⟩,(R u126 Z2989 126),(R Z4764 u78 78)⟩⟩,⟨⟨⟨Z185,(R Z5067 u78 78),Z185,Z185⟩,⟨Z1202,Z6330,Z1202,Z1202⟩,(R u107 Z2228 107),Z3500⟩,⟨⟨(R u16 Z370 16),Z5258,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R u92 Z1464 92) u124 124),Z6722,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,(R u113 Z2554 113),Z3773⟩,⟨⟨(R u16 Z780 16),(R Z5505 u86 86),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1620,(R Z6973 u88 88),Z1620,Z1620⟩,Z2811,Z4276⟩,⟨⟨Z1082,Z5970,Z1082,Z1082⟩,⟨Z1962,Z7492,Z1962,Z1962⟩,(R u126 (R u109 Z3137 109) 126),(R Z4812 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1091 u86 86),(R Z5984 u88 88),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1973,(R Z7507 u88 88),Z1973,Z1973⟩,(R u109 Z3147 109)⟩,⟨⟨Z190,(R Z5074 u78 78),Z190,Z190⟩,⟨Z1207,Z6342,Z1207,Z1207⟩,(R u107 Z2234 107),Z3517⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5271,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1478,(R Z6758 u40 40),Z1478,Z1478⟩,Z2575,Z3800⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z5542,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1625,(R Z6980 u88 88),Z1625,Z1625⟩,Z2820,(R Z4355 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4910 u78 78),Z35,Z35⟩,⟨Z1109,(R Z6056 u88 88),Z1109,Z1109⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R Z7572 u40 40) u88 88),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,Z3255⟩,⟨⟨Z261,(R Z5111 u78 78),Z261,Z261⟩,⟨Z1227,Z6406,Z1227,Z1227⟩,(R u109 Z2316 109),Z3560⟩,⟨⟨(R Z507 u78 78),(R Z5337 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1527,(R Z6820 u88 88),Z1527,Z1527⟩,Z2648,Z3859⟩,⟨⟨(R Z904 u26 26),Z5665,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1754,Z7140,Z1754,Z1754⟩,(R u64 Z2845 64),Z4564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4943,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1156,Z6158,Z1156,Z1156⟩,⟨Z2085,(R Z7655 u88 88),Z2085,Z2085⟩,Z3319⟩,⟨⟨Z316,(R Z5156 u78 78),Z316,Z316⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z6484 u88 88),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,(R u49 Z2495 49),Z3652⟩,⟨⟨(R Z613 u80 80),Z5382,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1588,(R Z6871 u40 40),Z1588,Z1588⟩,(R u113 Z2708 113),(R Z4052 u78 78)⟩,⟨⟨Z988,(R Z5747 u124 124),Z988,Z988⟩,⟨Z1853,(R Z7405 u40 40),Z1853,Z1853⟩,(R u49 Z2902 49),Z4741⟩⟩,⟨⟨⟨Z139,Z5020,Z139,Z139⟩,⟨Z1189,Z6300,Z1189,Z1189⟩,⟨Z2155,(R Z7782 u40 40),Z2155,Z2155⟩,Z3417⟩,⟨⟨Z351,(R Z5212 u86 86),Z351,Z351⟩,⟨Z1403,Z6594,Z1403,Z1403⟩,(R u49 Z2526 49),Z3712⟩,⟨⟨(R u16 Z732 16),(R Z5464 u86 86),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1608,Z6944,Z1608,Z1608⟩,(R u126 Z2774 126),(R Z4188 u78 78)⟩,⟨⟨(R u92 Z1024 92),Z5778,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1887,(R Z7432 u88 88),Z1887,Z1887⟩,(R u43 Z3018 43),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4865 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1097,Z6002,Z1097,Z1097⟩,⟨Z1983,(R Z7533 u40 40),Z1983,Z1983⟩,(R u126 Z3201 126)⟩,⟨⟨Z194,(R (R Z5085 u78 78) u124 124),Z194,Z194⟩,⟨Z1211,Z6358,Z1211,Z1211⟩,(R u107 Z2239 107),Z3527⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5279,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1490,Z6784,Z1490,Z1490⟩,(R u113 Z2602 113),Z3816⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z5547,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u64 (R u16 Z1635 16) 64),Z7005,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,Z2828,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4918 u78 78) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,Z6088,Z1113,Z1113⟩,⟨Z2028,Z7597,Z2028,Z2028⟩,(R Z3262 u128 128)⟩,⟨⟨Z270,(R Z5128 u78 78),Z270,Z270⟩,⟨(R u90 Z1281 90),Z6420,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u109 Z2322 109),Z3589⟩,⟨⟨(R u107 Z542 107),Z5364,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u126 (R u90 Z1558 90) 126),(R Z6826 u88 88),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,Z2652,Z3868⟩,⟨⟨(R u90 Z923 90),Z5671,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1779,Z7189,Z1779,Z1779⟩,Z2853,(R Z4577 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4963 u86 86) u124 124),Z88,Z88⟩,⟨Z1160,Z6182,Z1160,Z1160⟩,⟨Z2094,(R Z7660 u88 88),Z2094,Z2094⟩,Z3325⟩,⟨⟨Z331,(R (R Z5180 u78 78) u124 124),Z331,Z331⟩,⟨(R u90 Z1353 90),Z6514,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2507 113),Z3672⟩,⟨⟨(R u109 Z657 109),(R Z5405 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1592,Z6898,Z1592,Z1592⟩,(R u113 Z2720 113),Z4084⟩,⟨⟨Z993,Z5757,Z993,Z993⟩,⟨(R (R Z1863 u40 40) u44 44),Z7416,(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,Z2942,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z164,(R Z5055 u124 124),Z164,Z164⟩,⟨Z1193,Z6314,Z1193,Z1193⟩,⟨(R (R Z2178 u44 44) u46 46),Z7788,(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,Z3488⟩,⟨⟨Z356,(R (R Z5219 u86 86) u124 124),Z356,Z356⟩,⟨(R u92 (R u90 Z1441 90) 92),Z6634,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,(R u49 Z2531 49),Z3721⟩,⟨⟨(R Z772 u80 80),(R Z5469 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1613,Z6956,Z1613,Z1613⟩,Z2795,Z4214⟩,⟨⟨Z1031,(R Z5847 u124 124),Z1031,Z1031⟩,⟨(R u45 Z1892 45),Z7456,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3044 107),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4891 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z6018,Z1101,Z1101⟩,⟨Z1989,Z7537,Z1989,Z1989⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5091 u78 78) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,(R Z6378 u40 40),Z1216,Z1216⟩,(R u107 Z2277 107),Z3546⟩,⟨⟨Z477,(R Z5300 u124 124),Z477,Z477⟩,⟨Z1506,Z6797,Z1506,Z1506⟩,(R u113 Z2612 113),Z3825⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5581 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1652 92),(R Z7070 u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,Z2834,Z4516⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z6114,Z1148,Z1148⟩,⟨Z2046,Z7601,Z2046,Z2046⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5145 u78 78) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1293,Z6442,Z1293,Z1293⟩,(R u109 Z2326 109),Z3603⟩,⟨⟨(R u107 Z551 107),(R Z5370 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z6851,Z1576,Z1576⟩,(R Z2675 u124 124),Z3883⟩,⟨⟨Z958,Z5708,Z958,Z958⟩,⟨Z1784,(R Z7215 u88 88),Z1784,Z1784⟩,Z2869,Z4586⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4978,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1166,Z6202,Z1166,Z1166⟩,⟨(R Z2100 u112 112),(R (R Z7673 u40 40) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z3357⟩,⟨⟨Z336,(R (R Z5191 u78 78) u124 124),Z336,Z336⟩,⟨Z1372,Z6572,Z1372,Z1372⟩,(R u113 Z2516 113),Z3680⟩,⟨⟨(R u109 Z664 109),(R Z5420 u86 86),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1600,(R Z6905 u88 88),Z1600,Z1600⟩,Z2734,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z1001,Z5764,Z1001,Z1001⟩,⟨Z1876,(R Z7423 u88 88),Z1876,Z1876⟩,(R (R Z2971 u26 26) u62 62),(R Z4757 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z5063 u78 78),Z179,Z179⟩,⟨(R Z1197 u88 88),Z6322,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R (R u43 Z2225 43) u44 44) u47 47),Z3495⟩,⟨⟨(R u16 Z364 16),Z5248,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z6694,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,(R u113 Z2551 113),Z3763⟩,⟨⟨Z776,(R Z5482 u86 86),Z776,Z776⟩,⟨Z1617,Z6966,Z1617,Z1617⟩,Z2807,Z4252⟩,⟨⟨Z1063,(R Z5870 u124 124),Z1063,Z1063⟩,⟨(R u109 Z1925 109),Z7464,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u45 Z3124 45),(R Z4796 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4902 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z6044,Z1105,Z1105⟩,⟨Z1994,Z7561,Z1994,Z1994⟩,Z3211⟩,⟨⟨(R u65 Z232 65),(R (R Z5098 u78 78) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1223,Z6390,Z1223,Z1223⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3553⟩,⟨⟨(R u90 Z488 90),(R Z5317 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1517,Z6809,Z1517,Z1517⟩,Z2626,Z3848⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5660 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7098,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2840,Z4556⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4934 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,Z6134,Z1152,Z1152⟩,⟨Z2078,(R Z7636 u88 88),Z2078,Z2078⟩,(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5150 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z6464 u88 88),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u126 (R u109 Z2363 109) 126),Z3632⟩,⟨⟨(R u16 Z576 16),Z5376,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1583,Z6860,Z1583,Z1583⟩,(R Z2680 u124 124),(R Z3991 u86 86)⟩,⟨⟨Z983,Z5713,Z983,Z983⟩,⟨(R u107 Z1819 107),Z7261,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2889 u88 88),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5014,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1185,Z6218,Z1185,Z1185⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7773,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3378⟩,⟨⟨Z347,Z5199,Z347,Z347⟩,⟨(R u92 Z1388 92),Z6584,(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2522,Z3688⟩,⟨⟨(R u16 Z685 16),(R Z5444 u86 86),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1604,Z6937,Z1604,Z1604⟩,Z2757,(R Z4152 u78 78)⟩,⟨⟨(R u92 Z1017 92),(R Z5771 u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1883,(R (R Z7428 u40 40) u88 88),Z1883,Z1883⟩,(R u126 (R u90 Z2990 90) 126),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨Z186,(R Z5069 u78 78),Z186,Z186⟩,⟨Z1203,Z6332,Z1203,Z1203⟩,(R u107 Z2229 107),Z3501⟩,⟨⟨Z380,Z5267,Z380,Z380⟩,⟨Z1466,(R Z6725 u40 40),Z1466,Z1466⟩,(R u113 Z2555 113),Z3793⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R (R Z5507 u86 86) u124 124),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1621,(R Z6974 u88 88),Z1621,Z1621⟩,Z2812,(R Z4302 u124 124)⟩,⟨⟨Z1083,Z5972,Z1083,Z1083⟩,⟨(R (R Z1964 u40 40) u46 46),Z7493,(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,(R u126 (R u109 Z3139 109) 126),Z4816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1093 u86 86),Z5986,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1979,(R Z7509 u88 88),Z1979,Z1979⟩,(R u109 Z3150 109)⟩,⟨⟨Z191,(R Z5077 u78 78),Z191,Z191⟩,⟨Z1208,Z6344,Z1208,Z1208⟩,(R u107 Z2235 107),Z3519⟩,⟨⟨(R Z402 u88 88),Z5273,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1479,Z6779,Z1479,Z1479⟩,(R u49 Z2576 49),Z3810⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z5543,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1627,Z7002,Z1627,Z1627⟩,Z2821,Z4382⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4911 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z6066,Z1110,Z1110⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z7573 u88 88),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,(R Z3258 u128 128)⟩,⟨⟨Z263,(R (R Z5112 u78 78) u124 124),Z263,Z263⟩,⟨(R Z1275 u26 26),Z6414,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u109 Z2317 109),Z3561⟩,⟨⟨(R u43 Z522 43),Z5339,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1540 u26 26),(R Z6821 u88 88),(R Z1540 u26 26),(R Z1540 u26 26)⟩,Z2649,Z3860⟩,⟨⟨Z906,Z5666,Z906,Z906⟩,⟨Z1755,Z7141,Z1755,Z1755⟩,Z2847,Z4566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4948,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1157,Z6162,Z1157,Z1157⟩,⟨Z2087,(R Z7656 u88 88),Z2087,Z2087⟩,Z3320⟩,⟨⟨Z320,(R (R Z5169 u78 78) u124 124),Z320,Z320⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z6488 u88 88),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u49 Z2499 49),Z3653⟩,⟨⟨Z618,Z5383,Z618,Z618⟩,⟨Z1589,(R Z6872 u40 40),Z1589,Z1589⟩,(R u113 Z2713 113),Z4056⟩,⟨⟨Z989,Z5749,Z989,Z989⟩,⟨(R (R Z1858 u40 40) u44 44),Z7406,(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,(R u113 Z2921 113),Z4747⟩⟩,⟨⟨⟨Z141,Z5028,Z141,Z141⟩,⟨Z1190,(R Z6302 u88 88),Z1190,Z1190⟩,⟨Z2175,(R Z7783 u40 40),Z2175,Z2175⟩,Z3418⟩,⟨⟨Z352,(R Z5213 u86 86),Z352,Z352⟩,⟨Z1404,Z6610,Z1404,Z1404⟩,(R u49 Z2528 49),Z3716⟩,⟨⟨(R Z750 u47 47),(R Z5465 u86 86),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1609,(R Z6947 u88 88),Z1609,Z1609⟩,(R u126 Z2777 126),(R Z4196 u86 86)⟩,⟨⟨Z1025,(R Z5783 u124 124),Z1025,Z1025⟩,⟨Z1888,Z7453,Z1888,Z1888⟩,(R u107 Z3037 107),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4867,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,Z6010,Z1098,Z1098⟩,⟨Z1984,Z7534,Z1984,Z1984⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z195 1),(R Z5087 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1212,Z6366,Z1212,Z1212⟩,(R u107 Z2240 107),Z3533⟩,⟨⟨(R u1 Z414 1),Z5284,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,(R Z6787 u40 40),Z1494,Z1494⟩,(R u113 Z2603 113),Z3817⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z5548 u124 124),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R u16 Z1639 16),Z7006,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z2830,Z4476⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4920 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6102,Z1114,Z1114⟩,⟨Z2032,Z7598,Z2032,Z2032⟩,Z3263⟩,⟨⟨Z273,(R Z5134 u78 78),Z273,Z273⟩,⟨(R u90 Z1284 90),Z6422,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u109 Z2323 109),Z3591⟩,⟨⟨(R u107 Z545 107),Z5365,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R Z6833 u40 40),Z1572,Z1572⟩,Z2661,Z3875⟩,⟨⟨(R Z932 u86 86),(R Z5702 u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1780,(R Z7190 u88 88),Z1780,Z1780⟩,(R u64 Z2855 64),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4965 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R Z6188 u88 88),Z1161,Z1161⟩,⟨(R Z2096 u112 112),(R Z7663 u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z3326⟩,⟨⟨Z333,(R Z5182 u78 78),Z333,Z333⟩,⟨(R u90 Z1358 90),Z6518,(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u113 Z2509 113),Z3674⟩,⟨⟨(R u109 Z659 109),(R Z5412 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1594,Z6902,Z1594,Z1594⟩,(R u113 Z2725 113),(R Z4112 u124 124)⟩,⟨⟨Z995,(R Z5758 u124 124),Z995,Z995⟩,⟨Z1869,(R Z7417 u40 40),Z1869,Z1869⟩,Z2946,(R Z4752 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z5057 u78 78),Z172,Z172⟩,⟨Z1194,Z6316,Z1194,Z1194⟩,⟨Z2204,Z7791,Z2204,Z2204⟩,Z3489⟩,⟨⟨(R u16 Z358 16),(R Z5221 u86 86),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z6638,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨(R Z773 u80 80),(R (R Z5470 u86 86) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1614,(R Z6959 u88 88),Z1614,Z1614⟩,Z2797,Z4216⟩,⟨⟨(R u92 Z1035 92),(R Z5857 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u45 Z1904 45),Z7457,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u64 Z3063 64),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4893,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,Z6022,Z1102,Z1102⟩,⟨Z1990,Z7547,Z1990,Z1990⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R u65 Z225 65),(R (R Z5092 u78 78) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1218,Z6382,Z1218,Z1218⟩,(R u45 Z2307 45),Z3547⟩,⟨⟨(R Z480 u26 26),(R Z5307 u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1507,(R Z6800 u40 40),Z1507,Z1507⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5583,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z7073,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,Z2835,(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4927,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,Z6118,Z1149,Z1149⟩,⟨Z2047,Z7602,Z2047,Z2047⟩,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R Z295 u78 78),(R Z5147 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1306,(R Z6452 u88 88),Z1306,Z1306⟩,(R u109 Z2327 109),Z3610⟩,⟨⟨(R u107 Z556 107),Z5373,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z6852,Z1578,Z1578⟩,(R Z2676 u124 124),(R Z3978 u78 78)⟩,⟨⟨Z959,Z5709,Z959,Z959⟩,⟨(R u43 Z1789 43),Z7218,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2872,Z4588⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z6204,Z1167,Z1167⟩,⟨(R Z2101 u112 112),Z7698,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z3373⟩,⟨⟨Z340,Z5194,Z340,Z340⟩,⟨Z1373,Z6574,Z1373,Z1373⟩,(R u113 Z2518 113),Z3682⟩,⟨⟨(R Z665 u78 78),(R Z5421 u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1601,Z6908,Z1601,Z1601⟩,Z2750,(R Z4136 u78 78)⟩,⟨⟨Z1002,(R Z5765 u124 124),Z1002,Z1002⟩,⟨Z1879,(R Z7425 u88 88),Z1879,Z1879⟩,(R u126 Z2978 126),(R Z4758 u78 78)⟩⟩,⟨⟨⟨Z182,(R Z5064 u78 78),Z182,Z182⟩,⟨(R Z1198 u88 88),(R Z6326 u40 40),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u107 Z2226 107),Z3496⟩,⟨⟨Z365,Z5254,Z365,Z365⟩,⟨(R u92 (R u90 Z1453 90) 92),Z6717,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,(R u113 Z2552 113),Z3765⟩,⟨⟨(R u16 Z778 16),(R Z5487 u86 86),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1618,Z6967,Z1618,Z1618⟩,Z2809,Z4258⟩,⟨⟨Z1064,Z5958,Z1064,Z1064⟩,⟨Z1939,(R Z7474 u40 40),Z1939,Z1939⟩,(R u45 Z3125 45),Z4798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4904 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,Z6050,Z1106,Z1106⟩,⟨Z1996,(R Z7567 u88 88),Z1996,Z1996⟩,(R u64 Z3220 64)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5099 u78 78) u86 86) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1224,Z6396,Z1224,Z1224⟩,(R u109 Z2313 109),Z3555⟩,⟨⟨(R u90 Z499 90),Z5328,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1519,Z6810,Z1519,Z1519⟩,Z2628,Z3849⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5662,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7109 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2841,Z4558⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4936,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1153,Z6138,Z1153,Z1153⟩,⟨Z2079,(R Z7652 u88 88),Z2079,Z2079⟩,(R u64 (R u48 Z3284 48) 64)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5151 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z6472 u40 40) u88 88),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3633⟩,⟨⟨(R u92 Z599 92),Z5378,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1584,(R Z6863 u40 40),Z1584,Z1584⟩,Z2681,Z3996⟩,⟨⟨Z984,(R Z5714 u124 124),Z984,Z984⟩,⟨(R u107 Z1828 107),Z7398,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2890 u88 88) u128 128),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5015,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,Z6294,Z1186,Z1186⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7776 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3380⟩,⟨⟨Z348,Z5204,Z348,Z348⟩,⟨(R u92 Z1391 92),Z6585,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u49 Z2523 49),Z3707⟩,⟨⟨Z688,(R (R Z5451 u86 86) u124 124),Z688,Z688⟩,⟨Z1605,Z6939,Z1605,Z1605⟩,(R u126 Z2762 126),(R Z4164 u78 78)⟩,⟨⟨Z1018,Z5773,Z1018,Z1018⟩,⟨Z1884,(R Z7429 u88 88),Z1884,Z1884⟩,(R u126 (R u90 Z2991 90) 126),(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z187,(R (R Z5070 u78 78) u124 124),Z187,Z187⟩,⟨Z1204,Z6334,Z1204,Z1204⟩,(R u107 Z2230 107),Z3503⟩,⟨⟨Z383,Z5268,Z383,Z383⟩,⟨Z1467,Z6726,Z1467,Z1467⟩,(R u113 Z2556 113),Z3794⟩,⟨⟨(R u16 Z783 16),Z5521,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1622,(R Z6975 u88 88),Z1622,Z1622⟩,Z2815,(R Z4304 u124 124)⟩,⟨⟨Z1084,Z5974,Z1084,Z1084⟩,⟨(R (R Z1965 u40 40) u46 46),(R Z7503 u88 88),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,(R u126 (R u109 Z3141 109) 126),Z4822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1094,Z5994,Z1094,Z1094⟩,⟨Z1981,Z7531,Z1981,Z1981⟩,(R u109 Z3151 109)⟩,⟨⟨Z192,(R Z5078 u78 78),Z192,Z192⟩,⟨Z1209,Z6350,Z1209,Z1209⟩,(R u107 Z2237 107),Z3521⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5274 u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1487,Z6780,Z1487,Z1487⟩,(R u49 Z2579 49),Z3811⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z5544,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨(R u16 Z1633 16),(R Z7003 u40 40),(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2822,Z4384⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z6068,Z1111,Z1111⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z7574 u88 88),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,(R Z3260 u128 128)⟩,⟨⟨Z267,(R Z5114 u78 78),Z267,Z267⟩,⟨(R Z1278 u26 26),Z6416,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2320 109),Z3572⟩,⟨⟨(R u43 Z531 43),Z5354,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u126 Z1549 126),(R (R Z6823 u40 40) u88 88),(R u126 Z1549 126),(R u126 Z1549 126)⟩,Z2650,Z3861⟩,⟨⟨(R Z907 u26 26),Z5668,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1756,Z7142,Z1756,Z1756⟩,(R u64 Z2849 64),Z4568⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4949 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z6174,Z1158,Z1158⟩,⟨Z2088,(R Z7657 u88 88),Z2088,Z2088⟩,Z3322⟩,⟨⟨Z321,(R Z5171 u78 78),Z321,Z321⟩,⟨(R u92 (R u90 Z1348 90) 92),Z6498,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u49 Z2505 49),Z3654⟩,⟨⟨(R u45 Z628 45),Z5389,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1590,Z6887,Z1590,Z1590⟩,(R u113 Z2714 113),Z4068⟩,⟨⟨Z990,(R Z5751 u124 124),Z990,Z990⟩,⟨(R (R Z1859 u40 40) u44 44),(R Z7411 u88 88),(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,(R u113 Z2928 113),(R Z4748 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z5051 u124 124),Z162,Z162⟩,⟨Z1191,(R Z6304 u88 88),Z1191,Z1191⟩,⟨(R (R Z2176 u44 44) u46 46),(R Z7784 u40 40),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,Z3452⟩,⟨⟨Z353,(R Z5214 u86 86),Z353,Z353⟩,⟨Z1412,Z6616,Z1412,Z1412⟩,(R u49 Z2529 49),Z3718⟩,⟨⟨Z764,(R Z5466 u86 86),Z764,Z764⟩,⟨Z1611,Z6950,Z1611,Z1611⟩,(R Z2783 u86 86),Z4200⟩,⟨⟨(R u92 Z1029 92),Z5785,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1889,Z7454,Z1889,Z1889⟩,(R u107 Z3041 107),(R Z4781 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4880 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,Z6012,Z1099,Z1099⟩,⟨Z1985,Z7535,Z1985,Z1985⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z5088 u78 78) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1213,Z6370,Z1213,Z1213⟩,(R u107 Z2241 107),Z3543⟩,⟨⟨(R u1 Z420 1),Z5297,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1497,Z6788,Z1497,Z1497⟩,(R u113 Z2604 113),Z3821⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z5550,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R u64 (R u16 Z1641 16) 64),Z7007,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,Z2831,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4921,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z6110,Z1115,Z1115⟩,⟨Z2043,(R Z7599 u40 40),Z2043,Z2043⟩,(R u64 Z3269 64)⟩,⟨⟨Z277,(R (R Z5135 u78 78) u124 124),Z277,Z277⟩,⟨(R u90 Z1286 90),Z6430,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2324 109),Z3598⟩,⟨⟨(R u107 Z547 107),Z5366,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,Z6849,Z1573,Z1573⟩,Z2667,Z3881⟩,⟨⟨Z936,Z5704,Z936,Z936⟩,⟨Z1781,Z7193,Z1781,Z1781⟩,(R u64 Z2858 64),(R Z4579 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4975,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,Z6190,Z1163,Z1163⟩,⟨(R Z2097 u112 112),(R (R Z7667 u40 40) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3328⟩,⟨⟨Z334,(R (R Z5187 u78 78) u124 124),Z334,Z334⟩,⟨Z1360,Z6526,Z1360,Z1360⟩,(R u113 Z2511 113),Z3675⟩,⟨⟨(R u109 Z660 109),Z5414,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1596,Z6903,Z1596,Z1596⟩,(R u113 Z2726 113),Z4120⟩,⟨⟨Z996,Z5760,Z996,Z996⟩,⟨Z1873,Z7418,Z1873,Z1873⟩,(R (R Z2968 u26 26) u62 62),(R (R Z4753 u78 78) u86 86)⟩⟩,⟨⟨⟨Z173,(R (R Z5058 u78 78) u86 86),Z173,Z173⟩,⟨(R Z1195 u88 88),Z6318,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2206,Z7792,Z2206,Z2206⟩,Z3491⟩,⟨⟨Z359,(R Z5232 u124 124),Z359,Z359⟩,⟨(R u92 Z1445 92),Z6642,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u113 Z2549 113),Z3737⟩,⟨⟨(R Z774 u80 80),(R Z5472 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1615,Z6962,Z1615,Z1615⟩,Z2801,Z4228⟩,⟨⟨(R Z1038 u88 88),Z5859,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1918 109),Z7458,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z3076 u28 28) u44 44),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4898 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z6032,Z1103,Z1103⟩,⟨Z1991,(R Z7552 u40 40),Z1991,Z1991⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z5095 u78 78) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,Z6384,Z1221,Z1221⟩,(R u45 Z2309 45),Z3550⟩,⟨⟨(R Z483 u26 26),Z5309,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1515,Z6801,Z1515,Z1515⟩,(R u113 Z2616 113),Z3842⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5585 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7086,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2836,Z4552⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1150,(R Z6124 u88 88),Z1150,Z1150⟩,⟨Z2048,Z7603,Z2048,Z2048⟩,(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨(R Z296 u86 86),(R Z5148 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z6458 u88 88),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,(R u109 Z2328 109),Z3613⟩,⟨⟨(R u107 Z557 107),Z5374,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,Z6853,Z1579,Z1579⟩,(R Z2678 u124 124),(R Z3980 u78 78)⟩,⟨⟨Z969,Z5710,Z969,Z969⟩,⟨(R u43 Z1802 43),(R Z7229 u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2878,(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5012,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,Z6206,Z1168,Z1168⟩,⟨Z2102,Z7769,Z2102,Z2102⟩,Z3375⟩,⟨⟨Z343,Z5196,Z343,Z343⟩,⟨Z1378,(R Z6580 u40 40),Z1378,Z1378⟩,(R u113 Z2520 113),Z3683⟩,⟨⟨(R u16 Z682 16),(R Z5430 u86 86),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1602,Z6933,Z1602,Z1602⟩,(R Z2755 u62 62),(R Z4146 u78 78)⟩,⟨⟨Z1005,Z5767,Z1005,Z1005⟩,⟨Z1880,(R Z7426 u88 88),Z1880,Z1880⟩,(R u126 (R u90 Z2979 90) 126),(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z184,(R Z5065 u78 78),Z184,Z184⟩,⟨(R Z1199 u88 88),(R Z6328 u40 40),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u107 Z2227 107),Z3498⟩,⟨⟨(R u16 Z367 16),Z5257,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1456 92),(R Z6719 u88 88),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u113 Z2553 113),Z3771⟩,⟨⟨(R u16 Z779 16),(R (R Z5503 u86 86) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1619,Z6969,Z1619,Z1619⟩,Z2810,Z4274⟩,⟨⟨Z1065,Z5962,Z1065,Z1065⟩,⟨Z1943,(R Z7489 u88 88),Z1943,Z1943⟩,(R u126 (R u109 Z3134 109) 126),(R Z4803 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4905 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z6052,Z1107,Z1107⟩,⟨Z2012,(R Z7569 u88 88),Z2012,Z2012⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z239 65),(R (R Z5101 u78 78) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1225,(R Z6402 u88 88),Z1225,Z1225⟩,(R u109 Z2314 109),Z3557⟩,⟨⟨Z500,Z5330,Z500,Z500⟩,⟨Z1521,(R Z6812 u40 40),Z1521,Z1521⟩,Z2645,Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5663,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z7138,Z1731,Z1731⟩,(R u64 Z2842 64),Z4560⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4937 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,Z6142,Z1154,Z1154⟩,⟨Z2081,(R Z7653 u88 88),Z2081,Z2081⟩,Z3317⟩,⟨⟨Z300,(R Z5153 u78 78),Z300,Z300⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z6476 u88 88),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3637⟩,⟨⟨(R u92 Z605 92),(R Z5379 u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1585,(R Z6869 u40 40),Z1585,Z1585⟩,(R u49 Z2682 49),Z4010⟩,⟨⟨Z985,Z5716,Z985,Z985⟩,⟨Z1837,(R Z7399 u88 88),Z1837,Z1837⟩,(R (R Z2891 u88 88) u128 128),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5017,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z6296,Z1187,Z1187⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7778,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3382⟩,⟨⟨Z349,Z5207,Z349,Z349⟩,⟨(R u92 Z1394 92),Z6586,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u49 Z2524 49),Z3708⟩,⟨⟨(R Z696 u46 46),(R Z5453 u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1606,Z6941,Z1606,Z1606⟩,(R u126 Z2768 126),(R Z4176 u78 78)⟩,⟨⟨Z1019,Z5775,Z1019,Z1019⟩,⟨Z1885,(R Z7430 u88 88),Z1885,Z1885⟩,Z2999,Z4768⟩⟩,⟨⟨⟨Z188,(R Z5072 u78 78),Z188,Z188⟩,⟨Z1205,Z6336,Z1205,Z1205⟩,(R u107 Z2232 107),Z3505⟩,⟨⟨Z386,Z5269,Z386,Z386⟩,⟨Z1471,Z6739,Z1471,Z1471⟩,(R u113 Z2557 113),Z3795⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z5529 u124 124),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1623,(R Z6977 u88 88),Z1623,Z1623⟩,Z2817,(R Z4330 u86 86)⟩,⟨⟨(R Z1089 u86 86),Z5976,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R (R Z1967 u40 40) u46 46),(R Z7505 u88 88),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,(R u109 Z3143 109),(R Z4823 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20357 ok20357)
