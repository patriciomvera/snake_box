import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29030 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 64874167) (lf 3589) (lf 3589)) (node (lf 10069198377858070) (lf 23123259408) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16792832795812) (lf 27694505006) (lf 16792832795812) (lf 16792832795812)) (node (lf 15421267873936) (lf 12116654317604) (lf 15421267873936) (lf 15421267873936))) (node (node (lf 22720877191) (lf 198933) (lf 22720877191) (lf 22720877191)) (node (lf 31052357287) (lf 12527377345560) (lf 31052357287) (lf 31052357287)) (node (lf 8740173365) (lf 27430787136) (lf 8740173365) (lf 8740173365)) (lf 42523)) (node (node (lf 27824823947) (lf 222127) (lf 27824823947) (lf 27824823947)) (node (lf 23801973389) (lf 6766965536346142) (lf 23801973389) (lf 23801973389)) (node (lf 5840188786643076100) (lf 28374507582) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 120515)) (node (node (lf 24333593235) (lf 14594741413912) (lf 24333593235) (lf 24333593235)) (node (lf 25950510765) (lf 25813876776) (lf 25950510765) (lf 25950510765)) (node (lf 5984586550283110412) (lf 21513662484) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 25028547102796))) (node (node (node (lf 99979) (lf 66975475) (lf 99979) (lf 99979)) (node (lf 25946305169) (lf 13213498376208) (lf 25946305169) (lf 25946305169)) (node (lf 33065624726) (lf 27696077876) (lf 33065624726) (lf 33065624726)) (node (lf 8600134121530564) (lf 12941558052902) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 7048439728771718) (lf 217375) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14107824679) (lf 30104666136) (lf 14107824679) (lf 14107824679)) (node (lf 25819441324) (lf 27702369356) (lf 25819441324) (lf 25819441324)) (lf 8811378329097370)) (node (node (lf 6581131785) (lf 213327) (lf 6581131785) (lf 6581131785)) (node (lf 6589011495) (lf 6556821374921758) (lf 6589011495) (lf 6589011495)) (node (lf 8036632797480068) (lf 12937530994696) (lf 8036632797480068) (lf 8036632797480068)) (lf 62247653)) (node (node (lf 14433815) (lf 24201982004) (lf 14433815) (lf 14433815)) (node (lf 5514450355327091730) (lf 12392904812590) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 106063) (lf 12939141607444) (lf 106063) (lf 106063)) (lf 34288291503))) (node (node (node (lf 43324037) (lf 33354305) (lf 43324037) (lf 43324037)) (node (lf 91811) (lf 39860248) (lf 91811) (lf 91811)) (node (lf 7664325145) (lf 13218598649910) (lf 7664325145) (lf 7664325145)) (node (lf 108231) (lf 25249216568) (lf 108231) (lf 108231))) (node (node (lf 7118946179815563) (lf 203051) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31317118601) (lf 24204306460) (lf 31317118601) (lf 31317118601)) (node (lf 17062196767) (lf 55636052) (lf 17062196767) (lf 17062196767)) (lf 130783)) (node (node (lf 28093784719) (lf 212315) (lf 28093784719) (lf 28093784719)) (node (lf 8468057615) (lf 27690310686) (lf 8468057615) (lf 8468057615)) (node (lf 14114132489) (lf 14315162738700) (lf 14114132489) (lf 14114132489)) (lf 62771943)) (node (node (lf 9857679021583380) (lf 14595960645708) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8527424342803602) (lf 25814954048) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8389164117101710) (lf 12117486886954) (lf 8389164117101710) (lf 8389164117101710)) (lf 55889))) (node (node (node (lf 43851399) (lf 215971) (lf 43851399) (lf 43851399)) (node (lf 8034429471640226) (lf 45166616) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8202774059) (lf 8950049647657018) (lf 8202774059) (lf 8202774059)) (lf 31765065)) (node (node (lf 14041896524426) (lf 205113) (lf 14041896524426) (lf 14041896524426)) (node (lf 25144153739) (lf 24995984412) (lf 25144153739) (lf 25144153739)) (node (lf 17070641) (lf 28364587050) (lf 17070641) (lf 17070641)) (lf 54887)) (node (node (lf 39660179) (lf 218023) (lf 39660179) (lf 39660179)) (node (lf 16378903745702) (lf 6556272961281064) (lf 16378903745702) (lf 16378903745702)) (node (lf 104011) (lf 21512092686) (lf 104011) (lf 104011)) (lf 16042568028328)) (node (node (lf 41760403) (lf 6765864145661968) (lf 41760403) (lf 41760403)) (node (lf 15719492133) (lf 6767792317556782) (lf 15719492133) (lf 15719492133)) (node (lf 25469513) (lf 25274906680) (lf 25469513) (lf 25469513)) (lf 16271059509)))) (node (node (node (node (lf 9739) (lf 17487962426550) (lf 9739) (lf 9739)) (node (lf 21650812559) (lf 7048850952969232) (lf 21650812559) (lf 21650812559)) (node (lf 93751) (lf 34136980526) (lf 93751) (lf 93751)) (node (lf 108227) (lf 8597240898675748) (lf 108227) (lf 108227))) (node (node (lf 27015844485) (lf 214297) (lf 27015844485) (lf 27015844485)) (node (lf 8104385361822854) (lf 25004373016) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 11122667829094428) (lf 28504533056) (lf 11122667829094428) (lf 11122667829094428)) (lf 114397)) (node (node (lf 27829026447) (lf 206149) (lf 27829026447) (lf 27829026447)) (node (lf 31856089741) (lf 13217266434078) (lf 31856089741) (lf 31856089741)) (node (lf 30789702341) (lf 8172413332232200) (lf 30789702341) (lf 30789702341)) (lf 8530729332999330)) (node (node (lf 28628560517) (lf 24445217820) (lf 28628560517) (lf 28628560517)) (node (lf 25950510737) (lf 26887622696) (lf 25950510737) (lf 25950510737)) (node (lf 31864494789) (lf 16789066016788) (lf 31864494789) (lf 31864494789)) (lf 31871060140))) (node (node (node (lf 68101) (lf 65918651) (lf 68101) (lf 68101)) (node (lf 13215790084240) (lf 27418204176) (lf 13215790084240) (lf 13215790084240)) (node (lf 8739122741) (lf 30112006196) (lf 8739122741) (lf 8739122741)) (node (lf 8600133718083732) (lf 12255703884848) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 7084555) (lf 199973) (lf 7084555) (lf 7084555)) (node (lf 14107824677) (lf 21237873692) (lf 14107824677) (lf 14107824677)) (node (lf 17062723131) (lf 30118297676) (lf 17062723131) (lf 17062723131)) (lf 24422989)) (node (node (lf 9573450028423176) (lf 211285) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 8468586023) (lf 24469072926) (lf 8468586023) (lf 8468586023)) (node (lf 19172871) (lf 7331286930716680) (lf 19172871) (lf 19172871)) (lf 64346853)) (node (node (lf 48050839) (lf 15419383005238) (lf 48050839) (lf 48050839)) (node (lf 25146780339) (lf 14179611221038) (lf 25146780339) (lf 25146780339)) (node (lf 6020685853485732878) (lf 12939142133780) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17486886587566))) (node (node (node (lf 51714693) (lf 62049) (lf 51714693) (lf 51714693)) (node (lf 10280713976038404) (lf 6133646028722200) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 16257413673) (lf 27428165686) (lf 16257413673) (lf 16257413673)) (node (lf 126663) (lf 16248963387448) (lf 126663) (lf 126663))) (node (node (lf 9431338016052228) (lf 201009) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 12117354301576) (lf 88092) (lf 12117354301576) (lf 12117354301576)) (node (lf 17062190623) (lf 34150087776) (lf 17062190623) (lf 17062190623)) (lf 30257029793)) (node (node (lf 23798817421) (lf 215393) (lf 23798817421) (lf 23798817421)) (node (lf 5444222897855679502) (lf 30106239006) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 5912387943877871624) (lf 12938067865612) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 62770887)) (node (node (lf 21649239689) (lf 54101582) (lf 21649239689) (lf 21649239689)) (node (lf 7664330261) (lf 52516936) (lf 7664330261) (lf 7664330261)) (node (lf 10892384785) (lf 22858988586) (lf 10892384785) (lf 10892384785)) (lf 27566641))) (node (node (node (lf 6977933276680327) (lf 206089) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 85543) (lf 11977621527576) (lf 85543) (lf 85543)) (node (lf 25416263339) (lf 14181208202298) (lf 25416263339) (lf 25416263339)) (lf 56994505)) (node (node (lf 6316368399) (lf 198973) (lf 6316368399) (lf 6316368399)) (node (lf 8245948290520738) (lf 14594320924700) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 25953394848) (lf 14523744937002) (lf 25953394848) (lf 25953394848)) (lf 54851)) (node (node (lf 7400970914441363) (lf 205173) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 90673) (lf 8948810281147432) (lf 90673) (lf 90673)) (node (lf 61709003) (lf 8174888038719502) (lf 61709003) (lf 61709003)) (lf 29153899)) (node (node (lf 49100427) (lf 13213483677712) (lf 49100427) (lf 49100427)) (node (lf 5552520258781471764) (lf 7893829671742510) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 28105874121) (lf 31180509240) (lf 28105874121) (lf 28105874121)) (lf 13096848483985460)))) (node (node (node (node (lf 75397) (lf 31779433) (lf 75397) (lf 75397)) (node (lf 15277240429710) (lf 6767925729979408) (lf 15277240429710) (lf 15277240429710)) (node (lf 8470687271) (lf 24474840116) (lf 8470687271) (lf 8470687271)) (node (lf 15727897157) (lf 12941289617444) (lf 15727897157) (lf 15727897157))) (node (node (lf 22722978441) (lf 212253) (lf 22722978441) (lf 22722978441)) (node (lf 6587436581) (lf 7472851201331224) (lf 6587436581) (lf 6587436581)) (node (lf 25953662645) (lf 34141699136) (lf 25953662645) (lf 25953662645)) (lf 113307)) (node (node (lf 7259959083474570) (lf 214345) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 31859235469) (lf 7893277768440862) (lf 31859235469) (lf 31859235469)) (node (lf 30788651653) (lf 7328538151626760) (lf 30788651653) (lf 30788651653)) (lf 27576901)) (node (node (lf 14588969297028) (lf 51199006) (lf 14588969297028) (lf 14588969297028)) (node (lf 25950507665) (lf 14591109146664) (lf 25950507665) (lf 25950507665)) (node (lf 31863442061) (lf 7329639273875476) (lf 31863442061) (lf 31863442061)) (lf 31869474988))) (node (node (node (lf 5511685) (lf 34291445487) (lf 5511685) (lf 5511685)) (node (lf 15418974875792) (lf 8952243033784336) (lf 15418974875792) (lf 15418974875792)) (node (lf 8739122713) (lf 6768205708162102) (lf 8739122713) (lf 8739122713)) (node (lf 42567) (lf 15966568214576) (lf 42567) (lf 42567))) (node (node (lf 37558923) (lf 208165) (lf 37558923) (lf 37558923)) (node (lf 14107824649) (lf 12529507520540) (lf 14107824649) (lf 14107824649)) (node (lf 8740691487) (lf 14596209420366) (lf 8740691487) (lf 8740691487)) (lf 59095757)) (node (node (lf 19499129481) (lf 218453) (lf 19499129481) (lf 19499129481)) (node (lf 14914708015) (lf 25005945886) (lf 14914708015) (lf 14914708015)) (node (lf 54365831) (lf 8177086256685064) (lf 54365831) (lf 54365831)) (lf 64342693)) (node (node (lf 48053911) (lf 48793146) (lf 48053911) (lf 48053911)) (node (lf 32664021683) (lf 14042977572916) (lf 32664021683) (lf 32664021683)) (node (lf 28105870991) (lf 22053679140) (lf 28105870991) (lf 28105870991)) (lf 29153897))) (node (node (node (lf 69127) (lf 197891) (lf 69127) (lf 69127)) (node (lf 23264053893) (lf 7189177199251480) (lf 23264053893) (lf 23264053893)) (node (lf 5624718865320142888) (lf 30112530486) (lf 5624718865320142888) (lf 5624718865320142888)) (lf 111193)) (node (node (lf 9434638162336260) (lf 212277) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 15966585309320) (lf 12531118139420) (lf 15966585309320) (lf 15966585309320)) (node (lf 98881) (lf 14311926571016) (lf 98881) (lf 98881)) (lf 15491736383648)) (node (node (lf 28093784713) (lf 197987) (lf 28093784713) (lf 28093784713)) (node (lf 23802498703) (lf 12392635328552) (lf 23802498703) (lf 23802498703)) (node (lf 31325522569) (lf 16236615331852) (lf 31325522569) (lf 31325522569)) (lf 31773257)) (node (node (lf 7610840062175368) (lf 58803808) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 15717393941) (lf 54089806) (lf 15717393941) (lf 15717393941)) (node (lf 13040393745) (lf 23664294960) (lf 13040393745) (lf 13040393745)) (lf 64875251))) (node (node (node (lf 9808650761) (lf 204045) (lf 9808650761) (lf 9808650761)) (node (lf 5299825134215644166) (lf 7049264343574552) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33737762475) (lf 28502960186) (lf 33737762475) (lf 33737762475)) (lf 56988313)) (node (node (lf 4865508142411944966) (lf 201023) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23801976485) (lf 52465692) (lf 23801976485) (lf 23801976485)) (node (lf 50684064) (lf 14526160865322) (lf 50684064) (lf 50684064)) (lf 124645)) (node (node (lf 11416121877) (lf 215971) (lf 11416121877) (lf 11416121877)) (node (lf 8737021457) (lf 24203257896) (lf 8737021457) (lf 8737021457)) (node (lf 105037) (lf 19075198990) (lf 105037) (lf 105037)) (lf 62248619)) (node (node (lf 9996488740972556) (lf 21244165136) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 24340417173) (lf 7471892081439790) (lf 24340417173) (lf 24340417173)) (node (lf 30253883025) (lf 31717382206) (lf 30253883025) (lf 30253883025)) (lf 32946890932)))) (node (node (node (node (lf 75399) (lf 31765049) (lf 75399) (lf 75399)) (node (lf 30241275545) (lf 6768200607888400) (lf 30241275545) (lf 30241275545)) (node (lf 24608853655) (lf 13218330214452) (lf 24608853655) (lf 24608853655)) (node (lf 6128983214411523092) (lf 8174891259944998) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 5921439234722948) (lf 220445) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 7663276583) (lf 7895888303269912) (lf 7663276583) (lf 7663276583)) (node (lf 13219555535020) (lf 30117249096) (lf 13219555535020) (lf 13219555535020)) (lf 108187)) (node (node (lf 6581132813) (lf 212301) (lf 6581132813) (lf 6581132813)) (node (lf 8316454742348940) (lf 7190002638284830) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8036632798268098) (lf 7329775102217224) (lf 8036632798268098) (lf 8036632798268098)) (lf 28625445)) (node (node (lf 14592728181380) (lf 26222876736) (lf 14592728181380) (lf 14592728181380)) (node (lf 13217941246096) (lf 8952246255009832) (lf 13217941246096) (lf 13217941246096)) (node (lf 8317833031813260) (lf 12114506833940) (lf 8317833031813260) (lf 8317833031813260)) (lf 34288293583))) (node (node (node (lf 18098693) (lf 34290130142) (lf 18098693) (lf 18098693)) (node (lf 26147) (lf 11565283686424) (lf 26147) (lf 26147)) (node (lf 16255315481) (lf 25012237366) (lf 16255315481) (lf 16255315481)) (node (lf 111315) (lf 12943168139314) (lf 111315) (lf 111315))) (node (node (lf 40705675) (lf 214313) (lf 40705675) (lf 40705675)) (node (lf 22726658697) (lf 14591099686940) (lf 22726658697) (lf 22726658697)) (node (lf 8471211551) (lf 17482429034574) (lf 8471211551) (lf 8471211551)) (lf 48719)) (node (node (lf 21647138441) (lf 214359) (lf 21647138441) (lf 21647138441)) (node (lf 14910510631) (lf 8950045889560606) (lf 14910510631) (lf 14910510631)) (node (lf 14114132549) (lf 9776970865676) (lf 14114132549) (lf 14114132549)) (lf 27577895)) (node (node (lf 7656975881) (lf 50366016) (lf 7656975881) (lf 7656975881)) (node (lf 6556824359486610) (lf 24472776758) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 8389164252632262) (lf 22322114598) (lf 8389164252632262) (lf 8389164252632262)) (lf 29151793))) (node (node (node (lf 10235399) (lf 201987) (lf 10235399) (lf 10235399)) (node (lf 24338844293) (lf 12392631134232) (lf 24338844293) (lf 24338844293)) (node (lf 5624718865319612440) (lf 34139077686) (lf 5624718865319612440) (lf 5624718865319612440)) (lf 23374361)) (node (node (lf 27560059533) (lf 214327) (lf 27560059533) (lf 27560059533)) (node (lf 10492234942923786) (lf 17478939338780) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 17071673) (lf 28361955340) (lf 17071673) (lf 17071673)) (lf 54885)) (node (node (lf 7330463521249416) (lf 209257) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32123999911) (lf 14041902782504) (lf 32123999911) (lf 32123999911)) (node (lf 8177095005538440) (lf 6202639041701902) (lf 8177095005538440) (lf 8177095005538440)) (lf 6489412817325690920)) (node (node (lf 14864921995400) (lf 66684542) (lf 14864921995400) (lf 14864921995400)) (node (lf 7664323093) (lf 58808416) (lf 7664323093) (lf 7664323093)) (node (lf 10891858449) (lf 12943194355762) (lf 10891858449) (lf 10891858449)) (lf 65922739))) (node (node (node (lf 4758337233296296964) (lf 213265) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23532490375) (lf 24199063576) (lf 23532490375) (lf 23532490375)) (node (lf 17205151224986) (lf 34140126266) (lf 17205151224986) (lf 17205151224986)) (lf 63069)) (node (node (lf 23529857679) (lf 211265) (lf 23529857679) (lf 23529857679)) (node (lf 25412589221) (lf 58769436) (lf 25412589221) (lf 25412589221)) (node (lf 102083) (lf 16383600024618) (lf 102083) (lf 102083)) (lf 124647)) (node (node (lf 4973805503337735172) (lf 213919) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 12866065) (lf 25008567336) (lf 12866065) (lf 12866065)) (node (lf 5984586550283113540) (lf 15962004814862) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 61707947)) (node (node (lf 5119330265992800268) (lf 22586347536) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 32932981413) (lf 25815449646) (lf 32932981413) (lf 32932981413)) (node (lf 30253879953) (lf 6203878945082404) (lf 30253879953) (lf 30253879953)) (lf 126583))))) (node (node (node (node (node (lf 5637) (lf 66973415) (lf 5637) (lf 5637)) (node (lf 10069198377858062) (lf 45162512) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16792832795796) (lf 28499814446) (lf 16792832795796) (lf 16792832795796)) (node (lf 108115) (lf 8174890991509540) (lf 108115) (lf 108115))) (node (node (lf 22722974343) (lf 205077) (lf 22722974343) (lf 22722974343)) (node (lf 31052353159) (lf 24467500056) (lf 31052353159) (lf 31052353159)) (node (lf 8740173341) (lf 14182013508672) (lf 8740173341) (lf 8740173341)) (lf 63051)) (node (node (lf 27829018251) (lf 198981) (lf 27829018251) (lf 27829018251)) (node (lf 31856089765) (lf 22590017566) (lf 31856089765) (lf 31856089765)) (node (lf 5840189336398889988) (lf 31165818430) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 120483)) (node (node (lf 28628560531) (lf 21917397016) (lf 28628560531) (lf 28628560531)) (node (lf 23802501777) (lf 7191378370007080) (lf 23802501777) (lf 23802501777)) (node (lf 28105348805) (lf 13490531108884) (lf 28105348805) (lf 28105348805)) (lf 31871310509))) (node (node (node (lf 83603) (lf 66975467) (lf 83603) (lf 83603)) (node (lf 30241272465) (lf 25807585296) (lf 30241272465) (lf 30241272465)) (node (lf 16929599868054) (lf 14592719759412) (lf 16929599868054) (lf 16929599868054)) (node (lf 7755433910044820) (lf 8176265649489958) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 7048439728771716) (lf 218399) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 7663276581) (lf 39907352) (lf 7663276581) (lf 7663276581)) (node (lf 8740697655) (lf 14595940984908) (lf 8740697655) (lf 8740697655)) (lf 113245)) (node (node (lf 10876099081) (lf 215375) (lf 10876099081) (lf 10876099081)) (node (lf 8468586027) (lf 6767927609027614) (lf 8468586027) (lf 8468586027)) (node (lf 101959) (lf 18269892616) (lf 101959) (lf 101959)) (lf 64344805)) (node (node (lf 40185491) (lf 26219704372) (lf 40185491) (lf 40185491)) (node (lf 5516420955310679586) (lf 12530343767086) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 14919441935) (lf 19880505364) (lf 14919441935) (lf 14919441935)) (lf 32138698415))) (node (node (node (lf 51712645) (lf 65121) (lf 51712645) (lf 51712645)) (node (lf 84517) (lf 7188490004479000) (lf 84517) (lf 84517)) (node (lf 16255314473) (lf 25817546806) (lf 16255314473) (lf 16255314473)) (node (lf 126675) (lf 16792815695928) (lf 126675) (lf 126675))) (node (node (lf 72205) (lf 204075) (lf 72205) (lf 72205)) (node (lf 23800924809) (lf 24472742940) (lf 23800924809) (lf 23800924809)) (node (lf 8470158879) (lf 34146942036) (lf 8470158879) (lf 8470158879)) (lf 114335)) (node (node (lf 28097979023) (lf 207763) (lf 28097979023) (lf 28097979023)) (node (lf 14914706983) (lf 14589766969374) (lf 14914706983) (lf 14914706983)) (node (lf 5912387943877872708) (lf 15964430192652) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 64869095)) (node (node (lf 9857679021583368) (lf 53577292) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 92725) (lf 50419776) (lf 92725) (lf 92725)) (node (lf 107089) (lf 12254925841450) (lf 107089) (lf 107089)) (lf 55857))) (node (node (node (lf 52240007) (lf 222127) (lf 52240007) (lf 52240007)) (node (lf 8033879178167428) (lf 6415533324393496) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8471209515) (lf 26892341306) (lf 8471209515) (lf 8471209515)) (lf 23368217)) (node (node (lf 14041895736452) (lf 210235) (lf 14041895736452) (lf 14041895736452)) (node (lf 31590275755) (lf 48788508) (lf 31590275755) (lf 31590275755)) (node (lf 17068593) (lf 14522669618212) (lf 17068593) (lf 17068593)) (lf 58983)) (node (node (lf 40708755) (lf 199029) (lf 40708755) (lf 40708755)) (node (lf 8385998717799566) (lf 6767379195386920) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 20748875) (lf 16376747580430) (lf 20748875) (lf 20748875)) (lf 31333126312)) (node (node (lf 41760395) (lf 7188076613873680) (lf 41760395) (lf 41760395)) (node (lf 15719492117) (lf 12392891181102) (lf 15719492117) (lf 15719492117)) (node (lf 13040390673) (lf 41974840) (lf 13040390673) (lf 13040390673)) (lf 13096848487663668)))) (node (node (node (node (lf 4650039322884967428) (lf 31780469) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7821947101064334) (lf 11976547785744) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8470687283) (lf 6767930561817652) (lf 8470687283) (lf 8470687283)) (node (lf 124627) (lf 12941289091108) (lf 124627) (lf 124627))) (node (node (lf 22722974341) (lf 217369) (lf 22722974341) (lf 22722974341)) (node (lf 8104935117636742) (lf 7472301445513240) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 21723960603700) (lf 30115151936) (lf 21723960603700) (lf 21723960603700)) (lf 113363)) (node (node (lf 6132957785691270) (lf 209221) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25412586125) (lf 23126929438) (lf 25412586125) (lf 25412586125)) (node (lf 27567426181) (lf 7328125834763272) (lf 27567426181) (lf 27567426181)) (lf 117349)) (node (node (lf 28635902613) (lf 83484) (lf 28635902613) (lf 28635902613)) (node (lf 25950509737) (lf 7473128226723880) (lf 25950509737) (lf 25950509737)) (node (lf 28105345677) (lf 6274108103346196) (lf 28105345677) (lf 28105345677)) (lf 16317982808236))) (node (node (node (lf 3412485) (lf 17488499299514) (lf 3412485) (lf 3412485)) (node (lf 15414813339792) (lf 27686640656) (lf 15414813339792) (lf 15414813339792)) (node (lf 7664855577) (lf 47247412) (lf 7664855577) (lf 7664855577)) (node (lf 45639) (lf 8597242509288496) (lf 45639) (lf 45639))) (node (node (lf 11278859) (lf 202021) (lf 11278859) (lf 11278859)) (node (lf 14103628297) (lf 41434140) (lf 14103628297) (lf 14103628297)) (node (lf 8740695599) (lf 53538892) (lf 8740695599) (lf 8740695599)) (lf 24422941)) (node (node (lf 9575653213215756) (lf 212309) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6589009423) (lf 8949358694788126) (lf 6589009423) (lf 6589009423)) (node (lf 54366919) (lf 14311925775368) (lf 54366919) (lf 54366919)) (lf 62245573)) (node (node (lf 41758355) (lf 51211318) (lf 41758355) (lf 41758355)) (node (lf 24609384083) (lf 45701166) (lf 24609384083) (lf 24609384083)) (node (lf 6020685853485730830) (lf 8597925945964564) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 16455422287022))) (node (node (node (lf 43330181) (lf 62017) (lf 43330181) (lf 43330181)) (node (lf 5263726380768838660) (lf 6344752262828056) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16257413657) (lf 27696602166) (lf 16257413657) (lf 16257413657)) (node (lf 102039) (lf 16380497263676) (lf 102039) (lf 102039))) (node (node (lf 4830534739116168196) (lf 197939) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 15966585310372) (lf 12392873352220) (lf 15966585310372) (lf 15966585310372)) (node (lf 5733016363415923758) (lf 66649208) (lf 5733016363415923758) (lf 5733016363415923758)) (lf 30255981217)) (node (node (lf 28093784717) (lf 217441) (lf 28093784717) (lf 28093784717)) (node (lf 23802500775) (lf 41480222) (lf 23802500775) (lf 23802500775)) (node (lf 28104298121) (lf 13487825776652) (lf 28104298121) (lf 28104298121)) (lf 62770855)) (node (node (lf 21649238665) (lf 55674452) (lf 21649238665) (lf 21649238665)) (node (lf 15718443571) (lf 27425566796) (lf 15718443571) (lf 15718443571)) (node (lf 21274185) (lf 16240655521834) (lf 21274185) (lf 21274185)) (lf 41521))) (node (node (node (lf 70153) (lf 208137) (lf 70153) (lf 70153)) (node (lf 7394316839) (lf 23393754136) (lf 7394316839) (lf 7394316839)) (node (lf 25416263323) (lf 27697650746) (lf 25416263323) (lf 25416263323)) (lf 56994457)) (node (node (lf 10611335695) (lf 203069) (lf 10611335695) (lf 10611335695)) (node (lf 8245123388097674) (lf 25801293852) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 50690224) (lf 28364533802) (lf 50690224) (lf 50690224)) (lf 6381115388755739682)) (node (node (lf 76309) (lf 203659) (lf 76309) (lf 76309)) (node (lf 8737021481) (lf 7049266491058216) (lf 8737021481) (lf 8737021481)) (node (lf 53843595) (lf 8597100506931214) (lf 53843595) (lf 53843595)) (lf 28628523)) (node (node (lf 12803069781130) (lf 19358824464) (lf 12803069781130) (lf 12803069781130)) (node (lf 25414690469) (lf 12530330135598) (lf 25414690469) (lf 25414690469)) (node (lf 30253883085) (lf 32791128120) (lf 30253883085) (lf 30253883085)) (lf 32943483573)))) (node (node (node (node (lf 83589) (lf 31779385) (lf 83589) (lf 83589)) (node (lf 15277104901262) (lf 7893825645210640) (lf 15277104901262) (lf 15277104901262)) (node (lf 8470160935) (lf 12806013350964) (lf 8470160935) (lf 8470160935)) (node (lf 15725791765) (lf 8597928093448228) (lf 15725791765) (lf 15725791765))) (node (node (lf 27017945737) (lf 215325) (lf 27017945737) (lf 27017945737)) (node (lf 7661178405) (lf 26883428376) (lf 7661178405) (lf 7661178405)) (node (lf 25953662637) (lf 27432884296) (lf 25953662637) (lf 25953662637)) (lf 128735)) (node (node (lf 7259959083474566) (lf 216393) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6626779844921484) (lf 11978426833950) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 30791801541) (lf 21510519816) (lf 30791801541) (lf 30791801541)) (lf 27576869)) (node (node (lf 14592728181394) (lf 15415754145832) (lf 14592728181394) (lf 14592728181394)) (node (lf 13217941772456) (lf 28498241576) (lf 13217941772456) (lf 13217941772456)) (node (lf 31867640461) (lf 8596276678510612) (lf 31867640461) (lf 31867640461)) (lf 122479))) (node (node (node (lf 9705989) (lf 17557085609182) (lf 9705989) (lf 9705989)) (node (lf 18979) (lf 37810192) (lf 18979) (lf 18979)) (node (lf 16257413687) (lf 7471893155181622) (lf 16257413687) (lf 16257413687)) (node (lf 36375) (lf 16791205081136) (lf 36375) (lf 36375))) (node (node (lf 40704651) (lf 197927) (lf 40704651) (lf 40704651)) (node (lf 5335924988247821320) (lf 12804386476060) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 17062723119) (lf 28508203086) (lf 17062723119) (lf 17062723119)) (lf 58043085)) (node (node (lf 21647138445) (lf 221525) (lf 21647138445) (lf 21647138445)) (node (lf 14911036943) (lf 8949633572697118) (lf 14911036943) (lf 14911036943)) (node (lf 8106588688450694) (lf 8317823746088968) (lf 8106588688450694) (lf 8106588688450694)) (lf 60132005)) (node (node (lf 48049799) (lf 51213370) (lf 48049799) (lf 48049799)) (node (lf 25146779283) (lf 17478951435316) (lf 25146779283) (lf 25146779283)) (node (lf 32132931215) (lf 22053682212) (lf 32132931215) (lf 32132931215)) (lf 56941))) (node (node (node (lf 3936775) (lf 199555) (lf 3936775) (lf 3936775)) (node (lf 30781297317) (lf 7470652178059288) (lf 30781297317) (lf 30781297317)) (node (lf 5624718865320142872) (lf 8952248134058038) (lf 5624718865320142872) (lf 5624718865320142872)) (lf 25473621)) (node (node (lf 23257750155) (lf 219445) (lf 23257750155) (lf 23257750155)) (node (lf 10488934797427722) (lf 14042952394780) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 8740698681) (lf 14527762571272) (lf 8740698681) (lf 8740698681)) (lf 15491736379552)) (node (node (lf 28097979017) (lf 207203) (lf 28097979017) (lf 28097979017)) (node (lf 32124526247) (lf 12530074283048) (lf 32124526247) (lf 32124526247)) (node (lf 31327621769) (lf 8175712404011020) (lf 31327621769) (lf 31327621769)) (lf 31773225)) (node (node (lf 14864921996436) (lf 58820192) (lf 14864921996436) (lf 14864921996436)) (node (lf 8202250789) (lf 17482441096270) (lf 8202250789) (lf 8202250789)) (node (lf 21274129) (lf 16241460828208) (lf 21274129) (lf 21274129)) (lf 65923827))) (node (node (node (lf 9808654857) (lf 206093) (lf 9808654857) (lf 9808654857)) (node (lf 5299825683971458054) (lf 7260370577680408) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 12944407090330) (lf 15418158792762) (lf 12944407090330) (lf 12944407090330)) (lf 15422343712920)) (node (node (lf 21378702987) (lf 203071) (lf 21378702987) (lf 21378702987)) (node (lf 25413638827) (lf 53516316) (lf 25413638827) (lf 25413638827)) (node (lf 25953394848) (lf 14527771484202) (lf 25953394848) (lf 25953394848)) (lf 117443)) (node (node (lf 11422413333) (lf 221561) (lf 11422413333) (lf 11422413333)) (node (lf 17064495) (lf 6767928951204904) (lf 17064495) (lf 17064495)) (node (lf 14651005509) (lf 14312731078670) (lf 14651005509) (lf 14651005509)) (lf 65920747)) (node (node (lf 9998687764228108) (lf 6133644954980368) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 32930883237) (lf 12805208044590) (lf 32930883237) (lf 32930883237)) (node (lf 30253882057) (lf 15970877886544) (lf 30253882057) (lf 30253882057)) (lf 16868812368052)))) (node (node (node (node (lf 83591) (lf 6777679273082794040) (lf 83591) (lf 83591)) (node (lf 25946308241) (lf 12801181512720) (lf 25946308241) (lf 25946308241)) (node (lf 33199842983) (lf 25817022516) (lf 33199842983) (lf 33199842983)) (node (lf 32940337813) (lf 12941557526566) (lf 32940337813) (lf 32940337813))) (node (node (lf 7047339141565572) (lf 210207) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6587436553) (lf 14588961663000) (lf 6587436553) (lf 6587436553)) (node (lf 25819444404) (lf 52490312) (lf 25819444404) (lf 25819444404)) (lf 128715)) (node (node (lf 6581132809) (lf 216397) (lf 6581132809) (lf 6581132809)) (node (lf 8316454338906252) (lf 7471477617092638) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 7473132551373956) (lf 7330049980126216) (lf 7473132551373956) (lf 7473132551373956)) (lf 30722629)) (node (node (lf 77335) (lf 27425588812) (lf 77335) (lf 77335)) (node (lf 91699) (lf 44101672) (lf 91699) (lf 91699)) (node (lf 8318658068976780) (lf 12251945788436) (lf 8318658068976780) (lf 8318658068976780)) (lf 34288293551))) (node (node (node (lf 18106885) (lf 17557085609182) (lf 18106885) (lf 18106885)) (node (lf 84643) (lf 23125309464) (lf 84643) (lf 84643)) (node (lf 8739121705) (lf 8949636793922614) (lf 8739121705) (lf 8739121705)) (node (lf 111303) (lf 23907037234) (lf 111303) (lf 111303))) (node (node (lf 44899979) (lf 216361) (lf 44899979) (lf 44899979)) (node (lf 31317118629) (lf 22580056092) (lf 31317118629) (lf 31317118629)) (node (lf 17062196791) (lf 34145369166) (lf 17062196791) (lf 17062196791)) (lf 48671)) (node (node (lf 23794622089) (lf 217431) (lf 23794622089) (lf 23794622089)) (node (lf 8468059663) (lf 26885001246) (lf 8468059663) (lf 8468059663)) (node (lf 10890807817) (lf 11428944694284) (lf 10890807817) (lf 10890807817)) (lf 29150759)) (node (node (lf 7656974857) (lf 51216448) (lf 7656974857) (lf 7656974857)) (node (lf 8527424343074466) (lf 47798326) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 7825252091006094) (lf 22322117670) (lf 7825252091006094) (lf 7825252091006094)) (lf 56881))) (node (node (node (lf 37556871) (lf 203659) (lf 37556871) (lf 37556871)) (node (lf 30783396517) (lf 12530070088728) (lf 30783396517) (lf 30783396517)) (node (lf 95803) (lf 7050093540704314) (lf 95803) (lf 95803)) (lf 25473609)) (node (node (lf 27560057477) (lf 219447) (lf 27560057477) (lf 27560057477)) (node (lf 5372024291182003210) (lf 14592978742300) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17071665) (lf 14522663326732) (lf 17071665) (lf 17071665)) (lf 58981)) (node (node (lf 7330465535301768) (lf 199021) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 32123999887) (lf 23129550888) (lf 32123999887) (lf 32123999887)) (node (lf 8177644761352328) (lf 10189557737486) (lf 8177644761352328) (lf 8177644761352328)) (lf 31333388969)) (node (node (lf 8141339) (lf 11840188854288) (lf 8141339) (lf 8141339)) (node (lf 15718443557) (lf 88184) (lf 15718443557) (lf 15718443557)) (node (lf 25469517) (lf 23932730418) (lf 25469517) (lf 25469517)) (lf 125557))) (node (node (node (lf 4758337233298133510) (lf 215313) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 24606232199) (lf 6767926803721240) (lf 24606232199) (lf 24606232199)) (node (lf 8809037429298330) (lf 13769696645184) (lf 8809037429298330) (lf 8809037429298330)) (lf 47643)) (node (node (lf 27824824975) (lf 213313) (lf 27824824975) (lf 27824824975)) (node (lf 31855040165) (lf 61468) (lf 31855040165) (lf 31855040165)) (node (lf 104131) (lf 16795916888106) (lf 104131) (lf 104131)) (lf 118467)) (node (node (lf 4974933052512019460) (lf 211867) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 17064465) (lf 7050091124785192) (lf 17064465) (lf 17064465)) (node (lf 5984022775292528652) (lf 16236883770382) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 8812479994762410)) (node (node (lf 9998691925764108) (lf 11980312173584) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 32932981397) (lf 26889195566) (lf 32932981397) (lf 32932981397)) (node (lf 14390073069712) (lf 11429459545124) (lf 14390073069712) (lf 14390073069712)) (lf 31780407))))) (node (node (node (node (node (lf 5639) (lf 66973367) (lf 5639) (lf 5639)) (node (lf 10069198377856014) (lf 17477870353424) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16791892478100) (lf 30110433326) (lf 16791892478100) (lf 16791892478100)) (node (lf 43603) (lf 8597103459721252) (lf 43603) (lf 43603))) (node (node (lf 27017941639) (lf 211225) (lf 27017941639) (lf 27017941639)) (node (lf 6415535501558918) (lf 8949357889481752) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8202775069) (lf 27699223616) (lf 8202775069) (lf 8202775069)) (lf 38427)) (node (node (lf 23529856647) (lf 202053) (lf 23529856647) (lf 23529856647)) (node (lf 25413638797) (lf 11980315843614) (lf 25413638797) (lf 25413638797)) (node (lf 5840189336935760900) (lf 15970863195728) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 124611)) (node (node (lf 28635900563) (lf 51195928) (lf 28635900563) (lf 28635900563)) (node (lf 25950510761) (lf 7472853348814888) (lf 25950510761) (lf 25950510761)) (node (lf 31863445189) (lf 14315164835860) (lf 31863445189) (lf 31863445189)) (lf 31869737645))) (node (node (node (lf 99987) (lf 66975419) (lf 99987) (lf 99987)) (node (lf 30249665177) (lf 8950044010512400) (lf 30249665177) (lf 30249665177)) (node (lf 33065618582) (lf 28501387316) (lf 33065618582) (lf 33065618582)) (node (lf 8600134121530516) (lf 15965762908202) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 71179) (lf 220447) (lf 71179) (lf 71179)) (node (lf 14105727525) (lf 34131213336) (lf 14105727525) (lf 14105727525)) (node (lf 8740697647) (lf 28507678796) (lf 8740697647) (lf 8740697647)) (lf 25475669)) (node (node (lf 10884489741) (lf 216399) (lf 10884489741) (lf 10884489741)) (node (lf 6589011471) (lf 7893827524258846) (lf 6589011471) (lf 6589011471)) (node (lf 20746823) (lf 14311925772296) (lf 20746823) (lf 20746823)) (lf 61196997)) (node (node (lf 41759383) (lf 51210292) (lf 41759383) (lf 41759383)) (node (lf 5516420680164066322) (lf 12805221676078) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6020685853485732934) (lf 14313536385044) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288279215))) (node (node (node (lf 39131781) (lf 65089) (lf 39131781) (lf 39131781)) (node (lf 10277415441155076) (lf 10878109891608) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 16255314457) (lf 8950049110786102) (lf 16255314457) (lf 16255314457)) (node (lf 108183) (lf 31165807672) (lf 108183) (lf 108183))) (node (node (lf 3896777221) (lf 216367) (lf 3896777221) (lf 3896777221)) (node (lf 31319216805) (lf 27425544220) (lf 31319216805) (lf 31319216805)) (node (lf 17062194735) (lf 58781792) (lf 17062194735) (lf 17062194735)) (lf 115297)) (node (node (lf 21647137417) (lf 211297) (lf 21647137417) (lf 21647137417)) (node (lf 14910508559) (lf 28495620126) (lf 14910508559) (lf 14910508559)) (node (lf 5911824443228325896) (lf 16239308101644) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 61198023)) (node (node (lf 9857679021582344) (lf 17482178690124) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8202250803) (lf 17480562048064) (lf 8202250803) (lf 8202250803)) (node (lf 10892384841) (lf 22858985514) (lf 10892384841) (lf 10892384841)) (lf 28615217))) (node (node (node (lf 43855495) (lf 198921) (lf 43855495) (lf 43855495)) (node (lf 8034428933981316) (lf 6556270813797400) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5660817894048293914) (lf 7473130642643002) (lf 5660817894048293914) (lf 5660817894048293914)) (lf 31765017)) (node (node (lf 14041896524420) (lf 212283) (lf 14041896524420) (lf 14041896524420)) (node (lf 31586604683) (lf 13769684058140) (lf 31586604683) (lf 31586604683)) (node (lf 11263474171670576) (lf 14522670142502) (lf 11263474171670576) (lf 11263474171670576)) (lf 52803)) (node (node (lf 47000211) (lf 200053) (lf 47000211) (lf 47000211)) (node (lf 16378903745678) (lf 7048854174194728) (lf 16378903745678) (lf 16378903745678)) (node (lf 20223499) (lf 11289069373454) (lf 20223499) (lf 20223499)) (lf 31332602024)) (node (node (lf 49102491) (lf 10464719286288) (lf 49102491) (lf 49102491)) (node (lf 15717386773) (lf 24204830766) (lf 15717386773) (lf 15717386773)) (node (lf 21271057) (lf 26348652600) (lf 21271057) (lf 21271057)) (lf 6705586425683814452)))) (node (node (node (node (lf 69253) (lf 31780409) (lf 69253) (lf 69253)) (node (lf 15277240431766) (lf 23391656976) (lf 15277240431766) (lf 15277240431766)) (node (lf 7664854567) (lf 7471618008837172) (lf 7664854567) (lf 7664854567)) (node (lf 108179) (lf 15964957601828) (lf 108179) (lf 108179))) (node (node (lf 27017941637) (lf 220441) (lf 27017941637) (lf 27017941637)) (node (lf 8104935922943110) (lf 13214572118040) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 11122667829094428) (lf 8952249476235328) (lf 11122667829094428) (lf 11122667829094428)) (lf 113355)) (node (node (lf 7258857692533894) (lf 211273) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 31859235493) (lf 45169694) (lf 31859235493) (lf 31859235493)) (node (lf 30791799493) (lf 8383657005292552) (lf 30791799493) (lf 30791799493)) (lf 28627557)) (node (node (lf 28635900549) (lf 99868) (lf 28635900549) (lf 28635900549)) (node (lf 23801975441) (lf 27424495656) (lf 23801975441) (lf 23801975441)) (node (lf 31864494733) (lf 11289873106964) (lf 31864494733) (lf 31864494733)) (lf 31871047852))) (node (node (node (lf 9703941) (lf 130687) (lf 9703941) (lf 9703941)) (node (lf 15418974878872) (lf 28491950096) (lf 15418974878872) (lf 15418974878872)) (node (lf 16255315509) (lf 17478939373620) (lf 16255315509) (lf 16255315509)) (node (lf 61017) (lf 12942899703856) (lf 61017) (lf 61017))) (node (node (lf 19667467) (lf 204069) (lf 19667467) (lf 19667467)) (node (lf 7663276553) (lf 23129509916) (lf 7663276553) (lf 7663276553)) (node (lf 8740695583) (lf 17482160599116) (lf 8740695583) (lf 8740695583)) (lf 24418845)) (node (node (lf 9575653213215752) (lf 214357) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14911036967) (lf 7471889933956126) (lf 14911036967) (lf 14911036967)) (node (lf 52792967) (lf 7331836686534664) (lf 52792967) (lf 52792967)) (lf 62245541)) (node (node (lf 48049811) (lf 48788515) (lf 48049811) (lf 48049811)) (node (lf 32662973107) (lf 12531149073460) (lf 32662973107) (lf 32662973107)) (node (lf 32132931275) (lf 8599300335509524) (lf 32132931275) (lf 32132931275)) (lf 17486886575278))) (node (node (node (lf 51718789) (lf 31769153) (lf 51718789) (lf 51718789)) (node (lf 10280715586651140) (lf 6415121007530008) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16255308313) (lf 28501911606) (lf 16255308313) (lf 16255308313)) (node (lf 126615) (lf 8599305704218684) (lf 126615) (lf 126615))) (node (node (lf 9434636550935556) (lf 199987) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 15965644998792) (lf 23385365532) (lf 15965644998792) (lf 15965644998792)) (node (lf 5733016363414871070) (lf 28364553770) (lf 5733016363414871070) (lf 5733016363414871070)) (lf 15491736383696)) (node (node (lf 28097979021) (lf 220075) (lf 28097979021) (lf 28097979021)) (node (lf 23802500751) (lf 34132786206) (lf 23802500751) (lf 23802500751)) (node (lf 31327621829) (lf 14312462643212) (lf 31327621829) (lf 31327621829)) (lf 64868007)) (node (node (lf 29167530633) (lf 30107562080) (lf 29167530633) (lf 29167530633)) (node (lf 7126927893) (lf 53565516) (lf 7126927893) (lf 7126927893)) (node (lf 10892382737) (lf 23664291888) (lf 10892382737) (lf 10892382737)) (lf 124531))) (node (node (node (lf 5509489161) (lf 198925) (lf 5509489161) (lf 5509489161)) (node (lf 5298136284355380230) (lf 6415945641256984) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 33738290867) (lf 8951011720338490) (lf 33738290867) (lf 33738290867)) (lf 59093705)) (node (node (lf 10615529999) (lf 205117) (lf 10615529999) (lf 10615529999)) (node (lf 8245948021818506) (lf 50364444) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 50690208) (lf 14525087119402) (lf 50690208) (lf 50690208)) (lf 118501)) (node (node (lf 11416119827) (lf 213369) (lf 11416119827) (lf 11416119827)) (node (lf 6589010449) (lf 7471478959269928) (lf 6589010449) (lf 6589010449)) (node (lf 54367883) (lf 12251142054926) (lf 54367883) (lf 54367883)) (lf 29152811)) (node (node (lf 3899402765) (lf 37763088) (lf 3899402765) (lf 3899402765)) (node (lf 25414690453) (lf 24473267246) (lf 25414690453) (lf 25414690453)) (node (lf 30253883081) (lf 25274907708) (lf 30253883081) (lf 30253883081)) (lf 32946899156)))) (node (node (node (node (lf 99973) (lf 16271069753) (lf 99973) (lf 99973)) (node (lf 21650813585) (lf 12526303603728) (lf 21650813585) (lf 21650813585)) (node (lf 5588619561984091158) (lf 25011713076) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128983214411523140) (lf 12116922753062) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 27022140041) (lf 217373) (lf 27022140041) (lf 27022140041)) (node (lf 5513169417) (lf 27420301336) (lf 5513169417) (lf 5513169417)) (node (lf 25416264365) (lf 27701320776) (lf 25416264365) (lf 25416264365)) (lf 108235)) (node (node (lf 74257) (lf 221513) (lf 74257) (lf 74257)) (node (lf 8316454742348964) (lf 23395327006) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 28642216581) (lf 14315161690120) (lf 28642216581) (lf 28642216581)) (lf 30726757)) (node (node (lf 7471476828873860) (lf 15419379335208) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 13217941772432) (lf 15415742873640) (lf 13217941772432) (lf 13217941772432)) (node (lf 8318658068976836) (lf 6203876797598740) (lf 8318658068976836) (lf 8318658068976836)) (lf 33349199))) (node (node (node (lf 18094597) (lf 34291182814) (lf 18094597) (lf 18094597)) (node (lf 20003) (lf 17474107535376) (lf 20003) (lf 20003)) (node (lf 7664849433) (lf 7894105623393334) (lf 7664849433) (lf 7664849433)) (node (lf 60951) (lf 12942900230192) (lf 60951) (lf 60951))) (node (node (lf 44898955) (lf 200999) (lf 44898955) (lf 44898955)) (node (lf 5335924988247820296) (lf 13216704909340) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 17062723103) (lf 30118821966) (lf 17062723103) (lf 17062723103)) (lf 30122813644)) (node (node (lf 23794622093) (lf 210263) (lf 23794622093) (lf 23794622093)) (node (lf 8468059687) (lf 13215377424414) (lf 8468059687) (lf 8468059687)) (node (lf 102985) (lf 8388192490790920) (lf 102985) (lf 102985)) (lf 118375)) (node (node (lf 6414433838244998) (lf 50364451) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32664022707) (lf 12806295417910) (lf 32664022707) (lf 32664022707)) (node (lf 32132404879) (lf 14315704852516) (lf 32132404879) (lf 32132404879)) (lf 29153841))) (node (node (node (lf 10228231) (lf 199939) (lf 10228231) (lf 10228231)) (node (lf 24337795717) (lf 11565304664088) (lf 24337795717) (lf 24337795717)) (node (lf 5624718383880622104) (lf 47771702) (lf 5624718383880622104) (lf 5624718383880622104)) (lf 23374409)) (node (node (lf 27560057483) (lf 210231) (lf 27560057483) (lf 27560057483)) (node (lf 10492234943714850) (lf 24190674972) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8740698673) (lf 14311929716744) (lf 8740698673) (lf 8740698673)) (lf 15491735330976)) (node (node (lf 28097987217) (lf 201065) (lf 28097987217) (lf 28097987217)) (node (lf 32124526223) (lf 12804952192040) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701663940) (lf 8176262159829004) (lf 8177645701663940) (lf 8177645701663940)) (lf 27562537)) (node (node (lf 14863981684872) (lf 83576) (lf 14863981684872) (lf 14863981684872)) (node (lf 8202250773) (lf 28499308628) (lf 8202250773) (lf 8202250773)) (node (lf 13040392777) (lf 16378899782704) (lf 13040392777) (lf 13040392777)) (lf 64349875))) (node (node (node (lf 4757210232804084740) (lf 200975) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5299825684776764422) (lf 7471476811786264) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17205151229098) (lf 30113579066) (lf 17205151229098) (lf 17205151229098)) (lf 47699)) (node (node (lf 27821153931) (lf 205119) (lf 27821153931) (lf 27821153931)) (node (lf 23801976461) (lf 54041628) (lf 23801976461) (lf 23801976461)) (node (lf 35395) (lf 15971283161130) (lf 35395) (lf 35395)) (lf 117411)) (node (node (lf 11416119813) (lf 199555) (lf 11416119813) (lf 11416119813)) (node (lf 12869137) (lf 12529524829224) (lf 12869137) (lf 12869137)) (node (lf 10891856397) (lf 15962004811790) (lf 10891856397) (lf 10891856397)) (lf 62772939)) (node (node (lf 9998691925767188) (lf 6766963657297936) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 32930883221) (lf 25010140206) (lf 32930883221) (lf 32930883221)) (node (lf 28105347729) (lf 16795511613520) (lf 28105347729) (lf 28105347729)) (lf 16868812368052)))) (node (node (node (node (lf 99975) (lf 128635) (lf 99975) (lf 99975)) (node (lf 30241275537) (lf 25002275856) (lf 30241275537) (lf 30241275537)) (node (lf 24608590998) (lf 26890768436) (lf 24608590998) (lf 24608590998)) (node (lf 32941386389) (lf 22296424486) (lf 32941386389) (lf 32941386389))) (node (node (lf 7048438653193348) (lf 213279) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14105727527) (lf 28494047256) (lf 14105727527) (lf 14105727527)) (node (lf 25819444396) (lf 17481623728200) (lf 25819444396) (lf 25819444396)) (lf 104091)) (node (node (lf 10876100105) (lf 218445) (lf 10876100105) (lf 10876100105)) (node (lf 8316454742345868) (lf 12390743697438) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8036082504795268) (lf 7330462296989704) (lf 8036082504795268) (lf 8036082504795268)) (lf 30722597)) (node (node (lf 8139287) (lf 100012) (lf 8139287) (lf 8139287)) (node (lf 7933291059) (lf 17477328760872) (lf 7933291059) (lf 7933291059)) (node (lf 8318657665534092) (lf 7330601346556948) (lf 8318657665534092) (lf 8318657665534092)) (lf 32139746991))) (node (node (node (lf 37032581) (lf 65145) (lf 37032581) (lf 37032581)) (node (lf 85667) (lf 12389920552984) (lf 85667) (lf 85667)) (node (lf 8739121689) (lf 7050093003833398) (lf 8739121689) (lf 8739121689)) (node (lf 126681) (lf 16791473516594) (lf 126681) (lf 126681))) (node (node (lf 53288587) (lf 197931) (lf 53288587) (lf 53288587)) (node (lf 23800925833) (lf 44060700) (lf 23800925833) (lf 23800925833)) (node (lf 8471207455) (lf 15421648453716) (lf 8471207455) (lf 8471207455)) (lf 115423)) (node (node (lf 28089589385) (lf 221527) (lf 28089589385) (lf 28089589385)) (node (lf 14914706987) (lf 7473126884546590) (lf 14914706987) (lf 14914706987)) (node (lf 11964549641) (lf 21511565324) (lf 11964549641) (lf 11964549641)) (lf 31247911)) (node (node (lf 9855475836790792) (lf 52528712) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8527149196461202) (lf 13219149152314) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8389164252632206) (lf 16240118650918) (lf 8389164252632206) (lf 8389164252632206)) (lf 55913))) (node (node (node (lf 43848327) (lf 205711) (lf 43848327) (lf 43848327)) (node (lf 30783392389) (lf 12804947997720) (lf 30783392389) (lf 30783392389)) (node (lf 8471737907) (lf 7261199774810170) (lf 8471737907) (lf 8471737907)) (lf 31769177)) (node (node (lf 11839114384516) (lf 198969) (lf 11839114384516) (lf 11839114384516)) (node (lf 25144679083) (lf 24459111452) (lf 25144679083) (lf 25144679083)) (node (lf 8740172337) (lf 14522663851022) (lf 8740172337) (lf 8740172337)) (lf 51779)) (node (node (lf 75283) (lf 203117) (lf 75283) (lf 75283)) (node (lf 32123997839) (lf 45174824) (lf 32123997839) (lf 32123997839)) (node (lf 8177645701663880) (lf 11428945218574) (lf 8177645701663880) (lf 8177645701663880)) (lf 31333140680)) (node (node (lf 15481371) (lf 6132545443344400) (lf 15481371) (lf 15481371)) (node (lf 15718443541) (lf 66672766) (lf 15718443541) (lf 15718443541)) (node (lf 13040392721) (lf 14317583900722) (lf 13040392721) (lf 13040392721)) (lf 16271074901))) (node (node (node (lf 4758337233298133508) (lf 216337) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31052354215) (lf 7471614250740760) (lf 31052354215) (lf 31052354215)) (node (lf 17205014647962) (lf 26893914176) (lf 17205014647962) (lf 17205014647962)) (lf 48667)) (node (node (lf 27829019279) (lf 217409) (lf 27829019279) (lf 27829019279)) (node (lf 31855040141) (lf 66649116) (lf 31855040141) (lf 31855040141)) (node (lf 100933) (lf 14527776202812) (lf 100933) (lf 100933)) (lf 118435)) (node (node (lf 4974933053048890372) (lf 42803216) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 10700453750263824) (lf 7261197358891048) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 5984585725245949964) (lf 8599299530203150) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 121453)) (node (node (lf 81439) (lf 12392629037072) (lf 81439) (lf 81439)) (node (lf 32930876053) (lf 27426068526) (lf 32930876053) (lf 32930876053)) (node (lf 15421268400272) (lf 8174203796737060) (lf 15421268400272) (lf 15421268400272)) (lf 33353271))))) (node (node (node (node (node (lf 9735) (lf 64868023) (lf 9735) (lf 9735)) (node (lf 5155429569463331854) (lf 6415532250651664) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16792832788628) (lf 45674542) (lf 16792832788628) (lf 16792832788628)) (node (lf 109267) (lf 12254093272100) (lf 109267) (lf 109267))) (node (node (lf 22720877189) (lf 213273) (lf 22720877189) (lf 22720877189)) (node (lf 8104935923207842) (lf 12802255254552) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740170269) (lf 8951012525644864) (lf 8740170269) (lf 8740170269)) (lf 6237280849675981850)) (node (node (lf 27824823943) (lf 204101) (lf 27824823943) (lf 27824823943)) (node (lf 31859237549) (lf 12392632707102) (lf 31859237549) (lf 31859237549)) (node (lf 28642218693) (lf 7327988395808776) (lf 28642218693) (lf 28642218693)) (lf 124579)) (node (node (lf 24333593221) (lf 17480959458328) (lf 24333593221) (lf 24333593221)) (node (lf 23802499729) (lf 13766475419688) (lf 23802499729) (lf 23802499729)) (node (lf 31863445133) (lf 15964432289812) (lf 31863445133) (lf 31863445133)) (lf 31871060172))) (node (node (node (lf 6836920372497540) (lf 65922747) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30249665169) (lf 26881331216) (lf 30249665169) (lf 30249665169)) (node (lf 16929599868054) (lf 8951423231895604) (lf 16929599868054) (lf 16929599868054)) (node (lf 8599858840176788) (lf 12942094923818) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 3938827) (lf 198949) (lf 3938827) (lf 3938827)) (node (lf 7661177353) (lf 13215362726940) (lf 7661177353) (lf 7661177353)) (node (lf 8740697631) (lf 8951426453121100) (lf 8740697631) (lf 8740697631)) (lf 25475613)) (node (node (lf 10884489737) (lf 221519) (lf 10884489737) (lf 10884489737)) (node (lf 14911036971) (lf 12528182651934) (lf 14911036971) (lf 14911036971)) (node (lf 27038279) (lf 15961199505416) (lf 27038279) (lf 27038279)) (lf 61196965)) (node (node (lf 40185479) (lf 15417633194038) (lf 40185479) (lf 40185479)) (node (lf 5516420955041973266) (lf 13217538539566) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6020121941324106766) (lf 16787446984724) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17486886587598))) (node (node (node (lf 43326085) (lf 33342017) (lf 43326085) (lf 43326085)) (node (lf 10280715587439138) (lf 21246262296) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 8739115545) (lf 26891292726) (lf 8739115545) (lf 8739115545)) (node (lf 126687) (lf 15969252575288) (lf 126687) (lf 126687))) (node (node (lf 10342375949) (lf 198961) (lf 10342375949) (lf 10342375949)) (node (lf 31317117577) (lf 45150236) (lf 31317117577) (lf 31317117577)) (node (lf 17062194719) (lf 17484844953696) (lf 17062194719) (lf 17062194719)) (lf 12391577405141072)) (node (node (lf 23794621065) (lf 213345) (lf 23794621065) (lf 23794621065)) (node (lf 14914706959) (lf 15414400696350) (lf 14914706959) (lf 14914706959)) (node (lf 5912387943877872648) (lf 16376747056140) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 61197991)) (node (node (lf 21649239701) (lf 54085198) (lf 21649239701) (lf 21649239701)) (node (lf 7664330277) (lf 26888695880) (lf 7664330277) (lf 7664330277)) (node (lf 21274189) (lf 12942120613930) (lf 21274189) (lf 21274189)) (lf 53809))) (node (node (node (lf 52252295) (lf 200969) (lf 52252295) (lf 52252295)) (node (lf 8034429470852228) (lf 7048852026711064) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5660817893911712794) (lf 27429214266) (lf 5660817893911712794) (lf 5660817893911712794)) (lf 59093717)) (node (node (lf 73231) (lf 219451) (lf 73231) (lf 73231)) (node (lf 6556273527833738) (lf 14182002491420) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25953657505) (lf 14523476500522) (lf 25953657505) (lf 25953657505)) (lf 58987)) (node (node (lf 47001235) (lf 202101) (lf 47001235) (lf 47001235)) (node (lf 16378903743630) (lf 23397948456) (lf 16378903743630) (lf 16378903743630)) (node (lf 54368971) (lf 11426508327950) (lf 54368971) (lf 54368971)) (lf 120427)) (node (node (lf 49100435) (lf 20438855696) (lf 49100435) (lf 49100435)) (node (lf 5550549658663143444) (lf 6556823522405422) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 25469457) (lf 27959271480) (lf 25469457) (lf 25469457)) (lf 13096641922902068)))) (node (node (node (node (lf 71301) (lf 16271594041) (lf 71301) (lf 71301)) (node (lf 15277240431758) (lf 24196966416) (lf 15277240431758) (lf 15277240431758)) (node (lf 15986880051) (lf 12531135441972) (lf 15986880051) (lf 15986880051)) (node (lf 109141) (lf 16789594468388) (lf 109141) (lf 109141))) (node (node (lf 27022135941) (lf 211229) (lf 27022135941) (lf 27022135941)) (node (lf 86569) (lf 25809682456) (lf 86569) (lf 86569)) (node (lf 21723960600604) (lf 50393152) (lf 21723960600604) (lf 21723960600604)) (lf 128733)) (node (node (lf 7259957204161670) (lf 213321) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 31855037069) (lf 17477874023454) (lf 31855037069) (lf 31855037069)) (node (lf 28641168005) (lf 11015016163336) (lf 28641168005) (lf 28641168005)) (lf 30724709)) (node (node (lf 12389946041476) (lf 42810398) (lf 12389946041476) (lf 12389946041476)) (node (lf 25950509713) (lf 8951009304419368) (lf 25950509713) (lf 25950509713)) (node (lf 31867640517) (lf 6625951826855956) (lf 31867640517) (lf 31867640517)) (lf 16317982808236))) (node (node (node (lf 18092549) (lf 33349183) (lf 18092549) (lf 18092549)) (node (lf 15418974878864) (lf 30102568976) (lf 15418974878864) (lf 15418974878864)) (node (lf 8739122729) (lf 34138553396) (lf 8739122729) (lf 8739122729)) (node (lf 45591) (lf 23638601776) (lf 45591) (lf 45591))) (node (node (lf 11279883) (lf 207141) (lf 11279883) (lf 11279883)) (node (lf 14107828777) (lf 12392068042780) (lf 14107828777) (lf 14107828777)) (node (lf 17062723127) (lf 34144844876) (lf 17062723127) (lf 17062723127)) (lf 59095765)) (node (node (lf 9575653213214728) (lf 217429) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8468585999) (lf 12803060560926) (lf 8468585999) (lf 8468585999)) (node (lf 60661447) (lf 8598474091169800) (lf 60661447) (lf 60661447)) (lf 64342725)) (node (node (lf 41758343) (lf 48842298) (lf 41758343) (lf 41758343)) (node (lf 25146254995) (lf 13218343845940) (lf 25146254995) (lf 25146254995)) (node (lf 32132931271) (lf 12116681580580) (lf 32132931271) (lf 32132931271)) (lf 17486885526702))) (node (node (node (lf 51726981) (lf 49729) (lf 51726981) (lf 51726981)) (node (lf 24338846373) (lf 6766964731039768) (lf 24338846373) (lf 24338846373)) (node (lf 5622748059043647512) (lf 15417621921846) (lf 5622748059043647512) (lf 5622748059043647512)) (lf 8670640303869078)) (node (node (lf 9434638161548292) (lf 202035) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 15966585310344) (lf 45636636) (lf 15966585310344) (lf 15966585310344)) (node (lf 5733016294024305694) (lf 14522662278152) (lf 5733016294024305694) (lf 5733016294024305694)) (lf 7931769028452512)) (node (node (lf 23798817417) (lf 221537) (lf 23798817417) (lf 23798817417)) (node (lf 32124526251) (lf 11980318465064) (lf 32124526251) (lf 32124526251)) (node (lf 28104297097) (lf 15961736376332) (lf 28104297097) (lf 28104297097)) (lf 60657319)) (node (node (lf 11015690987656) (lf 30115950688) (lf 11015690987656) (lf 11015690987656)) (node (lf 15717393957) (lf 27694002254) (lf 15717393957) (lf 15717393957)) (node (lf 25469519) (lf 12942925920304) (lf 25469519) (lf 25469519)) (lf 30729779))) (node (node (node (lf 9804456457) (lf 203021) (lf 9804456457) (lf 9804456457)) (node (lf 5299825684777029154) (lf 6767789364766744) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25145726619) (lf 7895892866672698) (lf 25145726619) (lf 25145726619)) (lf 59093657)) (node (node (lf 10615537167) (lf 197951) (lf 10615537167) (lf 10615537167)) (node (lf 8245948290253962) (lf 26875039772) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25953394848) (lf 28364536874) (lf 25953394848) (lf 25953394848)) (lf 120549)) (node (node (lf 7121154581) (lf 214393) (lf 7121154581) (lf 7121154581)) (node (lf 12869161) (lf 12392085874728) (lf 12869161) (lf 12869161)) (node (lf 8247326714725514) (lf 12938336301070) (lf 8247326714725514) (lf 8247326714725514)) (lf 62773995)) (node (node (lf 8194894349) (lf 10877036149776) (lf 8194894349) (lf 8194894349)) (node (lf 32932981427) (lf 6768204634420270) (lf 32932981427) (lf 32932981427)) (node (lf 28105872017) (lf 16792827258940) (lf 28105872017) (lf 28105872017)) (lf 32946899124)))) (node (node (node (node (lf 71303) (lf 31773241) (lf 71303) (lf 71303)) (node (lf 25946308249) (lf 24465402896) (lf 25946308249) (lf 25946308249)) (node (lf 5588619561984085014) (lf 7472305203609652) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128138514200037396) (lf 6626778876502054) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 27022144137) (lf 218397) (lf 27022144137) (lf 27022144137)) (node (lf 14103629349) (lf 27688737816) (lf 14103629349) (lf 14103629349)) (node (lf 25953659565) (lf 28506630216) (lf 25953659565) (lf 25953659565)) (lf 128723)) (node (node (lf 2285640201) (lf 211277) (lf 2285640201) (lf 2285640201)) (node (lf 8315629705185420) (lf 6415946446563358) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 30791797381) (lf 7329637663262728) (lf 30791797381) (lf 30791797381)) (lf 28625477)) (node (node (lf 14592727393412) (lf 24204314164) (lf 14592727393412) (lf 14592727393412)) (node (lf 13217941770384) (lf 30108860456) (lf 13217941770384) (lf 13217941770384)) (node (lf 7754883078391948) (lf 6204151675507732) (lf 7754883078391948) (lf 7754883078391948)) (lf 29138479))) (node (node (node (lf 9710085) (lf 34291178718) (lf 9710085) (lf 9710085)) (node (lf 22051) (lf 34129116176) (lf 22051) (lf 22051)) (node (lf 16255315497) (lf 12806281786422) (lf 16255315497) (lf 16255315497)) (node (lf 6165082517612825622) (lf 8600953361059888) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 53287563) (lf 202023) (lf 53287563) (lf 53287563)) (node (lf 23800925861) (lf 13766462820380) (lf 23800925861) (lf 23800925861)) (node (lf 8471211567) (lf 54063182) (lf 8471211567) (lf 8471211567)) (lf 49759)) (node (node (lf 28089589389) (lf 213335) (lf 28089589389) (lf 28089589389)) (node (lf 6319525391) (lf 25811255326) (lf 6319525391) (lf 6319525391)) (node (lf 9816541705) (lf 8599298724896776) (lf 9816541705) (lf 9816541705)) (lf 29151847)) (node (node (lf 78361) (lf 50415168) (lf 78361) (lf 78361)) (node (lf 32664020627) (lf 13218612281398) (lf 32664020627) (lf 32664020627)) (node (lf 32132402831) (lf 12116950016038) (lf 32132402831) (lf 32132402831)) (lf 56937))) (node (node (node (lf 10231303) (lf 201607) (lf 10231303) (lf 10231303)) (node (lf 30783394469) (lf 22588444696) (lf 30783394469) (lf 30783394469)) (node (lf 5624718865320136728) (lf 17479207809078) (lf 5624718865320136728) (lf 5624718865320136728)) (lf 31765077)) (node (node (lf 23257750149) (lf 213303) (lf 23257750149) (lf 23257750149)) (node (lf 10492233332311050) (lf 47212572) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8740696625) (lf 15352396292104) (lf 8740696625) (lf 8740696625)) (lf 52837)) (node (node (lf 6203464102779016) (lf 204137) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 23533014671) (lf 13217269055528) (lf 23533014671) (lf 23533014671)) (node (lf 7614145052117128) (lf 8388193027661836) (lf 7614145052117128) (lf 7614145052117128)) (lf 16267907625)) (node (node (lf 14864921996424) (lf 99960) (lf 14864921996424) (lf 14864921996424)) (node (lf 15719494197) (lf 55662676) (lf 15719494197) (lf 15719494197)) (node (lf 21273161) (lf 23932727346) (lf 21273161) (lf 21273161)) (lf 64874163))) (node (node (node (lf 4758337232222555140) (lf 211217) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 24607806119) (lf 12389938391064) (lf 24607806119) (lf 24607806119)) (node (lf 17205151229082) (lf 48820282) (lf 17205151229082) (lf 17205151229082)) (lf 47691)) (node (node (lf 21378702983) (lf 209815) (lf 21378702983) (lf 21378702983)) (node (lf 31856089771) (lf 55617564) (lf 31856089771) (lf 31856089771)) (node (lf 101059) (lf 16246161070122) (lf 101059) (lf 101059)) (lf 120551)) (node (node (lf 11422415381) (lf 201607) (lf 11422415381) (lf 11422415381)) (node (lf 8737018385) (lf 24471694376) (lf 8737018385) (lf 8737018385)) (node (lf 14649952781) (lf 12938336827406) (lf 14649952781) (lf 14649952781)) (lf 62772907)) (node (node (lf 9998691925767180) (lf 11564230922256) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25414683285) (lf 13217524908078) (lf 25414683285) (lf 25414683285)) (node (lf 30253882001) (lf 16798732839016) (lf 30253882001) (lf 30253882001)) (lf 32943220916)))) (node (node (node (node (lf 75403) (lf 33355323) (lf 75403) (lf 75403)) (node (lf 30249665183) (lf 8949631693648912) (lf 30249665183) (lf 30249665183)) (node (lf 33065624742) (lf 27427641396) (lf 33065624742) (lf 33065624742)) (node (lf 32939281045) (lf 15965226037286) (lf 32939281045) (lf 32939281045))) (node (node (lf 7048439726935172) (lf 215327) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 7661178377) (lf 15413595389976) (lf 7661178377) (lf 7661178377)) (node (lf 25416001708) (lf 34143796296) (lf 25416001708) (lf 25416001708)) (lf 128667)) (node (node (lf 10884489743) (lf 210255) (lf 10884489743) (lf 10884489743)) (node (lf 89647) (lf 24200636446) (lf 89647) (lf 89647)) (node (lf 8036632260609156) (lf 7330599735944200) (lf 8036632260609156) (lf 8036632260609156)) (lf 26511909)) (node (node (lf 14430743) (lf 23396675630) (lf 14430743) (lf 14430743)) (node (lf 7395894803) (lf 34135407656) (lf 7395894803) (lf 7395894803)) (node (lf 8318658068973708) (lf 8597238751192084) (lf 8318658068973708) (lf 8318658068973708)) (lf 34288291535))) (node (node (node (lf 39129733) (lf 33354337) (lf 39129733) (lf 39129733)) (node (lf 87715) (lf 13214557419544) (lf 87715) (lf 87715)) (node (lf 16257413685) (lf 7261199237939254) (lf 16257413685) (lf 16257413685)) (node (lf 111255) (lf 12943168665650) (lf 111255) (lf 111255))) (node (node (lf 53302923) (lf 199979) (lf 53302923) (lf 53302923)) (node (lf 31319216807) (lf 23398997020) (lf 31319216807) (lf 31319216807)) (node (lf 17062196783) (lf 30120394836) (lf 17062196783) (lf 17062196783)) (lf 114383)) (node (node (lf 23798817423) (lf 210267) (lf 23798817423) (lf 23798817423)) (node (lf 14910510607) (lf 27421874206) (lf 14910510607) (lf 14910510607)) (node (lf 14112033289) (lf 21511568396) (lf 14112033289) (lf 14112033289)) (lf 27037223)) (node (node (lf 9857674860046344) (lf 17481641819208) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8527424074368146) (lf 25009647674) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8389164252630158) (lf 16377557605414) (lf 8389164252630158) (lf 8389164252630158)) (lf 28627505))) (node (node (node (lf 52236935) (lf 206083) (lf 52236935) (lf 52236935)) (node (lf 6345029317903492) (lf 23125356568) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8471737899) (lf 25818595386) (lf 8471737899) (lf 8471737899)) (lf 25473561)) (node (node (lf 14038137640068) (lf 201017) (lf 14038137640068) (lf 14038137640068)) (node (lf 23533541003) (lf 47737884) (lf 23533541003) (lf 23533541003)) (node (lf 17070649) (lf 14522665423892) (lf 17070649) (lf 17070649)) (lf 51747)) (node (node (lf 13380115) (lf 205711) (lf 13380115) (lf 13380115)) (node (lf 12118160657550) (lf 6345166727175208) (lf 12118160657550) (lf 12118160657550)) (node (lf 8177645701662856) (lf 12116139991054) (lf 8177645701662856) (lf 8177645701662856)) (lf 31333140648)) (node (node (lf 15482395) (lf 6343651677450256) (lf 15482395) (lf 15482395)) (node (lf 8201194005) (lf 6556686083450926) (lf 8201194005) (lf 8201194005)) (node (lf 21273105) (lf 16241729263666) (lf 21273105) (lf 21273105)) (lf 16271067733))) (node (node (node (lf 20573393543) (lf 220433) (lf 20573393543) (lf 20573393543)) (node (lf 24607805063) (lf 7893826718952472) (lf 24607805063) (lf 24607805063)) (node (lf 96829) (lf 14044574554176) (lf 96829) (lf 96829)) (lf 42571)) (node (node (lf 23529856651) (lf 219457) (lf 23529856651) (lf 23529856651)) (node (lf 25413638821) (lf 6415121812836382) (lf 25413638821) (lf 25413638821)) (node (lf 11428729413) (lf 16795921606716) (lf 11428729413) (lf 11428729413)) (lf 124651)) (node (node (lf 4974933053049678340) (lf 51191824) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 23802501801) (lf 13216719601704) (lf 23802501801) (lf 23802501801)) (node (lf 5984586550283113484) (lf 11291507836948) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 28628557)) (node (node (lf 10069194215795726) (lf 14179335445520) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 12943601780884) (lf 14179597589550) (lf 12943601780884) (lf 12943601780884)) (node (lf 15421268398224) (lf 6274934884556836) (lf 15421268398224) (lf 15421268398224)) (lf 66973427))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a2a268863e685959709f87292ccc2ba11d80962cc9a6639684c6133858a1e187e21fe9a6268f9a6e38795952cfd16a4bb91992ccc0960ae9a4a11d8b326838b3e1e187ee1f887fa6949a3e69b84723e78e2a56584c63778e4e698902a3f192c642991965ac874622d88c268d816a17656b32059a55565cf9e11c96b26924b3f2cc9a0e02582ba692847613384be3788e163938e6215b9a6269b9a322cf9a3656587961eb9a3e69482ca729832e0c7835233583ae2738941565da6e40a851e56581ba0a49a29565ce7200f81626859d6645990a64b1832e3078fd12cfc2ba11d809672b84be2cc9a0e05a85d61c39d352cccb322cf9a3602582ba69287861f887fa68f9a6e11c8f9e38a959676996b3147856e1629a32698881a40a8fc64b190a645991962af95a70038749565da6e0618efa0ae9a4a11d9a5a0bf8aee56584c61629a6240a9795565c2ba69284763768dde39384ae69896b21509a321a592ab14492a300b85d52cfc1562cc95a61fb9a512ccc1863be80960ae9a4a11d84ce3938e663989a626969a6e2bb902a5e582ff2cf8d1a2cc42bb11d860617f86021789a666949a0e68d8ed60559daa4a89a5a39982fe132851e1bf856e1629a326929a6239c959668882ba0cb8e1a27b8c1e30f9a6e1eb902a3f492ca4b390ae42d92aa4ae8eb23c08a6a2b88a390aec46e0ae82ca68f88c220685b246092d61e2919e1d055976929a0e69483de1ea959619a9a550bfd2a26968e661819a6617f9a521809a0e1789a3676a81563b587865699a2275e9a3e1f99a6e38a9a6e6929a220558ed611b82fe429917a16c90e722f9a55436d28643942ff01883de27b90da44091d24b1819e2478ae22908c1e0bf88963f45d7b01883de27b815611b88c20af85b245e90a6436910206782fa2b88c1e29055a71e18ed611b87e21fe9a4a68f9a6e2308e2a3e785b245e918242990b647492c646789163f188661d152a31809a0e1789a3605586066998ed611b85fe6948e2e2bb92a275e9a3e23085b2569917975ec06a27a87e21f99a2269b83de309819e282920b43792d648252a31809a0e01a86066998aee38b89ea17f9a521789a3676a81563b5846e11d92a21328de23989a6e3c092b64ae90a642d917a48285b228288b62308c2668f9d7a68852a31809a0e1819a662bb8e2e17f85e268d8ed611d851e1bf856e162871a68c9a4a6988e724a895a742992b63c052a36999a0e2bb8e2e27e89ea0558ed611b9a52459917a4a89d6616b85b23759a1619c88b62308f9a69a9a3e1df803200f82ca0879a222da83de1ea8b325695dab0558ed611b8476008805202784b20259a5a68889ea38b8aee0f7819e43690de42990b645e920a16c8a0a22d88c23099a3e69b8e6f3ea877d12ec096688808e6838052008801e27a84763778de23858e4e3968e6212e9a626999a6e2bb8c26282920648290a642d916645e92a24378e6e68d846e3b5815616c819e22d83de24f9a5139bc5d618f869e1a6869669a9a1668c8ed239b80ae11a8dd613a8f9e204877a68f5da711d809e39984c5768d02e6925d9f2069a49766d2d64555d9738c806e1265d930b29d8f3ea88d21df5d7f75f9a22762da4a1ea87921ee9a5268f9a6e2349d873989d833ea877e00884cd75fc0961338de23989a4a69b87ae1e59a5268f88d275ec2ca1df53374cd84ce3969d773df9a6575cd0da481819e0bb8a0975bc6561969d6b6859a6a05d8eee1754f233578cce3674f1b3c68dde3c85d6711b80ae19b84e1758d0ee757d2f644d5d5b3928eb9089cc6e44f92e249c4223088802e0895d573ea87e63f9549b22488662259499754da5226f9a49697c9ea01d8a0a2809a5e29c8c266885a5f69b8a726975d4f5ad8eaa5e35d4b16785923938eb9751cfaa3918fd9750c1763b885dd489d2c2489464368c9a3a1909a353b2cd7a3368bf23674ec73b28dda3b15d3f35e8c0e3338c9d74ecd7a2f58ace2dd5d3705a85ea06e5d333bb8f55414d0524138e1174bdcda1099d2b0f1804d2afce721394ab32af8c762ac5d2727b8c3e3978a413b9ceea3b98d41748cce20ea5d1f33883ad746d2f24955d173558c2e0f99d134969d0f4b89125742d59613b95a1741d1224bc928d740c90e21f89c973fcac62bd5cfb3368d7a2f69cf23468d9973dc3160ea4bd335f8a562b38bd22dd4b7f35e8bda2958b7d73cca5635e8bda2dd5cef412906d73acd7a2f98d623665ce74128fb21df5ce33bb85dd3d7cdf237f8fb23d590753d6cf5e37b8f59737c38623ad1364bd91090ecc3ba24288c90e7c3b231f839d239c8ea34f88e5736c3560f08425735cf323cd821d734c6ba1465ccf3918eb9732c6f62ef818e0955cc735d83b672e5cc30f2841972fc73a20a5cbb2569cb5607dcba6079882215983172ed51a540885253b581f21e88626075cb70d0840172cda6a6998f6a68e416f059816e3505caf3818dde02584cd72ac46e19e88be16a5ca70b28779728c4661245c9f02281bd) (ReplayFast.packedGroup 6 0x13044bb1e184ba11d9dd239684c2132861a0259a5276cddb2688472769982ba68e8e4e1c95de711d809e39984c938ace2a2bb8f0112ec4ba68f9a4a1e28c36778da52777c61a774533711d84ce3999a5a3969a660ae9a3a68382fe2bb9335776c08e1334c371e184761e487966888c3669b5dd7692878611d878a1e487966949a2269b85f230dc09639884cd2dbcc3630f8c9e2ac876b27c80c62db8e9229944bb1e182ba68e847612e9a22025876a1339d773938e5a75d9a612ccced616a476b6928b3212e9a221e182ba68e84761da9ca63ea9a6e1eb9a5218689266999a5626b8f7e698857668c8822621476b2cc84a61e1876a774861a69487ae3f79a6d3e1cf866995dd3699869b0ae8699772ca066964b3312e9a220b2878611d8e6e69b9a4a1eb9a521869a660b284761df8fae1dc80960ae9a3a2cc831e771c3522124c3b39b9a6e1eb9a49141c47672982ca02599a666b850627d8d4230e832d141ce120138506384804e4039db70d9884912ec4ba68d9d7e17c9a5276cc7aa6925d8b00f85c21df5d7f11d878676244bb1e184ba2049d7e76c9a6e1ee9a4976cc4763988faa13380221de5dab3ea8fdd12ec4ba75fdd7e6925d8316285aa6838ed61879a6575fc2ba1ea9a521869d731a69a652ccc5761c9cf7e698469b3e19a3912eda4a1ee84ba69b458b05585a512ec51e1e182ba68e84763988faa133802a014808e0279a0e696815627a9a5619185a645e917e42990ae45a84ba68c85766988e2275c8f7e2b89db112ec9ea1378dae39a8e7675c8e1269a8aee3b79a650aec4760ae9a4a2cc9a221a687861e49d7e1ee84ba68f9a3669b851e15b858a3ea846e3989a3269884ce39c80220238e6e1de9a0e22d8812695957e1379d8245a92ee45f469b695869a771856e12e9daa1c952ab15b84761a59db61318dda37792a9771c56e12e82ba11d846e11c9a3668f869676d84c63768dde14387522465db7006801e1448dee1755dab15b84ba0ae847622d958a68d869624685ce377801e131558b22f88c6562491b1a585d112ec2ba7699a5a11d84c212e84bd1c9cb3268882ba1a6856e7699a5a1c99a6e3098e366928476246801e00b814a1318dda3938e5a1449a62699863e1a5902a68d8ed616d917a4299da9562da3e1f59a51246cb320ae869a15b9da6696872669b9a4a11d891a02384c63939a6240a9a223098e3601c89ea3f492d242e920e2829a2a2b8829206f51e776d8915246cb3268882ba1a6856e7699a4a11d9a0e24688122059a3e1f59a52269958a39684c6006850a18f869676e9a35246da0e2cc9a220ae869a15b9da6696872669b8c2638d9a4a47987d669489a656283de396891a47590b64b38fd240a9a62763ce8e3af51e76889a6e3098e3601c9a4a68f88060af8f9e76f919642991024b182f63f29a2a226889627396ad1c9c69a15b8b3268882ba692847639884c6130808e1f987f26839a3e69483de0af88ba20589a61d0919642991d2244469b2cc9a220ae9a4a11d9a3211a872669b8e6269588221a69a521fc84c2133851e162801e008808e6989a0e39c91e655f84de45a90ae45f919a7609a3676f9d8e68f5dbf0af8741760c15616d8ece3b58f12699557f19a9dca68d51e722d8e6e68f88c668d85da3b88eee699916f3d89a691a6da561c99a6e39882ba11d869a22d88ba68f87e6760469b11d82ba68c9a5676f9a367729a4a269882211a8b326889dc668383de55f869e1a69a6a6858e7602b84ea45b90b64799dcf417899555fc476695957e772c63e1a1868275a5dc768c82ba6929a56208872669b8e6211a8b326888476023816a13184ce147858a1f99a6268f8e720af874246690ae45a84de18f8686770c5d63bb9a6976fc2ba6929a562699a32208872669b8e6211a8b32688847619a88be76e9a0e02384c6133851e16287e66989a3e39c82be1378b3e1d05dbb0f781562449db71699caf76b91d1565cee23c4472768c9a4a1c992cb2089a554abc9ee0278e6628e4e1f37f8f112afc9ee0278e6628f472768c9cae68f8b3268882ba69284761c9851e1629a62387902a39c8abe3078c2669689ee0278e6628f84ce29a87d63ac92ae42e91c275488a12afda321c9858a6988e720ae9a4a40a8e1e147846a76d90a645984de2af863e02b9a1656591be42b92ca3f4559769288a2268959668a5db73879dab4b18fd11c9cb3268882ba6929da66968e363099daa698902a1c98fd176ccf1a69947271508e7211a92c64b290a642b916646f84de228863e268872576acb3268882ba7699a5a3099cae68f847639384c6130808e1f59a0e69483de76a558b6839a220f7958a6965daf4ba917976ada5238d9a4a7549d7b4098fd24b390b6475891d3c5cee23c5558b69982fe2bb958972bc46a2cc9a220ae9a4a0af8f9e206874a46590a64b19cae7699a5a38d8c264098fc972bc2ba692881a11a8f9e2cc9a220af874a46690ae45a919642991ba147858a698902a39c8abe22884de)) (q (ReplayFast.packedGroup 6 0x1de816205e8dfe4139a0e18c8d4276e8f0e6888d660cb5de3141814a43182ba1909a3268d846e147861a6998ed616b917e42b916a4b284dd75cc506270849e12990c60ae864239a9de275ad0c668d84ba11d88fe75a90e65ef5d6b01083d241488f1270c14a43182ba1909a3268d846e12e9a3a5d09d6a22d85a645e918242990b6474919e2708dc66929df668f87d669489ba24549c305290c668d846e0ae864275a88b6169917e42b916a12e974268c850614784de7599a160589e0268889c269487d675c5e031f89d737679a3d270da0e4319a3611b84ba0ae89c268e5d6b0ae90c61909d692cfc74a2cf84d9428d0a20055d6b4319a3612e974277b9749431c2ba68e9a4a43189ae69550c74319a554cdcee272c50c775c9a4a141851e0ae9a3a11d90c642991664cd9a3211a8652208919613784da39d80ae75a5337780816a05d9335780c50615d9a6275c82ba68e84763df8f726999a6a3b886b217555971ab80c21758dee1465337683850615d9a6275c82ba68e9a160ac865e08c93364fd52cf2459a51431d18e431850614782ba68e816a05d9a0e685865e08c86f9431c2ba56590c646385064b384aa75c851e0ae9a3a11d85d618f86fa72c822a1ad81ba6858232683559714192ce12b9d7256552cf75c82ba11d92ce7808e4e133808e78186b65659cb1781da0e12e82ba68e9a160ac82324fe5e034b385060ae9a3a698859e4cdc6b23dc9a694b3dd7214182ba11d92ce68c857669893361758ee2431533775c933577fc5763e39a6177ec3ce23b5d730ae9d7177dc46a2068745774d1664ba918e1be5337007816a4cd50ab42a801575bd2d647552cf12e82ba68e847675b9741465c63e11a882213784da39d80ae69a86b668550c73bb9cb142ec9a224e4dbf3078c266968c3b27b8a432c88a4130dc9ea38d8c262824b1f11d80961fb84cd2c2cb1e2c28d41201d2ea465472726a88be24445f70e185f34319119141da4a17c9a5230d9a6e0ae9a3a26e87266839dd230e8db236f8e366969da677985f668d850605585ae45e90a64748fd268887e22014fd36839a5212e83de2474c3b7748e5a1c99a0e0ae9a3a17c9a5226e8c3669b84ba11d88063f48c3a13285f61f89a361419a2211b81560f7806224791d247591da42990b642e917a4b390e216b819e3738ae23f38c1e3099a5a75ec9ee2904fd31c99a0e0ae9a3a17c9a5226e8c3669b84ba02780966969a220f78c2675e4fcb4098fd1201ddd239685f230d847668f8fca30e84c202588053f2c47277482ba68e85f269489ba12e85f668d85063f25df30338c9d77ad0263f15caf4af92d13f2c8c27609cae24547270238c3a18787263f25d774399d813f2da660ae9a3a3df9cb26988f173a08ebd30ec2ba68e847675d84c517ccc3669b82ba68e847669285f202386161318e4e698855e40a96b517ccc3a69287d668f87ee6888c3669b84ba683806217c9da669689ea38d8c261d38a0a2b88fca2bb9a663968f153f2da0e17c9da66968c3669b8e3630e87ee688806227a8c2612e87d668f9a4a1d38a0a0af8f9e0ae9a3a68d850677a90a6440918e4b182f60be8fca063889a22586f977acc3a1f59a3e11c917a77b85891d3c2be3e78472481920e42990ba46591064b49dea1d245f330e87ee68887d668f82be30d9a6e3e7847212e85f21869a361419a663b5815616b918242d919e1d39def5629a5577acfca21c82f530ec2ba68e9d7630d9a6e7799a5a38d89ea11d84c213285f2185861a014809668d85066839a66688846e0558ed62bb8c2616b8a0a45e92ea4814c3711d8e6230d8c3a69487f217c84c130ecc360ae8c3a75cc5f675c5dd7030851176fd2ee4645db369a9a1605d9ce175fda32142850e00b8dee17756b33a39a6130ece6212e82ba68e847613084c61fe87e60239a226929a3e68383de26e8c3a22e9a5530ec47224491d242991965ac9dbd30dce6212e82ba68e847668d846e1418c3613084c61fe87e61fc808e6889a4a68f9a5268389ba2309db930dc2ba75c9a3639884761869a5230d88b62309a3e1f98e6e00884c930dc61e683861a694850668d846e12e82ba68e8c361fe9a2269289ba76e450768d82ba68e864219285060309a1530dc61e683861a6949a3611b8e6212e82ba68e8476132801a0259a2214189c32709db9141da360ae9a3a11d863e190864e1448e9669a44bb14184ba22d878611d8c3a6928c3668f9d8669b87ba75f5d8711d9d8575fda2202582ca1338de21df4c3b6928c3a68f850612e88b61e184761a69a661869a521ea87ae6889a6e0b28e6d30ec50630e84ba68d88c27784c3b17c9a5230e9dd668f4c3b30e82ca76c4c3b14184ba22d878611d8c39237d2ea45945071e1847611b847268d9a3e77a9a4a75f84a617c9a521ea87ae6889a6e0b28e6e3ea85c217188e2237850575fda4a11c9a3e11b9a361e1847675f9a2202582ca1338de2398877e69b88d21eb9a5177ac46e68d878611d9dd239685f6) (ReplayFast.packedGroup 6 0x6958466453832a16b85a636c8ed622f9ca26999a521838db50cad18242d919e0ca9a3245f90ae45a914e02c9a2e0199a5602c9a2e11984ba7288dae137882269244bb02c9a2e1499a490f4ccd2327432b481914e02c9a2e0199a560ca9a623a383d268f84ba1e18506728869a69689c269986c2696851e3ea8b3d36dda3a1519a492cfce4227a8ec229a8a063078fe9270c9ea02c9a2e4538066728851e4ad92063b58aee38a8a0269b8a6a3918ec11a6c78602c9a2e1a69a6e69287b268882ca1c9c09a30f832d1a6c0b21a69a2d1b0da6e1a6c7b669245071e180b268b8e1638e8e3e69b9a5a3ea8fea30f9a4a1ec9a2112ece8e02c9a2e119849a1228e161478ebd0f4d14e02c9a2e019846623183d21268db61d1881669243d302c9a2e1e39a490cad14e02c9a2e0198e26728855269242bb3ea9ca502cc0b20ae9a3a77f85050bec3d20f3804d02cd0c60ae864268c9a3611b850614784ba692859e39380b20be9a3e20684de45a90ae45f919a0ca9a522309df637385a90cac32a4319a3611b84ba11d8b1e68882be1d28dce3e785ae69b81561fc9dda683432b4319a3611b9d821a688c20559a521859a0d0bec0b269290c60ae864268c9a3611b85061479a5620884de45a90ae45f82fa76088be69486161869a0e69981563b585ad0bec50614790c668d846e68c82ba19080b26929a5620884de45990a64749a3a26b84ba0be87d656292cd0bec5061479a4a68c9a5620884ba0ae90c668d846e19080b21379166429916a42b917e481859e39384764cb974213386c2014808e02780963a09a0e6969a2275281561628a6a16b88b636c9d862818c2669b420700285ad02cda4a68c92ca1c982ba4319a3668e80b20559a0e1878f8502cc5061c9849e1289a3239a8dca3708dae692820643182ba1909a3611b851e12e9a3a11d904e16b9a3e45e917e42990ae46e920645a84da00080a269589ae02c889e688836e0b2832a752804e3078a6a27b9dc902cda3243182ba1909a3611b85061478dc216b917e42b916a13680b202b800e00091e245e90a646e91024139a3e1c9849e39e8e7e1678e4e69284ba68e99aa66889ae228889e3328c6e49c90c244f902666a9a6e3ea8fe641e8c1e265899a0be83ba0ff472739a8dca3708dae14182ba1678e4e431864268d846e1c98052023809e0259a0e6969a22055904e16b9a3e45e90a64819d4a29a8a063078c267559a6d1c9cdc614182ba1678e4e431864268c9a3611b851e12e847613387262709a521f58b1e68f9a2241382be0028b3d270c47614182ba1678e4e1338dc2431864268d846e2709dee16a49c30ae9a3a69289ba1c98476141859e39384ce68c90c61909a3611b851e12e917a45f90a642b91ba45a88a2136800a4139a3e1f9902669b472769292ca68c42073f38dc62709a3e081801e43182ba19085061479a3a11d9a4a1678e4e13387e21f587e66889a5269b89ba569917a429918e47492b64b186fa08a97be3f38dae1c99a1608c9a0e0728ae236f8f026994dbf12e8dbd1c9d0c668d84ba0ae9a3a0589a0e69583de1c94fcf0ae9a3a69289c268f801e11d8206141859e39384ce1f59a5226e90c614795a645e90a647487e26888fce68c8fd268d57bf007847608185060ae859e39384ce569917a42991d268e9a4a2709a3e1f59a5226e87e26888fce4319a3268d851e3708fd37599a160588fd1569c14a43182ba1909a3611b9dee1694fcf2709a3e081814a00790c60ae864268d846e12e9a3a11d916645a90a642b91d24b1917e16b8db23738ed66998e5a13387e21f587e66929a226949a6e26e8fd236fcdbe3f349c3081814a43182ba1909a3268d846e12e89c245a90ae45f919a16985ae2308dce3b59a526998e5a2c79a2269282be2068749270c14a41390c60ae8642270504f43182ba1909a3268d846e141851e12e8dc237185ae45f918242b90b6692916a46795a5081c14a43182ba1909a3268d846e141851e12e820668f869a45f918242b90b645a919e4138dc669295a720695a6136504f43182ba190814a0819a3e1a6917e42b916a270da3268d846e141851e76784dd1a6d0c668d846e76085ae2308ed6694861a69942070819dde6948506127803e43182ba1909a3268d846e14784761a684de759881268587721de817241388f11a6d0c668d846e45a90ae45f9d75081ddde69489c205290c60ae864268c9a3611b85061479a3a3708e6a39d85ae69a917a45f90a642b9a4a46391e226e86fa1a69a661878ede683823268582063d39a5641688be2088995270da4a14189c2127814a43182ba1909a3268d846e14784ba75a9a3e20697be694861a6998ed616b917e46090ae42d916a46784de1368dc656957bf23f88c223997bd75ac506270849e129803e43182ba1909a3a11d9d727789a5226e9dba1df8df275a5dbb694850612784a6052803e00790c60ae864268c9a3611b851e12e847666999ae22d83d2169917e42b916a1379d662049a16))) (q (q (ReplayFast.packedGroup 6 0x68851033908e8e15f8ebd431da4a26c88b240b90266989a6e39087de76a4b3f0db85b20ca9a4a12080b268b8526208957e2cf8dbf11991ba47092ea4af916645684de1368dae0008495229c5b269580b268b846638c88a66988ed236f91c24af915a1234ed302c9a2e16c832a6928482119851e1499a323a390a66858e2a68d8ed6057867616b91824b591567659a221f6893d38ac696173802e1444dbf69588a669880b268b8e320db85b26959a4a1208466123914e4ba916645e891e68d8ed62cf88122089a323a3857e429850e685863e3b44b3f26c889d247c36e16c9a560ca9a4a12099ae3c085ce174802e007803e010817637f8eee1e09a1669a88120d4868e2279d2e5d2894e58248a769280b268b855238c836e16c832a119848e45391524ba92ee459917a46f9da222c88aa25589465d28b323c09a3516cda4a02c9a2e1ec87b6688891e69b432b0ca860e69985b23de9a6116cc32a1799a3669284826958b3e38a9a3219d88a50cac32a68d85ee69985b23d99a69247c48243148a74299a1516cda4a0ca9a3602c9a2e1199a521e985ee6998e3217a9a0e019849a45392ea4598f0245592d647585b20db8eee2299a6e69589a62474a433978fdd229c0b268b84666929a521e98e32019849a45592d647591524bb91be1209d52409891622c88a622d851e149881275f491f3ea9a4a02c9a2e1e9848224789160f788b668885de1fa9d890cada4a0ca8b3e68c432b69280b268b9a521e98482119832a290855269890a66859a5605786764634a4369280b268b87a616c836e184914e45492ea4bb917a46f8a4216d86a636f45b712080b268b8466467850e00c80c237c8e961e09a1669a88b60578eda19f85b50cada4a02c9a2e69487a6119851e1bf861245392ea45e832a3a5919a69a9a1642dceda19f8ed305785ad0cac5b20db9a521479a4a02c9a2e1e9861245492ee46f8a421bf848214680c26859a5605786760ca4a4369280b268b87a6204889e2699a5516cc4823b49a3642d9a3229080c21a885b2694919e1c591da466851916cc5b244051db16c90b668c8a421a88ed268d9a4a02c9a2e6958e2a69487a626988be5f087525f745b312090b668c8a424299a6203086a239b8ed268d9a4a02c9a2e16c9a521e9919a146881269589a6430519b0308e6e69280b268b87a6184914e4ba917a466519f39b9a4a02c9a2e1e9861245392ea45e8482144919b3a58dbd429c6a23a3857e7754e6f692848202c9a2e14785525ac851116cced268d860a683815602c9a2e019860e6998ed638c90b668c8a421a89a4a1208466124914e45492ea4bb917a46f85b222d9a5625b867a2529a6a3a59dd615f9a62466919e39b9a6e1ed90a5467da4a1e187de228902a69b519b69280b268b82ca68887b24304a433b49a366858a4219d9a55290ced268d815e466461302c9a2e1198a410cac0b268b846669588be169918245e92d64ba91560ca848e6838e321849a65466da4a02c9a2e4409a521e98ed268d8466695918f26988be47951033b48e2a68d50b73b49a362cf9a493f3c0ae19b846644084e236b8dc21238fce42d5103119916645a92ea4bb914e45f848e36c90b52cfc0b268b85261199a5619a882238a9a521e9904e4ba914e290c48e2cf848a38c9a6e2909a6538ac0b268b8466183860a6998e2a6834e6b1fa8e69439d2be47650c70b287ea39b50c31198e2640b848e22891524bb91bd42dc15e19b85ad13ac82213a50af22f8915429d02a2284fcb44192be4564f9b3578c493b4ced217a9a0e1799a5268883de17b9a6602c9a2e1198e320199a4a69487a612691564b591d6754891d3b4da4a02c9a2e11985ee6998e3217a9a0e01985e669487a612690a645592d64ae84823e687ea69b8ed20b280b268b846638c806669287a6126915a4af92d20c88c1e3f2468711985261a184dd3c0c0b268b869668c9a5614991953b4c0b268b8e32007809a6968aee3c08ece3b485de1a79a693e6c2ca1799a5217b9a6617a9a0e42980b268b846638c806669287a6126915a4af92d2120877e39b8f9a77a9a6d429c0b268b846638c806669287a612691564b591d622d9a562698915413d16645e84e93f4c9ea2bb8a093f3ddae4534e7f02c9a2e69b8e3a3c48f1a3958e422b89a5a6979a6139ed2864844e6b38e9a6d2c3cb0e2c98d4138aced6055832a76b85ad13ac66a22f85aa1698dc200284e9385ced63c04dcf27a8c262814dcb1208dee37f851a00c8781141c15e1414dbf69a9a56193ceda72a450702c9a2e439850512ec48218f84ba192c02e00f851a37c878112ec63e120864e146803203087826858dfe19284b9193c63e37b8e961779a6a1939a3536dc0b268b805201d806e6969a2230f82ca0cb4a4339480b268b805201d806e0199a5a6889a0e27b8c3e2904b3f1198e3a1f0848d270c14e08c81911b0d1564b591d6245469b45e916616a85a6370800a138450711985a512ec5de68d432b05580b268b8066) (ReplayFast.packedGroup 6 0x68d9a6a05785d216991ea4af9185174c9a277342cf69280b268b852668c848239b974200b86761a39dc268d42bb17389a216688b60ca85d214782ce0ae87862489a52184891275b91550aec2ba56042cf17385d21c8870a147859a695832a692848202c9a2e66b88a6683806619382ba5d693fa5d08822063898a2619a325d89766583904a0f288ae1de803e0b39cda106959627388f122bc48237c8fae3d7851a2b380c20338b750aeda4a12080b20ae9a2d229c8a617385d21c8870a147859a22d9a560ca9a4a12080b268b846674d81ba68d802e00f814a0589a1619d974616988224609a324b5857e14691566988df2389877a1e1848d229c5ce174870a147859a695832a014864e008801a692848202c9a2e1de8df23ea851a69b9a321ed88225d6464f26888b602c9a2e1198786248848a1b09a51174c5ce268859a22d832a174864e1e1892269486c2184464f692848202c9a2e0ae96a1174c8b60ca9a4a12080b268b85261549a326988e8e14385161a58712006802e00c9a36238918245e92d64ba915647485d21de8de23af45d326888b602c9a2e11987862489a5224481ba68380660f7849a39a9a21173da560ca9a4a17385d219388ae1f688a522bc0b268b832a69585ce17488ae69b8e3a193878616688b66928466688880e01b88d21269a3645392ea45e88e25ab96a621996b5238da4a12080b268b8466149855268c9a623a390a61439a1618f815e16948af1939a4a1f788a769489a65db96ae21b9781193da4a12080b268b82ba5d7975a21796a1174c59a695832a692875217489b25d745d316687521739a560ca9a4a12080b268b99ae1ec87b61e99a2269b9a5276488da68d89b25ab85261549a326988836429906a685978a19d905e5d386a669a45cf16688b6695832a692848202c9a2e11999a666b851e1739a361749a32208957e1a692ea453864e1d4867a1ec87b61e99a2269b9a5236d88da23584921d9ce3e38c9a5a699809a2c29d2519ec0b268b8466123848a38e8db669b464f69289b25db45d314785ce68d859a22d9a4a12080b268b846615f9a6238985d218f84ee1a99a6a3b685aa46092d6455848e1e182bb1ec87b668882ba69b45d302c9a2e6988e261739a361669a560ca9a4a11999a666b85d220487661d4883220d89b25d7974e1ec87b619d867a6889a6e6859a6a36d8b6e12491524bb91be40b88ae0db8325174c8b66959a4a12080b268b8466174851a3a59a6a3b6867a16a974e5d1918221492d6455848d174da5669299ae03080ca68586765d39746269895a694960a2358425173c59a695832a692848202c9a2e66b88d22389a521e989a6184975e45387524ba976e45988223c09a325d3898a5e285ce69a90761a38e9a46e45cf3a58eee4a88519166da560ca9a4a12080b266b85b2229851e174859a2479a52269861245392ea459864e5de933222f9a363c0891a173974e372802e007817625e883274b9611193c5b21478482184914e4ba917a69289a602c85d21669a620ca9a2e1c28e2a6998dbe68d88be193974a69a86763a59a160309cd220490c138ac5b2147861245592d64759a4a2698e2a42b9a3538ac0b2174859a698832a120891a3bb916d37bc9ce68a4dbf3b88919247c32a43145d314785b20ca9a4a12080b268b857e68c882255f8dbe1749a5226c9a2a22889ce4099a6e1f78931174c4820ca957e692882216c80b268b8466184914e4ba916641384de68d8e764659a6a3bb85d1229c8a6695832a692848202c9a2e119891e149855238a9a326989a364299a1619d815e37b9a5226988be52e85a65d2886a45f86a64bb9a6a4789dcd37bda4a02c9a2e1499a321549a623b49102699491f695832a2479a3637b9a52431d19e68a4def22f96a9247c91e6954b3f02c9a2e11987de1f69a6e6888e3a01b8495247c5b20ca9a4a12080b268b84665a8891e3c091664ba914e184848a4639a51247d69e17385d255f802e37b851268c48a716c9a562299a522478b3e68d90c638ac32a692848202c9a2e149855268c9a623a38e292cfc48269289a60ca80b268b846622f96aa149855268c9a624299a1619d815e5d285a61a9917e69a92ee4788b3e2049dcd2cfd6aa5da886e5df491f2cf84822299a526929a56269836e16c832a147870a184914e45492ea4bb916645e91be227891e204882268d9a3222f864e5d29a6a19d8e9646eda16466c0c21464b3f2299a526929a5626985b20ca977a22f9a362cf851e431c61245391524ba92ee45991be2474b3f69289a60ca84825de88be68d80b268b96ae2cf85261749a3237b8e292cfc9a602c9a2e5ab977a14988be68c869668d48a7695832a69280b268b88a66998b3e68c90c614785526988e423a38ec2466919f2738939466c4820e79d1e0b287da0d48771431da4a0ca8b3e68c89b20db85b212090c647092be456919a273839e0b287da1df8e1f3788e1d466c5b202c9a2e11991026988e26768849660c918f01b87da)) (q (ReplayFast.packedGroup 6 0xf0804d39accb62f18d8d323cc8e3269cc107ec1fa2f44e2b3038f9937bd2024524dd33588bee3674dc34b891b136fd29236dd2e24444db3360841a34f9069235cd6e0ef8d8e4a292f60ce897a23548db2369135310d0464108e1130fcd8241290752dbc1f62dd4b3f3038d663124b333038c492c9ca0e3104b233908f112c3dbc626e9ba12c2cc0e310499f0ee89060fa499b0fa899717e910d16cc3b60ce85b2100491f23a8381051c33a1a64143050801a051491b3cd8f4238449130b8864b3028649238c73a71f48db4bd9289235d13610048d336188af0d88419198ccb23028661229d29a47f483708b83e51d9c75221046c30d89cc11abca562ae469b35d894e0ef84011a5c712278468f2a48687495867b4bc921d19dd2e2496466330c8382197d2564bc910d193cd8241a464b30c864749692e244983e9190c3520e946134a6914517ed2f244845db0d485cf402884116dc3b673185b30fa85a744d92f6447459b0d29cc1162cd7a3c845070f18419124c07612444eb3598a0e31144bb3a78e9a327432b41282cf40290690aec5ba250426b3978c3e3fb42073908ebd072ce463af415f3948f11055c26a06e40b3695815e18f815668c82ce16c832a45392ea45e916669280b268b82ba68e8546119882246584de1369a363708205057c0b20ae81561649a320b385b20ca914e4ba917a4599a4a68b9a3a15184660579a361909a5626b84ea1989a51057c15e1939a15057c15668c82ce16c832a45392ea4599a4a02c9a2e0ae9a3a151848211986563f380ae68d84e239d9a6a738816a68389c617e415769582ce16c832a45492ee464914e4ba917a69280b268b82ba68e8546120846626b859a20484ba1be815e683823268581ca1ae86ae69a9a363b6815616b41cb03085aa1688509057da4a02c9a2e0ae9a3a15182ce166881212e89ae16c832a45492ee46486fa08a914e4ba917a120846666b85061628dca0729a360579a5219885a23a385aa1469a16006803242d878269a8f5222b81bd057c58a68d82ba68e82ce166881212e85b20ca914e4ba917a12080b268b846622f85b616985a205785aa68545070ae9a3a0b3859a20484ba69289ae16c80b268b85460ca91524bb91921be85da68d850668586ba173450708a82ce16c832a4579286484914e4ba917a0ae9a3a12e848202c9a2e11999a666b85060579a5216b8ed669986220708ae22c98b22696861206e803e05b8fb21e0461302c9a2e01d82ce1208022022877268887de30d9a6d176c2ce0ae84821ac85d9166da4a0ae9a3a26b82ce120859a18f864668d86ae1ac9a1617e9a0e176c5da72c45fb0b385b269280b268b82ba68e854618445db3b8816a17e85d9191c59a18f9a4a0ae9a3a26b82ce16c80b268b8546119832a453915245792ea4bb928645e91be4649212228889e1be836e08a85ce1ae9a16141815e08c9a5216b9a0e3b38db23748ed669986220708ae22c89a5a19180762808a0a06e8ea2307803e69883227518e7d191c2ce16c832a45792864849a4a02c9a2e0ae9a3a15180520229a222828c360b89a6e55687de742459b0ae9a3a16682ba68e8f863a5865e0ae9a3a1629a361919a4a26b80b268b85460b385b20ca91524bb91921be914e4ba91de66b8ede3d58f52416899626688be0fe9a52192801a03080ce6858b7608c8ace683862207146635a796be24b96c5192c22a0ae9a3a12080b214482161689a1639082323ae9a0e2f48649197c2ba68e858a68d864602c9a2e0b385b20ca914e4ba917a120846666b802e010814a07285ae20d8ece3b58eda6999a6a3a58f5214485a23908e123ec9069162da4a0ae9a3a26b82ce16c80b268b8546162864e685865e05a9a0e184c2320ca86121be465f0b382ba1209ce24cd85dd193c2ce0ae848205d9d427389cb1184ddbe454458b0b382ba68e8482198865e76c42cf69280b268b82ba68e88b669589ae1629a362349a521e986c20b345d32088e761a145ab3a39199162da4a0ae9a3a69589ae22d80b268b8546120846619185d21629a520b3914e45492ea4bb917a477869a46485a616a9a321be814a0578ece3a5822a68586ba0308f52734821641688120fe899d162da560ae9a3a19180b268b9a4a26b88b6151846666999ae23688d6184832a45391524ba92ee45e91921628b321be9a0e699822a2c3864b18881c1184c2ba68e80b268b9a4a151846666999ae1e187b21ed9a2269b8db6184849245392ea45e858a2cc85aa6839a663b38b0e1888e523c7461302c9a2e66999ae1d945d30ae85cf68e859b3dd9a690cac2ce6949a4a02c9a2e0ae9a3a1518b3e19e42cf69280b268b82ba68e85461e98611072c48219241c3070801e07242bb69280b268b85ce0ae87a637b9a510aec59a0ae875220485ce2689a560ca9a4a12080b268b82ce5a8870a5d0957e68c857e4309a610b3c59a0ae875220485ce22d9a560ca9a4a12080b268b8466149855268c9a624299a160b3863e1a586a6) (ReplayFast.packedGroup 6 0x21813568fd00a4195a3702d81354a0c1d64a05a3304d9a2f00c831d68ad04a1935a233c89141685cb2a0248a3d683cd0a2bd59af2b48e1166ac3ca10959a700f831d668c07a2cb57df3919cce37c8fd91a1c68630a4ee744f92464a04b6b3b98b6a2b757c32958b755efca462d5578b0cf88720e157832928b4d5dfc08628d577b3258b755dbc33a0ed83fd5dac9fe4b48af25d9d236497533735489fe4cd92d119eca8619e8af1466ca4a466575f0d5804d5d6ce5e28e574f2b38b713fbcf2e2d54fe33fb8de23f842d30d582d14afc6862a250bf35682e23c089fe4af4dd742f8dd55d2d00a19356c73368d99582ce4a28e555b3d88b494bdc65e0df52f313b884913dc4f676d52ef3578cce36652eb0278e6613352e32b18b494b7cd4e5b152d71d488394b0c09a28e52bf19792d14accd6236652a73578da14a6c07e0218c454a1c36602f8c9d4a0cd7258251d32e691d1192cd561924e6f0d88e6d16ccd7616c491335589111d3c7961d3527f3619d2d477cc0a7454e6b3fe91dd235ccbe23547c71f1955935bcd6e39a449338f84913f4ce2e3f44a031199d951d2ccd673d440735d8405136c46a136474711e9cd111cc4721d2474311c874516bc4721d044e311a84e1137c46a137446f11b85ad27ac9ea2804a0727a8a05282c9ea282448f119848d126c4661264b4f35c8b4d30ccc0a30c4c2b3028c29103cd7610343ff35d83fd102cd761024b5735c8b552d2cd722d24b5335c8b51125c466125448b119848944bd29a44b40174b5801542ad2ee42a51534bb915148dd2c248d50fb4b090f945dd2c245d526f4b8926d45cd2e245c527b4b892dd49dd2f249d52334bc9231468d2f24684d0f4bd8d0d471d2f647151ef47b92b1485d1ee48550d34a190d1470d2be47051074af9105428d2ea4284dd74a98dd5343d27e34352774a08d0d31bd27631b527349e8c6d49bd27231b50b349b8c6d005d0b2005574739c84e711a84e55d0c342100cd7610056c732f8d8f35b8d8d2c9ccd23598b255afc34a10656b735d9cb9374cd7a3744507361850530dc07230d45ab11e85a95acc47a77556af11f9d415aacd8273b56a71209ce55a8c47e73844cf11d84cd132c4761324a3327b8a3128fc9ee28f42d330682d1131c47613144bf11d84bd145c47a145451b11e8519369cd7a3694da335e8da1367cd7a3674d9b35e8d99144c47a144450f11e850d142c47a1424c533038c51311cc0e3114c4f3038c4d2b7c9f62b74a3727b8a35059c1667274a3b27b8a392ddcd7e2dd4dab35e8da9299c9f229945df11f85dd175c47e1754b7b35f8b792dccd7e2dc4b8335f8b81419cd82419506f360906d5a7c0b268f477f120877d1e0c4821e0477b12087791dcc4821dc4777120877552ec48272944233618421105cd86105441b3618419107cd86107507336090714aaccda52e50a711e90a5178c5e24aa56133369ce9583cd8673644273618425582c3fe3428b4d569ca562f78ab9565cace2cd558b01e8131560cdf23af557f35f8a56327555b1ee87ca70554bb35e8d622f98d9d48ed29a48e467b19e92314fec3520ea53371a18a85448d12240d41ef07981ee01353330d28e7d4cbc99a0de459b35e8432166517b0c591794b6cbee114522335d833a100520335582e226744c311d84c1451d2e24884c2f30282e22679d1230b48a745188a62725133480913140fd03e25d8ed1474c0e24744b6f3618a562f78b6d0b3cd860b352d33028c2d4b3c18e0fb46630b78d563f08661474d1d209692cb48892e243d52c72928a8d462d2c246286914a8c38a43b518735691853b2c4463b2464b0bb864949ac9fe2a152630bb83e920bd13e370882d42fc0164a190bd496c33a0e052570368385263cd762639cb50cacd820ca4127049839d492cd762619cb548fc5fa43c52134899115481d29a49850ff48090fd47ac37a36d90f5479c0c608751e3442838b4bd923d0dec38a3178379446d11a35c8b52480924d477c98a46e4fcf35e84323f351db3028cae0bb8fc23558c312c9cc0e2c951d70638b9209544eb30384e9474ceae33080e22928b9a2a351cb1d485d946fc1f21184f0332c8f0146ec4d620b51b34b0918946bc2e20fa4c4b3038c4946ac9960e05113356818e4449d0e0f9519f36183620f28425466cea22a351970ee890a0b783e9463cc963248841461c18e0f951832b38d4145fc2ee3558fc2192483f35e832920ec83a326883d45ec35245bccd60e951673478d2223b46c336186c1455cd7a3f3514b2d9822122bcd2234488ad44dc126747512374692d9431c3ae0e9807e39b50c320a90b723290af46b90774bc91c941acc0a27f8c29416d2f646a504f1ce9c753f3ccde3684f9b3cd8f513e1ca4a3d7d2f649a8c6d3d4cffe4018e113c8d2c24924f1f03783853c0c2e20e04edb3fd885a72f4c8f361904a32390693b4c73a0ec4c4b0c58c493b3c0de0df44c339384c139fcd867304e6f3618e6e02d842139bcd862348506)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc2c605c804d7d2c0c27be5f471a785d57d0c7022755f3f1359c3155bcea655b5f3b3a8956d753d6ba3a99d4d7cdc80e0b287817ccc9a21c784424055f2f00680320c85f2b0e5813100dc03600e8f517c9c7162755cc33299cc17c8c42e1065e473299e457c7c90a192425f063825d7c6c71e2755e4f2f58d9972fde4e44e5c7b17e9cbd704c1060135b7725b84d66dd5c0f16184bd6cfcd4e7809d516cdc33e46accbe46a5b1700f832d448d1226cd9c121ee9b156cdc7b61ec9b3d448dc7a6cd87ca7034cf732b917d1d1cfc244843f73a587450f8c3e233d83f57c5cb5233b8d8d7c4d06e41c9006310420332583560d782022dd5f0f0838203080804d7c2c0927c1c16206f416b05a81bd7c0cdf63808f55383cdea0098e0e0c78fde2cc5eff3778f557bec51a4018e964195ef74508f2244f8d767bd52133328ea203783864848a917bdc1d6292926e33fccfe2d35ef33d296a97baccca0e05ee73338d5e7ba8faa52e9eed3eccb0a7b98b313ebc7763ec8fae1935eef3f78e5e3115eeb2cc8b0a0b29ee7026831d7b8cd1e34888f17b7c4ba1465edb5839eda109927e34e8a622dd5edb325835e2dd8ada0135b7f34e842513accd213a46571959b7d7b5c08a0248c4507bdeb607b5ed33c88c6d07bc1ee74adeb6108841e0d79d29043cf5241c41030438102013461f023861d7b3cdbe3c05ecb3108f9b1938f9a41b5ec710d89dd7b0ce5e3845ebf0f2841d7aece5e2ad5eb70f0835610651b776889e90b4c3c20b44edb25c83423b683be46d861210350af47682ee242873a42b51ab0b78d4e46a91957accac62d45eaf4249541518d07a5185eab3b69e7a72d5ea716e88e556cd07a56c5ea334d906d5dac3ce1de575f0d7975d556cbae2b1955a5da5e9f07c841d7a0cd627a0491f0b88cb20ed891d42dc73a25c90b63b65e9b2f88da5548ccae33095217a5c1f21085e9369a8da231e8c7e36c5e8f41e946d69acd223479a6a1934f8735c8f857a2d1464088a857a1ccda2fc8da9448ccae4488c317a0cbee3695e7f33280de5e24edb0d08ed979ec61246d5e7778b840d5d9cd5227f97653b6c9723b6491f0d0891e5d0597b292997979cd04641950af42b87d179bcd1e19358af31f8da1589ce62133498b262986e62b897e5f5498b26297e625c9625262c98625b898a5995e6b41e9665799c9726ed4e8b32e8e89778dde24945e630ce891e4885c173548ac64cd8f7a5da597b0379c1554cc3420cf94893a2ccae33295313a1ce8a3a18c9d54dd53632f9979797c33a24758a741e98a5187ce5a18784cd796c33e0e05e5727f92d1794cfc2507520716e88f1469c5c638450af48191a53fecfc254e49770cf873a25d8ffa40f90ae20a5e230b79e21793c5fa0fb5e4b44b91cd791c8da783433322680da0de43270cc80220c95e3f3a38519405d0165eb52f723a9cb5405d4c25e195925ec9e3e10f844e405907a5ed48370ce83b632c82e235592f630c92524999d5e44c88360ff50175868cb20b88d563028d760ed833a5ed94065ee900a1938d1e40e8d3679197922f280de3a892f60df868e405910a5e68f5e7578a4629283fe5e881ce2f58b75791cd563028cda5848d9a5e68bda06397a20f98ac6343911d790ccaa5da5e3f5308d56302843e11382e232c97b6501961a5dd8d760ed833a7298ff6442910e7578f5e17e83fe29183e607381d606397a274e979978ed79a78dd6125e4498f23a898d780de024475ddb1ba82595ecddda5ec5e3323f89d578bda222d55e2b3468d99789c7623845e232158381495c89a4955e1f20a905a442558b02e9589786c9f63505e1707783fd784c0e20965deb2649de9783cd4a3635e0b1ba81d20965e073d29071780dd5e72d5dff326842577bc4fe0135deb0748409778dd5e5d05ddf2268ea61bc80da1595ddb42497b5775c3be773c97a1015dcb02384cd770ce5276fcede3845dbb41288ed76dc6ba3d55cb30759cb22d45db307583fd76acc421935da348591613cccf3e3cc8e11767cc9a1935d9727f82ee4775d930bb9335762c04e761c3c60808415263c3b62635d830ed840175fca66327576730a97662c05d774479d5e0e29cbb72e83fd75cd1d63da8afd75bce467339d6b37c8fdd759ce5e28c4fa73e98fdd06ec16206e5d572958b71754c3b60fa5d471ad9d31750c09228d5d3732683a574bce5e28f5d2729292e1745ca3e3958b35082c42607fc1fe082804d1d1c0c21d152832929281743c8da3635d0b048839d73dc1220eb5cef31d8c960ea5ceb3999d79739c12e7485ce31ff9d462035cdb32683ad734c34a0eb5cc330c9d1a72fd28e3635cbb3198b4d72dc9720ef974172ccd0a0ff52a733392a536fcdbe4b75cab3248b81729c33e21c8f0171dc9fa2bd511b0ce81d644683811a3c9fe354868e4b45c170ce81d60df9ba336d8ee569bdd1a30c5a6b3268419699ca4a0759a663b952f74bd8c31699d1462a35a633368da1697c3621735a5b27e82d63115a4b) (ReplayFast.packedGroup 6 0x2cc60cb27ea0c975dc1d62b19d760fb540f1bd940d840c5ba18b60ff1da8c9d83ed1324935a6f0b59a6d83dc5ba7b854db219887e22594d983ccfc26105d6b224887e5b8570b3a897095bdcea63a896f530add6a30a60ef27f8c297fbd0fe499587b61e886e5bd4c2b32b8d5230a43d30d383d17aecce204b849e73b9fee2039ce27ae60132958bde8045ce70d49ce549acbae49a60eb336a0bd839cb9273f60e31b8825519eca4a19e60db035a0d9837cbda7554e2b3338e29836ccda2958bda2ab60d712d8629605c88a21c9815834d0ee09660cf43b8255832c2d65d460c73339ed62965ba32929ba12aace563908aa9830dd6209557a75fc86fe5e152773cc9065318cd762b181d62e497a60ff8c6249d913982fcbda36660bb3908eb9808c4ee80860b72038e527fb60b313b870e1af60af39e8a057accb8e0779eb182acb8e077840e6889eb175acf224974d0f2b1838a3438c624b85c873769d691efdc861ef9c1d829cde63828fdd828c51a2978e962e0451712e8515404cdf638290127ce5a9f3798df63ae4e873a18eb937edc926a78aee7234deb37a8dfa3af4f1b3ae859517bc5ee3c6421702d8215827c84a20e90021df5ceb0279ce9826ca3628c92ae0218e4a16860972228872608609302584c9823caa63b1608b07483fd821c49e2035f377cd8801820cdde378905581fc2ca1df4a632988c9d2c0d2ae7fa40cb142850e03284b9296ccce38a975a5d44a3b2a7929a28e417f05f85dd0f4ca5a0f44afb2be8cee2c0607b16885923a39ccd80ce032368570b3a99709582ca9a582607741288f181cc1d21ba825581bce5a1324ee33b88f0d81ac1d62d3606702d8131818d1c62324dff3778dfe3f6605f20e884a0d6877d816ce5e0249d79815c33a76c60534029071813cde237f8f0d812c5c223c604739884c9810d2f65cb603f2988b814bdd2f6495603b35f8a560f4522325e922180dcfe26d35def3fe94f11b2c6ce77b86c950fd43e07598d980ccc7a68a41eb29581e9300ce623f74b7b2de8b822958c0180bc87249647ff11d87fd61dc1d2101411f04784aa164495f256894e61d495325789525995eb33cb9eb180ac01a00782155e9cac607583fe6888b4d502d61e5e981d6502602760d8fc2644602312785917cec9f23048c9d55bd56e3ab9f39069c1a606b804d807c6a6419601b31c8c8a0e95d3731e9d35034c34e0346017120847a21149532538951804caba2ab8e4a75e46873028d5249d40fb1a18a8503dc0f600080f9803c35273d52f340283524bc600b0d3810a0e858af107842234898ad5f0cbde5f060070d88421800cbe23678c7631f8b7634e8415795cd527954953251895259550b70ef90b54b3cd5a4b35e230cf9e21495ccca495468f32a868d4cdccaa4cd5ddb3329dd97cac07e7ca5cc324b9f25352cd4a730520b1ee920954dce8a54d5fff24992055e2ccca5e25d533539d51562c57a56242073a08205793cd627935f230d29f217d1ceee7d15c0f0209c0d548ccca5485e9710d9e95124c4661244fd301a8fd12dac34a2da575333397517a4c43e7a45ffb74f92ee2d88e923d55f570d49f557fdc44a4a94b6b10b8e7d0f4cc0e0f4417b350817a2da476740287657fcc35204b87497fbc80e1ff8faa3f65ddb3fd887240d4b0f0379dd926acb0e26989aa6e65afb0759af97faccce3578b097f9c9ee27d8d622fb8b297f8c9ee27c8df63798cda2fc8aaa2ab812a3af5fdf1c7892e2795fdb27b8e0a3798cd63118b0a0c58fdd7f5d1226d3878e6c95fd316184c57f3d1320fc5fcb3608c1227c9fc34029fc17ccdf322755fc72b693ad7f0c3523275fbf24283ba0fa5d074b79d064655e47791840116dc90e16d5fbb0d8884916dc2ee35585b52b6d0924e941eb07a8ada2dd5fb72928d5a33189fe0b892d24cd92520e295595d4cd5e31153ff24a85ba12d8625244ccb224453f74fd975207493fd4fdc1de07593f5175c1763bb85d57dfc2367df4c3b0248e5630e58f342198f13bdcef6384558b0a395897ecce4e02384c57ebce8e14352230ef92217eace4e16380821314ed71608ed57e9d15e43480e97ddd0d24575f6f7dd8d8235e9f6d7ddcd8235e9f766455fa32a981397e7ce8e1455def16f9ded7e6d64662289826184ed73a380ba145446f3b5846d423d99642399897e5ce961435f93604980a41f980d7e3c0c21425f8b02e85117e1c0ba1425f8308b9f7f02980e97dec3de55e5f774219921590ce3a3e78fc5257c96a257895259044e302a84e17dcce961445f6f427908a6645f6b02a84e57d9d082426999139dc0b608744e339d84e17d8cf063845f5f05d96a1783cca67835db73a596b1709c066122520b1ea87b2709419701a89ea4828195728cede3a58b6676d52170199ca1175c6b617550d748590d525dc85625d5f5b33784463745f57337844a0e95e9f10d9e9d7c1cfaa1de426301e82627c15f533b78f0d2a8caa2392808628f5f4f30c9d12461576732a9765)) (q (ReplayFast.packedGroup 6 0x1ba97f184cd6963f0968949dcc4249d5fc33609fc1794d4667949459809e0266474a972a580be29948c738ea1311b1c47a11f86c519ac8c619a88265f3600f44c92711f1ccde111a00d1f0c3c610547bf1f087c61ef5efb02e9ef9042c10a046a04b01382fa81260af402a1b21765f67360900a3279d4b34b864d498cd564985ce32e99cb1485c43228051e738c9215407c43e10746cf3308b9a4518db64b1901e3c744f304591e5034c10613c80d21b38e9275251e70c384aa7384db310b834a7c88db21084d9f18c87ee18b417310c8cde05ca1bd2d8c432337836235e900a23488ae86f850634c8d9e3278b624795b93033851105cc1721065b8f0cf88720e048a721488a65d04a5b357929a29641ab06a81b601351bf10691be10949ab85689aa8579bc13bdcc123058d2a34b8ef56b1ce4a28f49eb2b98a7627a4a033378da91f2ce3201b8a021f2591b2309bda22e88c66e3508f4239f66424907a64648c322e88c26e44a034578c2682b47cb1f28a016aed80e602909a5fc46576ae9baa1959ac56aedaba199868a6db5abb6af865a6ae622b1838731518c02e007813941fd46241f946d889c02e0078131888c2be0bd4f9f3e78471887ce3a1f2806e125621b3898495237c81a23762171498495884df0a0988aad883c36268fa20b34f8425796c862796620710e9e855b1cbf25b1620311191553c7ccc63c75e4b3fc926d0fcde4a0fc61ff0f08415833c1d672ca0cd87ec44a4555cbb0e29d5e0ed9cb9800cbe28005fb31859fb1483c2f64838a090bcc2be0bc61f73918fdd87cc03200f821d7c0c6ba0fd8e960889f023d68f560b38dde310508f423991d87bdd7a2ad5fcf7f39265878c2c60f5606f110871e2785baf42497355cccd5a654572b05d85dd435d0d65ca90865ce50d7435907a5cc50d741f973d049c44204948df23788067da8dc611c4e233888a7e03d90d627a5b8b81b863212f53437a4a1e24d053476f19b8a2319bad4d0c34a4d1842e106934236ccdb231e81730eb83a602d807e05c61eb020a1e739384c9878d09261461df3068c0e0cb60931fea091876c0a6015822e03b5dff47682ee49991320f8417b05e9dfd875cc5e3198a8d0d7defa7d2835e1094c4b3358c497bbcbce3524b3f3358d667bb8b3d1a4c4d61a45b1b01883de064413f02e857204f453b7009c1a14e9bf51e8db1a1e89c1d874c4ba75f54db26894da60761cf0b785b1872c702871c92627461c32b18b920768b524a891d53facc0e3058fe92c3cbca2c351bb3fd886e46e600307da00210e8d1a3488b76325841575ccac62e481d6356818e0ed83fe852913a450923243e9d7186fc34a10c8421386c0563868aee29f89e91f0db426d387c26c65f1f0ee9f1d86ec2e279861b702e857a14461b35a9864d847c366210600b0b885b17c5d00a781590f310a11d636d8da260894e64358db62e896a63658c33ca98c172cc38a757a181315d1427c58f223158b55257c1d6757838a41c8f2672c49532578951800c43a8005e5732a9e553bccce2802417f3bc817d556ca4a5565f4f3559f4d484cbca4844e0f0118e0d705cb967055ef72e69ef5764ccaa76452832e6928142fccb242f5d9732a9d9576ad00a76a5fb72e39fb572adcaa41c57ff07581d25ff614b075a14a2d461af0ca9885462d18a45061ab421993d869c87a2159885868c4ea64d619f3068c161de619b421985d39ac86a39a61974219549864d08665d618f421999580fcace80f618b036886a0e1581760594de21694f5838c1d283841eb2f781e9738dce21685e1b3049e1983ce0f265947ff12087fd861d89a3f09821483d106483518303583a935fcd7e4604a2b28a8c45375c1de5154acb2b28dd5860c1d672cdcb23198b5585fc1d22c35dcf0ef9dcd85ee05261c5cbb2b181d672e5f174509d5e3c8928a7c5617750e8ba26355dcf0749dcd85ce01e212616f26183b65d0616b23f9d51736cc7a7364c330b88c31198c33a19842b706182b5198c88a1984c532cc8c5233492ad75ece5675e61670168e321256163025832d5d6cc465d68b3124cc70624c613b1c1a1390adc2ae0ad81ce2e18b4d257c96a25745371d4a125138c536138615f26989ae6e7615b26a9bd9855c48211f88e52a2ca4a2e28a8919ecea22b1867946ec34226191b9854ce563948b0920bc342261924a135882d853c08a0c8614b4938dee0ff5e772e58a4a0779e75851c996496614312785ba24a862971dcac671d5e7725e8f2e79d4fef2928fed737c33a73783fd2facbea2838b2d84fc0b6013613b16e862584dc18e27f91dd84cc05a1255d177458b2d84bc6e61bd941984ac1160c3839d750cb1675060f760081d650660c3830840551dc92a83d547351d849e51c612724a9ea530ac9fe30a9d25848ded606f5d272e29d25847c91a68f611b13ba1174028849844c6f61b993b95c1cea63a89705843ca267fa4fa734d8d1e2c98a0e3e98e522ca610b24395c5841cf4a68f4a433118a42) (ReplayFast.packedGroup 6 0x7bd926e3409db13e5c3b689191853cfc9a24054ecf3318ecd1a3c68e47b97851a3c68e5ed470b075833a2f29ba23c7468f1a397b27a4961a3e5940640690325e48f3e33094c20ce8f1e4429d5e0e292825e89e063d28c7a72a9e4e07395921c2979940cd40626897b2584979a56481c20639a7a112901653092ee3328bda1c281d65e8470b0ce83b673783fe036913a5ae85fa1c29e324b3501b3e594065ec9e92586868e2689756074901a584979a56481c20639a7a69c844a405a0be088501b5ec9e925868f9650181d21a397923308f3e53080de73783b65644f3f5e497b21a3844a87e9ff635897ae5e689fe3cf4f975ec844e7a09e864a9979a5e497ae27f8f965308cde87e8d1e40690323b1501b5ec844e7a09e864a9901a87e8d1e337868e7239d4e40cdd9e73d501b28d977e0e74f975ec844e7a197924a997ae7a0979a7a4961a1a38d465644f3f6f29d6628c8e4a4084d470ce90bd1a3d7b27a489a23cf86d21a3844e11290164bb8b86351961a56494c222696ba1c29756501833a0ed97b207483fe45090fa0968256037818e78e4d475ec868e11289a240592ee2e18f3e11386d27a49616563940252f8d465d5870a5ae886a0369772402a0527818f265e74d470ce83b65ec81d20ff914243e8b0e81c978e06396125e5440f0ce81d28a0840d1a3d7b65ec92a65eb8f3e7a4902640c961a3e5868e3688daa3478d4635895925d283b65dd887221b834253096ba1c8870a2fd97564fd812e261840e0e79a6e44e468f3e5868e5ec8c7a31f8cde530887222697765ae974a846884a41184fa3d54f975ec9e9258690264a997ae3e597765d28d1e276a1fa23f94c28a395913e5d7b21a38f4a5d59e9258690264a997ae21c89865308cde28095927938bda0ed97925e69de283b468f5ec902e4a997ae814977621c886e53096ba87e8a023478d622e190663269d3673686da0b580d65e4868e5e64f3f5ed8f3e8148f9653088725dd4f975ec844a2784f3f5ed8f965ec9e92268902e409961a406975675d8f3e278844e112901650192ee0748bda2d99ad27339ad575dd01a409902e3e59d762785e37358a1f975dd7b27a4961a5d597a20778f26113959250182228709ad26b5979a3a09612733501b5ec9e925868f963c98f4a27889d65e8844e11288fe564940653083b62e99ce20cea14a75d911e33b83760fa4f973c9a29a3e58f4a5d586ea5014f975ed97b27a4901a40c961a3e597a250181d627889d611288fe72c9592530911e0ed833a4b383fe5e69ef678d629b5ec844e27862972f8a24d8a4ccc6874c0de699579f75d979d46bcd5646b5cbf3379e4d5adcd5a06383b672f96b577cddf287440fb32a89fe2e28a4a03e5fef0b880de7959fee0975c3f0ed81d270f628f0ed89118a2c3b675485a61004997265837d6cdc8566cd4df337c900e8a1c77e2105a3301f9a318a0dd622c3627f260a1cd42bcfc221690ad492cd4e0ed9d0e492627b218a2757a2de8a49162770cfa27348089963c05cf71109cf570fc6ea063a0c14a8c0de29281da2e6825a4a88b55152dc3e1529c29897c3fe4a2a1bb3178d8d862cc9e84ac76a1094a370268a35834c3b632ca1b9802ccbe7885e7b32f9deb0cfa18939ac33e39a9e7a77a4e9b1439f963a69071184c61272d5fd3108841e3268d3e193450b1439f8e1428df60069d291d1cff61d15e9b242917d1d1c2ee3558745798c44e7a65d770759cb28345bef03683be7375bd710d88d1582cd5680251ef42597b5458cd5a75d48e325188e1430c3b67984fc731690c13accb165824e3b1a99f710a6c29a2c581c1373c8b61e0407301c8dcd237c2be23741570588155155ce3a29f8556231915a4589cae47b8fc63718eb11d3cc2601a874e3f45bd30209fd1408d0226f5902e6fb502340990226f456271fc9625762c43a89743a70d2a12a1b683ae0e98bf60418302762626f1bf862578accda2f69e2a755623f112a23d89ace3e2819da37688491896e25a79562672348d3e0b362632348d3e68f625f07ca00573fc462117834a66a491f256886224745b335582e2253890616c440b2f29e0a07490ee43d9d5e451a1d610242b72928ac60ad9cfd43aca4a2e68b5542ac2e24b441e342a90ea078625b494838a74942af07c81ee7b5929a0ab62571c79ec530ccd5630c5ea33d29cab7a89ca97d3c2e232c9f4d82fcd5e333a0bd894cd560b883e5839cd5a063a0e5893c446280411704583a9892c2d646160e33ba9d628385d770ed818e2e49d75891dcba44762433d2906d88fc9222765877035849e81e4eeb25898752b7ceea2b75f0b2c59f0988ecb663d641730d28171824ce6282460770f2a07588dcdc613962330ed81d67374a0f3598a0e2ca5d1f084906634d8d3e2e08c9610952d727586a681446db04b9d1d1a4c6da1a44803424991d178c7524b588e620085e22744bff08b837d2fecbfa2c98bfd88bc95a253986d86ce13258f615f120847e23e57ef51086ea5fb615b))) (q (q (ReplayFast.packedGroup 6 0x83d81d237548a322889162048dcd09bc16209b8b660309a6d388d04a3e6405f0178e214d5c47a7c0534b332a02d46dca4a46d449301d84914c3c0567e0530b3329b8d03ecd5203e530333193b14bfc07689a50ab0d4a11538bccb242a4a5b3338a5927ace2e27a52bb1e79641385ce323854a0b38f8a092c8cede2c852b709b9f0930cccb230c407338d807104fc08204f4fa33e8a1f51b2cd4e5cc46c71b186c9483cd525564d0f35c8d0d46dccaa7055123402a171420cd527904beb3598be940ccd5e8314a0b01d8a09169c5a64b34fdb3539a6538ec5022124a2b18e868d152c37603c419738d8c260658012483449338f91b6124449b02e8e3911bc6ba76d40074ad92ba76b9d9a11b8006126453b3598a2914bc54a14b853a14c8542701454b3f6854a151855270c4fdb6fd9bf21579bf914bc52214b93f53c6cd863508c8a106417711f801e010817674a411f12a811e3c64fc7338811a0e846b71ad9f5d3c4c362827466b6f89bbe6e5866a6de4e03378958137dce7e3268c3d379d5b653e981a0c982de2439b4133cc6fe85049f73d29d1d20dcf4a0849ca91a1deb61dc9bb5178c42e7aa96910c1c90a1ce89720ef8342215a1ce4308cf23f1403b00e9932338900a0d48842662a11651787860fea05282b9f663a5803200f82ca2959cee739996a0868a965cb81d62e988866b9403b4028352662a11657c83b65178d8229a8cc200e864e0ca8d2e63a890a773917e602997e7818cd677c403b4028352662945e57c8ea22f28cc21e18d8244f9d5e451803a65f8c0e3358c9e2918a8e03583aa0c1a0ad00ed252476998900ad3ae00a90964dd402b7f18e0a37985e23f68ada3828de61788fde27b8fda5d487ea0b5883624897a23578cce1a18d9a3808df63d389f600e83fa010821a4eb939200a8f122f981367a381d640c8f2a4489a1940cd37e4c38cc24ec4f132e1931a27d93ae4e49e8e3e5907a4e245e34c6883627d93921789fe24bf908220f96124d593860d09d71178c9ee7fa939627b9fea4c688364e493ae27d8f121788d723028cae4de8a4a4d58ff60d08f5e49491da88f93493c4d37a27b9fea40c952200a804a0c89a9e3a88b964c293824c0833a3c4a1d2516530b4c282e24ec998e6c3503327b9fea2b8802a012832227b939627f90324c2844e71853b32e699794ceccde11449f720d9fc64c889f6420904a0b350334c292fe4c693964e1937a4488b9229289fe40c49f74c889f67a490834eb907a4ec49f74dd93ae42089f63269a2927dd3220f2804200e97b639f99aa10e821e27d93395edd3225ed8e7e10f937578cdf22348a1f978bcff60cf8f5d786cb0a1fe8c45785c9ee00a804a0c7a0a63135cff73f9ebd778c3ca68a8c9a46f46873808df65aa88e6275869e3d543db749924248c8d5a2b18d7227fa25a1a183da2bd5d9f1139e8520dc8364d95d770b7a16a2755d673478d227ff51830b59181753c1da2c350233aa92c527dc5ba4128d8227d8e0a304804a35094764085d0f0b89e593c4c9ee27d8e023798bee7f98d623c48b2d741c33a0ed9e15733cf2643a501f0f2901d315cd4e0ed8ba20758c5672ca25d408c77a23e4d1325c83427914adb11392a520dd3ae6e893922b68d124c689ee20d97524a992ee0b5930a10f844e2e18cca4c892fe0ce9d7265e9386584937920dc02a012832241e8e0a379930a4ec8fda4e58cca7a482e24c8902211392fe20d87a24099e5d408db124099b01344ce0a37d8de61128cde7fda1fa3f68d62344907a4c693864c893b27f293560d09d724bf90227f88eb93c4c1b23c45c8f063a25169ac34a7a5501311089e1344cd223449a6a2349011718c2e26c15c1f1c6812a8085bef3389fc16f2c3628465ba36e89375404c34a4044f1f2188f1d6e8d0964eb5ad710e9e81420d0824ec49f330489f23359fc1474c6f24745ad3332889a6fb5a7b0ef9e7569cc2ce0d8a20969bc6ba08751234c280de4de48c36f688c26ed47a30efa0551e6c79a44887961e787a1699dd0e76057bb10c97b9318c33a318598f11392fd530cf2653057bb35891555edd08a4ec57b30ed899a49657af36183ca78645e3112802a0129f56178832d5e8cd5e7f6479b4489fd61e4879a707579f163a1e95e6cd860d89f395e5ccba4924d2734b8d26327561b40996195e4c92e1a351d707590ee475578f3539d055dde1460f857570cea2915b2c296070561b863998d533c6a25ac44bf02587ee12f54932f58da5477d2362bd516f0ee8cc627f818e0b891dd42cd0b252480de5b250b303680e25334c6f0c5916d0adcd722e28a4a3028d5227f90b23d78c6e48c921a3c882b5564c59278f85a1530cf2274954072929d91500ca2238453f71499c614afc7360ec52830d891be34f974949bc9fa83951ef402a17286d50bf1aa87292a2c6aa27845e324885e11c2c0de330833a699902e1c242b72a280d60ad468f5ed907a1a397b940ccd5633192be42a501b2928f2a0759e2e76c4d03) (ReplayFast.packedGroup 6 0x48fd282e99ed004ca6e29e8c2227f819a002801205480ea3e783ea0dc881e80340f7090a1da03d80ee66e837600399be1fd87da67d99d23e7881221885aa18f86f9139ce8e66d848630385822a896ba678862e3908ec229a8aa61248aea679419366d806617499ce151848a45691c267a81921fa423b0218c0e28f8e561d0419367a99ce15180f21218c0e3068c8231c836e064999e168837666f87f60c899f6026902a6788ab629f970d064c36e66d8002672847a34c8d2a3048c0e30680ba064823a6788086013818209c9a365168a9e09299e508ed9b601985d2151848a4578e7a00099ca30392fe3f48a7267b99e60a8945a08c99ba72884e5064c1a266f836e01985d2151848a45790da03c800267282e227099ba09c819202199e230999f61f7823a139cf7267c423b3218c8a21083f5064c0661748546122915e43689c266e800267280ba11e8c12306804e68d814a064819e3dc824a67c99e62a79ca26788aee67b40f317480026728c0e13999be03c999e08e99c218d99ce151896a67a87a667d902a61182e256a47a713999be08e99c218d99ce15185d200099ca03c999e25a87a667a496b30385825b682e2557423b03c999e13999be17480026728c16303823a8068636673854625a85822a896da6788c264e099f525ac4e608ea01a18d99ce15199be01b85d267aa21a45691c2673882367a87eb40b89c622c463703c999e13999be1748002672849a15e829e27399f218d99ea15487ea53e8f6267b47eb67a99f640a96dd18dc57a126847a34c8d2e3038c8a3a38aa23b590a688a91ee6788ef639199de10999f6309982e58d896a613423b00099ca03c999e13999be1748c0e53a823a15e949615499ea2a899e2309863667d423b174800267280f266799ce151949616099ea08e87a753e87433df99ed03cc4e666f85d200099ca11e8c163048c0e3228c72035854e0dd83aa52594ea03c99f68878c2645799e2434823a3a3857e39299ce0a68e121d099b609080f652c8a6a3c1a0991d0c48618b94b10a6cc0e0249ac63ac8a6a093d9e609380f508ed9f667a902a53b40f31748c721398c8a03583aa66f8376153949601b8002672848653e99ee859915e434874266d87a666e80a603c80ea08e823667999ce182857e0a699ea29f99e11e9c0d611e8c123068c8231c80c2058804e02499e21e990a667a8ab629f94e11e9cc1630393821684743174854e53e99ee859915e43484e666f837600099ca12181864c3868e66e862e42986533de99e9139c5d23038c1a1d099b6019832e0c9807e026836e66799e21538e3e125915e434930e66e865253e84e667d46536788e3e17499b6019854e125915e39e8002672848634a8d1667b8b3a2bb8e1a5d899ea429862d139c5d230383260db8c8a31c8c1a0cb807e0eb999e153809a6788e3e1d099b6019849645691c2194915e43490da1398941194c9a240988b1139d30e66e8c0e18399ce09080ea03d800a29d819a67989fe13945d31e187b21ed878e66f99f6674863667a85521d099b6306872617499e2194999d1d0c08a877465353e99ee18d99ea29f8dd518dce463fa45d33038c1a01f87ea0cb45af0c8854b0e599c114ac07e87741a33038c1a01f95b5056d9e63038192068814e0568aee42099ba139c28251644df18d868d136c54a0db847356099bd000c5261348c0e3218c8a2128472000916a45484da38f8e3267899ee30e9c2666d44db000916a4548c8632284d221284728858052016806e66799be02bd5fe67040033218c8a134884a11c99de208852630380ae201914e000974613999ea36ba21601d805a6788aa266740031498c0e00080aa885a21a6678e3e120d9ea2a899e111cc7861e3a19e67440af677882214980ae137863e19499ce16b99c102bc74267699de2088c8632284d2212852634c8d2e34a8d1637180ae674847277d800e136865225f894a25e99ce62189ce1938f1a59540af39c99ea36b99de17499f22088c8632284d221285263058c1a12087821de87da1f7892224a99be67d8b2288799ee4578e7a02b84da18f86521a099ce66e872a08a827614a999d02bcc0e02b80aa66e999e2a8964267899b62bb8c3516bc74267689ce67788223218c8a134884a1498c1630684de1399f6a003999e0a785ae67487824df877916bd9de2088c8632284d22128d2e16b897e252864e622474367788223218c8a134884a1498d3234b8c1630688fe1e988f21e099d222e85ae1d0800e88d564301e8c12306816284f55ff3038c1a56dc3960c855833038c1a853452b14a805a1ec83767e9a215556c89221995fd53ece523fa53f77589e0941accaa41a53b34229995236c8da7735397603938b2ef9c3d4dfc92a1ca520b6a6938a6a847bf1ef937e4829b1e1ed9b554e4d8fa27f99114e2cae66a55387615909660d53833918fe54dfc7be48287a61eb9b254dec05a1229f7603c4dd72bb8491126c57a12649af6d99b5e26b9b61373c3ca76e4917)) (q (ReplayFast.packedGroup 6 0x12199e201b8073189868d01bc00267280ba00499ce15185d2389848e45691c201e828a57f99be01b8a6a04d836e1fa406f00499ce15185d2389848e4578e7a00099ca11e8c163048f7201c99f267d8e96770405b67a80126738546002848630380d616896ba03b862629f8c3a67840131748002672847a3058c1201b99f23a5849a66780123b78e123908e5239599ea67d99e240a8555004c0f62688002672806e67c849a667854e016801200285d2121848a45691c213780f215f809a7eb40f3121800a00099ca01b99f2126999e016854e03d99da174848a137915a72b90e647089a203c8c1630699ea05599e205699f640a92ba22899d1056cc0e31ca05a0248b161ab9d2d055c002672806e67c849a667805a174854e122915e4348e7a67b8a7e38689ea66d99e609b99ba029815503dc00a67689be00099ca01b99f2126999e3a5847a3058c123208c7203d8ede3848e423948e5667a99f66788ab640a8a7e63d40f700099ca01b99f2126999e15380f5055c4da4de40f767b970215f865103cc002672806e67c849a667854e004800a67689be1a380f65c0871a03c40f73208c8a31c87167e59f663d640f35fc990a51181da4d599b9026c812227836e0dd847101bcf2600099ca34a8c8201b8b82429809901bc06e03c8f2600480026728d2e321906603d9f8a3a399ea154902e5ce40f73c98d2e3219066004999e153971e3cb96d103cc002672857e026cf6e67a401300280026728d3234b8d2a3208c8632286a680786a267c8b8266e99de10988f2004871203c80f6026966503dd05e50f40f300487121c08d3234b80026728c8a1a8842667799ba3208d2a1a98b82321a01e03c898250240f30048702322800267286a234c84263218d2e807961e026c00267286a667c806f41799dd004c00a676800267299de2698d3234b88f232286a210999ba3208d2a1a98b8267c8c86807801201b905e59c406f63689826708b4607599e60aa9449004d8c262e400f67789a63218c8a674884222e8816618400b00099ca34c8d2e3038c1a3218c8a03c800a003860a00487f61f6808a67481560c8806e1a9a01e67c99de21088fa10988162549f9a67d8d1687e905e586406f004800e022800a182815603c87f667d87da34c8d2e3218c8a01b89ce2488416677864e2109026262406f0038012022800a1828c0e30683221ca8c8a31c828e0a483ad004d9c2002800e18280026728d323228c720a489ce004842611483aa15e8731004c60a0a489ce1a88729003c00a03c85d200099ca3228c7266d8066003999e153801267aa21a456915e47090d201b99be0ea83764c399ba1a899c227399de02687de67d902a22c88aa25594d1026d9de34b8c8632299d221088167d2950a531896653d406f67a999e1fd87da67d902a01b99ba1a899c26748d3234b8c8632289ce677884223e881661b97d6252988101bcc0e306a1da4c38a7e0db99e20268321004c00e667854e66d806600280f217480026728c0e3218c8a15f90a666e80a605380124c3836e0dd99be1f69f2e2109f9d004c46643290ce45484962318dba67d90a21f787f667482be66f400f00280f200099ca11e8d3234b8d2a3048c0e3068c8632280ba003855267a8e8e4298aa23b5818267891ee01399de109884201f87de1d499be67d8c2644099e266d8d2a3038d1667b8b3a2bb98ca653898259e400f0028002672857a12699b611e8d2a3038d16670829e27381a266f800e67a8e8e2a8a22a3bd99e22ce99ee3918aee03d9715003c002672800a12699f215e8f6288a99ed002d9c2673800a003828a00099ca01e80ba1518c0e01b801267a85822a896ba04e99e21888aa612499ee2b999e5004c0123e499e5004c0121d0406f06899be01b85d2151848a45691c200099ca02e807a0a28a6a04e8136160836e208400f00299ce1218c0e667800e67a85a203b815329a8a7e2a099e275099e503bc05a1748546122915e43480026728f7203b99f211b99b9003d99e01685461748002672847a3048c1a122915e39e90d200380ee66e80c2058804e02299be054837609341533048c1a11e80c2058804e02299be3a3801267b8e324ad826e6788ef62818e4603dcc2667d40ef029823603b400f667805a1748546122915e43480026728c0e29a800e66f9582022836e6b199e229d99e600499ee3da99f209b9f7e66e400f667805a1748546122915e434800267280f211e8c8a31c82d60dd83aa0a699e229d99e6003823666e826e67c80123da99ed004c6222c696c9003ca7667982963048c0e30680ea51693b602989fe24b99ba4f184524f081b607fa111002d9ce15180f217480026728c0e66d8066122914e457915220190da434919206484e6667824203d8a6a00399e23929ac628c809a2b899be066837600280e9003c0026728e8e01985d2122915e4348e7a436915a441914e20180f2004837603a800a003819a27f82f5004ca7629a88fe6668c0666f815a1fd87da67d99d2) (ReplayFast.packedGroup 5 0x671868e17f8d3234b88f1004c002671868e17f99da34c8d2e675801667d87ae00496e202887e267488f601896f1028c01200099c61a385fe676860266d9f7a66f401300099c66758012667853e15899ca67a8e8e3938ebd005d9d6004999e00099c61a3860266d805617f99da3228c7282499be0ea87aa0f7837651e94721f9853e15899d267299ea0bc90a644199ba438822e03d401300099c611d8d2a3038d1616199d6004964266d801666f80a26f49faa7698e5a39899ea6788b3a67b99f640a8c262bb9945028c01202d80026718082161827604c801680699de67585fe67689a666f847659099b60f78d3234b88f257195da1c0842e567897a555401700099c600480b616182767ca99c1004d9d600099c61618d3234b801282499f60059c0e7ea84be1f899ea67699d223d902a63b806322e99dd005c0026718586004a09267d99d6020847634c8d2a3048c0e3068d1618085fe1818182676804e1eb80ba05299ca67b99b667580026718d2a3218c8a34599e22ce8aee60f87e221199d22069891004d9ba67580026718082161847634c8d2a3048c0e3068c8632299be004860217f860666d818267699ee05380620f7804e02880ba672846a054a0461f98846674881a0af95624c4801615090de67a819e2a88aee678415330399f655e95ee1508c26120401366f99ba67580026718082161847634c8d2a3048c0e3068c823229bd27ea9da639899ea67899f6309902a5c8854267280ba12680120138b828068182658828a109945a0759685052dcea2af8a9e2cd40f70539b1903bc65a13840773a080f1019ce4a2ab405b3038151004cc12306847a02e804e34c8d2a562813209d8181002d85e2609829000d9d61218002672847a174800a676801267389ba151805a3a380664569152470919201d86fa18f80ee66e866667c806e03ccc163048e4276f40ef3a399da67389ba30385aa5ac8812160889e667836e0dd99be6709582189901501dd9ce02199ba03099da26e80761ae809b3dd99f1021c22a08c823608f99b666799e601e80ba1609fa101dce8e144851a1608812667889e090836e0dd847266d406700499ce15185d2122848e0198e3267b405b004800a121805a01bc62a1a3405b019805a6704067303807601999e230e99b5016c002672805a66780ba00499ce15185d267a8e26123915e436847a3048c0e306806e021823a2a79d7a30e804e6798ae266d814a092819901bc05a667801200299ea))))) (q (q (ReplayFast.packedGroup 3 0x66d99d6052999e00099c6023800e673855a056a1e6005415b0528002671815615d99ca2069821055d99e00099c667a805a60e81533038c8231c8ab62ae8b1673a414b00399ce00099c618799ee5e78f7e67a40f73058c1a1df99d2676800e00099c606180f666780826e2857267299d6206878a676852a66f83de56840f73058c1a1df99d26768012028c0d667680026718c8a31c99d602899be0ea83de0dd9479028cc0e306a161005d9ea03580026718c8231c9de66788ab629f96d5004c78a675400f00099c63058c1a1a385fe67680121c5849e67580161df800d005c002) (ReplayFast.packedGroup 2 0x671801200399ce67699d626e9786127999e1569701004cd2e34c88f23058c1a1df801200599d666d99d2676800e00099c63218c8a1e28846028999e02085726e2401767499da00099c63218c8a023814a67588461e2815615da1e5004cc16306877e67499da0048c16306877e67480f6)) (ReplayFast.packedGroup 1 0x5d9da66d801666f83de00399ce0048002671847667589ba5e18632127956a157853267a99ca3a380f202640171528002)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(1,6579097431457682981),(2,8949636508968991),(3,28366427178),(4,14525089797162),(5,3807806427060574250),(10,105667),(13,17556679805063),(14,2356001543937616538143),(22,3807029132314039305),(23,1894190602793263113),(24,7435593024562730),(25,4205426945294699656),(27,16243075667108),(28,12942928595084),(29,16455825729186),(33,2152852715498658865679),(43,7435604856211498),(44,14317711826952),(50,4006810749039628455),(52,3609084200015436935),(59,20218437193225),(62,4088545417140809),(64,3500750621911618697),(66,605413898197844843483702409),(67,8988401584932002),(69,7611458537465989),(71,4151346155909106821),(73,13838559029393),(79,13766353039497),(80,13766483845257),(81,19662509981209),(84,8177301155289736),(87,32945591468),(89,14039616135309),(90,14041762306692),(91,8811378329066123),(92,15487963053721),(93,22993256075),(94,1182874106877835327127194),(95,27295046827),(101,145023081968708088492189555204),(104,28362222217),(105,3500891359399975558),(106,3699789372880132742),(110,11839114910340),(112,27425579149),(114,32944540840),(120,159795751183058683312999428),(122,27835835019),(123,6836922257056388),(126,14252499099281),(127,3500961729889246852),(128,1922197484753781599876),(129,32140284584),(130,1792492405704369972356),(133,6132957785691273),(136,14179607584911),(137,5174290599591316502),(151,4902736442195976712),(152,27417975433),(154,32935078037),(171,532949359869978338324987537),(173,426298806659355057314894358),(174,6768412568149675),(179,34291150495),(180,23932512403),(190,6838640511356036),(191,16245767637132),(193,1064788298824954388),(201,28501422229),(202,66942647),(204,9859944751048721),(215,4602480243282624154),(222,19248976242696),(226,211791),(231,21515020424),(233,267901344633604298373859193488),(236,5660817893912503325),(244,8670639898833543),(246,1127235968512134779421),(248,19524392069132),(252,5677776619786741772),(253,32125832847),(255,19657937923086),(256,19662099985430),(257,19662099985422),(258,1876070171072537096),(259,1317235756244677137),(261,11016497343630),(262,21516596374),(263,21516596366),(264,21516594318),(265,21381065870),(283,32122162831),(292,5232362016805),(294,32124522121),(302,8142874722520726),(304,16035842445477),(305,15691170269828),(306,15692244011652),(307,15692245060228),(311,16243074091148),(314,28642218644),(316,3825679607854871173),(317,33065620103),(321,21516594315),(322,3284754176798179487),(323,15829952975015),(324,15828877659782),(325,2051487103507484191878),(326,15829952974470),(331,15966584522793),(333,12875151531693),(334,14872049166469),(354,30254932128),(358,30248091289),(361,10103214249882641),(362,16036111404687),(363,1959161901500802074666),(364,2995146320525849),(365,2995145789423133),(371,34273584278),(373,32123213455),(374,34273584281),(375,16105367754378),(376,1059593108675610412871221),(379,31863169707),(380,221977),(381,15240887951174664),(382,213789),(388,57594899999),(400,14868010840724),(401,12004201134830612),(402,2092772301066222106),(403,66974966),(405,8385997507206191),(407,174873),(408,4263157299952153),(410,1116197322051418265829484),(413,215893),(414,572404129033603184366148),(417,3357094069506178098),(419,172),(420,2787442124183145030158),(421,25949978769),(422,19662509981206),(429,32126883471),(432,25146769567),(433,1125715859937551276645508),(434,30118296093),(435,1989234463802587969233416),(438,13835339641494),(450,2182562408059122193),(457,16862759955090),(464,8318034467119658),(465,2183407243030719005),(466,14661582138504),(467,1081101620936058874381),(473,17548613347990),(474,32130567823),(476,12806297577106),(477,16655125670067),(478,16654588274322),(479,16655125145234),(480,16655125669522),(486,16791486146613),(488,10068167183053329),(495,16792828323893),(496,11016496290955),(497,15486488490641),(498,4124071639140885),(511,25280464532),(512,50381376),(523,2127673134846066202),(525,34279874207),(526,48063654),(527,34284598967),(553,600638189952170999322),(555,29710172319),(560,6626916878548027),(564,24603868826),(565,1750639123141246489),(566,24265906470417),(567,3588920376148969138697),(568,3392974212848971317),(569,25282045098),(570,147225),(580,4087236378506265),(581,14179603856911),(582,4602202692570930850),(583,2995145783654937),(588,3465427166173683345),(599,7448935515048132113),(605,4472477100292633),(611,19327233048093),(613,10033596720490504),(614,9893138809500692),(615,9998692604721684),(618,25279152193),(619,12116681589284),(636,17552106155673),(637,17556538482335),(640,30253596825),(642,22276404709925),(643,8318177032639689),(650,16243075664012),(653,14595962014357),(654,2106899606564699736713),(656,8529765377337492),(662,7931148401453193),(664,4439367835583327367),(665,15833181032070),(674,16449904918671),(677,15833585258121),(680,31328406153),(682,8354461990884038),(684,15970888681608),(687,28506688165),(690,141381939357399861166017612804),(694,30254924433),(695,16451657373322),(702,11688643994617868),(704,8600477313896613),(706,16797136956100),(707,9575172044759566),(711,15693453019797),(713,32805067465),(716,16797136956052),(719,8529282855940756),(722,11759150178276422),(723,11757088458443790),(724,11759150178276366),(725,11759150178274318),(728,4601600702697779856),(730,25953123993),(731,14252096437905),(732,16383207118022),(733,14321487285390),(734,4295322396969738382),(735,16385488818830),(756,27836912270),(762,7508385912398476),(766,8600408595733648),(767,2584130318511991168525),(768,32946874533),(778,2183831177381321289),(779,850138489812765391385),(780,23380213643801),(782,31865277069),(783,34290130107),(784,8989294401258658),(785,15147331848340),(786,16797136153241),(787,16796599290004),(788,8600133716494996),(789,3876957330356753),(792,1126911498020117295633),(795,14661583975062),(803,34274623647),(828,8316386694486697),(829,4263158245243418),(831,11757294752402446),(832,1018473647945519507741355025),(835,3811454284453059009050),(836,1750392832538721818),(841,17281662946454),(849,1533938094002944537),(850,7984500744212),(859,24202299085329),(863,8811239547181722),(867,24202299093072),(870,30256771280),(871,4257778537478040204),(872,30256771232),(873,30256767136),(874,30255718560),(876,8985372407709337),(877,215833),(879,19323213068825),(880,215863),(882,8281133738187943),(883,17548748612767),(884,15490927116433),(889,1002878973275465836687414),(890,61165731),(891,221983),(892,8140396384300178),(893,17555459489951),(894,4259574310397581880),(895,64345812),(896,63820456),(899,7755433902163608),(901,25028539209253),(903,63822508),(904,8987709010697890),(906,32808217236),(907,11969020128410137),(910,16936043634326),(922,2289766986495570449),(923,3501243205003580036),(925,7259957204161673),(927,25140739734),(929,4205392174315573398),(930,15421656855129),(934,17547939893415),(945,61182120),(946,15491462935185),(947,9856644067895313),(948,5660817893913029149),(949,31320526473),(950,4261370867760654),(952,31869474987),(953,7568867561991580686),(954,10067203499766801),(956,13834129844359),(960,9857472864203286),(964,6556893075553938),(965,32139233448),(967,5046604515971968017),(968,217935),(972,4602202692574348450),(975,14594478260888),(980,8989020060222626),(983,7444104811786046486),(993,7444104398663094806),(997,1443936741721647121),(998,8989225404423842),(1000,33216123572),(1001,8845942613971636),(1003,17548478867635),(1004,4403268670215762066),(1009,7083074480842885),(1010,150293),(1011,30256742041),(1014,1750498386051349014),(1016,64334004),(1019,11757088458169870),(1022,7469548514339352),(1028,25950237329),(1029,14591656800320),(1030,1172812185147399482385),(1031,15487835389582),(1032,5911824444034404872),(1036,7931148401453197),(1039,11056628142729757),(1043,6267086772923957),(1044,8847113526539938),(1046,211767),(1049,34291182830),(1050,11970670339856969),(1051,66974958),(1052,66972910),(1053,213819),(1055,17484849672720),(1059,66699456),(1066,34273578137),(1067,4263158111562269),(1068,3609013347925107209),(1069,2202018058281445919),(1070,25415997505),(1071,8422282870464655),(1072,1587452352362983956),(1073,1995749603165635162774),(1077,34150109224),(1082,11759150042456590),(1086,217873),(1087,221969),(1092,9892103855810577),(1094,266379987861218873837889553),(1096,8989219360169622),(1099,219933),(1100,221981),(1101,13834129845393),(1105,215881),(1106,8423450695245967),(1109,30256742553),(1112,2784864855931409),(1113,29711496882),(1115,1533938094405071377),(1116,215849),(1117,217897),(1118,14661857919129),(1119,2182844293613632026),(1120,14863981619721),(1121,9997656972077073),(1122,5174006920213449742),(1123,52260530),(1125,9998691797842457),(1126,5912986078204957192),(1127,25146769038),(1128,213813),(1129,2236207379969595496098),(1130,1749476388784845334),(1131,9998210889430041),(1132,217903),(1133,5851778945556),(1134,10915477798539807),(1135,4041992712854515862),(1137,211771),(1138,17548613347993),(1140,4262747670061582),(1141,7424717049151896081),(1142,23380884744733),(1143,7659361836674353164),(1144,171801),(1145,20080727443981),(1146,18767939905544),(1152,9998211568384537),(1153,8809037428513434),(1154,4258729885460361228),(1155,3082500874229513490964),(1156,2182315359256980497),(1157,30253596313),(1160,19661701529113),(1161,217929),(1164,213837),(1165,217933),(1166,219981),(1167,146193),(1170,1750498385116020253),(1173,9859944751049745),(1174,9857679023157780),(1176,9998210895723034),(1178,5912387944550011462),(1179,11694759893809681),(1180,7786378383466204182),(1181,2356399941885481551010),(1182,215929),(1183,3500504125684649092),(1184,4601566138013138584),(1185,4439367835577029255),(1190,15147331818117),(1192,1984368424414622225),(1193,59091616),(1194,30252831392),(1195,27432946341),(1196,30255718605),(1199,5662827526694398493),(1200,15695473642133),(1201,5912387943879447048),(1202,168721),(1203,9997661133616145),(1204,11969020535539732),(1205,8985303022657191),(1206,4060607311704833176),(1207,24202295917081),(1208,11759150178277958),(1210,26488166565),(1211,59091664),(1212,17548074373785),(1213,1117092803933618056209),(1216,2784586084132881),(1218,19257708261908),(1227,849633063622406318088),(1228,25140739737),(1229,1876493624525753364),(1230,7931421658528912),(1232,4600474594617663028),(1233,12254925846072),(1234,9859946631672340),(1237,16451647643791),(1249,50423860),(1250,2713463574772241),(1252,7472856568203840),(1253,3138732765029874193),(1260,66646081),(1277,10103418664002056),(1278,14868009003144),(1279,4131889198145559180),(1280,2236279508414761616517),(1281,960764735895162350109),(1283,3284752513812161070),(1304,13766481745545),(1308,6379730473334808),(1309,15212150611629),(1316,15491464534688),(1318,6415121025106489),(1326,16654588274325),(1328,29237876398665),(1331,15829280312975),(1334,12531143836217),(1342,32945579700),(1352,14595412521561),(1356,10878109904407),(1357,15421656838740),(1366,3284542377171382814),(1371,13766475698716),(1375,8670227180917398),(1380,3284824958128164998),(1381,8318658069502604),(1385,8177645567419016),(1388,17478938028060),(1410,2994940296313369),(1411,41756302),(1412,59087561),(1417,16861684124292),(1424,14521590422153),(1447,14311925769224),(1448,16448965138058),(1449,17557202495122),(1450,66968763),(1451,16311526184591),(1452,15828877659791),(1453,1389399799974607377),(1455,21516596377),(1457,30256763537),(1469,7050091137651264),(1473,7191378381820492),(1474,7472853358531156),(1482,16105367754383),(1488,19662106279450),(1490,66974903),(1491,16383207119558),(1492,30254925972),(1493,1876317633397928465),(1494,3970782161138690180),(1495,6836922120737924),(1497,2093475991198667276),(1498,8527493062551195),(1499,19657938711054),(1501,812739575612828821516),(1502,14321487261326),(1503,14595962014345),(1504,11757088458445326),(1506,19257708261896),(1507,3418389583510041),(1508,50690741),(1509,2183160608692387357),(1510,16934033518239),(1511,31320001161),(1512,30254925465),(1513,13217940406318),(1515,17209448298143),(1516,850137609374258180628),(1518,30252809881),(1519,11765270238502414),(1520,14252096430734),(1527,32944531656),(1531,6767375988850737),(1535,7259953953513999),(1541,3465180459479367737),(1543,6767930584920121),(1565,4420576971133899273),(1566,1848139587001627213881),(1577,8952248132747318),(1579,30241013390),(1596,34140111418),(1603,2356327461936969899682),(1606,12942120613427),(1640,3970500136136675973),(1641,12389946037892),(1642,25140472974),(1643,4367592540483716258),(1667,5984022775290934796),(1669,1116585389422719347036301),(1672,171807),(1674,66972859),(1675,12389946035844),(1676,7049264363806857),(1679,34291178679),(1682,7050432593597062),(1686,15147331783189),(1687,34273584287),(1688,30256763552),(1690,13286388871825),(1692,34273574542),(1694,2784589848002070),(1703,61182147),(1710,30115191854),(1716,2181820919266419214),(1717,30252809873),(1726,2254254776045591608849),(1733,14592727389828),(1741,3416945937627673),(1743,1749511779584326164),(1757,5851608816311849),(1759,27287956622),(1762,1737242738814795192452),(1764,15832234676391),(1768,100032),(1771,44089896),(1778,17548074373791),(1781,13287462614161),(1787,8986473002528409),(1796,1792384318899919327876),(1799,3627345302256964241),(1821,5987717959399545356),(1822,19598094151760),(1825,64343732),(1827,5119085143619285521),(1831,14038809516682),(1833,9859950664497689),(1834,34288017038),(1836,14538715573272081),(1837,38401764895),(1838,7442766773364734481),(1839,30253357721),(1840,25951558313),(1841,19662508932637),(1842,9575449339634190),(1843,11768014854955534),(1844,14864923570824),(1845,4602096853289079942),(1846,33193800328),(1847,1587239527471389704),(1848,28395928567313),(1849,13837221048980),(1850,28507736741),(1852,15489718391438),(1853,7613109953178769),(1854,30253355662),(1855,7894518627901582),(1856,5768869307158388765),(1857,10068165572442649),(1858,11635106588817),(1859,5047133657292880409),(1860,174877),(1861,2032968233056112547972),(1862,213845),(1864,13833189533832),(1865,22967089928777),(1866,6836922257054852),(1868,16454879108267),(1869,33193800340),(1870,15489719176334),(1871,16935246204054),(1873,16454879106703),(1874,66972883),(1875,9575587857052177),(1876,9999035523676692),(1877,16383207118025),(1878,31333126341),(1879,211743),(1880,147217),(1881,15212957490861),(1882,12392086143545),(1883,32944525492),(1884,2784860963089425),(1885,2622920636501484911129),(1887,1163827537165161588665478),(1888,19662099986966),(1889,14246448278667),(1890,15486490066577),(1891,31332585639),(1892,960764735757185739293),(1893,1533938093599765516),(1895,30251778705),(1896,43638870053),(1897,26486067365),(1898,8987851014893218),(1900,10068163423644689),(1905,33065618585),(1906,15692245060237),(1907,19661701529105),(1908,10383794401464336),(1909,19661701529102),(1910,13237654558633497),(1911,10422894707880465),(1912,4601566138550009496),(1913,26488164517),(1914,9857678891561489),(1915,7471476821518872),(1916,2272956331818542517910),(1918,17205151229075),(1919,4263158245243404),(1920,38267547167),(1921,34290114223),(1922,9575653082669576),(1923,47270111824),(1924,4902736167321215502),(1925,14872046561432),(1926,7755433906367141),(1927,5066202005209113622),(1928,9857678894709273),(1929,2162420403674759390882),(1930,32002907849),(1931,3811435706829984263705),(1932,30249664153),(1933,30252827289),(1938,7592758783861361686),(1939,30255718093),(1940,14592726067728),(1941,23376050819604),(1942,9857680237408788),(1944,15491464528529),(1945,6273821281379359),(1946,8949633571386398),(1947,66972893),(1948,34290130155),(1950,9858297366852113),(1951,9859949053882897),(1952,30252810385),(1953,30251761809),(1954,3092013497195602152516),(1955,34129113616),(1956,34284602015),(1957,13286388870289),(1958,2182844293479414298),(1959,13286388872337),(1960,34279874190),(1961,12944407092909),(1962,8322989976095),(1963,30104678936),(1964,22962928639519),(1965,42024595),(1966,1958982393037060387476),(1968,4422058364147958946),(1969,13288138161809),(1970,8987851014889122),(1971,1750392832129249814),(1972,6038981728046451734),(1973,15147331820165),(1974,3754291408358153348),(1975,2051487103508289498246),(1976,29711496874),(1977,7931145443436184),(1978,9859946764315668),(1979,7984500713489),(1980,34279880367),(1981,2649236575264828042257),(1982,8989219225161353),(1983,16454885153966),(1985,16860746704530),(1987,3735817413582200452),(1988,17555470255266),(1989,34279878319),(1990,25953393297),(1991,4087445900257821),(1992,25945781401),(1993,25953393321),(1995,28494080647),(1996,14594482455185),(1997,4404040798633028260),(1999,2142998694447963725353),(2000,25953394349),(2001,16447756654218),(2003,2092666194026312209),(2004,32140282060),(2005,15487834337940),(2006,30252806801),(2008,2236333553466789681826),(2011,114368),(2012,16447352950406),(2017,12530342776457),(2018,15828877659785),(2019,12530342776463),(2020,34150112302),(2023,16036109831814),(2026,31317904009),(2028,16037049354893),(2029,2996110820129305),(2030,33065618591),(2031,9998691797842452),(2032,8986886527348377),(2035,6146150981033273356),(2036,34267545230),(2038,29583836825),(2039,13287197851793),(2042,32808217284),(2043,785430489233037210129),(2044,7508108479124121),(2045,30254924441),(2046,2273263210943626161295),(2047,8809381025897114),(2048,30253334161),(2049,24603868814),(2050,9858297369999897),(2052,1996074709655453241476),(2053,33065617046),(2054,28361962132),(2057,14594346117696),(2058,11978433175173),(2060,17553723324064),(2061,7471476283306004),(2062,16933634019990),(2063,16383072345223),(2064,542393242515954348694187025),(2066,1182384348190868744244356),(2067,63822540),(2068,66968759),(2071,8672010659784870),(2072,7444243346487010330),(2073,5921439236297348),(2074,6019629290723229201),(2075,25949450897),(2076,9575653082669580),(2077,17548748608671),(2078,8633938723817608),(2079,16655125145237),(2080,34157218490),(2081,8597930390147732),(2082,10065964400389137),(2083,31327604873),(2085,12531135705625),(2088,3736100264967216262),(2090,1425850945823847446),(2091,17548075676306),(2092,6450788862075534),(2093,8353289994586260),(2094,31870799048),(2096,738988346639628114956),(2098,30254860821),(2099,1984404021099373068),(2100,2994939759442457),(2101,4259468213047351978),(2102,15489718126601),(2103,16385488819401),(2104,1443442098927313420),(2105,11686650724760081),(2106,30256766665),(2108,7473267286010446),(2110,171805),(2111,2273262788112289967247),(2112,4257989643979802764),(2113,17557075357359),(2114,12790562845749),(2115,16798347274957),(2116,6132545448337944),(2117,34273578134),(2118,17548074373782),(2119,33065624711),(2120,3970782161124006538),(2121,12874882309805),(2122,8422835575665814),(2123,23391666737),(2124,14589766167070),(2125,813190677333598021649),(2126,3393298446534386316),(2130,1016014860589587770385),(2131,14588969297037),(2132,16317309628629),(2133,49378979),(2134,13217510220305),(2135,33603536538),(2139,19661164658205),(2141,7260781825794618),(2142,17555459175478),(2143,4902736167184380433),(2144,6026879402484973073),(2145,7471618018568758),(2146,1163910547513492465595542),(2147,66646113),(2148,34145354318),(2149,34131198488),(2150,34138538548),(2152,14664802037832),(2153,13218582129177),(2154,34143781448),(2155,17549285425206),(2156,14592729737758),(2158,24202299088919),(2159,30240748174),(2160,1984368699292531217),(2161,13288003951264),(2162,13288003689120),(2163,1659510224232135193),(2165,11547631627283976),(2168,12803069782666),(2171,1121344577335866957566084),(2172,14179604701327),(2174,30256759449),(2175,11016496293518),(2176,30256738961),(2177,30251761297),(2178,33730407566),(2179,17555458440846),(2180,1996002546301737705101),(2184,4974933056136686084),(2185,11565311006345),(2187,6556816276487711),(2188,813081849184508977672),(2190,17486880005263),(2191,15487835400857),(2192,34291162799),(2194,10002611217642513),(2195,30253593233),(2196,9998206727893516),(2197,13288137375377),(2198,3876132708717076),(2200,17555458441375),(2201,34273575071),(2203,3392876096229034124),(2204,1533514919464677910),(2205,1533514919471495705),(2206,2995146326817305),(2207,1173027688467325008409),(2209,4440069457809845394),(2210,1749582213826227220),(2211,4087236379032089),(2213,30253331089)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29030,get4 s29030 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29030 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a945e1b8884241298ea40e87360ec907647d9d0266240830148d3e0d8842640280ae028904a01d89a224d903a020808610c92f263a945e5cb88761bb89ca71a91f21a891c64af884d021cd3e01480820d88426028904a01d89a224d904203aa07e6d482de4f386f60219c6903ad00a21380bb1aea051029c0ae412807626889366028432535887a720405341290421dd89a224d80524128076238909662a408b42798a1014d04a02b805210c909e63a4053412987221490421dd8076268893634f80521099c8271c895620997ea70d86a226d9c59014c0a241295120b798724d8935a410877602b83fa01d89a224d835610488527209ade71c9b42255873e0c78052022807e6a49a42053822e02981e102bd04a01d89a224d8d3e23480ae61c88526f040af42780a20ee904a4108d3e234877601d89a224d8d1e6ec873a62898aa21f98aa45592a65418de6861891102ac61247340a342595f5026c362109408f1a286726bb972a71340871aaa051020c36207c842501dc902842406b2f58ace6859595018ddf2212405f1119d09016c73a71c40572a7977d005c59614b96b9004c5727e2400f12d868d000cc0e00099c600480160039faa5e78aa2185861a1fc87ee1f599e266d99ee67d99d666f99d238d874d003c0026718c16303800e01599f63988fe5015c056678801667081a266f8c2600399ea303805a675400f005801200399ce67081a266f805667899ea00099c630387f267d99d6309855e40a972212797a9016c7ba40a9845015d9ea00099c60058082004800e67384763038c863228abe3998a9e679805a185964277284c658999ba1f5857204a99f608f8055016cc0e00099c62af80162a799e63999cea67a8082004800e6738d2a3218c8a34599b62cd824a18692ea13196261f5857204a99f6015d9d66748846672902a2069429005d9d6667801200099c63228c7201899be0ea837600599ea015805e66d808e1858152016962653887ba67d405f015801667a8002671801200399ce01792ea1868741017c00e673999e090805600599ea00099c6004806266f837631c8c8a0ea855a32099e22ad805e29f8aee53899ee1ee94fa67d405700599ea6678002671801201899be0dd8c7232283aa00399ce15687f267d902a52a849e52f40176678002671801201899be0dd8c7232283aa00399ce156847634a8c163048c0e3458e4e00599b601585763a394a6384806a1fc99f630999e273a8abe7698a9a3c18b3501ad9b600480026718d2a34584c2779861a6788b3a67b8aee52840633038c1a02587ee0cb405767280aa015800e6738242156837603a90ca018806a6748792237406b3058c1a3218c8a2128779018c00e673855a004800267187861f588de674401700099c6393999e0048c863228c7202386167ec84ce2c785761f599be0ea99ca21199d20dd881a52d401300099c634c8d2e676801200587e223d8061005c06a0058012676800e673800267199d626e9786127800e673800267184763048c1a5c0855e14c855a67a99ca66780ba59081a666e8086511406b66f8002671801201a87e667d807602699e2309800e6738c0e54e868e8068442127945a1bc9725026c002671801600399ce3039cea30e8b1667b8f8a679407767d99d6005800e67380026718476303837666799c2590828a66e80766788abe2a88a9e67a99e640a823e519407767080160dd999e0a2836e67d8002671808e004800e6738c0e309868e12781325c980ba14c99c901acd2e34c88f6676806367499d63218c8a677884220588ba61c401703c8002671809a020801600399ce67699b6004878611d8c123038c1a3218c8a67580f618c84b60528aa201d99e201a806214c99ca3a38ed67e28ec221086c62748a6a2a987e61f880a267999f666f836e0928aea0f78195018c09a303814a2a899e203c99b600499da00099c634c8d2e02b99be0f7957230999f61f999d223d806255940af00099c6026808202b414b00099c602680823038c1a16b800e67399d667a855e03c99b667699be0f7902e55d40f700399ce00099c67ea96ba15799e903cc09a67699b60048002671849e15c858e67599ea03c99be0f780f61f999f640a958d03dd9ca6758c8632299d2211881a56140f367a99ca67580026718c8632287fa1f899f6674884640a881a5dc409b0048002671809a03bc49e1a3409b66d999e00399ce0908016268801200099c63038c1a026863212c99d615680f21fe99f603b99ea40a99c24fb84420c840ef00399ce156800267184b603b40f3667800e67399d615699da66d801200099c63228c7266f83aa0f7837651c40ef00399ce0819d8e67c99ca03b865a774409b00399ce5ae855a675401700399ce676801200099c600584b25e189ba67540173038c1a005832202640a309ca065026c01600399ce67699b60048002671847634c8d2a3048c1a66f83de67589ba5e1947e127837655a999e670853267280ba013813209c8181) (ReplayFast.packedGroup 6 0x4f968a45f969504fc3ba24282de0ce93023b3910a4439d5e17e922249899663d2980502cc36e0c982de3668ca233681a63f89b4a6d6888a21587961ed993662a9b3a6c880de817813e02c415f054890a05682de0db80524128d1e2e1823e068815e4bb8d9a0c98ca208d844e2e981a508dcfe208d415f2e1904634d8b962e98b8e64c945e654815e09241a308f8b8605680524128d1e36999162e981a2517415f2fa8a0e2c981b2057423f0568152014823e645996a3d2980a093828a517828e09d82450a3c18209d96910a2cb862f28bbe64c8fa665442770b7833a488913e36d998a09bc88a7ba424f054824b65f824266242475a481f67f4424332c83ba7a6423f2e1815224282de0db80524128d1e36992ee36683263f88c763288cda08d8b860ee890a0b78d367a4844e069823e2dd81ce0908bca59d42430ce83fe44e913e17e8db60f882460df423f2f2992908dc9368099b55069c3ba242946645f9459060de9210d945d056c15201481820568cbe0b790624109046412823606998d62e792de4a48db6802838261c888281796f23a584ee3d542374128d3e0cd833a1099662069c2365e3415b34f815a0cd833a109822d056cf4a3538d3e34d815a465978e46a911e2e1888a7578b763258a5610996964888bc25fd415b0698f4a32f82de4128d3e34d98be5fa815a1099662074943a5f098c62f092de4a3929217e8db675d837e1c880e65bc41a741281a6065415b32f82de3258b762e1815a4b741a734f8d365e381a62e1977a109423b2f39439069cd4e46583ba46a911e2229d5e0ff9695056d29236d8159060c1ce3c9904a34f818206982364b7978e4a2929262f98d650e9d5e0e28db62d58b528028c6634298720ff9bd659842372e78233424996d069c1824128196069833a06d81f608bd0925a541b74249465069cd4e465911e75783ba07391aa0ff888a5a581f6519419742498ed060c1ce410904a34781963d28b662f392de5e3929e4d9935e5fa90fe3cc86ea095868e061818e06098cd065cf262f38cbe0b7904a4b7978e4a29292635838a36d8b56319815b0e0888a63b41530149836054815a58f41833c29595056de920564153014983656b904a60a818260e819606994f20ce8cc606d982225c81e20549851078c44e06841b740e8d1e8148f2605398522b6844e7989e82369984a610983e2e183d9069c1960149836110904a068c9da278871e24f4197060983a014983656b904a60a8d1e507819687e985204c8bc64a29d5e72d9dce60897ca4029e062579841065d4f2507818260e83fa014983656b904a60a819661484563538bc6235868e5f2819f1c089e1065c18260e94f2331941e037833a412982a06598422e68a4a07587a23b99ef61b39855065d4f2507818260e904a60a95ae0ee819660f9e4e31e9e065f2819b25e840d065d41e060983a53c80de56b904a60a9042347916e61281925f29e06402985603c98228259a3225c9a45064c97a4e24183412982a56b83ba014983640e8d1e056961233696c687e983e366941e53c8d5a3188bda6104163110835244d415b0539851055cbce78341532f08fd9053d092615414b3aa80e210241333538d6d014c05203dc9a24e140f33338a4103ace9229940bb0d4a07e21040af81f85d9029ccd629040870d2843210640735b18451014c05201c8086023d0965a54087253904a020d09663b4073412909663b80a2268893601d805201c80864108d1e6f68082023877623898a9023d2f20299c81020c9a2551845a114887a0b7808243040875a5887e720408333196c664d407301c90966034073412805202389a224d807602089c621e887e2148072410904671a808641898aa551a05e176856e81f9c221ec9b51023c9622529661021dc6a725808e710856e70887b21e39b5281f9c7d020c0822589c81020d04a598894a7204073014904a01d89a224d8082598962a581894a01c408302080a62539c81020d04a5fa96f2258807321d9c81014d04a2688936410904634f80ae014900a0d884260208d8a02e972a03a846207d826609f802a01c80866e280221df884e11ba051021d00a4109046412a016212884213ea07e384808618c868d03ad04a411805234f836210980ba402a01626889364108d1e03a884a21084fa5a9a07e008804a7398e1203c8cd62cf975903ccfe21ef84a61a340eb4029042412884a21080c214496a681f8dda00884ca72187bd02ed04a014836234f9042109900a02ea05d021ce5a39487bd020cd3e41289a224d807602880ae01480820218362109900a02e8849029c87675a9735021c362410904a6028432535887a0b78086173408302080520d8900a02b80a241280762688936410894a63a8432544887a0b78842021e07e6d040830148d3e0d88426402a01602b80a24128076268893641090463478082029808603a96a681f804a6d482de0bb954254e843a3339d3e3118b3287c8a5e7b040eb6978051021c3624028432)) (q (ReplayFast.packedGroup 6 0x81482de412903a08e8cca222907208f83b60ce925a4429d5e0ff81ce72a819a76c813e50e423f2228cca0b79046412931e4c8966259493e23d483ba1ce9e2242b910e5a285fa46892ce1f4967e3eda10d08ec2de63b96960c198a9056c03a347815a368423702c815202a803a014966e41298be0b7830606940b302a803a054805241280b224d98be242a05241298be4108776621a1a601640b302a9e92014815200e80b241298ea662824265f890a4e893a60b7904634d8d1e814907204398a231ea1524c2910e17e91960f886ca0618a262ce40b34128d4e02c85fa46598be08d929236da00a85e42374128d3e34d92de2e190723268c921068b7210da17502cd10e4a3a00a4b780b2069e05262140b32e18d3e34da05241c8c9a324841a2dc84366258ba250b40ab00e8152014951e02a948e7a4954235380b254181a64a39e92550954632e8d3e34d8d8e2e190723268c921068b7210d952e2e893cd069d04a54480aa523954642b953a7a4954235383ba242904234785fa0fa82d6290815b31e907102cc03a81440ab412951240ea052541897202a8ed102bd092551403b00e80b2551815a7ab403b02b8d3e7c8815a054904a40e803a057818206981e342498a9069d03a412815205680ae34f9f2200e815e060819640e904a054815a02b8d3e7c8803a057818241087761ce9e6608b418363a96926628182628415f42aa0ae17689e20b280bb126839d00ecd3e7c8904a11080ba63a9692662803a17898a102ec44234f9f2202e815e0bb81a34249981057d04a0578d4e06981a2638968a2429d51068cd4e412815e06981a20789f1e08e8d49078e1323f09d5224298ed069c1a217e928e2f38d8d068ccba3299981057d43a5168ca606940bb4189042412903a34780a60b580ba0e3815e50e93e2519818250b415f4188f26412903a057819a3d2a03a08b81a2754890a63b823a61c97965fa41a344785fa757928e04c98c677397f5066d8d665b98965a0818324290b5057cd4e2e88c56598969624283ba32e9c7a0fa40af05680b24188f260548052410904a34f8d2e3478d8262f9916547890a0ee8d4e02b966e0d296be109842a07394466478cba45f991233580a60918c9e0b5990a29183ea2e8a0fa2d540af054805241280b2547815a6458936412904262f890a05783ba347991e32e917e64480ae029415b02c90620548052410904a347815a24d98be547890a3f3966e05780ba02999120bb8235057d8be1dd98861ce897271f415b34780b287e9e92523904a54483ba054890a4109546060815a535815e4f39dce44e85fa49892ce0f8953a54a818633392ee2f581a1056cd1e410815202ca1fa060954641295120ee890a057815a4f341830b582ee03c9539057e1fa2b696c654e952245f415b347a1fa02c9062781952e41295120ee81522429e925238f267388ba64478f9649883e254a953a0618cce06840b34188f26054805241282de05680b262f98ea7a496620ce815e5fa9e0663598ee198826e638910a2b69ce250e415f02c904a05698ea01498be7a4966205498ee0ce83b60b7866209b98e24428ada757a08a50e40b3056805202c991605783ba054890a0b790623c98d366628cca222917e65f819a51781825a48276496980a442910e781838a17e996a46583e233b86ca0618b4a2fa8a4a64c41a3418904234d8d1e3608a42068a152078826a2ce4183517904a34f9e9e0609bd660298a21ce896e1a1419b02c815a0ee998a3328152242917e65f888a0b7906234f903a360819a65a8f4a60282765a4823e09183360d8826e628910a1ce896e818424734f8d2e80ea18908fcc7e334842664c81ce03791ea2c3419b02c815a0ee998a3328152242917e65f888a05782de0db8f2634f903a091823e65496920668c7e334842664c81ce03790ea4788379066d0623c9904234d8d2e3478d8229081a28548a262ce81867b583e20c7911e0b0960e0e28c9e07397bd02cc36e418815201490423478d8202c8cce4bb80f20688dda854824a0a2819a7938a26093428b4bb8ada2f89909066c3ba0b790620668d5a465912636d828a65b8cca222990a4969e925a0428b2f68b5e349833609b94663b39935066d94264094522f68f4a7a499265fe819a59f424b34780b2333836e41080f2068a15237692a605790623c98152014903a3608b42078826a091824e6409e921138249093ccce34d8d2e34796122ce9ed60c780320b09d7d092d67e08f9451091c3ba3568d0e447919508fc33a0ee9cb2852911e33b9195078cdda34b8d1e3ec8b0a00c82c22869d7d068cd1e3839e1641890423f78c423ec8e920b08d2504fc30650b40b302c836e0c9815224282de014904a078823502ccd1e4129042054906205780b20db832624282de01482367a4813e0698cb2516413f0ee890a0b78f2640e813e06896122f6823e659968a3e5994908fcd5632c917e498996e6558d0e44741a30ee890a64b993632c917d04fc3ba2428cc6) (ReplayFast.packedGroup 6 0x186843e39f8c7e4079e921a386ae2498da236a89de7b8a23a17b85ea6a28f666a346af10fa1c90a1c632186854610f8e7e31f901e36a828612f9ec5184c9924e2454754e815e65286ae516818e2ef8546057994a1ab945a1848632186968a64b833a3369d726598bda83a8daa7598f3d151d68a60181d2151a0711b0c9864e246131ab945a18486321a386bb2499f41184c6125a246af186844e1a1c9e21c7868d18cc61a18c861a199953a1a198e11a2df421a346875a2833a057994a187998233286865169d7206499666018f4a8149e2a72a989a64b81ce21c80de7374687660815e652844e7a1992e2eb8ea21a199662f89be65f79bea4099bcd1a1c44e5a29a7a1a59805199c3b60ee9659196d68a0649805194cbb64b7463700e9749178c756040415f06885e278d997d02ec0ba05745e354e861a178968a18cde9218745e3178861a7a0945a3588da62f5961218c992d0ccd12636d833118cd9661569981178c5e2187d986185d07a66045e3186844e516843e58495ee54e968a64b854a3318bca0379806187996617881d63db8615187de0631e9e4d186c1a265f46172f28a4a43a9246493914643f8a8e3e38259184c54a601460721b882d180c4a26bf45e35a2992e5d59965175deb607f842102ec352402884a176a05227689e21f680b9174c33e49545cf0d1868d16bc1de3fb458f1238cf28498f0a3c19e25161ce123c2a0d5160d89a261980515ec32a42345770b7887a6d1457324a85d515bc92a16ea075158cdb6802455f4128551156cb9a1c245572639789154c3ca3619a2a05e96a9153c43222b8fcd152cbca074a17e151dd625db44671199735150c63a189a1523b8453f14c8fd628ea07914cd2ae78643df1b083dd0afcd5e3339d6e04f82bd14accc603990210e8ccde10c834a0e8450f3588d7d13edda228244ef4d79316241936d139d83608dd5ae2419829014c236014947d138c75e77e44db35490690cbcbaa3f643070b7830500cc032006832d133c2ee3559fce47644cb07f9d29131cbae27f8af90e5c982582431f0079b1501fc39601f831d130c88a0b78cca5dd44bf249868d12dc5ba1a344b31a3849724989d9123cf424018c3d122d0926024483226a0d111dc1925c64097025892e276441320e8e9610444734028362212a26211b84210f1c0b6088821e0f19f22889446b3cba1c1119cea25c4445b0d0a0a9104c50e144900a847440f3918ab50fadb6a6f3878e6ee4243230991a09088be6e1424b216904d025c7021c589da24985fe025824a5cf907a5cd424b0929749025d6e20e792a63f883ea02597350fad2a67ad9e321dc83261e643df7ad83621088f1237c96b10f6c03a19343b32f392490e7dbae5cb434724b9f41025d6e25bc96067aa96ed017c7c611181223379cf61c8805e0d3834656480964a9832e1fb89e50e0c2e24448f010ddd0ee43e9d5e4a5a1ba0ff437341288f90d9c18e44b923a68392cd0d6c35a2438902570435b56a890660942f788b964e251965d0bcc3b633d42cb558889256e42930a4949a223885e540417b32181790b0c2c20b29c561e39c090b2c7b61e59bfd0b0dc66700879e71442bf7fa92c238a429f24382ee498829b7449e550a4c292527949a52a42930a496e621c96fd0a4c86252696e90a3d80e42597f10a2c02a3d59eca3d342773f58b3109ad5363a28ca632c953d093dfea8438a1a2fd410f4109046246810d092d042412900a817a0523a5851200c83668a1424725b9621019c0663b142436469bb108fc01a68b423b0749ad104cc8da04c42370bb82de54541a700799a5066cc022c0415f057a051060c85601641530738b0d02ccf4a78a40530b995d100ec0524029042412a05e054803a02c948257d888a4c5931a34d8d1e8148e9676a819a3f88e5e3918e52069a07e06041a757d88424638c7e0d68a420c79ed64a68b3a2ad95e65788ea237e419b00e95f6014900a02c94820548d1e066884231f835a3ec832605695ed066c03a410904a05480b252095f6347a07e05695ee060c0f242495f1056c88a0b98fc26d3405300e95f602a803a56f904a571805257681527a49eaa55540b300e80525768d1e87e80ab57c909257d403b34f80aa02c9f22054805241298be00ea052621873a41087762428936647885a71c40b302c8052054803a02a815a060904a62f890a40e991e42d81a5060d04a40e8d1e814a1fa060415b347966e87e969102cc0b208b413f3928e462c240b302a803a054a052353904a34d903a02c911e17e9d5e4a3813e3638b8641c8c922dc8b9e066413f3178cba76098ee25c98a902cd04a347903a41080b2242819502cc3b675492620b580a666098e242d989902ac13e02c80aa00e8152412a052424823904fc0b205480aa0b7803a412823604f98ea5a4830681498a104fc0b205480aa0b7803a412903a814815a113813e242966261c943a0ed833a08e934a4429d5e0ff9db20739caa066413f056803a02c815202a844e))) (q (q (ReplayFast.packedGroup 6 0x412906e2688026778804604a846273f857226a412b268802677880460a29a2a07d9006751411f2559c5d011c3ca412835e23c817616f87d60054027009803a01182ce5368179011c32a009804601bc9a230783266ae809a1c293862558575011c02600e906e268802600e80461a786aa583806e0478362448411f0d68c1e0c989a253681ae1dc870a4d182e211889326d0406f583803a16f9cfe467877a1c38e01011c02600e82ce3078326536870a0b89b3226d9b45009c9a2009804681481b237d812a09f8461011c04600989a201b81b20d8811e3b1872e07181f66df8b6d047c57e040409b427989d01bc9a2019cc8e118827e0a24047268804641c8c9a01991bd011c0463808026268869e1aa960e778806e801829206b87824d1406f26884621c1868d011c026268870e118806e26880261c384621aa9fd1009c17e01189a2009846202684722688462307826a0a481ae0479b9905fc04605f8e4e3c58ebe401907105fc9a200984620118dea022801a323928226882927e781ae26b9b9a6f19b7214889465ba404703b8045040d00a7ee408b0409eb600a84c9011c9a20098462307826a011a05237d808a04081ae0479baa6ae817e16a9b6e19c9b825ab8f666e9417f6ea9abe195867e3a39b82146817e80f8b79047e1120b892024498db67968665040c9f60848c9a108408b2688026118804637da052040870a89e8089040d86e54398d2639833e2188b9e7b3406f41c8c9a106806734f906d011c9a2009846289989a2009846202680461ad80660fd9eb63a0a0ba29a8e427d48ae21478c1e26b811e16484920c88aa26c182e21c24067019806d026c9a21188c8d019c8fe307826a040868d011c9a200984627f4402726880260118e4e3c58ebe81490060a48c3e05e40470098ec601181f62db8d3a026802601181f6268828a0724047009804607c81c6814802601181f2071806626881cb0a48179019cc3e37d8c7a324900609c828201941c73a09efe3c5404700989a2011a20e0a4812a883817904ac12a30f40470098e023b18c1e09a89a23558e823c581ca3778f565839de24a0878220282d60c8a14e04482b22e1804626781af42798e5011c5fa4a38d8e662402706b804600981f6883828a06cc17a02288621c241af4279399011c02a0118e420099f1105dc92a81d404705d804607c80265aa972a411906d011c026011417b022870a0cf81b105dc0ee00989a201b817641c96aa41b8c9a34f841a24e826618b4177009a05201b88fe307826a0a290ba040c62e0618201011d07241b8c9a882402730781023d281f605d847a009804611f93064cf83220b886e61ac417704081f63a0817682e8e422f49f5105dce8204081f606b8f4a05e828a5a88042007802e07d817649f9eda0d882a2146859106cd09e89c98e506bc4ae12784aa7ea8eba2f78bd207a81c60ac417b0408c1e1be862e06b81b235a8179080c2024498db60229d0e1c2420335585ed05ec1f605e8d3634f8b6e10784266a78296080417b07d8d821938c9a324817a1088d3a0a58b751bec10207d828a42e806d0a2da2a04acc9a66a41033a0810211e847e3818f5607c86bd040ce820408e423b78289040ce8226886fa0408f5674c904604a87d612785be24e470b427953d1acdab26cb866e6ca45bf0f288f904ace821be81023d58dde3ae812a41182ce30785be37f85925648dca7cb880917bc3e217b82e254345bf0f2835e164410300a8e822688f3607c828a5838de23938e46778870a1ac893a16f8102164470b307a0b21e0880a8538d9e1a346fb3a089a21be9d3203b806d1bece823cd828a3788e4e3919de24a09f3501ec07a51881bd1bbc2ee46d46e33d2802a24646cf00e82cd1b2c6fe1a346c734c84151abd48e53593ce4e29529199c6e6503465b63598c689698cd18cd09e5a4462b2fb92b1187cf4a30f40873f38d22021461b761820e01342530378251185cd723329e7e2e68a4a442838a33f9e2d17dc43233788ae234a26286f8eca34c876a7f045ef0ee89060fb407301c9a6111ac6ea11a4583057858117ac43a39f8c7e37440670198ebd160d9124259981151deb26889d0514accca0379199116e2660d8900a2f98d960b3a05234fa12a349428714a80e617d9229057c15e57b41a311289d9057c1a2057861d05ac16a18a415f0a1815e1168546160904a65fa0322768d22249864e27896aa3ff9d360c794ba7d18371160e23e18645471128619116c61e057883e18643771109fdd057c2860579e32186415f1858546199815e6528d5a0a1845a516818e160965a5f88bbe4e281d281c898643c837661985fa637a24a7d545831969949116c54618782861108666057994a1868a0202e8be25a29806160989a1169965151c286057994a1868cde112968a66198e235da1fa6608d1e5d2906e193a2426268f263268ff2659834225c9d725169e8673d992e3b1970a7498cc22929a067b4428757b815e6528286516818e1518632) (ReplayFast.packedGroup 6 0x1a341e74a992ee2fb81e611440c71f687de38a40370f28d5e30389a2412806635f835e0eb80366079ee637385be25085e67179c2a2099c5100dcd7a3578c0e0f2904a3508ad22b5a15e5eb8cce0c6975e01399aa0319d3e00d820b3f5a10d079c3ca357904a5eba15e16683ca3578cce3038d7a41281e6350831a2b5975e082830a0ae42d305198a90aec75e0b441e77b981e50abc1f20bf82ad079d04a0dc82ba23b4147009858204a84260798145124c13e3ae431b0c68539051c14604a8cce3038d7a26892a618a961279384524ec80630d4900a018414704a842605181e74ec8cce3578d9a762836240281e60b3979a805803a0438fd609341e740289f5051c49205e812a109814626892a611494664ec900a19381e600e436747d91fe17e836669683e1126d466655916265b414704a8d5e3338d9a5b1a2022f88146124c32a4ec41476559546051996e64d93b245094c281444270098582109980d11fd13a490a181109c12a109847e04a8d5e33396960ed8d9a18a81ca519924e37b8ee911fd80e04a847e109c3624ec900a0b3a05234f90467fe842511fc12a3578cce5a59956258938a5198d9a8808be2551854665b447309d8e11118cd6e868414763b81465a5409b0269545107c71a1a3410f0438f99106c95a2294417357a201101c31214e43db239976a23c43af87c960d0d6ca1e31343232868c4d0bfc47a11f86bd03acd5603a4027422802666542b32ec9fed0a7c2ee0a6cf2a89641230489cd10a4c3b60ee965d09ec18e09e427f1359c3909ec29a0f8426b05d82fe2cd8a1266b406b3588069094cbbe32a80e23aa89fe09792ca2a4421f2f5974d080cc9e12e9b9107ac92a12785ba89b41b30f2920503fceaa50140f714d868d03ac646795402703a80f6009803a5d285b662a402706c80ea03f835a04a803a0098c1e2688fe224d969610c9bde07a9e521bd9a3e2d89b9e1aaa1bd07ac0fe03a835a268893604a802610c9bda63b894662a41b303d80fe04a80267d6844663b99560ee829e7a1993503fc0f6009812a166969616d832a62a40f703d80eb00981b204a854e40291ca0d48d5605e80ea03f81e601998ee5a5894e07a939665541eb25383ba33792b27938b865ff840644e914217e90fa267918209641e70d4900a3378d821bd8842212864e81485023478d2e34986a63d28d9a77c8a9674887da71a89b271640ff00981b20d4900a04a946603accde360844644da2028a583ae3458d1e03f8c9e03a906506cc02604a8cde06c817a62a904a16681e65a59466731834244f81ea6559cc645090fa0d09cca1b09d72073980e7a8996d07acd763029612793993665b8caa2929e4a19341b362a81ea009812a33781b208082f651998ee5a586f60ee9cc60d0913a4509d5e17e90763c891f24b389ca65596124ac9e4e64d8b8665b8caa2929ef681a881e34188c9080c0260d284323f38d22358841607398ee51999560ee92ce48f9cc906cc12a0099f5a111a296880a24e7a18d222e181f63559696655996e64d9cc62b18caa27f8a4a44e81b244f41f71118cde0d2841609e9cd107ac12a62a80261668cde07993aa4eb94665a586f60ed9cc6256913a4509d5e17e8f2247c92ce272868e655885e4ac81ca5cd858e60341e7009859a111a2967a18c0a5a5996e64d8d7673183422928caa37b92723fc9a29072cbd62f9996e06b9935071ccaa84d417b24198ed05dcf0a7d8412b4279989047ca4a2e29335045c30e04540671b986f65054027551802618d8065009c02605d832a019402732c80660098d560d8804663b920230b912a27e90fa04794661bd82ce3478d3634f84260739cca655845a5848b2e64d8186094411f10ea265019d54604a98aa0478c1e0c994da0b89b02009843a0199b46255980e51986f605e9b3106cd2324518a863de8af1047c11e55141af2e585ad047c12a01982e232c8026268811e05e8c8e68a96aa0a2843a3fc90be24a98aa6038dce0cf886279689561cd9e1d05fcbd6565417b5aa86aa0a2411f0098c8e10e817a62a980e84b8862047417b15b868d05dd69616c98ed04ad69624798a9019d8aa2188065026c86262a406762aa27663b40470d88765009c04600989a215e870a18c85b206b4047009809a1c2891e5a5402705d89a2011a052009817a118872e1aaa005009c1b205d89a2011a0520d8900a80580263608c1e846810221084f61268e961d6875604a817a11888d21418d32735821e0198b662ac89ee500861905ec04604a817609fa26505dc046814900a307817606c817e05e9a7105fc362268817e21084621f589a906cc6ce011417f0d8a01612a884213d875605f81e607d802a013417f0d8a016109927e34e802a5e68b6e339417705d8046814812a05ec46e0404177268804605d846289941770118362402802604a81e607d802a0f6a01621085e2168412b69c8045019cce683f404706c89a2019804501bcd563c0865e38b40470ca89a20119de201b4047)) (q (ReplayFast.packedGroup 6 0xa4892658545bf0b88c3286c930264d437b019837a0f2d07a65d437b0de9e8d0e5c15e23f843e51b83962488fe20c99e52056a28e58f43974f8839650e437b00d83ca156837a05792a610f84ab41e96990decb9a0378a4a23f837a449924646b8d0a0ee8b4e07384aa12f855a79a44ab10f98ad0f2d61241e993d0dec2e2332914636d86764b1837a40a8c310ebc15e0838fe20c9815a60e420f268892e4054067520806657d417f31a9035019c036019850a4f695ea7a4855a555406758495e100dcd6258488fe17580a200d821e2f58ace7938f4a36992ee31d8c7a114858274e9a2a083893a05f85be27e9a4a576818a510951a63d80662f280de68e418b54782e205e925e499922617c913246b83ba0eb943100dc0a2584803611492a6160951e06294460b8990a63e930259b418b572947e4f495d6573855a5534037028951e028991e23f85d6028818a576961251198be64298fa2f283ba14a921e48a85fa17c91ae79f858200d9885062c5d6358818a114a031062c5d6412832a0288d625848d7a68a83ca0a296aa31e8c863fc900635081ce36684aa2b08b8606285e6160951e3028cb217d98f6641988235c8a4a5e0833e7b445f7511990a63e861662145ef8149a724d58101028c01a02845e70319ee5175c502648850241e991d0dfda4a66841e70759ae902fc0be74e411b32c82e20df407b32c91ae0b88995015c34a10c94464db93763378056048a08e5c08ea61bc807a04681e617598865fc872e7e19f3d01ed90263e807a27f9aa9178c34a10c8c6d16fcb2a1888b2d16be09616b45b72609a7d16cc32605645af53c885a54145ab605981d164d3d651a93de0e5943515fcbee511428f809828d15ed51e15c966d15ddfea16885922a68e8e75645730ce83b635582e22668f0115bc75a210455310c8cde73443570d5a1fd0cbccb60cb454f1c5868d14fd44603898f9014c052537453b865954114dc536863998914dd07a424999114bd466424945d122c48a6034523132851b662909664540e742c80e64ee450b57d839b41e95f90e4c39a0e48c9d140d0964ec44f71b786ea4fa44cb427880112bce4e3c5421f0878c7679343c741f94650a9c2a61aa8b660f1872d0adccaa0ad44ab2d99d45039d41203993e5127d95e633898259f449b1fc87ee314447b0068d5a6404473580886e59143af62d80de2f28ea20eb44673fe9545109c42e0d290c5026ccd60268b31016cc0e016417f358860e182817d106c87258b440784399ad08dd05208d43af8758ecd0eac92627543a763f8be663d43734038e390dacff60cf895620a43677aa98510d7c30e3f1431b04f8ebd0c2d04634789f2335831611c42ff30a9e8a74942fb3558d5a65242f774689fa05e42d35df8a360e841f7880a24e34881f507cc43a07c98ad0aec43a323428f0c9a0350a0dc765d4423746988f1079c35217581e5088cb923e5406701997ed079c5f62d8407701d823506ec26606e41cb2e49cb9062d04a16f417b3558e2d048c1220e9410b855810905bcba6406414732a920d04accca78b40d711e8509029cea6119409b3ea80a5016c16e848403711692ed006d09600640273338629006c01a0098581006c036051812a4a9801a10c82f60a484460db817a4bb8b863578cce00989a262a94665a59cc65ad9d5e65591f2793805a4e18c4a0c597522c4809a272885e03582225ff9aee8309af66ad87f21f7818a6b29ada8888fca47940d705198aa7319d5e47c89ca21789a2016938604a96b6655961205198aa731914243e996e5cd81d61a3825a1bf9875026c6f6519405b1bd8419006c9a204a801a00d817a4bb8b863578cce05198ee62a8946016809a07299561bd80d5072d3aa4ec8cce5849e4e082802a043822a01989a227291fa43e828e551996e7539935006c03605e812a4a992ee3578cce303814635e89a263b98aa519843a2fb8bf20aa95325a5869a44e85fa01685326558d5a26782d65d48e2a5d6853e00680223b1836a145852e5cd405b24d9ee6607805a4e140d70638d5a0d989c900dd3b20a0822a04a814603588fe1a381e64bb8b8600d98aa603859a5a583b6731a0e2450818e3c881ca65541e741292a63578cce2689a2a0ae81b216e96aa8558ffe08a84520f686e20c58275035c1e60a0822a412812a0518036166812a5e8822a05189a201998aa5a583b65ad9cc610691424e190fa65583165d492ee2e18d5e3338c0e35e9e4e1018b065ff8d4209680d61a383aa24a834e1ff82f900dd04a4a98d5e2688452154803662a41e75aa8f4a00a828208a814604a89a2079859a5a583b662a895a1bd93aa2298e22126820a4e142830b4812a0a092a50b4c12a05182ba4bb92a635789a20bf855e11496962f882d273191423c8828e65b9eb265542ff4a992ee2688bee50a803611442bb4a989a207982831119465079d6aa3d2802a68a8ffe4a992ee3578cce079855e11480720aa82820a582fe388a1520ae93fe1a342bb066a102) (ReplayFast.packedGroup 6 0x18c06205644db4ef916253942931988291106c2e20a6841a6d344bf13684be54a44db58c829a52143af056801a62f83ba62183ae51144c715c960a62a898621597c512fc66260f429b0db8c1e0a6449f65b916251943cb023859a54743af0cf88720e040fb60e98423a880f906ec1ba63e415b0eb83ca12780362b6815e767815a8a595ae57995e257d8fc23a880fa57a415b2b68fe2057832656b948205695f50ebd5f64f6849e002803a0eb974a7a484be56f84c657195563b681d2075959e89095e9131c49e56b44bf12f83ad130d9124e498fa6428d5219e41bb51181ba54742ff27f8caa29282fd0b2c2ca217886655d4413104a051127d7920f244271b595790f2c3ae0f543972e192ee05742eb4978d0a477429f2fca24d03ac01a02380ea63e407b0069901018c01a00d9901002c3960ba850a0028ada0579d9e018807a0f295468a5999664d98560a7996d01ec3960ba850a0028ada057844e76780620b883ca0db8326665993601e8be22eb9b090f2d7920ba439700d8062655400b018800a51942eb142801a018991d0b9c2de5ec40eb0ed80e9014cc1e00682e20144063142803601882e67678ada057907a0baa24e8a58b860f2995e64f8a4a3a89d925e4985d0bad07a01882e62b6815e55297923f885b261742e70029e8d0a6c3263f88159082e07a15d407b551998261582e665b829a64d400b00d88fe175807a7fd92a610f850a00283961a389265519696665995661598ee356a27d002c50a175807a4a9843e7fd803623f83960ba842606384aa0ed92ce447820a75784c20ce800a760442754a983e59f849e0fcccca0b7888a43042eb12f85d5070c1ce73e407b0ba85d600d88fe57d82fa057807a337844a66593aa65593ae280818e07098560bb827a5a58b6a10998ee62a83ba0fc903d09ec18e45883b6765996e2f69935070c036655818e112822a248892e63b81c202185b65a5407b17582ea57d803623f839605782fa551995661582e232c818e0f8827a449993636d86767888c324b498aa27e807a86c843e22b9a6101ec2e209e9936458807a836996d0e6c3ba13342eb0ba839a063858223f839677f907a61743975e485d50bac03641e995d0b6cea2330818e35689fe09e926a13684c62bd82ea0b68a4e2948fbe3ee8efe2b24063140855900dc06200d9e360f5422735d83423fd822672d40630e5801a358803678da20251185f616483960068d6200d8cde7939e36584990a0068cde3668b8635e81d663e850e018988517dc39600680363588fce78d966d164c39600d9e36006855b41e9921143ca4a3308d760d08ff63408ee50e5d09600d9e3657640634029d4a01840370e580367a0844e5208407006951d0e5c0367a0844e0e583d757d801a647439700d9e82113843a23f8bee4bb858202383968a383af42595d90e5c582425902615e95d9083d5ea0069909023c08e59b41e7082954506bc1ae6889dd506ed91e642855a59b416f1ba8f2e4a8406b00693d9019c01a5784037358961200d80662f59e4e36992ee31d8c7a10f9d3a05b806a551815e23f95f6164993606e969505bcace781864e80a803a24b816d01ac06600d8d622f58da64bb961201a820a3f88326057843e23f815a56c963e0e583ae06ec0de01e406b7938c7674e8d622f58da610f8c724bb8ace0879612248892e05b801e008a02a0f58f3a14390568208e1e01a416f06e9d15019c16e551806605b93cd019c16e00d8d6258480664a98cce10f820a5e4803a5d2864e4018ffe12480f2069823e086952654b948e16b8ea2079406705b806600d815e083840600e83265d285e73f894f277b85ae0bb9b4d101d79200d420f05b820b41e954905bc20a519820a00d816e7a48066101802a584820e4ea99365a582d615297526038a2604345bf0ce8ecd101c06600d815e0b8820a05b9e92584820f64d996e4c09695082c03605b806608384063329e9200a961223f945651393e235c8a4a0ce820a00e941e19382de222826e3fc97b24428cea3d7420b7a493e24be96125138922082943a0439a7a506440700d820e333816e7a4806600a8d62584840664a938e5a080de3a8854a600810e378820a04f80f26109a322229a4d101c03608392a627392ee2e18cce3038cca05b9e9200a8d625848d7a5e4803a383864e41b974a4018ffe3c9a09603c82d60699a321a389268788d422b084064468c0281e967659496060cf8285083c036019816e05782e27a488fe083868e24b803a0c98fe25d29b123f08291083c15e7a488fe083803a0c98fe25d2837b056829358fa09615c416f0de816e65b407b0ed833a01e416f0de806600d96120a494664a9843e64d969666583b60ce816d0a4c37a0a49465164c15e23f93de164a28e2489e510a4c06600d815e0b8837a00a8d6258488fe5e48fe20c9829210f8da26c48c7e39f893e0b88d564ea993663b999661580de0ee89764cb9a1e62a87b6050860239b429323f85be499913246b83b6)))) (q (q (q (ReplayFast.packedGroup 6 0xa994f10b3d29236d928e17e928a75783b60b8833a5db8bfe894416309e82a658f41470188d8a09e822a11589d903ec1b60b380fa09e82760ca81e208b83b6051844212c41470578162329926219291261588145058c8fe05842cf0b3814d0bcc06213840fb06580fa0b3803a5d2815e0b182e705381e20bb890a6cf42db42482da05381e20c195450b6c27a58e948a6cd964d0b3cd8a1a382a60dd852d0b1c27a08b42a7018827a36289da11581637cc89d903ed8f205782c63538d8a42190920a983c661682ee7ef911e17e9d5e4a39cb678380fa2e78bb62f09972656993a07e81627e4922286542a742182a50b1c68e36283c60adc0627c642a709e9699045ccd61d28116704427b00680ae20042431359c4505ac50639d842102cc16a18e40af02c80ae2da819502cc0ae09d9f220f0827a2da8d3e1938ffe1e0842e0d2842241b86b609081f610b834a1089f220f08b6a34f864e3ff878241b86b609080624d083f62789cda02c85fe18387160a9866a3e083e9035c6a203540cb3619f8e1b180c909ec0ae10b88d234f974a02b8b6a10b9eb609e87863c4834a37c8422278854e533427b02b842e03ca19902bc2b609e8d8a02b827600e82ce14b974a4248cbe0b198a90b3c27a05342cb31e8ffe29042c72f38dbe78842b7362852210d86850abc90a62f427b09e84c90a8c01a644429300698f90a3c01a621407f10d9e9601f9e9d0a1d7e65b085d25f3427b1a39cc209e8bce0a180ae4b7929236d81e279e9bad0a1c0a609d427b0188d8a1a3a25614b42773628535094cb8a0bf424f5568471051cc1e119411f051811d08fc06282141a300281a1001ce32001420b00289d907fc06220341f7018893d077c0621ff41af0189eb9069c6f2094419b01884f1062c06282d415b2f28529040c24e2fe40ff00682c900ac21200a81fd03ed08662c40f301889d903ac1de06b40c7400856d02cca8a7f440a7040a05211b9a7101fcd2231f82ad01cce9a70e40573038cd60c5805677c40635e4805f0028521015ccd20d640535fe922263340372e58cca03a40173348321002c05205680162b6815e767800a00d8056018807201fa296893805e2e1985664d996e03f973501fc072014800a056805600e974a0058ada057844e7a488fe1a59546031969501cc0520059d9e00280720178ec68a580360568056018803a5d28ada3f8815e1139e92029868e1c7892602c807e86c40b303e9c6e0bb91da3dd865a49490ae0e29896749988d01fcfc2861a0f260e8ff60d082b501cc8fe002815a0148016015803a5d28ada3f8815e7a483260de85e5018d95600e974a2b6815e7679e9212f805e5c1971a60f98922218745017c44e1a5805d005c00a014815a23f80167fd8cde1128daa015806201c94667a4815e5a5827a615407301880520059ff6015800a11280ba056815e00d82fa1a3892601c941e50e90ae50b407301489260029e9205688fe063807258f839a59840730ed84ce0fb982a7809821018c03665580560028052005815a7fd815e7a4803623f967e0bc983d005c00a0149e9200d8d7a0188c0e4bb92a63338d5e273805600e974a193906e3248ffe03c823e06980722f6a2422d98b5a82882be0668d42878892600540730698c0e2fd8ade35082c63ec807e1c9840e3f7406300280527a4815a00d88fe057805600e83265d2806202c807289080c617993ca54086c253440c70a484c502cc3263f8a1b2523841a5a540730ed80721368cf655140730a4849d018c4be65540575e48053056800a015803623f8936014801a018a2028a5829e8938d5e2e1858201c983263f98f61bb990501cc0c664040630ae832a00685aa02383d611e801a60d951e33282e5014c15a0158936002803623f807a014836e0ca80b200683c9014c32a00685aa01485824a98d5e1578451014c01a30780520a340570f5815a01c85824a992ee2e18d5e00d849a015801a01884465b18be20aa82a2082951e63e820e5c08cca0ce80eb2268285018c15a01c85824a98d5e33392ee01583fa002803623f84520c5975209d8a3a4fe806202cc3b6006944662191624b386c2083911e5fc9d5e7bc9cb662f407301c815a006806202ca2960a7a24e2e180c732b8c1e08384c263e8f660bf40b30188056056800a23f83b6006936a4dc9446458818e4b38bbe083912644a914619d90fa48d82da81c98fa02c97f101cc15a015800a00d88fe01e83fa006951e15e82e221c80ea62180724029e6d015c15a0068056160966e00280c66978036357855e4a9843a178815a23f8062357801a62f951e51198860ee92ce449912a36d923679f930a63e82d683a975249b820d015c15a006805659b81f6881a002056803601e801a083951e7ed98f9015c15a006966e056801a00280360628552485807a015818e51140570068c1e015418b140815a006978624a8062307800a23f83ae0b38d1e83a93920624503056801a5e1892a018800a17b83af056801a0eb951d) (ReplayFast.packedGroup 6 0xb843e11280f2544948e4f394d607f86ae584814a54940971ae802e004843e11280f202581e6051814201580a641e98a9029c0da1558e6a60340973a68096029965250b97da0368119029c86a029941a603962a0368cca3a983b688c9cde03981c260040a721a84d60b193e25a59dde03682165e24097551950652382da535401300b801211580960298535025c0f200b801211580ae55098a2517998a036978a44585f245d92e6628998a025886a03685361bc8ea6777856a77684d61218fb612287020d198523eb82c1025c6ba60284d6777401314d8d8200b842e03c852e0538636402974a0ca835242a80120d18d2e00582021228ce264c98ea09d998a0388eae0258409053c14e05583461ae801663a998a0d99691055c14e1228156074a16e261913e4508dc246c91ba1a4998a3c996aa00540f3142802e08280aa002844a10f9f4203c974a01c95c65208d1e31f83363668b864f680da077959a554897a0ef93f610040f302a800a7d0802e10f844a0828e9a571948207880f1082c9260ca9f4202a8e9a112843e52080f256795560b695bd03cd5ba566955226180f107dc11a603405703698125a68056665411b0ce81d25db913e4508db643e811a0e59e09067c89a21a942903cc86a09f40d70b8833289440975a4897a60240735d2904634d8d2e814900a360a11611b9f723a582020338f563658b7500bc096035807203c849606789da01881f60f7800a7e4801614e83c6036999200b9691067c0f2276800a02e41633a0831900bc9920749a2600b9ac103cc0d603c8635050de8e51940570ed81d22268055039c1420398ec669340d7082809614d849606780aa0059fd227880d61c08161067c07212580aa005819e5a4954208e9989067c01659294fe509989e61a83b6091819e08b40bb02e95f1068cbca0a940bb42195f9025c0962784073082853602e81a20b9849601c960655e80164ca932636c90d501cc2e612580aa00580724d4934e592989e36c98a501cc49602a80160b980725a3939e4e68db214d407312580aa067886e0058536065848a13580710b9c4960b980960bf972e00595790b9c20a0b942ff00289e50b9c19e12582e602a801666242e702a83b6122814e3fd86050b6c86e0b1c4d62619c390addae26b385266b24287249904a00742775a480fa555426f66298ea7aa98a1091c33a49588ea100423b0cf945e81098e908ccf86442422f08b964a25e97d108bc97209141b70cf82de30781b614b826e44385fa46883e206398ea1ce87d21f399523ed84fa2c9921264c421745d911507fc97a25c97d907ed43a59898725fa83b6261851e5d0913e36d8dc207e828677a8c5a20b41fb54391ba53241e34f6948256f95560d092f5077d59e4f6948208e955506fd8ea66498a2614897655041b763a890a614419763a980a25b98a1058d8ea6029b76628413b49688ea5db40573329cdd010c1d6143403f3d49a2900be226085401f010802e007803e04c4023015802204e415708b9691053c1e2628414712a9695015e122150402335991667b89f06170802206f80b2394805504eccd6359916604e8c4e0c494ba81380b104ec13a28b8092015413b06f80b2395805504ce15681241273a08c3d015c62618e85c63c3401709e822e005819604c8126015813a0539eaa078413b06583ba04c995662a985672d890a44e85fa4b3868e81b9465049d09204e80fa0c58016065813265598aa25c83420cb993604994661a381920d1980d04ec0160658132015c1e272d9d5e4a290926558652551401709e822e42480fa4219996005801218d401706581326558bb635395465e388d661585ce603401345e84420c58cd64fe83523038d8227c900a42a928603184ba00585120049ff207f8fd606d40170d480c60c581de3358d8230384ba0c29a3e4fe900a4a189f205592f23d28fd6005805604e413306582c604c816203e8d4e09d803a053974a24281e225c9eaa72d8342757a28a4a282d6118413305880fa36282c6065868e05183160d184ea1228132424993506dcd82077900a7f090aa4fe92863a79276299416306d816281b868d058cd8a05882c614b819607e803a5d282d907ecd4e362a19a865890a5e3a1ce2e78bc225ea19286a81fa7e44163362852e0ad868d055c37264340fb055878603e815e36282c6058853600e832a5aa81e23c98c560b9848a89082310b9cca60ec41630b181561e180fa05781623f0819686386360b941f727689e21c081f5058c2ee7bb4157053815609d80fa05882c65aa9ef23c98c5608c4163055827605891ca03e815e32982c6362848a0ec81e10bec06216142a71bc9e11055c14e17382a60b180fa0578ca605597ea0ec9871055c2a60b183b603e815e05597da2f38d110a9c2c6058806203e82a642aa05227584d24b58f261b48d8a12281960749dce25e91890a9c0621a282c603e815e3629f9263c81577739d5e4a28155058c16203e815e32982a60b38bce4b742a7)) (q (ReplayFast.packedGroup 6 0x2fc990246d98f9025ccde47692520e28b86002859a62f890a42b99fe6219fc268f845a2918f264b8990100bc3d6357802e3f383d602598be60d808e7aa8636621409700b809602e820d00bc0d260d95da54782de332888a03886ce02397b200b847a2f5820d00bc88a33282de5ec802e11e81d615f40e360d95da54782de00298867b9818262f8dce02397b211e92da6f040d34bb9836576800a24298be025820e02e951e0ca98867b98dce02383f2261813a5fc40bb576859a023841651180626408be663e804286b409b02685d5029c29a547409b32b98363f095da0259f1e62f409760d95da0f58096644832a0a6951e337859a7bc9e4e8a58171025c32a35795da00280964bb8be22f5855e05c4097187814e04e40632e4817d007cfb604c400f0638d5a0719e5627f82e9001c062855811604e87625aa86e2003800604682960049a2a31e8d9a148400768a8012018904a049845e11496aa018904a049801204581423248c9a04e876285586e20038f363d28f2612d80f6123863e00780a62fd8ec62b880d203c86d202e801a03f8006026809502ec06213781862fd8ae23b180ba00196f603840071e19c1a7129c920018e1502ecb8603880ba4fa886e50840bb093a0ce02e987d029ccde01888f20bc96120299d220c3831605984de081a1ed038cb8651095d6641966a62096fe72c834207590ee75c81a20e940bb21b824e05d9879007c062855904a00782f203b810e04b80ba0389c9e062417f356818e08881ca0b5922e0a0417701096f905cc01a02398865fc99021b09445058e12e8569445057d88621c951d04dc13613d97f1055d7020069579053cffe52e82c9010cb9a01040b72b38d6202d414b0a495e1051d9022ec98f9050cd9a4ce8da504dc01a109959d02fc0125e9970102dc0b60df813502dc0b602f40c30309edd04fc32a56f4103040868d04edea61a340fb03e868d03cc0f21a340b302c868d007c01e1a3413308f868d04bc1ea1a340d3034868d049c1b21a34123707868d02ec0ba1a340a7029868d046e13a1a3411751d868d043ccf21a3410b06b868d041c5ca1a34057150868d013c7c2013404b0158049040c05609a40fb01581a903cc0560be40e70159f0d00fc05600f40e30158115034c05605d40cf015817102ec05616340af015810d02ac05604840a70158109013c056013409b147956e3aa95dd025d56e55d407f00480734db801a4c540576e88013004868d014cd62524404b10a81ed008cfd60404017317817d004c0220028536008806218d8022249806200280121c7804a10d9eb61dc805200593a661498a263a998a42b824a057807e065405300484367ad87721c7931a56f95c656b95f6092896e5679a6a01f94820a6815d012c022018892600280121c7804a5a495f261498a263a83064049541012c0222498016008800a02a40237c680130049cc2008402f0b78cca2228139008c02e14d8636004871601280220ea805200580b9014c1be57c402300487160ea804a147805202a8022628998a63a954242b85ae06d815d012c53600487160ea804a278405356b8022614404b10b804a008969209b9851012d5be57d95ae5559eaa571402f004800a7c9402300e8d82004871600580fa09e892687182863038456335802216e9ea67ff9ee20f6809a0f39fda3788ffe0c4838e04c8c3e32780721da80d1008ccd68558c0e00e8d8200884a6128802e014804a34883ce7f68132041834e16780ce0158c9d00bccd6303807200b8eb601240738558d8234883ce7f681320f480573ff8f5217183d9012c8ee01288f2171a1563608f5230f80563a58e920e4859d015c8f223ba15608d9d321db81320d38a61014cd823a18eba326812500bc8ee00b804b0128e0a1de402f23c85c623ba1563608e123d4876e0f48131008ccd600e8d820088d6600b80521659efa16840533358c0e75b813e3a1838e2cc402f04b8b2616895923e883d1004c02e004807255e93f2014844a10f94ae581809601596cd025c00a7d040571529712025973e1848055025c83e5bc961211d4073004802e55e93f25bb839e002844a10f94ae58180727d096cd01cc54a1b09712015d6125c640530e78013004800a0259f4200b843e03c8052051802e03c8012112843e00280967d08052079814201580da41e81f5014c43e112800a5d2832a8148072347903a275841231f833636686d21cd88322e1914a02980524f8962a598969603683ba495910a44591c645d90fa777825a1a0866e23340533668b8600289d61b4805251980ae2268ea68349c8a058815d014c3b603681f62268cca4959cde44291162459d5e43e9e4e097805102bd43a25e9419029d3ce544948e53595463a9897a07482b612b9af1025c09600b801210f844a00280f27d080a602b80da038965258a96961bc8ea60cf886a13592560858565038c0ae03683b607d889a09181fe07e40af519819e50e93e250b941a3fd83ba20b40a7004800a7d08096) (ReplayFast.packedGroup 6 0x68002023822a002807e007815a0058d624aa8be603f83521769dc60dc80c61d584fe03e8101007cf4a016a105005c04e00680d200780f6047400304e804e006800a01f807229a802203c804604783ba033812e332800220d9bca056810e2e986f20368ea6226809605380d20638ac609790f243d85fa48c927a45c8db60f9a0e62bf856a0e187ca005400301c804e0068002009d6120344003013801a030800a00880f2011811e40280723368bbe11a815a0268bda34a800200b9cf1008c07208a804e204802210c93325ee802600a8039008c04e006812e0cf881204e811a01c8cda08a807e58480d206380220378c0a729838201b910a33e83ba27e812a0478a46323828a00f855e364a2122aa9209008c0725848d5e157804e006812e0cf881204e811a01c822a002807e04783ba58480d20e0858235792ee83a815a11a80c200880ad009c81201c8cda013801a002807e10c834a0d786da022810e04d80ca0448026030404f0288125012d6c62fc96123368091007c22a458822201882d6007402b86f80760c3830201f804a00a80e6154834a10c816900ec01a00e84320d2807a05283a23bc8fc604e804e098816e006803a10c834a1b6810e336814206399b21459a7613580560309a820848b9205640572a98ea66a1404f0d5804d007c162006806a0fe801e04f81762ee9e0e329928a0b39d5e04b9cb6338864203c401f22d816201d83ba015810e04281660079f4d015c13a06383ba00680d604b818e0ee801a0648bbe1bc80c202180e22958bda0458f4a2dc8b7e34a81ce6fba0c225c816d003c06a22d807a0638076006806605180a602d80ba01581620038192069810e02f80ee04c8fb65d98efa066805d015c06a22d807a01d806600680a602d80ba0638cce357853240c8a5a04e80560648ea203080be1b281523b19a1102ec3ba00682d646181c644980de36d831616f8165029c07204540030009a0222f80b900bc02e041972901ac06a060402713580a5004cd5e5b18025003c126034800e04b400b004800905cc01205c41370048135060c0125114147004814505fc01206e4177004851901ec01201e416f004828d059c012101416300482a1057c012130415b004820d023c01202341570049391054c01214f414f0048479052c01213b40770048075050c0127db413f004845d044c0121cb40ff004845103cc01262140e30049909037c01264440d30049901030c0125fc40b7004966d02ac012050400f2ec800d027c01254799127ed9909026d00a0d8957d024c09273e40532f88d622b380524ac8c762dd81ce099976e2cb82f644e4093024827280440933368a560448aae02780922858a225698d1a7558f167d4841e03440975848071021c1ca47540834bc91d2043407300480a2576801202880b2019991e026944601c8836021820e547815a486922a0e285f279f988669ca0520739ccd01cc012028806602c809a5118bca6478cc23a880820ee81625fc807210c951e05b80de08380aa2f580b602540ab00480de11e990206382b2097991243c90f617e91460f9a0ca2a4407300480a25fc806602c809a05894466478ea20028072360a2664a9988616080e2083805264082b24e4951e337834a3f3921686f82d234580aa030810e3b18241038c0123cb81da094861664097ba547409b004991e10ea0026b581f24a9820e64097f21608f2e09440970269a5622e969d020c14a02080e2025801a01995f20ae93da04f8012006859a52080f21cd80fe44291164169226053959e20d815a083414f2258369052c0e24268095020c082038c012038944662f82ba00e40e3019811e038859a00ec01200e9915038c32a04b80e204ec0120f5412f004951d049c01257640e300480e212d98865fc9e7e44590fa0548289047c01262f409700695f5019c06600498f9009c0123338d5e4a984520098532025411b004815d003c2e2003411700485d5043c01205540973338d5e4bb92a602582aa01540ff0cf8f1d00fd6aa00f80e102cc012148405f01780b1015c05e01540f30178dcd038c05e81d40d30178a2902ec05e67e40a70179c2d026c05e6944097366829636840771398076025405f004805d00fceee00f40970ab95d9016cd36837403b09e95d900ccf46087402f17796a279c400b60d95da0f5802e4bb99123f8a0260bb809a083800a24298be00e94462e99b5a0c9831e00c859a023821a6be403b5769836002890a62f83d600b92ee644803a6409f5a17a951e198808d00ed5da60d83d600b92ee64491da494838a026820e0bba0263f88b8e0479b5a052829e0c9400b0f5802e4bb9912026820e57698360bba0263f8800a7269b560c98ba65119f5a2e3990100bc3d600e95da0028d7a00b809a2f88bd62f69912511990263e82be3578cce034818e3a8805a6a9402f0f5803a60d820e00b99123f8a02602983d657691da4949d5e74682ee2e1809602383b602e944611f9db23c99a3e0d0988502ecbee))) (q (ReplayFast.packedGroup 4 0x1a829e013801a034808e000806a04e800a04b8006003815a15180c200580de834848204681220434017013801a000806a0048009003c04e006800201a800a004804a7a14007013801a034804e006812e023800201a800a5b180127a18d1e012864e056900a15180f20308972001811d000c00e584804e00680d2063814e0038cda0078002023801603c83420ed822a75c8bbe0568f4a2f68a562df9d56073a2122b083fe6ab913a450923243e8afe3da8255003c01e013801a00580f2000808e0ed822a04e8066010815a00880d27bc811e72d800e1694023007804e006800200580f2023813a01980420568f4a3a88bca3308d6200c8bd65d38c763248a4668a811e0898c0a6828492160401f013801a00580f2000808e08a813a007806601081720568d622f580a9007c04e005800208a961205c40170138016007802200680c211a8025008c01e000808e013801a00580c207483b608a800a0568bda008812e03f976e4aa858a44e80d203785fa723402300680c2472811e0648025007c002023804e0068016030800a019854a04b91ca047819203a80d272f8159005c002005801e7c58159007c066013801a023822a04e8b42075808205f4017402804e) (ReplayFast.packedGroup 3 0x11602c800601c800201a804e006800a0038416004400f013801a001806600380d22eb8072023813a330800201a80de055801604ba296056815e3d98251005c01a037836e351817a027811a4949f160ca9d5e0309222047400f0018072013801a000806a019813a002800e03c8ff6023804e0069f5a04b833a33080120378c0a0149ca608c8159003c00601c808e013801a000806a7d6812e0ce806604e800a18a80120ca8c7e037811e014815a69e80c284680360434007000806a336862a000806a8818002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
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
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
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
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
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
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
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
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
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
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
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
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  intro h16 h22 h56 h62 h64 h78 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29030 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk107.2.2.1.2.2.2,bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z747 u16 16),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u22 22) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1355 u92 92),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2101 u120 120),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z173,(zb 9 0 (by decide)),Z173,Z173⟩,⟨Z980,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨Z1520,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1520,Z1520⟩,bk45.1.2.1.2.2.2⟩,⟨⟨Z341,(m.conC 11 (by decide)),Z341,Z341⟩,⟨Z1133,(zp true [14,19,31] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1754,(R (zp false [30,39] [40] 1 0 (by decide)) u95 95),Z1754,Z1754⟩,bk113.1.1.2.2.2.2⟩,⟨⟨Z488,(zp true [11,41] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1229,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1229,Z1229⟩,⟨Z1969,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1969,Z1969⟩,(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22) u62 62)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,bk109.2.2.2.2.2.2,bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z820,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z820,Z820⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2202,(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),Z2202,Z2202⟩⟩,⟨⟨Z192,(zb 14 3 (by decide)),Z192,Z192⟩,⟨Z998,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109)⟩,⟨⟨Z365,(zb 38 1 (by decide)),Z365,Z365⟩,⟨Z1149,(zp true [14,26,28] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1782,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1782,Z1782⟩,bk113.1.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1275,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z1275,Z1275⟩,⟨Z1996,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1996,Z1996⟩,(zu 54 1 [50,62,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1427,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1427,Z1427⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u95 95),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z244,(zb 20 2 (by decide)),Z244,Z244⟩,⟨Z1025,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1025,Z1025⟩,⟨Z1588,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1588,Z1588⟩,(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨⟨Z388,(zb 44 1 (by decide)),Z388,Z388⟩,⟨Z1165,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨Z1856,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,bk113.2.1.2.1.2.2⟩,⟨⟨(R Z588 u16 16),(zp true [37,41] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1306,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u124 124),Z1306,Z1306⟩,⟨Z2048,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 8 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z931,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z931,Z931⟩,⟨Z1471,(zp true [28,31,62] [] 0 0 (by decide)),Z1471,Z1471⟩,bk43.2.1.1.2.2.2⟩,⟨⟨(R Z297 u78 78),(zb 27 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1076,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1076,Z1076⟩,⟨(R u64 Z1640 64),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,bk49.1.1.2.1.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 9 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1196 u95 95),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1890,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1890,Z1890⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,11,31] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1325,(zp true [22,25,31] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u56 Z2066 56),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(zu 57 0 [59,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z755,(zp true [7,22,35] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1360,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨Z180,(zb 11 2 (by decide)),Z180,Z180⟩,⟨Z985,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z985,Z985⟩,⟨(R Z1540 u22 22),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1540 u22 22),(R Z1540 u22 22)⟩,bk109.1.2.2.2.2.2⟩,⟨⟨Z346,(zb 33 4 (by decide)),Z346,Z346⟩,⟨Z1137,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1137,Z1137⟩,⟨Z1769,(zp false [3,5,51] [] 0 0 (by decide)),Z1769,Z1769⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨Z500,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨Z1235,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1235,Z1235⟩,⟨Z1981,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z1981,Z1981⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126)⟩⟩,⟨⟨⟨Z35,bk109.2.2.1.2.1,Z35,Z35⟩,⟨(R Z824 u78 78),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1414,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨Z2206,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 17 1 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1004,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z1004,Z1004⟩,⟨Z1576,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1576,Z1576⟩,bk45.2.1.2.2.1⟩,⟨⟨(R Z374 u16 16),(zb 41 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1153,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1153,Z1153⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,bk113.1.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1281,(R (zp true [21,22,38] [] 0 0 (by decide)) u22 22),Z1281,Z1281⟩,⟨Z2020,(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),Z2020,Z2020⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z906 u22 22),(zp true [11,19,22] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1431,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1431,Z1431⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨(R Z268 u22 22),(zb 23 1 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1036 u92 92),(R (R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u62 62) u78 78) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1592,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1592,Z1592⟩,(zu 47 1 [45,39,15] (by decide))⟩,⟨⟨Z393,(zb 47 2 (by decide)),Z393,Z393⟩,⟨Z1173,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1173,Z1173⟩,⟨Z1863,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1863,Z1863⟩,bk113.2.1.1.2.1⟩,⟨⟨Z596,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨Z1310,(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1310,Z1310⟩,⟨Z2053,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),Z2053,Z2053⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩⟩,⟨⟨⟨Z139,(zb 3 4 (by decide)),Z139,Z139⟩,⟨Z936,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z936,Z936⟩,⟨Z1497,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1497,Z1497⟩,bk107.2.1.2.1.2.1⟩,⟨⟨Z308,(zb 29 0 (by decide)),Z308,Z308⟩,⟨Z1090,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨(R (R Z1672 u92 92) u95 95),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,bk49.1.1.2.2.2.1⟩,⟨⟨Z455,(zb 57 3 (by decide)),Z455,Z455⟩,⟨Z1201,(zp true [19,22,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk109.1.1.2.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk49.2.2.1.1.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1330,(zp true [22,26,47] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2076,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2076,Z2076⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z775 u95 95),(zp true [7,26,31] [] 0 0 (by decide)),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1365,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1365,Z1365⟩,⟨Z2172,(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),Z2172,Z2172⟩⟩,⟨⟨Z184,(zb 13 1 (by decide)),Z184,Z184⟩,⟨Z990,(zp true [11,35,41] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1546,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1546,Z1546⟩,bk109.1.2.2.1.2⟩,⟨⟨Z350,(zb 35 2 (by decide)),Z350,Z350⟩,⟨Z1141,(zp true [14,22,47] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z1773,(zp false [3,9,39] [] 0 0 (by decide)),Z1773,Z1773⟩,bk49.1.2.1.2.2.1⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1244,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1244,Z1244⟩,⟨Z1988,(zp false [9,17,39] [] 0 0 (by decide)),Z1988,Z1988⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zu 62 1 [60,58,54] (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z829 u78 78),(zp true [7,47,62] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1419,(zp true [26,28,31] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 17 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1009,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1580,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,bk109.2.1.2.2.2.2⟩,⟨⟨Z380,(zb 41 4 (by decide)),Z380,Z380⟩,⟨Z1157,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1157,Z1157⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.1.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [28,61] [32] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1287,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),Z1287,Z1287⟩,⟨Z2029,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z2029,Z2029⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩⟩,⟨⟨⟨Z88,(zb 0 0 (by decide)),Z88,Z88⟩,⟨Z921,(zp true [11,19,37] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1435,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1435,Z1435⟩,(m.sepC 43 (by decide))⟩,⟨⟨(R Z273 u22 22),(zb 25 1 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1041 u92 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1625,(zp false [3,39] [40] 0 0 (by decide)),Z1625,Z1625⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128)⟩,⟨⟨Z397,(zb 48 0 (by decide)),Z397,Z397⟩,⟨Z1180,(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),Z1180,Z1180⟩,⟨Z1879,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,(R u56 (zu 51 0 [55,59,35] (by decide)) 56)⟩,⟨⟨Z613,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨Z1317,(R (R (R (zp true [21,38,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1317,Z1317⟩,⟨Z2058,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u95 95),Z2058,Z2058⟩,bk113.2.2.2.1.2.2⟩⟩,⟨⟨⟨Z160,(zb 5 3 (by decide)),Z160,Z160⟩,⟨Z959,(zp true [11,25,35] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1510,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1510,Z1510⟩,bk107.2.1.1.2.2.1⟩,⟨⟨Z321,(zb 30 1 (by decide)),Z321,Z321⟩,⟨Z1122,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1122,Z1122⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(zp false [20,33] [40] 1 0 (by decide)),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,bk113.1.1.1.2.2.2⟩,⟨⟨Z472,(m.conC 8 (by decide)),Z472,Z472⟩,⟨Z1209,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1209,Z1209⟩,⟨Z1943,(R (R (zp false [6,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z1943,Z1943⟩,bk113.2.2.1.1.1⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1341,(zp true [22,28,41] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2084,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),Z2084,Z2084⟩,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (zu 59 0 [63,43,27] (by decide)) 64),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z810,(zp true [7,28,31] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1400,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1400,Z1400⟩,⟨Z2178,(zp false [18,23,51] [] 0 0 (by decide)),Z2178,Z2178⟩⟩,⟨⟨Z188,(zb 13 5 (by decide)),Z188,Z188⟩,⟨Z994,(zp true [11,41,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R Z1566 u78 78),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1566 u78 78),(R Z1566 u78 78)⟩,bk109.1.2.1.2.2.1⟩,⟨⟨Z356,(zb 37 1 (by decide)),Z356,Z356⟩,⟨Z1145,(zp true [14,25,37] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z1778,(zp false [3,18,39] [] 0 0 (by decide)),Z1778,Z1778⟩,bk49.1.2.2.1.2.1⟩,⟨⟨(R Z511 u78 78),(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1253 u120 120),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1992,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z1992,Z1992⟩,(zu 54 1 [52,62,38] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1423,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 19 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1018,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1584,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨⟨Z384,(zb 42 2 (by decide)),Z384,Z384⟩,⟨Z1161,(zp true [14,31,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1849,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z573,(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),Z573,Z573⟩,⟨Z1301,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u124 124),Z1301,Z1301⟩,⟨Z2043,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z2043,Z2043⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 0 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z926,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),Z926,Z926⟩,⟨Z1439,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1439,Z1439⟩,bk43.2.1.2.1.1⟩,⟨⟨Z289,(zb 26 2 (by decide)),Z289,Z289⟩,⟨(R Z1067 u22 22),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u64 Z1632 64),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,bk49.1.1.1.2.1⟩,⟨⟨Z402,(zb 51 5 (by decide)),Z402,Z402⟩,⟨Z1187,(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),Z1187,Z1187⟩,⟨Z1886,(zp false [6,9,23] [] 0 0 (by decide)),Z1886,Z1886⟩,(zl 51 0 [50,49,59,35,19] (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1321,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1321,Z1321⟩,⟨Z2062,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2062,Z2062⟩,bk113.2.2.2.2.2.2⟩⟩,⟨⟨⟨Z165,(zb 7 1 (by decide)),Z165,Z165⟩,⟨Z968,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z968,Z968⟩,⟨(R Z1516 u95 95),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,bk45.2.1.1.1.1⟩,⟨⟨Z334,(zb 31 0 (by decide)),Z334,Z334⟩,⟨Z1126,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.1.1.2.2.1⟩,⟨⟨Z480,(m.conC 7 (by decide)),Z480,Z480⟩,⟨(R u56 Z1220 56),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1964,(R (zp false [6,30,51] [] 0 0 (by decide)) u95 95),Z1964,Z1964⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z696,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z696,Z696⟩,⟨Z1351,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨Z2093,(zp false [17,18,23] [] 0 0 (by decide)),Z2093,Z2093⟩,(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk107.2.2.2.2.2.2,bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z748 u16 16),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1356 u92 92),(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2102,(zp false [17,23,51] [] 0 0 (by decide)),Z2102,Z2102⟩⟩,⟨⟨Z175,(zb 9 3 (by decide)),Z175,Z175⟩,⟨Z982,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z982,Z982⟩,⟨Z1522,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1522,Z1522⟩,bk45.1.2.1.2.2.1⟩,⟨⟨Z342,(zb 33 0 (by decide)),Z342,Z342⟩,⟨Z1134,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1134,Z1134⟩,⟨Z1755,(R (zp false [30,51] [40] 0 0 (by decide)) u95 95),Z1755,Z1755⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Z489,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z489,Z489⟩,⟨Z1230,(zp true [19,35,37] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z1970,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z1970,Z1970⟩,(zu 53 1 [52,37,21] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,bk109.2.2.2.2.2.1,bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z821,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨(R Z1410 u92 92),(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2203,(zp false [18,33,51] [] 0 0 (by decide)),Z2203,Z2203⟩⟩,⟨⟨Z193,(zb 14 4 (by decide)),Z193,Z193⟩,⟨Z1000,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1000,Z1000⟩,⟨Z1573,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,(m.sepC 45 (by decide))⟩,⟨⟨Z366,(zb 38 2 (by decide)),Z366,Z366⟩,⟨Z1150,(zp true [14,26,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1784,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z1784,Z1784⟩,bk113.1.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1276,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z1276,Z1276⟩,⟨Z2006,(R (R (zp false [9,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2006,Z2006⟩,(zu 54 1 [50,38,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z883,(zp true [11,14,37] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1428,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1428,Z1428⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(zb 20 3 (by decide)),Z247,Z247⟩,⟨Z1027,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1027,Z1027⟩,⟨Z1589,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1589,Z1589⟩,(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨⟨Z389,(m.conC 4 (by decide)),Z389,Z389⟩,⟨Z1166,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1858,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1858,Z1858⟩,bk113.2.1.2.2.1⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1307,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1307,Z1307⟩,⟨Z2049,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 11 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z932,(zp true [11,22,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1477,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1477,Z1477⟩,bk43.2.1.1.2.2.1⟩,⟨⟨(R Z298 u78 78),(zb 28 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1077,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1077,Z1077⟩,⟨(R u64 Z1643 64),(zp false [17,20] [40] 1 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,bk49.1.1.2.1.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1197,(zp true [19,22,31] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk45.1.1.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120) u124 124)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,11,37] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1326,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1326,Z1326⟩,⟨Z2067,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92) u95 95),Z2067,Z2067⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (zu 59 0 [58,57,63] (by decide)) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z772,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z772,Z772⟩,⟨Z1361,(zp true [25,26,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨Z181,(zb 11 3 (by decide)),Z181,Z181⟩,⟨Z986,(zp true [11,31,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,bk109.1.2.2.2.2.1⟩,⟨⟨Z347,(zb 33 5 (by decide)),Z347,Z347⟩,⟨Z1138,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1138,Z1138⟩,⟨Z1770,(zp false [3,6,39] [] 0 0 (by decide)),Z1770,Z1770⟩,(m.sepC 49 (by decide))⟩,⟨⟨Z501,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z501,Z501⟩,⟨Z1238,(zp true [19,37,41] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z1982,(zp false [9,17,24] [] 0 0 (by decide)),Z1982,Z1982⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z825 u78 78),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1416,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1416,Z1416⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,24,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 17 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1005,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨Z1577,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1577,Z1577⟩,bk45.2.1.2.1.2.2⟩,⟨⟨(R Z377 u16 16),(zb 41 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,(zp true [14,26,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.1.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1283,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1283,Z1283⟩,⟨Z2021,(zp false [9,29,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z907,(zp true [11,19,25] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1432,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z269,(zb 24 0 (by decide)),Z269,Z269⟩,⟨(R Z1037 u92 92),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1594,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1594,Z1594⟩,(zu 47 1 [43,39,15] (by decide))⟩,⟨⟨Z394,(zb 47 3 (by decide)),Z394,Z394⟩,⟨Z1175,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1175,Z1175⟩,⟨Z1870,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z1870,Z1870⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z602,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z602,Z602⟩,⟨Z1311,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u124 124),Z1311,Z1311⟩,⟨(R u56 Z2055 56),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨Z141,(zb 3 5 (by decide)),Z141,Z141⟩,⟨Z941,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨Z1498,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1498,Z1498⟩,bk107.2.1.2.1.1⟩,⟨⟨Z309,(zb 29 2 (by decide)),Z309,Z309⟩,⟨Z1091,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z1091,Z1091⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49)⟩,⟨⟨Z459,(m.conC 2 (by decide)),Z459,Z459⟩,⟨Z1206,(zp true [19,25,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨bk109.1.1.2.1.2,(zp false [6,23,57] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk49.2.1.2.2.2.2⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1338,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1338,Z1338⟩,⟨Z2077,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z2077,Z2077⟩,(zu 57 1 [49,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 59 0 [57,63,27] (by decide)) 64),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z776 u95 95),(zp true [7,26,47] [] 0 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1371,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨Z2175,(zp false [17,29,57] [] 0 0 (by decide)),Z2175,Z2175⟩⟩,⟨⟨Z185,(zb 13 2 (by decide)),Z185,Z185⟩,⟨Z991,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨Z1547,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1547,Z1547⟩,bk109.2.1.1.2.2.2⟩,⟨⟨Z351,(zb 35 3 (by decide)),Z351,Z351⟩,⟨Z1142,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1142,Z1142⟩,⟨Z1774,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1774,Z1774⟩,bk49.1.2.1.2.1⟩,⟨⟨(R Z508 u78 78),(zp true [19,47] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1249 u120 120),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1989,(zp false [9,17,57] [] 0 0 (by decide)),Z1989,Z1989⟩,(m.sepC 54 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1420,(zp true [26,28,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1014,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1014,Z1014⟩,⟨Z1581,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1581,Z1581⟩,bk109.2.1.2.2.1⟩,⟨⟨Z381,(zb 41 5 (by decide)),Z381,Z381⟩,⟨Z1158,(zp true [14,28,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1833,(zp false [3,39,53] [] 0 0 (by decide)),Z1833,Z1833⟩,bk113.1.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1292,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),Z1292,Z1292⟩,⟨Z2032,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),Z2032,Z2032⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z922,(zp true [11,19,41] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1436,(zp true [26,47,62] [] 0 0 (by decide)),Z1436,Z1436⟩,bk43.2.1.2.1.2.2⟩,⟨⟨Z276,(zb 25 4 (by decide)),Z276,Z276⟩,⟨(R Z1063 u22 22),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1626,(zp false [3,39] [40] 1 0 (by decide)),Z1626,Z1626⟩,(R (zl 47 1 [46,45,39,63,15] (by decide)) u128 128)⟩,⟨⟨Z398,(zb 48 4 (by decide)),Z398,Z398⟩,⟨Z1181,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z1181,Z1181⟩,⟨Z1882,(zp false [5,29,51] [] 0 0 (by decide)),Z1882,Z1882⟩,(R u56 (zu 51 0 [55,59,19] (by decide)) 56)⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1318,(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),Z1318,Z1318⟩,⟨(R u56 Z2059 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk113.2.2.2.2.1.1⟩⟩,⟨⟨⟨Z161,(zb 5 4 (by decide)),Z161,Z161⟩,⟨Z960,(zp true [11,25,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R Z1513 u95 95),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R Z1513 u95 95),(R Z1513 u95 95)⟩,(R (zl 43 1 [41,47,35,59,11] (by decide)) u124 124)⟩,⟨⟨Z328,(zb 30 2 (by decide)),Z328,Z328⟩,⟨Z1123,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1123,Z1123⟩,⟨(R (R Z1677 u92 92) u128 128),(zp false [20,39] [40] 1 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,bk113.1.1.1.1.2.2⟩,⟨⟨Z475,(zb 59 5 (by decide)),Z475,Z475⟩,⟨(R u56 Z1210 56),(zp true [19,26,31] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1955,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,bk113.2.2.2.1.1⟩,⟨⟨(R Z693 u16 16),(zp true [7,19,22] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1342,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1342,Z1342⟩,⟨Z2086,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2086,Z2086⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zl 59 0 [58,57,51,43,27] (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z811,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z811,Z811⟩,⟨Z1401,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1401,Z1401⟩,⟨Z2197,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2197,Z2197⟩⟩,⟨⟨Z189,(zb 14 0 (by decide)),Z189,Z189⟩,⟨Z995,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,bk109.1.2.1.2.1⟩,⟨⟨Z359,(zb 37 3 (by decide)),Z359,Z359⟩,⟨Z1146,(zp true [14,25,41] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1779,(zp false [3,20,39] [] 0 0 (by decide)),Z1779,Z1779⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Z512,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),Z512,Z512⟩,⟨Z1254,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1254,Z1254⟩,⟨Z1993,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z1993,Z1993⟩,(zu 54 1 [52,62,22] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1424,(zp true [26,28,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 19 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1019,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1019,Z1019⟩,⟨Z1585,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1585,Z1585⟩,(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨⟨Z385,(zb 42 3 (by decide)),Z385,Z385⟩,⟨Z1162,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1162,Z1162⟩,⟨Z1850,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z579,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z579,Z579⟩,⟨Z1302,(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1302,Z1302⟩,⟨Z2044,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),Z2044,Z2044⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z927,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z927,Z927⟩,⟨Z1466,(zp true [28,31,35] [] 0 0 (by decide)),Z1466,Z1466⟩,bk43.2.1.2.2.2.1⟩,⟨⟨Z292,(zb 26 4 (by decide)),Z292,Z292⟩,⟨Z1068,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨(R u64 Z1634 64),(zp false [5,20] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,bk49.1.1.1.2.2.1⟩,⟨⟨Z405,(zb 53 0 (by decide)),Z405,Z405⟩,⟨Z1190,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1190,Z1190⟩,⟨Z1887,(R (zp false [6,9,30] [] 0 0 (by decide)) u95 95),Z1887,Z1887⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1322,(R (R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u22 22) u62 62) u124 124) u126 126),Z1322,Z1322⟩,⟨(R u56 Z2063 56),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 7 2 (by decide)),Z166,Z166⟩,⟨Z970,(zp true [11,26,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1517,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1517,Z1517⟩,bk45.1.2.2.1.2.2⟩,⟨⟨Z335,(zb 31 1 (by decide)),Z335,Z335⟩,⟨Z1128,(R (R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u124 124) u126 126),Z1128,Z1128⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.1.2.1.2.1⟩,⟨⟨Z483,(m.conC 6 (by decide)),Z483,Z483⟩,⟨(R u56 Z1221 56),(zp true [19,31,35] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1965,(R (zp false [6,30,53] [] 0 0 (by decide)) u95 95),Z1965,Z1965⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1352,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨(R Z2098 u120 120),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk43.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk107.2.2.2.2.2.1,bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z749 u16 16),(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1357 u92 92),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,23,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨Z176,(zb 11 0 (by decide)),Z176,Z176⟩,⟨Z983,(zp true [11,26,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1525,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1525,Z1525⟩,bk45.1.2.1.2.1⟩,⟨⟨Z343,(zb 33 2 (by decide)),Z343,Z343⟩,⟨Z1135,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1135,Z1135⟩,⟨Z1756,(zp false [39,51] [40] 0 0 (by decide)),Z1756,Z1756⟩,bk113.1.2.1.1.2.2⟩,⟨⟨Z495,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1232,(zp true [19,35,41] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z1975,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z1975,Z1975⟩,(zu 53 1 [49,37,21] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,bk109.2.2.2.2.1,bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z822,(zp true [7,31,62] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2204,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩⟩,⟨⟨Z194,(zb 14 5 (by decide)),Z194,Z194⟩,⟨Z1002,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨Z1574,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1574,Z1574⟩,bk45.2.2.1.1.2.1⟩,⟨⟨Z369,(zb 38 3 (by decide)),Z369,Z369⟩,⟨Z1151,(zp true [14,26,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.1.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1278,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1278,Z1278⟩,⟨Z2017,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2017,Z2017⟩,(zu 54 1 [62,38,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z904 u22 22),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1429,(zp true [26,31,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [27,30,51] [] 0 0 (by decide)) u92 92) u95 95),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z258,(zb 22 3 (by decide)),Z258,Z258⟩,⟨Z1028,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1028,Z1028⟩,⟨Z1590,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1590,Z1590⟩,(m.sepC 47 (by decide))⟩,⟨⟨Z390,(zb 47 0 (by decide)),Z390,Z390⟩,⟨Z1167,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨Z1859,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,bk113.2.1.2.1.2.1⟩,⟨⟨(R Z591 u16 16),(zp true [37,62] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1308,(R (zp true [21,31,62] [] 0 0 (by decide)) u22 22),Z1308,Z1308⟩,⟨Z2050,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z2050,Z2050⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 3 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z933,(zp true [11,22,28] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1489,(zp true [28,37,41] [] 0 0 (by decide)),Z1489,Z1489⟩,bk43.2.2.1.1.1⟩,⟨⟨(R Z299 u78 78),(zb 28 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1078,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1078,Z1078⟩,⟨(R Z1646 u16 16),(zp false [18,20] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,bk49.1.1.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1198 u95 95),(zp true [19,22,35] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(R (R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120) u124 124)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1327,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨(R u56 Z2068 56),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (zu 59 0 [58,63,27] (by decide)) 64),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z773 u95 95),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1362,(zp true [25,26,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨Z182,(zb 11 5 (by decide)),Z182,Z182⟩,⟨Z988,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z988,Z988⟩,⟨(R Z1542 u62 62),(zp true [31,47,62] [] 0 0 (by decide)),(R Z1542 u62 62),(R Z1542 u62 62)⟩,bk109.1.2.2.2.1⟩,⟨⟨Z348,(zb 35 0 (by decide)),Z348,Z348⟩,⟨Z1139,(R (R (R (zp true [14,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1139,Z1139⟩,⟨Z1771,(zp false [3,6,54] [] 0 0 (by decide)),Z1771,Z1771⟩,bk49.1.2.1.2.2.2⟩,⟨⟨Z505,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z505,Z505⟩,⟨Z1239,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1239,Z1239⟩,⟨Z1985,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z1985,Z1985⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.sepC 62 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z826 u78 78),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1417,(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),Z1417,Z1417⟩,⟨bk43.2.1.1.1.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 17 3 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1006,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1006,Z1006⟩,⟨Z1578,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,bk45.2.1.2.1.1⟩,⟨⟨(R Z378 u16 16),(zb 41 2 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,(zp true [14,28,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.1.2.2.1.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [28,61] [16] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1284,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1284,Z1284⟩,⟨Z2025,(zp false [9,39,57] [] 0 0 (by decide)),Z2025,Z2025⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z908 u22 22),(zp true [11,19,26] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1433,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1433,Z1433⟩,⟨bk107.2.1.1.2.1.2,(zp false [29,39,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨(R Z270 u22 22),(zb 24 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1039 u92 92),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1597,(zp false [20] [40,46] 1 0 (by decide)),Z1597,Z1597⟩,(R (zl 47 1 [46,45,43,39,63] (by decide)) u128 128)⟩,⟨⟨Z395,(m.conC 10 (by decide)),Z395,Z395⟩,⟨Z1177,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1177,Z1177⟩,⟨Z1875,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z1875,Z1875⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z609,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z609,Z609⟩,⟨Z1315,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1315,Z1315⟩,⟨Z2056,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z2056,Z2056⟩,(m.sepC 56 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 5 0 (by decide)),Z158,Z158⟩,⟨Z957,(zp true [11,25,26] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1499,(zp true [28,38,62] [] 0 0 (by decide)),Z1499,Z1499⟩,bk107.2.1.2.2.2.1⟩,⟨⟨Z310,(zb 29 3 (by decide)),Z310,Z310⟩,⟨Z1093,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1093,Z1093⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(zp false [20,29] [40] 1 0 (by decide)),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,bk113.1.1.1.2.1⟩,⟨⟨Z466,(zb 59 1 (by decide)),Z466,Z466⟩,⟨Z1207,(zp true [19,25,41] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,24,30] [] 0 0 (by decide)) u95 95),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk49.2.2.1.2.1⟩,⟨⟨Z676,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z676,Z676⟩,⟨Z1339,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1339,Z1339⟩,⟨Z2080,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u95 95),Z2080,Z2080⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 59 0 [57,51,27] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z808,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),Z808,Z808⟩,⟨Z1383,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨Z2176,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z2176,Z2176⟩⟩,⟨⟨Z186,(zb 13 3 (by decide)),Z186,Z186⟩,⟨Z992,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨Z1550,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1550,Z1550⟩,bk109.1.2.1.2.2.2⟩,⟨⟨Z353,(zb 35 5 (by decide)),Z353,Z353⟩,⟨Z1143,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1143,Z1143⟩,⟨Z1775,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1775,Z1775⟩,bk49.1.2.2.2.1⟩,⟨⟨Z509,(zp true [19,47] [32] 0 1 (by decide)),Z509,Z509⟩,⟨(R Z1251 u120 120),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1990,(zp false [9,18,23] [] 0 0 (by decide)),Z1990,Z1990⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1421,(zp true [26,28,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 18 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1015,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨Z1582,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1582,Z1582⟩,(R (R (zl 45 1 [47,41,37,61,13] (by decide)) u78 78) u126 126)⟩,⟨⟨Z382,(zb 42 0 (by decide)),Z382,Z382⟩,⟨Z1159,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z1837,(zp false [3,39,54] [] 0 0 (by decide)),Z1837,Z1837⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z559,(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1293,(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),Z1293,Z1293⟩,⟨Z2038,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z923,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z923,Z923⟩,⟨Z1437,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1437,Z1437⟩,bk43.2.1.2.1.2.1⟩,⟨⟨Z283,(zb 26 0 (by decide)),Z283,Z283⟩,⟨(R Z1064 u22 22),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1627,(zp false [3,39] [46] 0 0 (by decide)),Z1627,Z1627⟩,(R (zl 47 1 [46,43,39,63,15] (by decide)) u128 128)⟩,⟨⟨Z399,(zb 51 1 (by decide)),Z399,Z399⟩,⟨Z1184,(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),Z1184,Z1184⟩,⟨Z1884,(zp false [5,33,51] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56)⟩,⟨⟨(R Z615 u92 92),(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1319,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u22 22) u124 124),Z1319,Z1319⟩,⟨Z2060,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2060,Z2060⟩,bk113.2.2.2.1.2.1⟩⟩,⟨⟨⟨Z162,(zb 6 1 (by decide)),Z162,Z162⟩,⟨Z962,(zp true [11,25,41] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R Z1514 u95 95),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,bk45.1.2.2.2.2.1⟩,⟨⟨Z330,(zb 30 3 (by decide)),Z330,Z330⟩,⟨Z1124,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1124,Z1124⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,51] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk113.1.1.1.1.2.1⟩,⟨⟨Z477,(m.conC 0 (by decide)),Z477,Z477⟩,⟨(R u56 Z1211 56),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z1956,Z1956⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R Z694 u16 16),(zp true [7,19,31] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1343,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨Z2088,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2088,Z2088⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.sepC 60 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z812,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z812,Z812⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨Z2200,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2200,Z2200⟩⟩,⟨⟨Z190,(zb 14 1 (by decide)),Z190,Z190⟩,⟨Z996,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨(R (R Z1569 u78 78) u126 126),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,bk109.1.2.1.1.2⟩,⟨⟨Z360,(zb 37 4 (by decide)),Z360,Z360⟩,⟨Z1147,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1147,Z1147⟩,⟨Z1780,(zp false [3,23,39] [] 0 0 (by decide)),Z1780,Z1780⟩,bk49.1.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [21,61] [32] 0 1 (by decide)) u22 22) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1255,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1255,Z1255⟩,⟨Z1994,(zp false [9,24,39] [] 0 0 (by decide)),Z1994,Z1994⟩,(zu 54 1 [52,38,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1425,(zp true [26,31,35] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk107.2.1.1.1.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1021,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1021,Z1021⟩,⟨Z1586,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨⟨Z386,(zb 42 5 (by decide)),Z386,Z386⟩,⟨Z1163,(zp true [14,37,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1852,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1852,Z1852⟩,bk49.2.1.1.2.2.1⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1304,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Z1304,Z1304⟩,⟨Z2046,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z929,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Z929,Z929⟩,⟨Z1467,(zp true [28,31,38] [] 0 0 (by decide)),Z1467,Z1467⟩,bk43.2.1.2.2.2.2⟩,⟨⟨(R Z294 u78 78),(zb 27 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1070,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1070,Z1070⟩,⟨Z1636,(zp false [6,20] [40] 1 0 (by decide)),Z1636,Z1636⟩,bk49.1.1.1.1.2.1⟩,⟨⟨Z406,(zb 53 2 (by decide)),Z406,Z406⟩,⟨Z1193,(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1193,Z1193⟩,⟨Z1888,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z1888,Z1888⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,11,22] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1323,(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1323,Z1323⟩,⟨Z2064,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2064,Z2064⟩,(zu 57 0 [56,59,41] (by decide))⟩⟩,⟨⟨⟨Z167,(zb 7 3 (by decide)),Z167,Z167⟩,⟨Z971,(zp true [11,26,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R Z1518 u95 95),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,bk45.2.1.1.1.2.1⟩,⟨⟨Z336,(zb 31 3 (by decide)),Z336,Z336⟩,⟨Z1131,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1131,Z1131⟩,⟨Z1731,(zp false [29,39] [40] 1 0 (by decide)),Z1731,Z1731⟩,bk113.1.1.2.1.1⟩,⟨⟨Z484,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z484,Z484⟩,⟨(R Z1222 u22 22),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1966,(zp false [6,39,57] [] 0 0 (by decide)),Z1966,Z1966⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z724,(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),Z724,Z724⟩,⟨Z1353,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2099 u120 120),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk43.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk107.2.2.1.2.2.1,bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z750,(zp true [7,22,26] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z179,(zb 11 1 (by decide)),Z179,Z179⟩,⟨Z984,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z984,Z984⟩,⟨Z1531,(zp true [31,38,62] [] 0 0 (by decide)),Z1531,Z1531⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45)⟩,⟨⟨Z344,(zb 33 3 (by decide)),Z344,Z344⟩,⟨Z1136,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1136,Z1136⟩,⟨Z1768,(zp false [3,5,39] [] 0 0 (by decide)),Z1768,Z1768⟩,bk113.1.2.1.1.2.1⟩,⟨⟨Z499,(zp true [11,62] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1233,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1233,Z1233⟩,⟨Z1979,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z1979,Z1979⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),bk109.2.2.1.2.2.1,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z823,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z823,Z823⟩,⟨(R Z1412 u95 95),(zp true [25,41,62] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2205,(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),Z2205,Z2205⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 17 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1003,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1575,(zp true [37,41,62] [] 0 0 (by decide)),Z1575,Z1575⟩,bk45.2.1.2.2.2.2⟩,⟨⟨Z372,(zb 38 5 (by decide)),Z372,Z372⟩,⟨Z1152,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,bk113.1.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1279,(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),Z1279,Z1279⟩,⟨Z2018,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2018,Z2018⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z905 u22 22),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1430,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z262,(zb 23 0 (by decide)),Z262,Z262⟩,⟨Z1031,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78) u124 124),Z1031,Z1031⟩,⟨Z1591,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1591,Z1591⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16)⟩,⟨⟨Z391,(zb 47 1 (by decide)),Z391,Z391⟩,⟨Z1168,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨Z1862,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z1862,Z1862⟩,bk113.2.1.2.1.1⟩,⟨⟨Z592,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z592,Z592⟩,⟨Z1309,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u124 124),Z1309,Z1309⟩,⟨(R u56 Z2052 56),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 3 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z934,(zp true [11,22,35] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1492,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1492,Z1492⟩,bk107.2.1.2.1.2.2⟩,⟨⟨Z300,(zb 28 4 (by decide)),Z300,Z300⟩,⟨Z1089,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨Z1665,(zp false [20,23] [40] 1 0 (by decide)),Z1665,Z1665⟩,bk49.1.1.2.2.2.2⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 57 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1199 u95 95),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨bk109.1.1.2.1.1,(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(m.sepC 52 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1328,(zp true [22,26,28] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨(R u56 Z2069 56),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 59 0 [58,51,27] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z774 u95 95),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1364,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),Z1364,Z1364⟩,⟨Z2155,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩⟩,⟨⟨Z183,(zb 13 0 (by decide)),Z183,Z183⟩,⟨Z989,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨(R (R Z1545 u22 22) u62 62),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,bk109.2.1.1.1.1⟩,⟨⟨Z349,(zb 35 1 (by decide)),Z349,Z349⟩,⟨Z1140,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1140,Z1140⟩,⟨Z1772,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1772,Z1772⟩,bk49.1.2.2.1.1⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1241,(zp true [19,38,62] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z1986,(zp false [9,17,29] [] 0 0 (by decide)),Z1986,Z1986⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z827 u78 78),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1418,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1418,Z1418⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 17 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1007,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1579,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1579,Z1579⟩,bk109.2.2.1.1.1⟩,⟨⟨(R Z379 u16 16),(zb 41 3 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1156,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,33,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.2.1.1.1.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1286,(R (zp true [21,25,31] [] 0 0 (by decide)) u22 22),Z1286,Z1286⟩,⟨Z2028,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2028,Z2028⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z920,(zp true [11,19,31] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1434,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1434,Z1434⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107)⟩,⟨⟨(R Z272 u22 22),(zb 24 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1040 u92 92),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1598,(zp false [3,20] [40] 1 0 (by decide)),Z1598,Z1598⟩,(zl 47 1 [46,45,43,39,15] (by decide))⟩,⟨⟨Z396,(zb 47 5 (by decide)),Z396,Z396⟩,⟨Z1178,(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),Z1178,Z1178⟩,⟨Z1876,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,bk113.2.1.1.1.2.1⟩,⟨⟨(R Z612 u92 92),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1316,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u22 22) u124 124),Z1316,Z1316⟩,⟨(R u56 Z2057 56),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,bk49.2.2.2.1.1⟩⟩,⟨⟨⟨Z159,(zb 5 2 (by decide)),Z159,Z159⟩,⟨Z958,(zp true [11,25,31] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1509,(zp true [28,41,47] [] 0 0 (by decide)),Z1509,Z1509⟩,bk107.2.1.2.2.1.2⟩,⟨⟨Z320,(zb 30 0 (by decide)),Z320,Z320⟩,⟨Z1094,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1094,Z1094⟩,⟨(R (R Z1675 u95 95) u128 128),(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,bk113.1.1.1.2.2.1⟩,⟨⟨Z471,(zb 59 2 (by decide)),Z471,Z471⟩,⟨(R u56 Z1208 56),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1939,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z1939,Z1939⟩,bk113.2.2.1.2.1⟩,⟨⟨Z688,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z688,Z688⟩,⟨Z1340,(zp true [22,28,31] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨Z2082,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (zu 59 0 [63,51,27] (by decide)) 64),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z809,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z809,Z809⟩,⟨Z1385,(zp true [25,31,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2177,(zp false [18,23,29] [] 0 0 (by decide)),Z2177,Z2177⟩⟩,⟨⟨Z187,(zb 13 4 (by decide)),Z187,Z187⟩,⟨Z993,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨Z1556,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1556,Z1556⟩,bk109.1.2.2.1.1⟩,⟨⟨Z354,(zb 37 0 (by decide)),Z354,Z354⟩,⟨Z1144,(zp true [14,25,26] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1777,(zp false [3,17,39] [] 0 0 (by decide)),Z1777,Z1777⟩,bk49.1.2.2.1.2.2⟩,⟨⟨(R Z510 u78 78),(R (zp true [21,25] [32] 0 0 (by decide)) u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1252 u120 120),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1991,(zp false [9,20,23] [] 0 0 (by decide)),Z1991,Z1991⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1422,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨(R u43 Z2225 43),(zp false [23,51,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 18 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1016,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1583,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1583,Z1583⟩,(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨⟨Z383,(zb 42 1 (by decide)),Z383,Z383⟩,⟨Z1160,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1160,Z1160⟩,⟨Z1841,(zp false [3,39,57] [] 0 0 (by decide)),Z1841,Z1841⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z565,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1299,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),Z1299,Z1299⟩,⟨Z2041,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2041,Z2041⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z924,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z924,Z924⟩,⟨Z1438,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1438,Z1438⟩,bk43.2.1.2.2.1.1⟩,⟨⟨Z285,(zb 26 1 (by decide)),Z285,Z285⟩,⟨(R Z1065 u22 22),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1630,(zp false [3,39] [46] 0 1 (by decide)),Z1630,Z1630⟩,bk49.1.1.1.1.2.2⟩,⟨⟨Z400,(zb 51 3 (by decide)),Z400,Z400⟩,⟨Z1186,(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),Z1186,Z1186⟩,⟨Z1885,(zp false [5,39,54] [] 0 0 (by decide)),Z1885,Z1885⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1320,(R (R (R (zp true [21,41,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1320,Z1320⟩,⟨(R u56 Z2061 56),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,bk113.2.2.2.2.1.2⟩⟩,⟨⟨⟨Z164,(zb 7 0 (by decide)),Z164,Z164⟩,⟨Z967,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨(R Z1515 u95 95),(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1515 u95 95),(R Z1515 u95 95)⟩,bk45.1.2.2.2.1⟩,⟨⟨Z331,(m.conC 5 (by decide)),Z331,Z331⟩,⟨Z1125,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1125,Z1125⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.1.1.2.1.2.2⟩,⟨⟨Z478,(m.conC 1 (by decide)),Z478,Z478⟩,⟨Z1218,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1218,Z1218⟩,⟨Z1962,(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),Z1962,Z1962⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1350,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1350,Z1350⟩,⟨Z2090,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2090,Z2090⟩,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,bk45.2.2.2.2.1.2,bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z813,(zp true [7,28,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2201,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩⟩,⟨⟨Z191,(zb 14 2 (by decide)),Z191,Z191⟩,⟨Z997,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z997,Z997⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,bk109.2.1.2.1.1⟩,⟨⟨Z363,(zb 38 0 (by decide)),Z363,Z363⟩,⟨Z1148,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1781,(zp false [3,24,39] [] 0 0 (by decide)),Z1781,Z1781⟩,bk49.1.2.1.1.2.2⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1257,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1257,Z1257⟩,⟨Z1995,(zp false [9,24,57] [] 0 0 (by decide)),Z1995,Z1995⟩,(zu 54 1 [50,62,38] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1426,(zp true [26,31,38] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1022,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1022,Z1022⟩,⟨Z1587,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1587,Z1587⟩,(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨⟨Z387,(zb 44 0 (by decide)),Z387,Z387⟩,⟨Z1164,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨Z1853,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1853,Z1853⟩,bk49.2.1.1.1.1⟩,⟨⟨(R Z587 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1305,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u124 124),Z1305,Z1305⟩,⟨Z2047,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 0 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z930,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z930,Z930⟩,⟨Z1468,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,bk43.2.1.2.2.1.2⟩,⟨⟨(R Z295 u78 78),(zb 27 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1071,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1071,Z1071⟩,⟨(R u64 Z1638 64),(zp false [9,20] [40] 1 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,bk49.1.1.1.1.1⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1195 u95 95),(zp true [19,22,25] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1889,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,(R (R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120) u124 124)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,11,25] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1324,(zp true [22,25,28] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u56 Z2065 56),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(zu 57 0 [59,49,41] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 7 5 (by decide)),Z172,Z172⟩,⟨Z979,(zp true [11,26,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1519,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1519,Z1519⟩,bk45.1.2.2.1.1⟩,⟨⟨Z340,(zb 31 4 (by decide)),Z340,Z340⟩,⟨Z1132,(zp true [14,19,26] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1742,(zp false [29,57] [40] 1 0 (by decide)),Z1742,Z1742⟩,bk113.1.2.1.1.1⟩,⟨⟨Z485,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1228,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1228,Z1228⟩,⟨Z1967,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56)⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1354 u92 92),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2100 u120 120),(zp false [17,23,24] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk107.2.2.2.1.1⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
