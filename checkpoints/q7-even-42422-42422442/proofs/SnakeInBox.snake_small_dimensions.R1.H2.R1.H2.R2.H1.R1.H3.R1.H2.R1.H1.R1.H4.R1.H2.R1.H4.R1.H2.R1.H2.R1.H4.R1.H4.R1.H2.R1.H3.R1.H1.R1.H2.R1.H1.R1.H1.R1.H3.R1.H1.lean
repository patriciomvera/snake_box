import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34237 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1008913531800387648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 1080976073237823546) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 8781397866791225835556) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 92369177608216) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 6567680476157833232392) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 1153051258388316202) (lf 15638012073) (lf 15638012073))) (node (node (lf 114908697059465) (lf 13087473688) (lf 114908697059465) (lf 114908697059465)) (node (lf 1080969475564863656) (lf 1144001175227432990) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8265082710607389065360) (lf 936838887815544844) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419117745)) (node (node (lf 972878684850651272) (lf 16107462702) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015911211163) (lf 16107143214) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 114360215797796) (lf 14564270233) (lf 14564270233)) (lf 14020088509751603462204))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 131955624009812) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 131955086557260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1153022670682914852) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 109961363914776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 1153035865627951152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 6863008542915004121128) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 936852081955274764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1675403390463279188)) (node (node (lf 12684845205) (lf 13087801408) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 116560715481146) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 101166478721066) (lf 1810587) (lf 1810587)) (lf 17249067233))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 6862945479326081286160) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 14966620196) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 855780697364103206) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 3416479) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026184060967) (lf 92369580261406) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 855780695350837256) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324271) (lf 140753327603820) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2080563219) (lf 11275624488) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 12751847438) (lf 974871) (lf 974871)) (lf 17114783975)) (node (node (lf 999903581552459918) (lf 15033172003) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1144019871287689374) (lf 123158724870216) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305045) (lf 130853695766576) (lf 15101305045) (lf 15101305045)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 16107307024) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 140751649767472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 6789194546121779052586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394321764486) (lf 9663963152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941055115281) (lf 112160789856286) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595529) (lf 11408850956) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107217)) (node (node (lf 10330428896601853558792) (lf 878304193461829676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 13825065006) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002143725928598) (lf 140750240202766) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056315)) (node (node (lf 125905692598437) (lf 900827140072210486) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 16107864148) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 17181409340) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412128261) (lf 131953878597690) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 855777398694952996) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 6715389545532692463640) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 7674485120582419595272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 8560118009296671146032) (lf 7449960491) (lf 7449960491))) (node (node (lf 114358941237384) (lf 900827138058944536) (lf 114358941237384) (lf 114358941237384)) (node (lf 8855301943827363070096) (lf 837761893560336424) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609772716176) (lf 936839987327189004) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445818464107209818288)) (node (node (lf 3959676955) (lf 139651063988270) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029082) (lf 109963377180726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 93469628776486) (lf 761883) (lf 761883)) (lf 1720444884563640414))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 123158389555296) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 1008919574550937678) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 1153024869706203172) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626565) (lf 3211631) (lf 42332338626565) (lf 42332338626565)) (node (lf 130304812916909) (lf 123155503644696) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 1153011673687425032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 1153035865762168882) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1243039678052057092) (lf 878304192522305566) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437233557518980268054) (lf 1080976072029863976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8117540287063797563540) (lf 129755123646476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 120958896783508) (lf 13423370312) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691405471) (lf 139650460008506) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 129753781469226) (lf 1728667) (lf 1728667)) (lf 17248952545))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 6715389541134645952528) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 14161510460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 7674674288259443916838) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026049810447) (lf 94568603549726) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 1153022668803866632) (lf 44535523123217) (lf 44535523123217)) (lf 13503516619794991923246)) (node (node (lf 10671562903) (lf 918841537642201128) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558569) (lf 6863008545114027376684) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 17181032462) (lf 1777863) (lf 1777863)) (lf 17249001657)) (node (node (lf 319523) (lf 1966115) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 113263388508236) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 130853829984306) (lf 1810645) (lf 1810645)) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 819734305340571664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 134154580115572) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1153018273038991402) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854093) (lf 878301992559493136) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215841098488869093392) (lf 16107421726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595473) (lf 1556492) (lf 132505178595473) (lf 132505178595473)) (lf 141303419363537)) (node (node (lf 10330573028832560988168) (lf 131954482970668) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 1015854) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 8781587005880947834894) (lf 5973385241) (lf 5973385241)) (lf 17114816755)) (node (node (lf 1026913085091496068) (lf 107214598537270) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197695665) (lf 15033401440) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 15973466222) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 109964250021960) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 918844283468480584) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 6936768495413189017636) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399558) (lf 3195235) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 7600833261072361553944) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 91268592222216) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 8560136023695180660784) (lf 16040943819) (lf 16040943819))) (node (node (lf 114361021636744) (lf 107212585271320) (lf 114361021636744) (lf 114361021636744)) (node (lf 11289920815357025861650) (lf 109962437656616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 1062942977795899404) (lf 1745107) (lf 1745107)) (lf 16846332147)) (node (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (node (lf 1007691) (lf 107763280150566) (lf 1007691) (lf 1007691)) (lf 140204578824383))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (node (lf 89462576903014139050622984) (lf 139651063988348) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98531217785703672605851654) (lf 131956428734560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 8560226089090658467876) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3228021) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062946280693907620) (lf 819738703387082776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532717199) (lf 8560036922513145774088) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1062953978281427004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295441557) (lf 918841536971112478) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 837764092583591980) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 140751447654412) (lf 974937) (lf 974937)) (lf 8523800631)) (node (node (lf 1302559) (lf 13825064995) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 116561118134336) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 97868346441776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564758318907584))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 100065222246416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 2097363) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1153024869840420902) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 7600833264370896437278) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 1153029265873731592) (lf 53331750395921) (lf 53331750395921)) (lf 132507192058063)) (node (node (lf 12282159251) (lf 94568939110444) (lf 12282159251) (lf 12282159251)) (node (lf 1405154423445192728) (lf 7600896322462261133356) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2023635) (lf 7674593210272011567118) (lf 2023635) (lf 2023635)) (lf 16443449529)) (node (node (lf 1368227) (lf 1335420) (lf 1368227) (lf 1368227)) (node (lf 175926223011888) (lf 13691224140) (lf 175926223011888) (lf 175926223011888)) (node (lf 1040479) (lf 127555697705016) (lf 1040479) (lf 1040479)) (lf 3375377))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350187) (lf 131951060025360) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772262603) (lf 9126903816) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 1153024870108856362) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398541) (lf 1144021517400522768) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 8264961087021922041886) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353741) (lf 15838576652) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856721)) (node (node (lf 101715094446217) (lf 1597486) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104750433446281242) (lf 100063880069166) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101272277) (lf 96766955749396) (lf 15101272277) (lf 15101272277)) (lf 16846250171)) (node (node (lf 88859811084653856798556166) (lf 918841538850160698) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151792) (lf 17046683772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564909264) (lf 17181573200) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490079)))) (node (node (node (node (lf 1597579) (lf 3277107) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 131955087138892) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 131954818121800) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 8707655926492527198244) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3178857) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 83571205586968) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 114358336749576) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224444023324234301610) (lf 1062953977476120624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322978) (lf 123156577386536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 1044931877552914444) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 10671579275) (lf 13087752250) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311917) (lf 105565599039546) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827037) (lf 130853024677926) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 1080947483116503056) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 122608163454988) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1153051257985663012) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349415) (lf 9371954879332323426328) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 855777396815904776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 1153051259596275772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 89620801880094) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 109962706092076) (lf 135802102669479) (lf 135802102669479)) (node (lf 679959) (lf 91268994875406) (lf 679959) (lf 679959)) (lf 2023655)) (node (node (lf 1288081172555022350) (lf 14227767331) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 140200551833759) (lf 139650862661696) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 107763951239216) (lf 8389402717) (lf 8389402717)) (lf 3285391))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 112159850332176) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 950357389721616432) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8560226090190170095654) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 107214597963811) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622121) (lf 100066161770526) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573325) (lf 9529573388) (lf 123709085573325) (lf 123709085573325)) (lf 1144046262788374734)) (node (node (lf 6715326495144419672198) (lf 11543273516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 12482723886) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826967) (lf 6789194530728616263694) (lf 1826967) (lf 1826967)) (lf 1153056760913395896)) (node (node (lf 10773096719422698307588) (lf 17046683715) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115691421873) (lf 16107814990) (lf 106115691421873) (lf 106115691421873)) (node (lf 2089183) (lf 12752224316) (lf 2089183) (lf 2089183)) (lf 3178773))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 711652307095502872) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 78074452492296) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 1153029268155433002) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605750796) (lf 878296495538143256) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132504104607913) (lf 900806795214782494) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085524113) (lf 765702099425329164) (lf 123709085524113) (lf 123709085524113)) (lf 132507057660081)) (node (node (lf 972861642219094152) (lf 109964249595950) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528627387) (lf 112158508154926) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272265) (lf 96768029491236) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347516)) (node (node (lf 127004935774343) (lf 1144021520219095098) (lf 127004935774343) (lf 127004935774343)) (node (lf 565315) (lf 927841587118587958) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 6494001601647080685604) (lf 1925349) (lf 1925349)) (lf 3162407))))) (node (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 131954483134528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 918836586887086138) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1153012775078117412) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 756688308603781144) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 6789041405042750504968) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1153052357899960362) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559503) (lf 878301993096364056) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080961228892078224) (lf 94569274638376) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855378520966094717072) (lf 1044925280483049484) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 16107724846) (lf 1269787) (lf 1269787)) (node (lf 138001528610987) (lf 139646433460270) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777817) (lf 127554355527716) (lf 1777817) (lf 1777817)) (lf 2089087))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 116561319788628) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 1144046260438679628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 7674692301558441803812) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820593553129611) (lf 3244397) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 130304812884139) (lf 112160387203096) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 6493992579054663139336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 1153051258790969392) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46730922074131) (lf 13087522846) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772796967) (lf 819747499480105000) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 1044938474622779404) (lf 134704738771141) (lf 134704738771141)) (lf 16443662549)) (node (node (lf 14832607381) (lf 13422362659) (lf 14832607381) (lf 14832607381)) (node (lf 12953559213) (lf 123157785346106) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 103365502009386) (lf 1826971) (lf 1826971)) (lf 17249067201))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 1080956279209656336) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 14161330214) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 7674638259462424887334) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3441021) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060943) (lf 6862945487022662680606) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 8560081958509419560968) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 140753864474740) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080563207) (lf 13087604776) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651826838) (lf 16107536428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 114358739402766) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783927)) (node (node (lf 999903581552427150) (lf 15033720928) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1144019871287656606) (lf 16107765832) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305037) (lf 134152230699056) (lf 15101305037) (lf 15101305037)) (lf 3178761))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 837764100167843978) (lf 9664692240) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262138234951729288) (lf 116011228872754) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059530792) (lf 6936768498711723900970) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 927828394254614662) (lf 10939924496) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 113260301500446) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858284177) (lf 11811553292) (lf 114912858284177) (lf 114912858284177)) (lf 132507192107185)) (node (node (lf 10330573011789929414664) (lf 918841537910636588) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 14227767342) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 7674728318260832927758) (lf 1777753) (lf 1777753)) (lf 8523849851)) (node (node (lf 774711505958748292) (lf 918841538581725238) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115557171377) (lf 14228095060) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348696) (lf 13154893892) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 954873085252239432) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1144046259230720058) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 8707628904894762926116) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 6862963498122637312024) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947084) (lf 8781289765007005958152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1153022671488221232) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256136) (lf 918841536568459288) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 792726996127137804) (lf 696403) (lf 696403)) (lf 9445818464106941382832)) (node (node (lf 3959644179) (lf 12214255651) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 112162400469046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778267) (lf 96768163708966) (lf 778267) (lf 778267)) (lf 14093884496544902529118))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 1144037463741677664) (lf 57728186064937) (lf 57728186064937)) (node (lf 6912811079) (lf 131955220774990) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 1062953976670814244) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3285391) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 16107372568) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 6494001586253917896712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 1153024871048380472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268876947) (lf 864780749256523806) (lf 10268876947) (lf 10268876947)) (node (lf 11437512781245968695334) (lf 1080987067146305576) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9003002018649834406036) (lf 17181425676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800691)) (node (node (lf 14765490330) (lf 13690830883) (lf 14765490330) (lf 14765490330)) (node (lf 140200686117051) (lf 109964048269376) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056395) (lf 130853293113386) (lf 2056395) (lf 2056395)) (lf 17248952513))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 7379472327789397770256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 14966816828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 8560118003799113007142) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 6862963501421172195358) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 882809989696618504) (lf 53331750412305) (lf 53331750412305)) (lf 140203907735787)) (node (node (lf 10268893319) (lf 1008898686447255592) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 7379517379178834346028) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023641) (lf 6125057700878335901710) (lf 2023641) (lf 2023641)) (lf 17248985321)) (node (node (lf 352291) (lf 1966243) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 116561923440716) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810637) (lf 17181327410) (lf 1810637) (lf 1810637)) (lf 3244301))) (node (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 1080966174814453776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 17181597886) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 6936804527508742930474) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175854089) (lf 878304191582781456) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766697) (lf 10604216350) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556937) (lf 13153894412) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363505)) (node (node (lf 10330573028832560971784) (lf 376867) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 17046683694) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 8781695092272004923406) (lf 6510288969) (lf 6510288969)) (lf 17114816747)) (node (node (lf 1026915284114751620) (lf 1144021519950659638) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 139653010145376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764496) (lf 2097342) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1144024269602144328) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 1080977173688991816) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 855780697229885476) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793767399556) (lf 3260771) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 1080958478769815576) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 93467615510536) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8707709976285125509168) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 112161460944936) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 140748897206284) (lf 1728707) (lf 1728707)) (lf 16443662515)) (node (node (lf 1269899) (lf 12482723875) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 16107618358) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 114360350015526) (lf 614427) (lf 614427)) (lf 140204310388927))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 6346364587667236257808) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 139654083887228) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 8707800041680603316260) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226315) (lf 3277173) (lf 25839664226315) (lf 25839664226315)) (node (lf 1062952877965025450) (lf 837753101896597528) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 131405532684431) (lf 8781397851398063046664) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 140750240579644) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117108257235077) (lf 1008913529518686238) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 100067101294636) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 140753058463756) (lf 729111) (lf 729111)) (lf 7986798647)) (node (node (lf 10551960965571011592206) (lf 13825761358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911309471) (lf 123158187999296) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 101166881374256) (lf 1810525) (lf 1810525)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 102264245534736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 1004406082002976804) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 882809991709884454) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189365801) (lf 10603577374) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750363153) (lf 1153035862943596552) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 10671546503) (lf 107213926809644) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719529) (lf 9371783753541599313964) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728663) (lf 1153012773601722382) (lf 1728663) (lf 1728663)) (lf 17248886969)) (node (node (lf 1400995) (lf 1597564) (lf 1400995) (lf 1400995)) (node (lf 175926222979120) (lf 139651667968076) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 129754720993336) (lf 778271) (lf 778271)) (lf 3457297))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 1144046256412147728) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 846751500762972168) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1062953977073467434) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44533509398537) (lf 878288798956634136) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607917) (lf 819742001921966110) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085556881) (lf 15972810764) (lf 123709085556881) (lf 123709085556881)) (lf 132507057856689)) (node (node (lf 119307280490633) (lf 107214597963822) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104750433446215706) (lf 918836583665713198) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564368585) (lf 129752305074196) (lf 14564368585) (lf 14564368585)) (lf 1144052310303654074)) (node (node (lf 88859811120682653817520134) (lf 954870335869190202) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231119024) (lf 837769594571014198) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843877) (lf 129757942218856) (lf 843877) (lf 843877)) (lf 3522847)))) (node (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 112163273277516) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 1144024264971616328) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1153018272636338212) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 100065759117336) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472298815690) (lf 127552476479496) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 1071961176730878000) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 107212987285534) (lf 10403094675) (lf 10403094675)) (node (lf 1089971177395601554) (lf 16107503656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1062946276330831884) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 12550660251) (lf 12885426211) (lf 12550660251) (lf 12550660251)) (node (lf 1423205656064114732) (lf 109963645616186) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1810643) (lf 17181229094) (lf 1810643) (lf 1810643)) (lf 9445881518900173848766))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 86871082516496) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 129757338238988) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 6494019617145101828134) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189349391) (lf 131951596896280) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 1153014972222357512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994217999302828) (lf 936856487383924804) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2080579607) (lf 107212987924510) (lf 2080579607) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 112161729380396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778263) (lf 96766553096206) (lf 778263) (lf 778263)) (lf 2023607)) (node (node (lf 105014031999119) (lf 14228414548) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144299327646) (lf 112163608428616) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 114361021104176) (lf 6241820749) (lf 6241820749)) (lf 3293443))) (node (node (node (lf 40133315338247) (lf 3359055) (lf 40133315338247) (lf 40133315338247)) (node (lf 25841543503883) (lf 113259361976336) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107132035209) (lf 950360688256548912) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760200) (lf 8707800042780114944038) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7600770206283894702214) (lf 878285499884830736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189333009) (lf 102265185058846) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178595533) (lf 9932275724) (lf 132505178595533) (lf 132505178595533)) (lf 1144046262788341966)) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 12885426222) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 855780695753490446) (lf 2023623) (lf 2023623)) (lf 1108019664322756792)) (node (node (lf 88255274378863047984037892) (lf 17047249022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744829) (lf 13825441870) (lf 141300197744829) (lf 141300197744829)) (node (lf 1826975) (lf 107764756545596) (lf 1826975) (lf 1826975)) (lf 3195157))) (node (node (node (lf 110510650499205) (lf 3359067) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 86871619387416) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 6124958618387998687240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 8707800044979138199594) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035389090457605750792) (lf 107212584632344) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030800529) (lf 918821193724297246) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178546321) (lf 792723697592205324) (lf 132505178546321) (lf 132505178546321)) (lf 141303419314385)) (node (node (lf 972878684850667668) (lf 112163272884270) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648939) (lf 1144030862041055278) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843417) (lf 101166076067876) (lf 1843417) (lf 1843417)) (lf 14020088513050675216444)) (node (node (lf 127005875298439) (lf 900827140743299136) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 1008906380411404342) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 6789149506826970382372) (lf 1990885) (lf 1990885)) (lf 3211559))))) (node (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1144021520621748288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 1080977172749467706) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6494019616045590200356) (lf 1892547) (lf 1892547))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 774702701878804504) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 855762003652886536) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 855785096081768496) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559497) (lf 878304192119652376) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564863632) (lf 11274666024) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906966672) (lf 1062939679260966924) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9445818464107210014896)) (node (node (lf 2080595987) (lf 10939760686) (lf 2080595987) (lf 2080595987)) (node (lf 7010609527555859234970) (lf 102266795671606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 129753378816036) (lf 761931) (lf 761931)) (lf 1720444884832141406))) (node (node (node (lf 4630585349) (lf 3178809) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 1144030866671910996) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 1144026463994871884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 8560136017098110894116) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 3342701) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915728511141) (lf 113259898847256) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 8560027915313891016712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 1153052358302613552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46730922074117) (lf 819744752982736926) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772698647) (lf 7527109343968265453608) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1062952873400696844) (lf 134704470204565) (lf 134704470204565)) (lf 16443547861)) (node (node (lf 12617728148) (lf 13423108168) (lf 12617728148) (lf 12617728148)) (node (lf 105565801365676) (lf 16107651130) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728715) (lf 107763548586026) (lf 1728715) (lf 1728715)) (lf 141304358904033))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 774698303832293392) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 14966636582) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8560081975002093977638) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3506557) (lf 43432789794823) (lf 43432789794823)) (node (lf 25841409253391) (lf 756691607138664478) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 1153018270757289992) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291503) (lf 1153049061915164752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691241495) (lf 878301994170105896) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 11543740460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 129751902421006) (lf 1777875) (lf 1777875)) (lf 16577781943)) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019321196298398) (lf 13422788680) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843421) (lf 17181311024) (lf 1843421) (lf 1843421)) (lf 3211529))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578930204834) (lf 139647641436176) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769480) (lf 1062972120223285308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621353596925313064) (lf 855780697632538666) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 116558836432926) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353743) (lf 12348489740) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074449)) (node (node (lf 10330573028832560988180) (lf 927836092177694764) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416524441) (lf 15033172014) (lf 12416524441) (lf 12416524441)) (node (lf 6510288981) (lf 8781532962685419290638) (lf 6510288981) (lf 6510288981)) (lf 8389615675)) (node (node (lf 1026915284316102818) (lf 1008913531129298998) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728441) (lf 139652204838996) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348688) (lf 13960200272) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1144016568390221882) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1153014974101405732) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 7379472332187444281368) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 9002650693891923230728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 855787295105056816) (lf 15906726059) (lf 15906726059))) (node (node (lf 114361021636750) (lf 1008913529116033048) (lf 114361021636750) (lf 114361021636750)) (node (lf 63225610002451) (lf 102265856147496) (lf 63225610002451) (lf 63225610002451)) (node (lf 942163) (lf 846770192460890124) (lf 942163) (lf 942163)) (lf 9445818463007429755056)) (node (node (lf 3959644171) (lf 12215148598) (lf 3959644171) (lf 3959644171)) (node (lf 9224218816401005428890) (lf 113261912113206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007699) (lf 101166210285606) (lf 1007699) (lf 1007699)) (lf 141304358985919))) (node (node (node (lf 2483200005) (lf 3506491) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 16107724924) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912860231) (lf 131955623428180) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 140750240383012) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580123812) (lf 10201563160) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131405666967695) (lf 6789149491433807593480) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 140750240546872) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408787) (lf 878307491057238046) (lf 14295408787) (lf 14295408787)) (node (lf 11437512781245968597014) (lf 11543101484) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9003002017000365523092) (lf 140750642249740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986896951)) (node (node (lf 120958896783508) (lf 13691543628) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691372703) (lf 112163071557696) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 134151828045866) (lf 1663131) (lf 1663131)) (lf 17248821441))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 1080958478232944656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 1728702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1153022670817132582) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (node (lf 11142049619144025096206) (lf 7379472335485979164702) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 53331750395977) (lf 936853185225162760) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090831)) (node (node (lf 12282175639) (lf 1008913530189774888) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 7527091331768779194412) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 6272640660667535507470) (lf 1777815) (lf 1777815)) (lf 17248985273)) (node (node (lf 417827) (lf 1966147) (lf 417827) (lf 417827)) (node (lf 1441187618913452080) (lf 123158993305676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 794719) (lf 12752191544) (lf 794719) (lf 794719)) (lf 3211535))) (node (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 837748703850086416) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 17181696190) (lf 7181295691) (lf 7181295691)) (node (lf 15638257865) (lf 855787294702403626) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 878307490117713936) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318390276241) (lf 139648580960286) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178579145) (lf 13959299084) (lf 132505178579145) (lf 132505178579145)) (lf 132507191877809)) (node (node (lf 84122774184073) (lf 1335342) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584825526706189451290) (lf 837769590141796398) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510288921) (lf 91269397528596) (lf 6510288921) (lf 6510288921)) (lf 17114816699)) (node (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 1966204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942040) (lf 114362363281476) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 927853686511222860) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 1080987069293789256) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 7674638258362913259556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 10200924184) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854109071898132676) (lf 96766150443016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1153024870511509552) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 878294296917508126) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 113260972589096) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 846773490995822604) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 1532059) (lf 12483584058) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 12214829110) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 127554489745446) (lf 1007643) (lf 1007643)) (lf 9445881521099734106334))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 83572547584016) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 116011228528648) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 8781695104366632828964) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062952877763674276) (lf 1080976070956122136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 6494019600652427411464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 8707800054874742849596) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295408773) (lf 131952335372318) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 102266124582956) (lf 105015777091751) (lf 105015777091751)) (node (lf 680007) (lf 140753326931980) (lf 680007) (lf 680007)) (lf 2023667)) (node (node (lf 1288081172555055126) (lf 13825065027) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 140200551866551) (lf 16107700288) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 103365904662576) (lf 6510321749) (lf 6510321749)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3539273) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 105562780467216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 1062972118612672548) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 140750240399398) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416622125) (lf 1008893184392413214) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 8781695088973470040072) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1144046262788374758)) (node (node (lf 12282224791) (lf 11543085091) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719513) (lf 1080973873275011116) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 7674611224670521081870) (lf 1827015) (lf 1827015)) (lf 1153056760913527000)) (node (node (lf 1466531) (lf 17046683683) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 116562057658446) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 130854232637496) (lf 1843423) (lf 1843423)) (lf 3522833))) (node (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 1143993478646038544) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 140746615259144) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 140750240432170) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035244958226898321416) (lf 878294296514854936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 132503030833297) (lf 1080966175753977886) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 16375513100) (lf 132505178579089) (lf 132505178579089)) (lf 141303419347153)) (node (node (lf 119309428007061) (lf 107214866432046) (lf 119309428007061) (lf 119309428007061)) (node (lf 105016045559987) (lf 102262903357486) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 91270471270436) (lf 1777877) (lf 1777877)) (lf 68727329366077)) (node (node (lf 100616656707719) (lf 131954483085370) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620096901296) (lf 9371783759039157452854) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106994141370981130044981282) (lf 17181802604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)))) (node (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1144026468625399884) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 1080977173957427276) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 7674674287159932289060) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577771) (lf 102264782405656) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464516) (lf 129751499767816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478797) (lf 140750240481328) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 10603487262) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 11275305000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 140749299908620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329415253)) (node (node (lf 12550627475) (lf 12886237248) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 112162668904506) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 96768432144426) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222821) (lf 711647914283483152) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503777927) (lf 14966439950) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 6936741474914936373286) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863553039) (lf 3375485) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060971) (lf 1144046256949018648) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 6789194527430081380360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 140750643249220) (lf 1957999) (lf 1957999))) (node (node (lf 1677910023) (lf 1144021518340046878) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 113261241024556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 101164599672846) (lf 974919) (lf 974919)) (lf 17114783987)) (node (node (lf 999886538786652302) (lf 14227767363) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019871287689398) (lf 113263120072776) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8389369941) (lf 127555160834096) (lf 8389369941) (lf 8389369941)) (lf 3318163))) (node (node (node (lf 40133852209159) (lf 3408207) (lf 40133852209159) (lf 40133852209159)) (node (lf 90068884478223274941366282) (lf 116557896908816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 116011228856368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760168) (lf 1153035864956862502) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 927820697673220230) (lf 878288798419763216) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737416622097) (lf 105563719991326) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858316945) (lf 11006148620) (lf 114912858316945) (lf 114912858316945)) (lf 1144045712696983758)) (node (node (lf 31337759285257) (lf 819749701120606252) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 13422362670) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 1153018271159943182) (lf 1630359) (lf 1630359)) (lf 1153056760108089528)) (node (node (lf 10773348923200854310916) (lf 878304194132918326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 139651802185806) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 114361826410556) (lf 1843297) (lf 1843297)) (lf 3293461))) (node (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124898317) (lf 6715326495137909162008) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 6272532570977943535624) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 1153035865225297962) (lf 16175145129) (lf 16175145129))) (node (node (lf 10035389090457605734408) (lf 10200834072) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132504104607889) (lf 1008893186271871006) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 846766893925957644) (lf 132506252353681) (lf 132506252353681)) (lf 141303419314353)) (node (node (lf 7969822186296669536392) (lf 116561319460910) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001394393267) (lf 131956428505134) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272217) (lf 103365099356196) (lf 15101272217) (lf 15101272217)) (lf 14020088513050138345532)) (node (node (lf 819747502366670982) (lf 918841539252813888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 1144014369366966326) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163)) (lf 3309863))))) (node (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 918844288233209928) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 1008908579434659898) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892515) (lf 6936741473815424745508) (lf 1892515) (lf 1892515))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 94568200896536) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 7231763262812585050120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 7674674293757002055728) (lf 7315742763) (lf 7315742763))) (node (node (lf 96766755192968) (lf 878307490654584856) (lf 96766755192968) (lf 96766755192968)) (node (lf 1080969475564830864) (lf 819747494782418984) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8855446076609906933904) (lf 140748494503948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8892402629997261095088)) (node (node (lf 2080595979) (lf 13087244334) (lf 2080595979) (lf 2080595979)) (node (lf 9224227824150620029098) (lf 105565330604086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 17181212708) (lf 1007709) (lf 1007709)) (lf 1720444884832075870))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 131956429316192) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1080987069696442446) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8707709969688055742500) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582149) (lf 3162479) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577765) (lf 116558433779736) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 8781388844198808289288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 8707800049377184710706) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243006692703223812) (lf 878301993499017246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65424767508519) (lf 7527172394363048755240) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 140750105313292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 14765211796) (lf 13422362691) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405495) (lf 12483264570) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 127554758180906) (lf 2056403) (lf 2056403)) (lf 141304358904001))) (node (node (node (lf 10134560903) (lf 3260741) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 94567664025616) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259970569) (lf 14966784056) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1153018272770555942) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 774706000413687838) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 8560117987306438590472) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 1153051260938453072) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893331) (lf 900827139132686376) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 130851414065166) (lf 1827033) (lf 1827033)) (lf 16577896633)) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 129754318340146) (lf 14832804045) (lf 14832804045)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 6863008529720864587792) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 116011631624260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145191) (lf 8707655929791062081578) (lf 16175145191) (lf 16175145191))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132681343016) (lf 123155906297886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573265) (lf 12616957964) (lf 123709085573265) (lf 123709085573265)) (lf 132507192074417)) (node (node (lf 84628054252196339615170568) (lf 131952939393068) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864792845495894168) (lf 1966126) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385289) (lf 8560226076996030562318) (lf 5973385289) (lf 5973385289)) (lf 8523833403)) (node (node (lf 8412490009117514285188) (lf 100066497888310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728433) (lf 16107962464) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457315920) (lf 15839248492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 131954818703432) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 1080976074177347656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 6789194542823244169252) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 7527046284777389129752) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 90169080578056) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 7674692308155511570480) (lf 16846282987) (lf 16846282987))) (node (node (lf 936845489248256136) (lf 131954482806808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11289920813158002606098) (lf 105564391079976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 679955) (lf 104465013489676) (lf 679955) (lf 679955)) (lf 7852679219)) (node (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 9224227823600260169882) (lf 116560447045686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 679963) (lf 12752044070) (lf 679963) (lf 679963)) (lf 141304358887615))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 139654084452478) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 1144030862041382996) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 1153029267752779812) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 139648178307096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 855775197792616456) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 1153049060304551992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876933) (lf 900827138461597726) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 819749693805674540) (lf 105015777091763) (lf 105015777091763)) (node (lf 729159) (lf 1062963868517138444) (lf 729159) (lf 729159)) (lf 8523800679)) (node (node (lf 14765490324) (lf 13691805772) (lf 14765490324) (lf 14765490324)) (node (lf 140200686117047) (lf 113262583201856) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 17181261866) (lf 2056347) (lf 2056347)) (lf 141303419248833))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 9664053264) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 1827006) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 855787294433968166) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 3441023) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328842871013425166) (lf 7527046288075924013086) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 44535388905489) (lf 140750240153608) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735783)) (node (node (lf 10671546515) (lf 1144021519011135528) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 7600878308063751618604) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 6936723447322287325198) (lf 1728711) (lf 1728711)) (lf 16443580601)) (node (node (lf 1351843) (lf 1966275) (lf 1351843) (lf 1351843)) (node (lf 175926223011896) (lf 16107798604) (lf 175926223011896) (lf 175926223011896)) (node (lf 778319) (lf 114361557975096) (lf 778319) (lf 778319)) (lf 3244303))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131685) (lf 1080987065535692816) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 1044951125986181200) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 8707709972986590625834) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361882121) (lf 131952335257616) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030833321) (lf 6863008537417445982238) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724066449) (lf 15570108428) (lf 114912724066449) (lf 114912724066449)) (lf 141303419347177)) (node (node (lf 101715094462601) (lf 548910) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104750433446281258) (lf 918834384642424878) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 5973286937) (lf 93468420816916) (lf 5973286937) (lf 5973286937)) (lf 16846315707)) (node (node (lf 30239724216359) (lf 900827140340645946) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 17047617662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 129755526299716) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473695)))) (node (node (node (node (lf 1335435) (lf 3227955) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 1008918479804039244) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 1008916276016054344) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 8560081973902582349860) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 90673421238059478307651596) (lf 131951596257304) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769924) (lf 101164197019656) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15772246187) (lf 936853187909517360) (lf 15772246187) (lf 15772246187))) (node (node (lf 82814444134824463330082835) (lf 774708756708950046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837769598262853778) (lf 116559507521576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 104465416192012) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 10671579283) (lf 12482797626) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860077) (lf 139650191573046) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608356753915930) (lf 129753513033766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 7379382255796850196496) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490512007) (lf 122606552645644) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1153049058962374692) (lf 16443547845) (lf 16443547845))) (node (node (lf 25839664226311) (lf 3449251) (lf 25839664226311) (lf 25839664226311)) (node (lf 1062952877965025444) (lf 918817895189413912) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8191291231262545068174) (lf 6936741458422261956616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218401956012) (lf 1153035866433257532) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 954846693886673028) (lf 131954482855966) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 974931) (lf 90169483231246) (lf 974931) (lf 974931)) (lf 2089207)) (node (node (lf 1288081172555055118) (lf 13826023502) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 140200551866527) (lf 12885917760) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 12752126000) (lf 6510321741) (lf 6510321741)) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 109960827043856) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 950356289538883622) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 7674728331454972461094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 13086605347) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189365777) (lf 86869740470302) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858317001) (lf 1153049057083326472) (lf 114912858317001) (lf 114912858317001)) (lf 1080995317913796814)) (node (node (lf 12282159239) (lf 11544059948) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 12214255662) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 6567833601843698991118) (lf 2023647) (lf 2023647)) (lf 1153056760913526968)) (node (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 123159127523406) (lf 106115691421881) (lf 106115691421881)) (node (lf 1827023) (lf 17181376568) (lf 1827023) (lf 1827023)) (lf 3358995))) (node (node (node (lf 84122371432581) (lf 3473751) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898341) (lf 6346391613663047041048) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 5460875831733246869512) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 8781532978078582079530) (lf 15638241481) (lf 15638241481))) (node (node (lf 82209907429028706310520840) (lf 774708756306296856) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 106114751733905) (lf 837756400431480862) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353737) (lf 2097164) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347121)) (node (node (lf 828746454143238280) (lf 107215269134382) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559979) (lf 1144016568389681198) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 93469494558756) (lf 14564368537) (lf 14564368537)) (lf 14020088513050675347548)) (node (node (lf 127005875314855) (lf 107214866972730) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 918834387863830582) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 17181818990) (lf 1892581) (lf 1892581)) (lf 3326245)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 1080987069562224716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 8560118002699601379364) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 105563317338136) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472298815684) (lf 17180983304) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792429645) (lf 8560226095687728234544) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 139649252048936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 104466221596684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329300565)) (node (node (lf 12550627467) (lf 12885450816) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 113262180548666) (lf 12953559227) (lf 12953559227)) (node (lf 2056413) (lf 97867943788586) (lf 2056413) (lf 2056413)) (lf 17249067249))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 92368640737296) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 116011228626964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 6789194543922755797030) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 3391869) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 1143997876692549656) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 6936768480020026228744) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 140753059168360) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691192343) (lf 107213658374184) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 116559775957036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 103363622961166) (lf 581655) (lf 581655)) (lf 16577880247)) (node (node (lf 999903581552459926) (lf 14228676692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751548574) (lf 116561655005256) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389369933) (lf 129754184122416) (lf 8389369933) (lf 8389369933)) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3440975) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431499) (lf 123154966773776) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 122608298623024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 8781695105466144456742) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394321764490) (lf 107212047761424) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737416605737) (lf 109961766567966) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 11140382732) (lf 123709085573321) (lf 123709085573321)) (lf 141303419363565)) (node (node (lf 48932092846101) (lf 878301994438541356) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288604825) (lf 13690830894) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023575) (lf 855787292823355406) (lf 2023575) (lf 2023575)) (lf 1153055660596461752)) (node (node (lf 95119098552453) (lf 878307492667850806) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 123159530176596) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 129754989428796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477723179) (lf 711652312329994264) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 6493893499862860808200) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 1153049059365027882) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316511015049) (lf 10939990040) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 131951999549470) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8855446076609906966728) (lf 104464610787340) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132506789224625)) (node (node (lf 972878684850667656) (lf 123158389325870) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001394393259) (lf 123153624596526) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777865) (lf 12752027684) (lf 1777865) (lf 1777865)) (lf 114852565098911132447113276)) (node (node (lf 1035927981128999074) (lf 954870336271843392) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 7822338323837052616762) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 8560036937906308562980) (lf 1876131) (lf 1876131)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p34237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232c4458829119220f41b98787057a0f427d3cfd31f4d1fce42087f289e7170c27985eaa02f020c341481f916e207a80ac8850fc722dc3f150138e721cd430a5011879e1d9c0c488351eff232c7bf500f870e3eba7b9cf7303693f067e083ce917f230445f877ca01b20d441e88cb11161fa444481b50b12178a7d1cfa31f5d3dbe7b788c8a0171b4c25a50098bb20ec40df85af0f2d401e09f9000a00b17340c485e11fa72204465813b1fa5400e2ec83b11da93f567ea87e8a00315b42e681891fd206d27ffc76b0ed218527fec5150ed21c623f8c7f11f820f427fdc5d90eda0edc3ce452b8a2214aa293c4110a4d3fe62e584dd08de125a7fbc1451f1d3fd641e8f75036d3fce6e683c91b6d3fc60aa8ed49fdf14442934fed911622227f5c11d062d3fa677181649fcf04ec7c7409382a610dc2b040918122000c0494fe58eda0e927bcc6711ef13f8e1a583d29fc314cc2f14fdf872a0f427eec06308953f6e3b283950ef53f6636586cf0c293f5e2c1817a9f9f17447e74fd5919622027bfc5d11efd3f4e3f481b49fa3176c1d68155037d3f3e2f1888111963dfe3f488c91efd3f360368fcb80ee3be27bbc5831eed3e1e2e88f869e13054c7844fc98332032c0de4f838ad2142c7c148239082208a7e3ced71f8b0f3c7e1c8891f83222c41e4fbf8afe19ec3ae4f8d8baa15ec7c64fbd8ec63b5c7d78fbb91023ee646588c89f6f04840d44fb58336176c76c8389029e055418d4fb391023b5a7d8c13103513ebe2e887310f093eb61d981551db13eae1b3875c9f5319ec3854fa78ada178a7d2c7851f4723247d0c8cb106a0f3a7cfc5d31f0f16e47b58f87117e14c446088830bc53e763988f869f3704bc095801c9f3317542e285ec9f2f19ec7cac43308c93e4e779877a9f23230445f4f8f8ba606240da4f8d8b8a1eb42f6486990d223044274f8b8b060d8c7bd486b916e21aa7c4c50b0aca14843328ed69f0f17443b18f6b0f0a3e1645f88c111993e0e29081651f0321a446087e09eff06d42a087849efb1db439b85d90f460eac3cb4f7b829205ea779cef3117d3de639b85d90cce18543b586cb0f293dde0a6817a9eeb222c3f84f73879e3dc63f48f6f919620d27b6c14d0e860cfa7b5c7630ef53da623c85b08d77175435d4f678aea1d627b2c5730b9214a27b1c5c7082214a27b0c6930da93d4e3b688a38e861e5a32ac1d10caa228a19cc1d11ec20ce42b086551ea53d860e881ff0ebf1ce43af47e591161f92450c64b11413d7e04f85b09ebb15fc2b04f5b8d1a09927acc3e7074922960ea88a49eaf1cec7aac57f0d021d6a7a9c05504013d4609b8f4f8b9206aa7a6c09b04cd3d2e0ea871306353d260ea87170635212643f884883bb071c0ee4f4787ba0c1a7a2c43700393cfe1fc851b08193bee3fa8f3f05cd3b2e2b98560916318ac34148a380aa080a3afc6550ac11d5e01d8efa833f1d5c2a5875e833b067c0ce801c9143013c102481787420ef23d9c7b300011ed63da8000902b22c445a88a2881f0fe4312851b081d124e0e78eca8923124c24885b0900b22e440a47e782d21f063e087e68d47205c45a88048c7f1a1431f86a283d3073c0f446a38d4617d445088b9111d07a631781e89e8718d4459c1cf03d110961fe8424908f01542b047b9908e1ee445987209e83013c1004f3f9176204279ec1fd03fe0034300826a9e7718e40f2c1cf03c93c660e78f18914b047479147bf8f7e22923fcc8b90ff13ce60e7803d0c7607a244bc8a10d49193e2fa87bf112d12ce1ff80510966193c21f4f37834616c2407c7f91172203a79ac157068507ae0e786390e2607ac003831a900722ec4014f338d1a099a798c1cf000a07aa40cc7b910313cbe0e781ea9e5b0ff401e863b08411f761fe803d0c76108a3dec7bd0fb9127e0e7862f03c9126624f859d09313cae1fe8425003a172c794c47309353c9e2b98f258b9214aa791c7130639078e0e781e29e43073c01e863b03cd3c7e311802d03b93c7634b80a104d13c6e34982669e330c5c18c80070bf607aa35dc5c10ae217aa35bc6b70bf21aea78bc7d101c3232c3f440df81be00340704cb9808219040f84caf997232bc15c8cc09e2b02842d84f138a8e151404c8f11813a16c2787c09b0d1a09aa786c68b0db93c2e17a810c90a722b442944f98baa15e427c85ea9e13033c7824a9785ba2a5a652c21504123292783c5d50af61ea42f64f05831e06f2775c5d71dd53c0e34a82669e031dc43b786149dff3b6c0e28efd83320072233c435086e0812230c4670a92118277dc3fd0a4a18dc2124691839e18ec0f5468f8d221a3c2d84ef98322064c00e4ef78b0205fa332c8830cc7230443445f38cca17cc3314ef58332028a779c8c111053bc623584889ddf11dc25e453b8a8214ec3c24eed8bae10cc23784d7096d3bae21984ba9dd31db43cc4ee78eda1c5c18e4ee5995632f410c8cc28db71a4c13546d98db6180436c4ee38fd2232c3ef4ee186ba160c0bf4edf8f0a0e1e3f8888b11a506061318267032a1a5434b85b082ef06042a68176870b0e1c2d783849dbb18fc34486c89db7053c0cb81c49db3066c0df4ed78b9a15942da85e29dab063c0df4ed3828a06d2768c5b709a21222767c5b70b9a13442efc56d0bbd3b3630685f91d9700e40f54ec9823a0c6a0edc1c703b5) (ReplayFast.packedGroup 6 0x106c7f74a4d82a20072465c03b1e5523062e790a69177173480648b98b9a3f8245bc5db1dfd06060e98180916b1cc482a48ad8ada4012453c79f1ef1227e2da8f88912b1384805489385be2932448c5d72045223e2e6901a8127176c049488b83a63cf243fc1d31eb521f61548f589083084c65245e7843632e20e3c1c71e3d06de2e981b6861f17342f341cd839a0c3a188c1cd062107c60e481f084bb072c12e440b87f2102a206c3f9081912962e784a48a43142c290451d8a1614722f2c5cd0bc91e162e887848367174c0d941b98ba606e23c3c5d10f0d1e2e2e8878a8957173c25544a98b9e12a2251c5cf0945129e2e784a683b3071c0ec482f908220ba3dbc88b0f6d000645a800090eb22ec43a47b591761ed2422c8bb108920c645d88308fb722ec3ed47f591761fd242cc8ad10b11f4e45687d28faf22dc3eb4801916e2002426c8c11099215e4608856900f230440345979196165a08bc8cb022d20a646588289013232c40448339066227a425c833109510c643f84308f8f21fc3e34879917221e23d9c8b90f6521ee45c88a68beb224c2fa4879911e17d243bc8950be921d644885f48b2f21ec2cb484d90fa165a2a1c8770a851f5e43a85428f6f21e42a14431909a10c208bc7d7022d00063db8000a1771d9c0c48ede83e707240f941b58ba606d285cc56d0bc317342f045278ae6171c29350b7831e05240df47898ba21e22279c5d509e541ce2c19072a0f3160483c4f7786ba3dda7f5c1d51fd53d962888f64881f00bc20748a183a222827a6c1d31e993d5e1ad8f569e8307447a04f098bb63c22782c5db1e093c3e0e98f0e9e470754791446783a2119a781c1d31e053ba62ec8ee89ddf175c7774ee783aa3b9a36dc1d30db5108e1fe84228e33145438c411f8a2e047a0f3c1cf03cd080e0e88202840b0744102426383a6098a2f7c5d50bdd17b62ea85ec8bd717542f545e98baa17a2100c1d1040107fe0e881fe83fb07440fe452d8a2214b2294c5110a5111ee200847a883f0ff420f442187fa108225bc5d7096d17c62ea85f0887f0ffc21f426b83a609aa132c1d304c909a60e9826884cf074c13344b98bae12e225ac5d7096912ee2eb84ba897b175c25e479d8bb21e723cac5d90f291e662ec8798863b075418e431f83aa0c7a18dc1d506350c5e0ea83168633075418c4ec983aa3b22770c14d1dc1070e2ed81c2837b176c0de41bf8bb606fa0e0c5db03811e5e2ec87968f3717643cd44eb8af213aa824c3b320913c760e98f1c9db7176c76d50b5803a3e6c0a38178a057171481550b3806e125a858c57f0cf61d6a857c391035507162ed81c49dab176c76a50ad886a1582855c405089542a62e581a6a14f06cc2c984a4a14b10cc2718464a147003c09b50a1827e177e2b685cd02d240542ef509f8ada426c76b509d88de126a84dc7e71119400609d9000a13319ec3aa4ff18bb20ee47f850978b9204d40d350958bae10cc2b050938f061d8c3d8877b0cf61c6c3ad509190561faa7e4c5db1f91423e1d98155067d13ae2ea85c309d617aa846c86f1189422e38d819e89e31754278486990d21122844c0cb019e0072843c1491db1178e2e685e2a10b174c09d81b4a0db131c83650838fc605a2840cf6f07a541fe41a83d090a322dc428507da02a058283dc56f02d1292e0338a4aa0f3052404181789193232c2e888c90f0941de3b38fae9f9f3f3c83ac5330a623b7a839c73b06ba1d72838c5170ac140ae2ea902a9147176c1dc88a28a3f142c28f506f8b4a1582836c429089941ae39b8758a0d3101422447bb800221fc3dd4fa78ba63e9a78dc1d31e35419e09d81649ea717647a95065845e32a2769c5d31da5402e219900a90df222c43747d590821f52659c34f150d329e66a8ca7041e32ca42dc8cb10b529361728a4c9e6701840328a8c82d7074c799416182d614cc0b04caf80ce32ba7fec7551ffa3de2831c16520c31f8c41c505f8a6614c419645278a22149a7b1c5111ec541762a6905b8abe1d6282cc2d907a5415e41a83d29dcb39141178ee4901b2104406505583de0cb2829c4e11dd5414616788d1101722b44054f738ba63dca827c13b079e3dc47c74ff58ba60b7405c8ff507a141367c888369dbf174476f4fa58ba23e92825c12102c541262ed815503360712823c46f0b6140b62298560867b17342dc876320590cee19d855f06793b7e76f81b4a08b04c40a6857702f53eb62ed8faca0870e541e74f53876a3d4a820cf6f07a140fe0418ef69fa71d9c7e9503d9df2069a81dc07700da007281cc5db031e06f478480cb02023e6c0bc4f278a223c9a415c8c1105540de28584050a392076465881c9f6317247d84fcd9f9a05da439c8cb10e6150a81ac73d0e8218523f4c7e91fed40ce7e183d29e4b14447924fc18b2a3eba7d0c5d509ee15e42f447e98fd20e547d0483f908220fa444c889072a3f02818c8d110c322b4430502f80c605a2807c5d3201d40b63c28fbb0bc540ae27e85ee9db3176c1db8ed8a0530e9c1cf83eaa04f063c7e850258a2a16c2811c4e90975408639d875891571d8c7d744f18b8613c42f44827904e17d44558892a03f14fc0b1501d80c6058a80cc5db2031403e3b1900f1da5406e2b584d30bc140661d48ed89fc320d441e88cb11161fa44448fe103693f4e2e888811112)) (q (ReplayFast.packedGroup 6 0x496e15d82c31b55496615f8d98a4af1e9c1d883f0835f172409a81aea2531b1c214846b225148960c781aaa1134894844525589d22f5a7a7cef91e9d42268448efda44a070c0e081531df9494e81a879aa4a31724927c18f034d49360c98191249701e4037801c834b06942d081aea4931d943bd5247831e0692922c4ef022147ee26991faa4871384369870aa4831a44127523f8ada178a91ec39f07e148ee3b683ab0f4e1e5a91cc0d3021948de2e581a8a46b1d9c464523383360702918c54d0aba118a8d4d1a91da548be1438e0895f313ec57c520f810a483a916c731067948ae8488370a45313ec08850a1832e4282913c14f203148960a78ed4a447063c0d45221895a141290fc4c3243b11ac25350cb82a6432a804c54b0a9a4022890c5a10b3e0ec4890921b87621e5a90cc19108f616c290bcf751041470e8e181b2a42b06541cf81a89fd305147f48ed2a427096473a52118d421df2787c2ad1e1e0ada907c67f09f61182904d2092422483c731828f1a154846137828505063432907c27704f23452904d2091c2233ec13e8e04a413482467c82891c0d48361378287050639ba905c27704f63a4a904c27304e233f208cc11902b1428e00190a2a40f00e4902c6391e5d480e5b38ba504b22d0a900c005002a04da8ffc0af036547f609d8fe9210947ee03185dea3f3161c2f146498f123eec2f046478c92191c2b051f78b6a14828facbc723e745545e951f18b6a15948f651ef84ee0a0c73451ed8e62232646485e0a3d7176c2ec83c4a3d304fc0b251e7a02a178a8f2c4050a3d42368468f6aa3c71c547644f0387123c0c1c251e1800a099a2f7c4e50bdd477e13086149047208c46a4803900620428eec3910351476e66c8c7901da34ea8ecc43309c211928ebc14511760f3a7b2c08706b2053477b4417882e04d47b251d586ae1cec8d848c9919222028e9cfd52359292e5818061149547464428ed6a39f15fc33d845ca39b192c10251cb800a022a810c357204143562b390d4a3933e443bd51c780c203ea8e2c09b0039470e88584a8a3831d9c3c251bf9dae46f68828880a37720743ef51b989b612e28dbc037084946d620085b086a70d4c17c83eca367019407d51b18f563efa8d7c429017a12a28d6c5b50bc146ae36984b4a3533f5476b51a781c23fda8d2c6451ffd468e322862b0c29468605c81b8a33f3ffc3ca519d8d2e0284133519b831206da7e0c821103e3dd44678fc0a33306243b38fcea32f18c43458614a32b1e8c835484990ee212420551938eda0e22897c0bb225e129a8c8c6810eb9463e2e585b0a31b087c7454f2b80c23caa8c5c0610b723caa8c4c67d033d461e3198420a2fb1e5435e917d095146160cc80d50379460e3b18fb90f0d460621f8560a2ff051485d517d90c61fcc0db517b828a22ac39887d7119d20be41788c6a2f311cc24e51779fda178a8bac14b011945ce05d8d42a2e31db43ce516f829a05fa8b6c433096945ae0399169829605e28b3c591091545967f685e4a2c7020c0bb51618da61e528afc46b0b2d457627a849aa2b7157c0bd51598852402a8abc5830cfa0d943ae51558b6a15942668405219d454e068801ca2a319f41b2819ea29f172c7fc846f229b108c319849aa297013c102489790f2225a8a4c79f0e6e1d728a3cfd50bc145161b29143810205da8a0c1491f923c247cd513f8e6e1e5238cc3150e3144f633c8614a27719fc27d82fb08c2095401d91398c76109286bc40321ad44de2af817ea26b218444351338986402a898c40308c542d60a590b4a25f164c0d9512d8866141281cc149207106fe1dc81bea25721844688788a20344044685129894640c6818878aa24f3c7c12a512581ae3c12891c5c5035544862af81bea23f1384879511d89ee17142bc85ea9f033e04290501f82aa3c12227c85108951136227844d0a36407a88dc1550e860ee419f51198a7e05a288bc1f70e8a195a88ac5730e4a10547f75113876e44463b68796a21f233c09f87d6a21b1e5435e81b9094e442e43087eea21316443c551078b2a1e12882c0e11f723f067e08ed2a207185423a86cd0969440643084a6a1ff02e40dc83870f0943f60cd81c4a1f700cc0454f1b81363c6a87cd0e31f5d43de81a8794a1eb14fc22544b18d1e12c423d50f3886612da878c473092d43be21484a4a1db197443a889aa1d7164425250e9806e107a873c4710b6143962bd87a90be129360ab8a4ca1c7234c870cf75037117a62bd87a90bd1437e07088810bc51996332851ca1bb03840d9503d8b9640f286cc08521b1436e7dd85e2a1b315fc34090a4a1af147c33188830bc54356202851f090e216443650d38a7a112a868c4a920621e1a867c51f0cc6220c2f048698b761014434851ea19b171481e50cb829e0072864c7630f09431e0de819b0779431635e84a8a00b15fc340900508c5430e31b8420a18311bc25a50bf8b8a17aa85ec46b0949429e2c984a4a143053c08f50238f7621da80dc7430f2d3e067c081629e6b07d479a500da01a05a2348c03d0d2140363f18885061d402e23584a2a00b156c3ad4fe18eb6100c32c84489f1300ec21048258f6620927bcc68108c13d6e3cf8fbe9eb31cec3ad47c58046048c03487b50f893cf6219845c9e570d348504f1f806600dc2944eff82ae32e60258560994b) (ReplayFast.packedGroup 6 0x4a5623b92bca4c300d494a50f18136098a44ac5cb21e106fe0aa81be8f3b176444a429d853a21fa38ac7150c12180c36b87170f39433e2b285b5219d44f60a4901889f3171427c45718ae244f2765c7f1036d1e6625d84b9087649823a0c7410e7a3ffc7ec879890b3144476544a3898e10a4251459781c2174c3b28f8f031214e42cb44b18b620274258448d89a2123442c91aca683066c0de533f829205fc7e4903aa67b11ac609533b8a260ffc2c187370ac1405e2b68569143d33561fe8d230c1e18142fe87270b064cec80b9163228633540bd86830abe1d6a99dc39f139e4ce617e93378f560fd299ac5cb03554c7e1d1931ea6634cc45164cd58b061eac66a51938c1617f48c986b526670ff420085cb09ea125a80bc99913a6405c3d589cea02f1d941b183fd1a4626fc2de81210802203c4e385650b0646540cf875913b6157c394903f02fe26a480b915507ea23244d781a3097e125a93ac57524e94cc650c86a112d1464e2e59312a0b70e7c0ca83ab2325348e2e48d229c0315c42e08fee99ab416c7eb4ca799aa329c10d82271c014cbe1b187370f460caa996c7730b6146561b1858323294cae3b3876313ed4c4e1fe84010939397e27784969c6b1b5425e4cd599aa397c1068e34994313ec98c484199424c4c4208dff043e32c2994c3fd07fe16042315327a4623bda80bc2490c0a17f417e9016a64b1e14991c54103694c8617c867d04a54c7e17883f48bbf01842ef531d85f20fd298dc1d71d620a446944381870216c250ad299055d282650a84c3099a282250aca15098e281a691c5771a45216642c8886a6330ff41ff80830b02117a98bc4e9262b10041ff91aaa62732846618e17041a39128e7c3fd07fe473a988c5750b9214a2987c5750a514c362c1851307fe1cec0a68560a6170d8c7eb51d3a3a606d2984c15506854c1e7be83af063d4c1679782eb11654c0e4fe840513fd4c0650e8a13080a289297fc0cd08ee12da97ec79f227d3cf62708f3ca5f71af432c8704a27b1704294436f8a4a108a1b6c36f0b2a0db23c0c66f22791de63bc85870f01203e2e2880ea5e3161c2ca8fa6988b000c00280e2930b26144c386149877098c132800525e130e62118496986f311461c8c37052230ea97cc75708b9179e0ea81d3071907260e485e6a5ef180413352f583a609a4305801ca5e716dc8cc52f18bf2079a977c04902114ba619a83c298cb192c0ff438987860e224a5c94d129640ea62ac67d0f61314e3178245006a079a623c23b25d131166228293051e3192622cc53052a31522a3c5570bb217542a387b10dfa1d6a620cc41188a082c62352ed817630f2975c70f022a0732974c64b0092080a12ec68704b94b9e32881fea5cb013c0fe52e380660232970c04904014b7e02481fca5bb012496dc64b040145fe398917ea5b316e48cc52d78ec63f3a96ac5b523314b4e1e0833e8c87010432152d18bf209aa967c2390092194410041f3808207ca966c04501c5190e32181f0a58b1a4c96252cb81361b6a963c5e5061e161496352c9910246b2963c52f094946b62b291aca58b194436e4b2789022c9a3ffc65f10661ffa961c6511e81203e2be85ec8657160c3ae43298656150419448038afe160c047411982da04620edc68d053a3d32014c02903b51a2634482bd05d2200c12e40438086190415f82e9101e07c2960c57d09e530763638786982710a426384a4981f304c60784c71839304e26184cd18254afe023816d2549125636884390969106e2e3846f09b61ab420d8494a57b035477a445988b218b401b8422a57718a43188754a57315ac26385e0a56f15ac93752b58ad60c3a31fc6190c7d4ace297853f0bc23f540da52b191a2234c4308fed094614bc2f041338aee01dc0998178a55f04c42e481a6a55b345470882931d254a6615b82649c4b00dc31684590841348e0988528995709ac1564ca385fa0fc2650cca3044208541168ca09947328c113820f1955346668c8d231d29328e94c8ca29a47386c1478d1c9a33346471482851a4d346614182891a0d340e6818e251a460a147484d03a55a34641418d02a55b0a3c1448e16a557326c6ca820d1b054a96019808ea5434a847068d13051e39c2950d2a104fa09dc68352a1a54a38a2758ceb12542343413d8cfca5430a049504eb19a4a389c13c8e6e9a5334a413e828f1c1534a668882771a09347e68f8eb11ce609f46944eb184fe0a546874d1f9d6239b41408d1ea553132c6f84a0f944e283c2668a18a54f1f5444651d38aca474a952cd2704f239c2951cce104ee3372950c2931c0d4a5e12c9296a53f386c683828d1c714a765b2825917454a6e3498264a533086c6fc529785a6381294ac23f03c54a4e31a8492a52318d40f2528f8b8215c42f64ab59472134455a528d894e4a2e2c285e0a5131e643cd87411ffd4a1e2dc8aeaa3b319fc8ec52858b6e1782941c3b121114a0606b80d5003949fe44e865ea4fb1c342568704a4f700e42965279807200f429452778c0a182c36b52758b923fba8ded1bd0bc549ce2e481a8a4e316e42db8bd0a4df16e42f0526d83aa074c1c28994a4d706540d5526986321c5c38a8796a4cf167c2d0838aa4cb13ec33f8464a4c715740a984b724c311dc00e4f638ae63d8a92fc2bf065948562e49214a4bb099c349868d0e11))) (q (q (ReplayFast.packedGroup 6 0x2bc25f84a48c87084c321547981c23e3a793d3591e4d3fce7f98dd8a8ef07540e98384a8eb00e49d554738d620bd415b5471885213042255055828a4152a37c6330c623fbaa36c4e925fd51ae43187f3036551a67a6810ca8cf0bb40834fcd8986031c90e4c398b9642a40bb8fcd0b5a01dc2ff8c38a8c70654a314fcd9f9a42a2a32c3af275d51860409460a8c70e7c99a546185f60442859c5cb0b5a42cc77c545f8b5a10c2a2ec5ad0355516e79c849c9f4f16e47d35459899a121a9bbc5b926ed515e27a8110a8ab04ec0a28ab0a8a7167c1c6514da29a125a8e6c08105da05fc12a824b02964732457c879115d51461618dd49e2f3c5c07d544f8a6e2132a26c4f50931512e16e80faa89313d4086544788de137424d53658fb2049a449c89326ca290aa22c39928870b8c1e84627872206920eec62703b9510683083d4a2b3021408847f18fe206d254bc4c122b128e654b8a38a87f10446915169a55e15dc0988d230326064420e801d207645a2a1ec54f0b6150ee20885731e8a01c422f5439882211829f3c4111ec622549f354378b7a3f6aa1ac3950eca4da43bd54339f865092a18c2dd14c150be26c85eaa85b113c44253e7882e4f9c9ac542b832a4cd2a14c3a5284f1ac424d54258b72178aa11c6a10156459c908542189f61c32898c427226112ce2598560a83f44e423150bd898642f2a0ecd23269a04c401b8176a83710145d5540588d65012a0cc2dd16c9505e04391d8a81702ec235940aa2e31d0c1da9170a823160409884172686348c1fe9410a82b0bd4914541387420692212c43309c61092a08cef9255d48462df83992421503e2df8fdaa81b0e547ce540b8372442ca02447b8d2e11eaa04c2dd01f1501e78085b0816b02d43d94535817611ac2df85d303121d940db85350fd614e44265405898a1292a01c3a10351500629e900a9e8b0ffc7a240fd899e03f29ffc399168d4e161cc9384a7fb1f4407d53fb84be0aca9fcc83907a54eee34e9022a6c34eec15b45358ba611ac05d84c526c206cc29a902b909a1faa78ac26f1c511e963d2902a83033c540c053f7828a3dca9fac46b10314e5e2df9396917f16fc1cc86a1079e3dcc41b8595117d015e02b801c905f1d942df882ea7e707d4335874527e310f432b53ef85ea0aca775c85b095503462718eea80af29340fa806f01a210ec02b53ed8db64f340c985b0a7d704442568106a7d309ac15853e7949a21629f2c65104a54f1e2fb93c6a65b183c305840126594f8e20084771f35228612588a104a93bfe0c985a9029a3adc9a78eff1f3538d630283ff0c16100471a53e1a5c205fa374c4bd0dd212da9efc04501b10cee1a1833b0e7e0c72914c08324514f761b082eb07e944e601e9138883f107c01d81a4a7b71b843ca53d980c6327a9ebc2db1b894f5601c88b2a7a717e42fd8772a7a3047418e53cf83fa07fc029875e8843115478f8420a79b02841354859886e2162134c68d04d14f2e0e781d305594b4696888b2a7931a3435953c78c021aca921c54d0a960d0475b9242a78b1c443b953c3817612929e0c04501114efe1d7901a9ba7374c6b9815d1939054619d834302a20c729c1c24d27060952605c7650ec6302a9dec7430f354eee2fd86090d654ee623584c30d8e4ac43c453b789864a1289dc08522754ed631a8f2ea76717249b853b1873e1e9c1d58ca2a2a703348a953af85fa1e9c1f953ad84be0e2a9d5c63911654ea605781068a5b1724793852ca74f038428750f78da643da9d2ce711cd20a0c70653a38b9216c293fc5d708662162921c1f500390fee1fd927ea1ef1e7492185ab08ea19cc87b4ee987563ba29d0c2591cd14e7e1d181a4a73b13342688a56a2c31e9c8b0482fa72e0e5c12c882ea7371a7c3bb53978eca4e5a9ccc6a90c2920be4178372a72f0e5c9085395827646829c9c76709a223229c8d14120f14e060909380a71f034c782538da04e2e4a896c463225a11829c5c76311914e2621992fea70f01240464665899a101433285e0a70b1a843bc538380920812296cf2d0a594e065f0915517854cee2bb933aa6ff02e40db537d84b20dca9bdd2f10f094de62db923ea6ef419c9bad015247d4dce2ca81b6a6e306541d081aaa6df04ec85d536d83120e547fa536b872a413a826c3cd209a1de29b4d04d07a14d9e001800501b14d9644982e316054d8e43a88a8a6c311ac05d81b326bf442c2524fe9827e05947f487df0b2a3ee47d7535d8726413a8b3c58722cd4d6e18e8344a6b304b409a801ca6af0e541c98b44a6ab19ac33a8ffea6a738648ae8e66a6a3064c0d5534f87fe144c2b05219802a145c90c534d9a4615dc861933aa16b153485a534b887613fa9a4c147023d456e2a5915aa68f167c2d781a69d6f07540e883409d53154428a831d06811096232845f0c5a109273ece7d1d520dac75b48198a1616ec42645f5903217d2099cd23267604cc8615345829a02041ac817e924b2494493801c927324e449d801ca687052c03a8178a67704c479250f389c643ca39ec7430e7a0c6a26fc57909be17aa990c4e70bd615242a684b70b5a06f28f2c5bb23c9010e10a8042a1f3051487c48698ace21a2905c36126414576137920a8a1f05148d044318b96457208bc50f022d0fee1fd8430a57b176499d436f8c6e0dba08cc0470231) (ReplayFast.packedGroup 6 0x3bd4aaa85b0aae313442698bbaaadf3c3c01c8f4311660acc2fc956d813609aa956c4cb298533f69568cfca99f05dc0bf812f0aa615640a594cea36b176c0c791b4aad704bc0d2556990b63ee488455678ec61e1c1c39084aacb0d548225223a16e488c1eb8f7aaac707bc16754019f72216c36394010f15558625a84b908760362aafc5830eb1557698787269c3f00d40f44e0f9c1e387c10a8dfaaab7063c0e052adaab64ab414182851a494ab6aad8d1b051e4ab2aadc29105260a1c68a4cfdaab633f467d8295255933f61458cfcaab7386468282891c4d55663af9180aaaf1cc419655558d2a0992aa9c5b709a21792aa8c5cf0b6e457aaa6c5112a99553e84a927f2a9b145439354b389a652ca8a3c4d1228e143aaa5c18f073e06aa884c4a9094e14f4884532181a64c842ce85a1096e54c62ae81bca8d70d5481f512f899644bc440953128d540c60dc81b70a7e15042c98595206212aaaa4c4cb2a4252a4aa3c881295d55163b68794aa8706547a84619804218642429541888e102a150c2a1276905d602680510ac205d42ba90a2a63b0d8498e553f86c60caa124c3630b0605347708f770e7641cc81088a504924b741a0553da08222aaa9dc4fd21c917b62bd87a10bd954e639b879f22ad08e60bf83eb009208e41005537829a19de39d835d1d6d19b633b866d1ffd41d60c4876720ea0c3aa8fcfb901c2547aa57c1b9036e14cca57512f90b6038489751b385ca46caa54c7ef2952218429784a8a8d71794187858528d5530e2dc85e4a217132c853d0a71102442a652c7250aea32928fbc56523ed4f362b294c28e331cfc38c51e58ace47929a1c58126851a5e34b93cc889b15bc22655358b724b5a4a5c081129544a626091289e9f06bc7a75263829e498a8bdc5d122f53e062b48f809f6b51dc7da528b8ad64a2aa99c53d0f154a2e26980bb251530163898726816b132c60240b1816202d2a88c1891f7203843b39324a7870d1c1e952c989965484964537381c24dcca88510b8176132ca8d830f0b12161429781b722164f0aa35c53328d54dce05c9372aa6316242f2546b817651ac253552f884e12aaa96d10511023b5c5f1552ba20a543a945c429251554a6358849caa4f19c43ad552587220f42a91c459006e108c31b875aaa43132c853551f836e06e42ca853aaa3b134c95a551b8996179485388808df71d6c37d86ef093154660ca83a1246d501e063940691832204945885b118147267b983cf0b2a472441b55178cfa1d72991c0e11f721e1c3c485952645545631c8726a3f320d441e88bb1f723fb48fc853aaa270acc7a182acaa233ee4070853b234133f61468cfcaa1f22042f2550d8036002c09b550b8f020952a84c62f0925541e80a8162aa0b18c439355038ec61df2812c5d90eda46d424d84970c664092a80c34907a553fe3cf873720d61d54a7ec67d06cd53ee3cf8f52a9f3031c0dc54f78ec6307487088d30a6653d67f69424a1c3438460e54f38ada0d2c8eb50e191a6031c87054eb8fbe1f8c070888529d53eee7dd8c1ca9e344d425254ef869a22d286ec7d10b124372a71c06129c553b67f68f7529d748fc2c49084a9d315b409d8731237a4bc42c48edea1273efc2bf9092a9cf19ec23053778ada4dda8b2d16511a5539602f812502c5538e1a6816890ef1c7438f8876a1831dc436690c0a9c3004c00c83ff01b212da853c85b01c202ec0dc81b70a7e429aa6fc13b037150f62b69424a183175c23784db287a4302a6ec71d0e3e408aa00c4c32801526e242949aa9b716d45e5540981821b0c811538981725022339c4e3271119a63398668a1bf16dc86f94b48cd319a430a54d989ea50a2a6bc47301455356358849b093211c49e682b505660bbc79c54d38726534a8dac5132369534e16a83d0a9a316e43be54cf9df216c2a66d425176d4f6e37a93da86b305341ac92d2a99716e47b554c9832a06b2a63c46f0971500e0ca9402a98b1d942dc94251de61df2a61c5b50a39510e1c99442a98311bc26d849aa97f0b8c1728b02a8bf1ac4a2f51b989da1c1a823c46f2371106e28885d708de136c24a841a8a53175c823441d883a14a25fac50f17e952f62878b08a01b134c031900ca977143c5b554b98a1e2e0a418c84511351fee41887faa25f02ec89754b78a1e2da2897d12f0a7e12a2a5ac18926fd135e23784d722d952ce03180faa5171fbc070886111024a2c25254b18bae1254812436f8b56126c27685af0b560dbc0d654078f2a1af4a5481b70b12164c2f09135094d106e20d9406a04b18547809024a95f16242f054ad8e860ebc3cd54ab910242e2a54c7ef01c22184440928ca35711bc26d91aaa94f11bc3ce54a589d246aa7c1c1211f05528e21c88908947164425154a18626047aa16c4c7285a4ae2a4fc4390ac14ee62db93b8a26f04c40bb454b8a9644daa4ec4032937048428f47418e821e5a2f3c1950bcd45ae2bb916b0a52107400e436f893a00ec1b75499852636faa4bc83d1fda4ad2a4ac8b907a1524e27a9460a9232f4ca47d15517c947f68fe90670b124dd2a46c4c70d7a44ca861c529218614aa899c429256a220442d9132a9173ce415b5489a2ee20f2a43c03903c5453e26e914ea90b327c6c3820d1b35520e05780d0a90320fc82c547f828a06e2a3ecb1105b22d72a3dc1070222)) (q (ReplayFast.packedGroup 6 0x34c0bd8c5914c1316e2028e5698b357dc1e6883d1fda2f9cab885e498af525c1e94c0b872a50cc1e844b382923c140c785db0b061cdc9a381a7227e166c2594627978e05ec5f581491e0a034c53284d317e22dac95b888d107e189c5dc8c0b05b62c7c1b08fd6981742dc0a48f0502f62fac5b580d314ca134c5f892b7111a20fc3138bb9227a03540d28ba916d60e8c1ed83d904c64e845a3462785ba189c1e847539e0a004c00c80dc82f705ec40784218f522fb20bdc5c51e0e272c7c695a9097e56ac0a48f05015e176c0d8875306ba3ddc770930d1f5a05ec0228f9b01aa2ed45f08bef174a2d9c6058bd90b7a307436388cd11a23e444308fdb0952108421484eb17851d4e5c981491e0a15f43a9817f008a56a40808f7b036205ec7c685c52b56203c85b818f0bb606ac7a3961f1f360de41ba83a1013a579c2d885510a2a493c62b95f71769315e62d8c590646315a927d5c304093d1e0c785db0a2646d41bc932c8ea73e34ad485c5101e15f40a48f05216e063c2ed87490ea60d949a790392c3e3d1c972924f025e05c40d583a103c6210458d524f8b8a493a990c73b0681108638d95a9101e15f43d48ae91396273c0a493211ef6587c782817f0e7601143ad8f9b08b60354281417b826217142be842102f63dec20e95ea827b00fc09e8162ac63219cb17c85b152d58b639b9110ac570bc41f55629a0c20582b13c3c31fe5589634d9502ac4700d40bb5621880a51c2a40d48111a94fe63f193f8ac3f17142f695a6ac3b14cca12561ba1224df2b0cc5f70c8a1c9c3aa56178afe4252adec5b7098656f2b0ace6307c239c299fc5cb267d584e1ed83d91cd142d685a817eac23172c0c79141034d583e8b494112699550636387670f1551762bf8464a817172c9b852678b96517424e4d6ba4ce49aa6b3c61d2a8135960cd876d076e0e2a6b1c13b2815322e2648c8b0dda358c6b34c8b9ad635942238c8a9ac732242238d628e0756bc3814c059ece31543ad462b8e760d742c190730eb218ac602560d810e3bdab05c2db2ac544960a59124ac1341f42f14ecb83123b2ab03c011002e0372b02caeb072a2b6ab01cadf080a2b92b00c515063957fe1ca8ba0abfb063c0df8b92abf7052478255f9829a0d0c0bf817b00924b8aafbd43116cd57d62d280a2abe7027406e55f199c6039c64a55eb923e248caf5492b831e24b44958ef89973052c65c40998132063c06d55edabda35e2af7c2811c0957b66ce827919c557ae0a590ccabd305340a483baabcf1c041824181832a0e0c0c055e587a603ac0b455e38ade47a28aec5c51e0d3d763d4880e9c4f1a0c39d8f5c9c233844906915d1cc538467088e2704ea381a728ceab1c52082c72855e18dce56baaefc13103495776120849e9d93047476483a706394eb600e819d2759576e1d787431eda3b9c3cb55d98d9a45b28e1c429099202ec8e1553faa7e18ac8ca55d780da020c0b79180abab1b94ad755d3906219829e0c171278157460ca837f0301573e1529260a78300cc12380ff27810cde19b93ce8053188c1498028ab9b05249a051018d8e02f4880878aaa67216c7dc95332015572e1ab873b067d57262b6833ca85f053419f45c38b8650baae3c355205157161d483eeab8717dc32595c18e4e1d6aa7ad4f511894a162b584cd272e3bcc94255bf83123e9a635cc6b279e39529bec765072e4df2742ce852b7e0f641eb8e8aab7f3a1475683e31d393a161f283db07ce3a12adec6c708d64ac460e55bba9120f42adcc53122ed22be4578720ab6f14f425554c78ec6568a873d0e70c29136626c94c6ab6b015410055b38af63e62ad8c3cb1ee250eaad7c8a70ed24bf2ac6c5b90ada5224ac655ad86ca3d52ad5c7a1101d56a62be90bea3f355a44405107906a47e445c8fb90a62441aad3c3bd216d56960a580751ded568e1a58fa2ab433dbc83b559f9d7238a413d8e70a0eb41d4a888880ab3b480485180dc98c331743c78c60ab371ab430a542d8ad610a4a1650c39e3e430a314c629033d554626192852aa22202424c3f91091313e024845b01224b8c7eb814d188d120639b879a888b1204222840a8be315f42f847b98a361ee479f4339989e31342b04337866e0ce2accc6b10931565e1f28dc4a18f431c1e15259ab2e370492c8d46ab2f565c16182cb1b15565e69d82c11a715656006800501193ac60068005011134a67588d29052a09fc67c55938e1e0732ac8cde11bd60f646e2558f8b5e0712ac6c34b208547a61a591e8a877031ca3f502f8ade40ba22fc5811e8a007403a845ea6bf13bc20b8f6308222254096943b26b14cfe1d192248bdf1ebc2f75321829205fc99f8101032f065c0de510991aa4422959c4e7264145d606381b725664d7a35dc17b22ea05da210d33b1a4618dc09885c90aee05dc21086baab1715dca0891690265415e9b982dd20ad48560989214a25b562c8968508ab1715fc2bd8508ab13003c00a80dcab0f001404d9512ab0b13440559583aaa64a9c07c55818032005c0068f4eaaff3d0c15981e2aafb052480140cf819e25c44b6801caaf73a7472a82150426082475f8ccf1c3e38b2abccb9116ca55de0f78b18aaeb4e74ab88a588e271c4c18c5573831205140d954278b9611bc26d94269deb518c2e485110bb6063c784922521524d641d180cb08e6) (q (ReplayFast.packedGroup 6 0x2d840988bd50b6a15ac09090b7031e2f6c3b1915511922f2439885cb171a31541d68bae98b3409c89e8b8d173e1cc491a4c55aa3a0b74446883f215e0f42609c7371ff919de44088831012198c16791f70d7a12ce38d84b285534a9c8d94231816a04c4099812102923c1405792b9110220a442d8fb91826164c2c88231227a400c1548bf1183a2da2154d02718aa52445d48b6b267e4df45a3423182923c1405780b5026204cc95c888110b6304c23485910852131c254933d111a20fc4418f910cc63ee42b585db04620aa44ed89d311564c344c842a98ad602d409881332572220c3318f91111a20fc0a48f05015e220442d933d0852131c2548c130b2211a41188441024219dc154871b0a4220045f1467782923c1405a856b098e04c409980af2572220442d8c130b22220c3318f91111a20fc99e8429095211a41188fb91f5a19dc5f891ed172919de7d680b50262048433b914118aa2ee4a488b6b14ca502c16e93ff07a131564558c1d16ad19de4eb88ab13190aa605a812f02f6052478290b7077a19dc8a0858306ba1cec77087590eb6011462a808c846302d4098813302420cbc0a48f05031e421c95e823110021c6c1549607135a172c99a94d913950aa60a492bd210e02d48a082a8900314843bd95ff17610aa635e82a916b62d641ca84b32bee0f42154c6bd09660aa2313c2dd07a112ce2c181d685532ed4a188fdf1749075e39b81d684631af44e88be30b061cdc8fb8bed0e36075e3cf95af0ea902d60a4930b016905e64d489a50986132c5dd961114ad04ce2da8c58816b0cbc0bd81491e0a063c2ed85831eee3f5c0bc8365008a406405a8beb17ae2ecc58c8f7b210e1cdc3138a5f01ba4b94abc81a7034a56542cd85cb074a15845e6845308a213146848e571c8612141548e5a816b05247eb8347065e063c0d381a50b920e4405a8bd51f8e2eba05ac1491e0a160c0bc8045065e12cc0d28391031e069c2e485cb0b363f5c1b280dd2b2a026c7bb92e520320d1c05785db0266316c05a8fc717c902d61c880590b0605242ed90870e6e0e942b0842708a602d43cf92a914a228fc5278a5903de130c72e40b58b720c1c5b39431079a20d441b8b9310b63e4411881d705621a6c3be85910eca129405a8a52846350c41e68839107a20047f68231255a28fa118c1ef046112ce80c81491fae0d942c181791eee0cbc78290b7031e176c85490791f9203fc03b81a7034a166c81c90870e6e12cc1d295d70f3e17dc30093c711664fa281cc9db13ae0ef481d83752691316e972804501ba069caca859b0b962f445f88b1d16d22e5453184d10e6e07bc2b084531b2504ce0a48fd706ca3ddc78292e52032160c0bc832f031e176c5dc8b8716b62c3c0f79039029205e4782818f215241e40808133175a2eac8748bb10986316a81cc737008a037452a81a72b2a132c2cd856108a639743cf8bb4a03305247eb8365068e3ddc1978f05015e42dc3c19039077a41448929019133a26845c38b5b161e1cc445586c7277223445d6880b2c22582c52a5125a16e0cbc7bb81491fae0d1c1b290390f060ef48288f05015e063c89290a92741449685b8f7702923c142c18179008a3f5c1b28347031e176c85490791f9201dc93881a507220dd49a4912524461ca4398934f131a0072911d0c90f121b1c5b4512591a623547f6883f257251f41e65051975e2e3458a8b61249e2f6a81cc1491fae0d947bb832f02f63c145eb8bb31632189c0578b910e622d94abc8be90d8e41448644f7b82f60cbc5eb89c3138e05247eb83650b0605e47bb8f05031e42a483c9039255e2f345e090e925ca55e45ef84050982395a313c2d916c90cbe0bd90b702923c1489280d5065e1e0c3139223138e270c5c88f9b0e622fa43b190c9119a3e44a4083bd17663dec5e6921128262d02a40c14902f6488c78280d5224a271c4e18f9b2615514e4e889d31f35406680c8bb6a447189c197878302923c1406980af216e063c9118fd7068e0d8c1b283bd1ef64e869d0873116ae2e1c5288b0b171641647e19552a74349c49d08b8714aa2d6c5878bb7175a07bc3b190c909a2233c464881f20bd4e869d08a51149e28fc5318a5905b207bc3b190c9119a233c46888d51f22207c405883f24220ca416683cd148e0c2c12b839128a6500a9d0d3a107a650ce16e82e516094e8641a883d1f723fb4864955317a1493e39894812191422e33d908aa447160c9118627065e052478280d5224a176c3948731269e26347cd522382620cbc0a48f0501aa44949118f9b1376159419e89d0a44726fc2b2833d13a53dee0c790a898b316e45f14c438b9204c42bb92228c4f052433b81491e0a035489285db1eee4c347cd432f8c4e10cc2c081491e0a316406a9125216e063c2ed8c431f363dec0bc807d010e007428b93490ac20cdc19787370e922dac58f8b971e8f07bc6cd4c438c4e16040a489d712da3fc47a38c4323b2272a621c98d03a2310a7a3c98d03a216040438c4392821cdc0f78c432129315e2c08347069205fc04389408c4f052478280d318b205ec05790b70c4e275c4e189a511c625b41d884d3133a0b742c192b518ae22341a387d502fe0164a254c5982924af44ed462782923c1406a9125216e063c7cd862707623f5c25983470f3e069c0d285b30b960e445da81491e0a) (ReplayFast.packedGroup 6 0x1e1a0bcc581138603747a280450cf6119207bc0b502f6033c4e389c3059a2f048a08a5f17ce2d9416e8131216e421c7f88ba31fd62e4407b88371f222fa42c08bdf1386271c2de83251fb61e3c38d8c1281ef05240bd80cf059a2f047f88b91064e421c05a8ba3138e270c8a08a5f16ca0b741e6839517d100ae067817b17d205ec19780cf17ae05e4216853d0a5e0b3405a89c71386450452f81491e0a2d9416e813117be270409080af0b7a12cc5f586c70ec655a488087d110ce11ac236851f0a42189438e88490056009407b44b382f602d409880cf17be16f429e852f0a7e0b345e089c71386450452f814916ca0b741e38121210e3fc45d18b91072a1d9419383cd106a20dc40e86631f221cdc400871b2b5a55e41964327868e0d2477b8087163105e6067817b059a2f0405a89c71386450452f81491e0a2d9416e813117be0cbc5eb80af02f22e8c19384a910ba218c7c8883f101a0b3c5f485bd072a1d947ed83cd04621c6c1a38beb0e6e3fc47aa9578864f05ec06781491e0a02bc1978bd7138e02d44e18b6502f22e8c1668bc12282297c16e81310d7a1b1c5f58be71fe22e445f483258b022f7c4e189c70b7a0e541928f9109663f6a192c837079a0d1c1a491490d022c62166c0cf02f602d44e389c32282297c0a48f0516ca0b741e3813117be142c1978bd7024202bc2148567099205e45d18be9072a1d941188beb1fe22e4416686bd17ce0c9441b83cd069254e458c432597461d945ef85bd1386271c3318f9109662002166c5cf0952217c431883f101a0f341678325064e1f5a118c6c721a105e68438fad17d62e443638731225612a2067c0b5026208c462a8d09019e421c65382cd17562d744d28bbf02f22e6c8a091ad14ae223416e883f07a20e545e242cd994e033c6848c55016a04c40a48f05015e0b345b18b5b12da450452784cb235a223462c82e52bee54e458242cd994e033c7f890871a1202d419781491e0a02bc33b8011002e2674b03898d207e315ca29898d132a0e541b2894105b207bc1e688351012272c166941504b2255a653c0cf1377052495e46779a12315405a813102923c1405791410cee2ec452e82dd09963164431888d258d19de05a9141019e3fc48438d0918aa04840a48f05015e15942da8677194e294c5288e5b097e130c5308a5908be100c28f886710e2202440e883f1eca26ec51f4f65aa72033a72dc0cf1fe202d48a0867714a2421c5298d09194e04840a48f05015e46b4441866323ee1c6c39b8e5b2b5a28fa72dc88d107e220440e880913770b640f78349079a0b341b583288cef033c6848c5502923c1405784cb235a22344dd867705b62c3ca9c8bb48cef033c7f88d0902923c140578c55099646b444689bb170e02d409088830cc647dc38d87370cee56b4587467783de19dc5da49bb85ba3162067cd09019e315411880b50262052478280af17ca2f1c5dc89bb0aca16d42658b6b0bc20b7462c888c9a13033c62a8231016a04c4090814920062f945e389bb0aca16d426585e11106198c8fb871b06c62fbc3d5867b033d329e05a899d1342450452a49bb816a276c4eb914114c9033e62a80b50262052478280af194e033c26589bb17622d6c36391f9235926ee62a80cf099608c405a8131204e44f44dd8d09177e47c45c44d09a27a409c62a80cf016a04c40a48f0506c63bdc04389bb026634224ddc5910ece2d645c287311375342626580af1a1214c439885e11f762d5a684c4cb11921e142b288d1171e2d8c58b880b0d8e582a4ddc4cb0d8e44043c485872561033e65382310292033c471899d134a0d8c81f40cf846202d406789a92282295a067cca7019e02d40a4903f22820d8c4d040cf994e033c4dd85b50aca315452a9027227a294452987310ece4ee446484bf1cb5033e05a812b025e052478280cf2282293a067c019019e239a653cc550462342425f84c3099605e44dd85650b6a329c72dce5b2632239a653c783065e181c0e881cf0c1a238c4d689cb0106524c4b686dd12821b1c33d8ca69cb726ec05a812102923c140579141149e2964363845f0806147c433885b1f721e1c3c48e578b2256da684cc550462052478280af1a1226ec8d688812ad21b1c527896d12e24e445ae49bb816a04c44df89bb22822972684cc55046202d409881491e0a02bc6848bbf16c61b1c16e8c5910c64422684cc55046202d409081491e0a02bc2b285b5235a433c440888d0806216cab486c716ba34241728c589a1316045b38b051eca19fc0438b5708c647b421390ea98b31f5441f83d31a1203ea62ac231016a04c419781491e0a02bc4db89b3177a2f548a08b6114b6395c62c8baf05ba3152684c34700b23bda62cce57065e34245ee80b502622f542da856518b1395e19780b5136e26cc8a08a5b02622f542da856504622ef40908e569a130cbc05a89b71366450452d813117aa16d42b28231177a04846848e57897e13445e490d708bf04ac097889508bd342619789b702923c1405a89b316c2450452d90b707622ebc16e813117aa08c45de80af18ab46b4446883f0faa512c02c93c31ded08c605a8131065e052478280af216e08c44db89b317aa45045b08a5b09a631545ee83b1175e46b444687d50b06512c8d98059162a316e1b2817e98ab0cbc11880b5136e26cc8a08a5b09a6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc09b425b8ada090609f94e2847f171c20d423da0aa485c287422f838607042af85af2435080e0ff92e503fa18140018efc83e713848b641eb89a23caa0e5c56d00c20b6c26580bd01f61f443e9885b110e4a320e4d3571669045e09091e8822b0f2c7e191ac81f340548f4406ba5761ae2010d56101bd007e08a801f0502008466e406995461a8455640418af617aa010c021003e0a040f58cea8043007c140811519ba008400f828119de007c140869b04da577442e4021822a007c0358021088e072400f828104ea338cae78c708043007c140827519c601a40e4801f01f20a04136804103c6573c0f2800318e217dc1008cdf04360082020c40305021a6c1368041093233a41ec82ff09ea0c02020c25b05021a1c13a81cb04da33a41ec82ff0602045c66f8641058a0b1c66c80ff18e2009410d8040822f33a408b8cd9059233cc32886ed25de080208bc65908064b9407f8103066a31c42308ced19ca08bc5934069803e0a0408a8069004a337408b8281047e31c208bc28104ea338a034c115003e09d4140806919c63374320811680d3007c140827519c601a400f828101f2045e1198cde81f3045400f806b85023372034c20700d6008400f828104ea0454034406b840e007c140868704ea072c08a825b058a0b1c020806998e2338c11f8cdc808318841fc80410406226444d889d0ff221e43d988450f8e07cc28684451ace10340358069027e0c34396847f0ad2048c07c87d10fa6216c08b84a70b160fec2a142038c4219820e4c69b0131008632084470c421ffc0e4401f8be636841208da5004204546bb869b04da007c101823d10c5080e6d686210882078c0f28003007200d467085f70c5e35bc64984851b4e146c2598843100a36b430c821b1b12080c190833125d6367a30ccb130a4e2c5a2f9c241004204546bb826d068e17cc0f181e5007200d43178d6f19264c9c6d3822f02ba2a022f9c1151aee1a6c00f81151aee17cc6d1828b1b3a090411f8021068e40122f9c2070482369431081151aee1a6c13686192bba573c1198c930be63382259c02f1e7d090608a8d7703d709b43484021822a35dc13680210d223692010c1151aee07ac30c84b3047a09046d38c93088e100c32e802119c112ce30c81151aee09b425995dd1b4d12ce08a8d7704da521c0f58c93022a35dc1368f211b4a111c6b78ce1090a078c79d8dad0a362efc5dd85c7096519766b78c931b4205dc0ae8aa08c331a6c43141eb8d3607ac431452d806a078a0f5c1151aee09b4930411584f60a4c6704095808e05bc044403d8c82197200fc26d1e76481c9028207003e00f401a865f10be20c4aee8233047a18646d48d731bde14b46f98dd31b2e072c04a83f90c82010403587c30ff21ecc0f98115064207ac6e34619850235bc6d28da71b423624223861902ba010442587c900d5197e103826d19b621746788ceb18e25774119823d0c4233bc66f8ce5088e1904020815d00d61f24419865e813302646738ce104fe33c2418cc9d0502324a205c40b1aee0a3c6d1440b84fa09e46be402184da124c30b863504da5774010803903c6081c11985f3050237cc6f7852d1b2e190402086611136227442287c7081602ac03445f39b52369c6d28d890c32111c32095d28a5b37cc2238dee813302646d4827d1bbd026614a82811b45009e1368863004e21ec31a88310926007c01e8035013209cc6b78da5192603b42f98dad0a3614b452e45f38c6a3cec35b86b9040e1824393867d0a3217cc6d34099804e21ec4188035007a007c431863504da33ac638809919ea3cec35b86b9040e1824393867d0a3217cc6774099804e21ec418803518e200f4675826d10c618d42498cdb0a3622c452e80f319da02645f048b18e3618d4249852c90f721ec670826f19b921ee14282731aed20c613693b510c5026637a8cf6804f218c1368d9d19c609e46bc8099004e00f49da402784da09e46bc8635092635c401386b70d7220c46e18db90a36172452e80ab179520c63048f3b240a1c9c103803d006a19f428c8db9192a36f42f9c61d088e1034291c8310be5103e30486b88133338c13c8d7904da18d424981a70d6e1ae4304868b1b82026490287272aba148c93c409999c609e46bc826d276a370c67182791af209b431a84930a5a06546b88003007a00d46dc8c950a36297405595f101de103c5ff8d3b1b76210c12c80990de221ec2508edd1b79218e42e885f90be0a341408d9c90bf36a41398dbe90bb338c678827519c121260408324901b0b94a80453980c6512a29bc5390a6e3b7a400c8cd0fd61d9c29d8f8e8faf43ec0d34677ac624792259c03d24f512a6865856088db1cec2c1907311621d6222fc3550e860d0a209d511072a41fa197c189072a1fc2193c1310aee05f2192c58318b505ee214846b28f502d617b8081020d00ae0a48f05015e05ec19780b5019e271c4e18bd722822d9452f802b1766409c89e900317222e8c5f587310ece1b1c3c588d110c2202cb058b1906c258345e082cd8852132425441798e6e129425384270d7a15842d392fc81ef417c290402b819e05ec05a89c71386450452f81491e0a04ac0978b6502622f7c1978bd7031e0b345e0802b097e13145f38bcd0b96117c20980f717d61b1c0bc800d119606ac5f4869b072216f43b1877d1f0a) (ReplayFast.packedGroup 6 0xda4ad346878c3a24cc17488f31eba24da30ec61d124626dc30e88130d0e1c844ed92bd02723e3c07088811dae0ff46918a228e4326dc30e88130d0e41d429bc53714591a1e3b285b90d0e248c0c48fcf13b51a1e95e8139124616e41ca876503123e3c19787eb01c220ac7c8888106e20dcc3be8fdb1dae1794387868704ea187c2618721102a1a92409c61d05d226dc47988130b722134327d2b90c9e1792426c189110203840db80c711f5204e17489108c3b0ba430e89bb1201193e48484bf239e243a30ec2e906d226dc305860f0c3a1d943b980cf122646d42e5890b2b7a23ea30ec5db05d20da4305860f146224443b9930d13d241dc4698fed0c3a16cc8da461d936e4ae450885e5097e132c29b931914e114de4db84c7097e473c50844f189ee473a174cda5136e274c17489db072a1d94ad1861d09e214dc09d818921c23e9c4bf45378eca24cc2b68cf3284913c628989d306d236942ea89b70b8a4cb40c182e913b61d942e784f108d616fc29b8f07126d14de4008537109913c64e982e909e11876005801b0032004c6b789250e524dba278c4f112624dac1a78a1916aa2522278c9cf094b15ec3d484f085d3183c6d283690c16274c3b98395136e46d42d985c50b92172c1748a2b144a2874ac689eb1a1215fc50993011f8e45540ae942c85d326dc6d2860f06d2182c4e98773236a17242e285cb072a1d941748a1f142e568c4f28d090afe28342148405098225fc3b28369136e0ff430580190c0a1b1c11886dd04d6232c15d8e7687ef13ec8e742e98c1e0da43058773236a17242e290170b9616cc1ca8765078e0fdca12958d067a3e1c4408883110a223439485410a7a1cbc395885b1f723e4442887e3107e1e1c60e877d079e0f4435f861f068e0d3c46b88d91b86278c3279093098611ac9cb881313c2129417480eb0c39235e446883f079e22143f1885107ee34242bf88d712f225ec30e815d22aa25f2679c8811f72307448d461d8852131c6798169089618746e3c34f21d9370e83b8b929b4f0d2c0b44da593a636940c48fa71b4e271a6d2cda5124535be0ad800b0036006400981591ade370c492958d1265370e1ca8189209e3e9c1a589e49b7306248d44dad8f3e46226d2cda51fe226426d2cda71b4a274a6d3c57b0f423e626d2d58d138d368639d8d6e9b3f10143ba84869ae31cdc8898ffb0f3e49da6b7c5d50af64d3a6b3c2451c3d34a698d8d289ac71e8c687c3b107dd342639d85db02aa4d3a67ac36319a933ce2b5906c99df01ec0884c7198e20a1413c8e6498e3345c1378d0e96a74a9ca5942a5854a3cea583c6af2731259e2bd87a10ea917be2f78b668f5f03a463845ef960e1ebc4078b070f5e4a3c4b3818f0b8a3e642f7854d1e0a56740d34b0796ca2da41d48b5916a60eb45838b570e62572454a4b078f5633bc98e8967075a05241b1858302fe3e2c1fa803325be0bcc67a8cf3160e078c7284cf5872e2cb2677ccef07522d62677cb69075a2d5c1d683b112ce33bc7c583d707221eac5b58cf38b0605240bf9077119a3e44a65871b033e462433d92e3008a3c12677ca9516ae33ac5b54ce9a84a14c4864496792ce3e345b2496780562a541d88b6b0ada33a45b485b90e621d8c45588c911a612fc7f68cef24722d8495c93b716ba2d7c99f9245010a259a677c2f705e2259a675c56d245933a61d68b5692cf00ac4b38b6896a70ec45b54967831e0ea41d8820316a6259c99a90a907b60f5c01c8ce896a70ec45a983db07ae078c674cb6b0e624324467881f152a1cc409f8b05069a388419682091d092d4e0c783a90762080c99a896796d62d644a9c731219223347c8939716bd080e1018b2c86373c0c13386090635080e4ab8b03064207bc4a982031b1d254e581895307620ea45a98967069a2a1a670c0af1e092d4e5458b53027e53bc40f88cf11562d124b3c3b1168e2c0c0f789530e6241dc467881f065a04fc543495396060c840a4896705fa0d8c2c1930b0f5605fc03b92df19c2254c8a081cf19d225424a9cb030bfa254c0f38ce983de380c672c21d1c8d33865818e4d1d1608541048eaf03d238824b3c149261625a44b3914099b323444308a96993b04fc64e4ca787a641848174c9d80c615bc1a593f902d1325e1058e8896ab1cec1ad8b5499270d548b74c5b8e624ee262cd3231f65315e0a28fc12aad31562028fdc97ff01fc2bf91d896ab15ec3d49516964f15d47924325810e0c9244cc89922ba2d52465c763072a2272458c57b09e522768208786913344745a148458e6244a22e0c57b1f4213dc33d8fbf0b82067c2ad884490f315bc80e485f8852358a42ec3b92779212e93c9204908b1174a2e8637236d210e2ad8735220520c64239558900b0d043ffc23b25b91fe60a68341074e22923e4cd95044a35d23e3c14d27c11f0e05d928b2a42551a336c7390cce1d7232fc7390e6a197a330c6611d0e39241048e1c8cc3198470a82111bf91986105821d1c85197e38691970e15197609f94ee8c8304840d24619992e4b7c6c645f3863a0cfa2d4c2fd07e5162e1d383ee8a8716dc8a3450d804a359a259c013003605649a744a7875e0d0a23fc5750eb91186a20902e888b1cdc2bf866d0eb9106e72582211c7d103639b8481234a1e5a1fdc7372b5e0caa19ac06720f50cc62d481aa861b)) (q (ReplayFast.packedGroup 6 0x4ab44fb494989da473a4a3c347033d232e465894580ca26624a1c3f7130506de06381b6927f171c987490386c60fca327c9110c9e240c489892b9102243e7dc88aa91eb1cdc3cf91129197502c8c947518eda17642008513032a463a36bc019002615c606e90488a6f031c4c4453586aa519228dc01900261e9c1d880dd045d129e1aa95da86d702f448d432fa666242a18fc27319ed0ba627a9598859b15c49038e0082b3172c1fe84012a5102561dc88a302aa563a032c2e9134226dc1b582cd0996039429a832f06d20ff4005860b00321814009809501160c7c484815911ea019413580dd040223ec05e82db191231f463d8c7f0a0e0b1c37f8c8a82b30c7c0ac836b01ca14d40058013012a022c4db82cd0996232c19783690c160064302826b11f6146c05e8205094d0c7e1b4832f0a6a0dac46582cd012a056418f80e50016004c04587a3136e132c302851b040a482c2838df08a370d8439b860f00360ebc2f944a78032004c06e860b0c0a482c28386d71aaa35441638d68863f1cdc2ec934f0aea03940058013011626dc26583fd003600644a180dd063e0d5c3a88537026e02f463b8c87191a146c4df431f8c0a004c100860b003209ac265860f0036129c18f8537017a31f46418c7b19020c8c16381cb128914de4c3893f231625ca0acc36b01ca14d40058013012a022c46587a3136e0b3426587370c0a17f42a6890f02b21d7429b892b0d061b9464c894380c601844a3492b8a6a232c39b87a3121e05642a6875d0c1618144954537936e132c30586050a6e24ae33e86d68a6f2424072800b0026022c30285fd0d0623d43728065193105661b585350026232c00d835702b20ec40728013003214da04ac8cb0f461cdc2ec85350afe4d3c04a890f8036004ca56879b0762056204ac8cb0e6e17642bf934f06d6039404a927691bf15fc49542cd91961cdc1b580e50a6a0cbc17489b70016004c500890d0f460b341d888df0afe243c044892b86c24642487c57f07fa0ffc2318681129a018466740958afe0ff400583ff236219ec1b0809508c5237e197836b01ca232c1748a01136e14d416683b1121a002c00c80130116283403180dd12fe02f464242cd8f46243439b85d901ca002c30280131266062405d813b03661fb43f182cd0d7a52b44f284b30ac615fc10294e3011625349058a26859b24cc486813b031202ec0d987ef10c2237c1668a0d23aa289a46fc90d126604ec0c484b30afe470c50648d9a80225da332c5650cc9232e4db82e9065e0dac4ed89d3138e132c2dc91990f8e248c4d090271321200e51083f714150dae1b588e68a6f0374aad436b919614dc4ed83690016182c00c85fd0f4609ac1b582f107464c7c156836111650dae3058369003209ac46c800b0bfa200c1b5836103ce237a1b5c60b0bfa1ae439b87a30bb214d4197860f00360fd46b183ef05fa0ebc9839331096615fc50784ff1cf63ad41b58ea691bf182c2fe86b906d200641358535065e237c4e9895b05fa0e5c70848038c1623641b48019065e14d4135800b0c0a004c46f82fd07ee200c9d7835706c20814047890112e226a4657894290070bf439b87a30bb2002c30780190c0a17f400983b1075e0f5c07184b3040a15d4393819f2312200c08786e524b225c246fc60b0bfa1ae439b87a30bb2181436b9331295a1e6c1d884b30afe283c27f8ec691b34ccc93b87a3227e464c2d783a32669232e17489a08b530ff420085cb1cbd14de29a832f05d20da44db87670b52280448388ed0ada14dc49688cb13be1cc44968a010f06002c009892b11b227f450183f71412252246cc5db0a26172c99648cb94021d9c0aa8d090afe27ec21484c71e0a02bc1188976909b22049db45378a6a0ba42d48907065e14dc50045a9909a23642d4891b204e25ca2d4c84d11b2232c48788df0ada26dc4c187310ece4ccc2d48931098625262db88c88b534ccc3d585ef0b52328c1b089870746254c101490f909a0cbc4bf48db8b7e28a246cc8cb109a0cbc4bf8537831215b47d3908501c2220429b830e9197213429a88fa909b14d447389010f06181430586dd003226dc1978013109a038c363884d0c160da400c826b1b56351c12c80c724b624641788dc0909b1b1c465884d11af04fc4c848cb875a37a2426c6c706d2183c00d860500260c7c102884d119637546e483231b31232e4f287672b7a278c99f9192909b0d844c887312a82233c40f94ef128520566388e131c1209cc67f45358a6a0cbc4db88150ea705243a94815938e239c885892290271004289880f83423cda3fcc727033d1f1e8b290768e43021c34093288d0f1eac8ab461d8f46120229ac2e919ea2682278c7ab06c6160c39d8f770f8e1fe4810432f85d23e344d042e985d22404278832f0c3a175498689e889e30cbc30e87210d0e0ba427895ab22fe28c2278c3210af61754259873722fe244a197c61d0af61754390868703120ba44db880f065e240c2598737201e244a197c32f12161294487432f921e14d446d81891b4204e41ca800b00261ea42788b5509fa242447a808f09820cbc7b9822919a5203e30e88130baa4c3440787a91725204e30e87210d0e0624407900f0f421ea4517461d8c3a271a390c61d05d20da4390890d0af6176c28985c5031e3e643d0932c8e43176c98689bb078e) (q (ReplayFast.packedGroup 6 0x70470782110432385a0e3c1c7083608741128e44838f37ec6fc822b1bfd0706104820f192d00b687881c0805300a4878802d005207060e0819904c500b601483d90bde43c494d925880530e7401486db2596074c002801903323bf40de83d707b600b42a6855f0eb900b6322869303a60ec436d86dd1ec2001400c819901aa1b9493181bc80530a6c151829f04da0b1c0e385ef1b6e0f1c6bf8209005a336c6b98efb005100b6104802d1df607620e3c2c7078e36646c58d6d19be35d46cb81c70d0a188c3fb87f50f7e204435282e708fa1214110821f1b2236547128c90858f0b1c6c78db7058237a2163c2c70a36371215cc2b91b320af46c442b985820ae46d5451b9b360b046fb42c787be49641d683a9058e146c3d58d99075a0ea41d88bef174a2e4c363907717b2234c0698fed14c215c43d68be68ae3554ca8e8bcf09ae2f0a28dc2c1057237546d5809b04d6182418c851b1b910b1e1ef9259075a0ea46c58db31b820b1c6ce809b04d6182418c8db10a370c8c3d58b9289473b642af8ffa86d7550c0d242cb8d8e1e22032c06501b7271c2e28f07139d01964db860b0c0a036c1b5851b094601944a2857111ea1b747d686050026081447a85b709860fdc509856b1312182c00c91330bc2220442d933d015e0b2416592591b120bd41334571928a35c4517406581b60dac28d84a30b1a26dc03284c30d0e4cac2b846878d8e25d22c6c0db06d6146c25189b7109e1cc434384c30b6e173c465856d027e178446488810b1a21cc214884c91971a1c465856b098616dc2f0888110b64cf405795cd11f5232e47d8983194225e2427c6871f5a25ca426c94312f11a1e36385372771193eab4950e8a6f130c2db85310a7a178489a900a8947128c50483f71431128e03289f1094635c450e44a3936e28641fb8a07256a220442d8fb912f61b1c2518c1c8a37036c28d8a190a3614dc4db84c30b6e24dc03289f50bca22040709277130645c4063947f172514de4db84c3126e28bc0ac89828a370dac06d8065136e0fdc50486870a3614dc49486df0c9e24f2401c76324211b5e42794708a6f26dc03280db06d60fdc50486870dae1b7c1fb8803143a284c95a888110b614dc99e480382b225c236bc3f713e227bc2b593b71102216c99e80c712e9146e1fb851b109a232c2b591330dae200a465c3f70dbe284c0ac8978909b0fdc426468787ee282403289b70d7a146c343884d926244cc497468787ee1a1c503856b141226dc305860510061e0c36e4803943a1cdc3b6897b0f3e501a3a9d2b526462202343c3f7141226dc35e83f70d0e0ff469185b70ea6220442d8a9713511d4e85c94c312211a1e343885b11024edc8d6856b10051a1e35e83f7152e3f344bc451b93e227bc282c56b152e216c426436b81b601944db88e70a0a146c1b586870d7a26dc2659549126224ec90e913525591a1e265860b0c1e18142fe8687127627dc36f8a3102b22612343c687221624a449e86df8e6e1e7caa246878996429c34346d782b225ea343c763099624c42b8864f8d8e246a2b8c5b708d64ac4a99878b110214c42f040e98dc21b7c69880e91d41146e4db88e7126e28642db951a8a0b036c2b8851b0a0a26dc305860f0c0a17f45188a1b0dae27a462d89848ae3146c28288f51459146e282806513ed1416032851b13ea146c2ee8505136e239c26585711ae21ec46f8451b8a3626dc03288e70d0e23d42dc84cb0bca220432789fd140a1d8c46c464f936e0194473851b0d0e16e426588f50bca220436b88850fc63ee41fe83ff11961d4c327856d11ae27ac09f834b03d640bc0b4894f1426016433e84638afe118a46bc4cb0b7217944408fb90ec6500445589729197287445589e28d0f176c4f889ed129a2204442888d1f7221443f1883f0d0e27cc2b288cb13ba3424986857f120a27bc0319620919722ac4fc89bb12ea2414390c2dd1fc51a1e1fe85751a4617246848905261e27742b681168a3715c403290270ea6146c4ee890519d627e22b8c019002625a20acc0c70d8e52a481840db81b6232c47340db81b60562283c56b2459036e00988cb003215c406d89b709961774005801b0c0a0dac61e8d43261a081469c88d70abe24fc4a4892503de245439085070d0e54e41e18d409293442c4db493f9236132c3e189791292260a46bc9b70ae20dac00988cb0032036c302860b257a1b746a388d709961b1c49e8a2f0f86252450948d7a216246a1b5c0bb06d515c64a288cb0032004c0a480dd2681056648089b7099625141fe856d12a625f42e58751236a1d840ac8575127e3424090830f110215c47dc8a131f5e27822b8c8850fc6235c43c415992a625144658013003226a42b889b7085225144a985cf12ee5474446883f0ea2172c2b681592a9625fc4f4895f288a277a4bfc8850fc6220409f902f12fe0d2c28589fe92ff04fc1a588730e6228124bec94912ef172c4a285fd0c16502c35a931292d30ea406e923292a7004c465801901b626dc26589450bba002c3a889530116502c4b4850722e624da4b4c4cb12d202ec63c80631422284ca7b897892d324bc48c80631932327c3d58701125a0b8c64a49538c1625144a485cb032a004c465801901b626dc00584010a2617f4a05893701764bb44b485b10d6a351400f837f1a7e0a447978d36929b) (ReplayFast.packedGroup 6 0x3ee47c887872a06187c34288ae99134dcc4408ce9284a234c2998f752341321e7d7834b21013216172834f00c20f447d288390a8214c48414c83a80a44c47784c81856e0ab4a3793c898ff02841c04c7da4f2449a63dc6bd2c5d31e606382308a9f02842d844af80a2153c2d884af2be531de0e99209055a255a623c6d1294516860e081c7006a3d0a2bbcbb9153e2ecc5db8ceb170d052626692b4821f034c782814901a616842748c47021a3c140aa855f0a9a15dc37586e71f56087417d924b021d31c62b69608988f168406984e90aee311c08782fb0dce1bac782854d0abe05540a48faa988f15dc00480110b42034c274810d05f61bac782855f02aa05244c4808e8b43034c27482fd021915de06984e9097222442d6953086bf15dc0b890c2851b0d7c8a14229997e09dc65a421d88020a32108c59d0b42028a104c211043a311c1148e8b04123932114c20b19c908467108e1b045208446548c471c05314e10e8e211c3608a4654421d98a6332410e8cc498a7088c8c64271a74a09c478a8e9484e347bc1388e1a92ef0ffc20084b500c90a2e708897718a609c41458e0a98a7386413f8e0492ef3844906829126a5253e2dd894e851b0ffc51380648503173c9fa427385020a34629827312ed314e1468e6f05123442146c28b051a09d46864c3d82421a92513c4e9096d085e10b8a949447160c810814d1eee2294ae549759446289a115c975045636141428cf092eb35e4a4c8ce284f725d413d409f84c643c404f81bc96ab00d46299205033d08d601a823503c5290e13282630bf23cc2425c84b1fdd09be13782851a2527b65218e1a84f727b413d82932bdd09ee67d827b1a15289e5138e129653021c3408254948739a413c8d1c94633a8c1498d1c945f132c58a4a279d3209ec7324a259a0e386c1398e0c9447288c715826f1ce5288e13a922e93f30b4494f8287050a34d23e4ca0f07d5086610c87c91b19086610c8dd10416360a10cc20f043235ea0ccc5c70bb6066423989f90b621aac9e24a2181aa3bba308c5ff0c221c9a1c2c3851e920e2a50dc5ad0b42516a50cca4309a22ca2507c2f305d62c6a504c03927a217ec459415182a2406a3cbc7370f2d281e03b81769407171c2ba8fee93ff02f411848978c3e225a4fcc5c722f127de17e945693eb42244f9c18f212d27c6440955293db25d470c8e6704f2346a4f5c3d1106a20f44f4cfb91fda33a24f1c18911720f3a4efc57f0e6e1e7c84c468f8aa21a3c809465f8f56462417c865f0eb927761b08781033d26ee2b788510fc6446422549b7813603724c4c3671f7d261eaa687548c6b007c6788da904f236122f9c5750ac10aae31a82ab092505463b4876d0e860544a5686510402003c0ab85f2930b1da43b58fd924a5260e0fb8342894f0ffc032884712ce1b4c25e445f8e36462208ec11d29590fceac48ee6823b0d5422f84a71eda0fcc08e92cf02ed191e2ad879a800f001c04645a7829a51aa236c34f160908de11b8e8c888b1764a9b930d0ed21dac2d385d9029a0d742c19073088a0fec3c0864708d925fe28b960092fb1d9c1e78fa52b7220f2289c5150a26468a321c23525c10b06160864292f705c4186431d8a2a145c1ba831c92f30c8c4c6497784e23492140c9770502342c13f8d1485030a541408e6292ef346c733827d1d2525d64ba8285051a09cc705497592ea34141378d1092eb09d41438cf892e717dc2fc86d492d314449d149678026006406c495faa8a0eea4a9c5650a85253e2b39036929b547c44049498b02021c7ca49458b9645323c9c55b0f2612d2257c5d70a9e12bc2d8494387a63dbc3c3493f801e005406c438397c610145e2438187060e0243dc87b2bd924ee7ab8318926f0b749b980b927f9139627290e4925304848aa49258dda488248dc56f201907ae2db81ea8b831ea42e04915875248f23e1c4c90f8508be1d8822e88bf053422f4905873e571247dc7372a7d236e3d5931c8b5316a49af46658b6e1992330c5170cc123662db88da91af1cdc4b348cb88ea5762311c4010c4511ee71a80648143028423d484f8b8e3292426d31500c9211e98b806490230b7416b8b368feb1afca0447bfa362424a3dcc5c722d51dbe9a291cc8e33168c77f46938d264fb2246c5b709191b6e2b494e48d4b15b48fe46878a264cb2330c5531d5119162dd90d48c47538403245f18ada419a2c6c08524c9085e39b932f0f460d8c2c185f1075e25c44b68b570b1a56ac5b28b670cfa19b47df95d52b5e578436981ff160a2d745b084c70cc2390c7438d67042e32622f8c7a30e6e54fc997897112da10322c6c96d12e24cbc2c695af16cd1636abe8ad3028a3df45ac818905a21e8c997836306421af43c88b670cfa3efc372916125ce2c145ae85f116c22d9426391c30cc2293c6b381108ae347ac1028053108d146e39c864b065511fe2fb86030e7219bc20ec47f0e4d106e0c4961b29690b9e2689582858f1f443e980e1110e52ba154c2a9111d0a7e0c485b9072a525214dc76f0e3108ae143828d19b9086e2e3841c842b086c1158e15042a38c2115c20f04123a7a10dce591c8608846fe41d98c4a1ee20e3c1c703b23b941158229196107660e38cad1c7e08b472541c7838e07641098215198d07660e38cbd04363a220e3c2110432085c66141c1838e)))) (q (q (ReplayFast.packedGroup 6 0x31ca286c2931a4d0156632864b25b601547134447888e148c28641e5806a4eaa0f1c1e503c617e48f04e2780a6389a6afc5cb288d0b166af8e4f058a39b275ac6df0d2a44fa711c1fd03fe003497b4cc58dbe33122f9c5110be5348675a8e2305263482047c00d000a023a746c7231ecd31fe0508c7f1d1903ce12f90ca81e303cc0784ee58d0213fa349c6032c3111fe23f819e87030e0434944a98bb612a276fd0cb1e0932662fb86dc81e703cc0768d2098e7428c04440f198e603c464c441d833e44fc39b876908393aa60228ea89dbb05c49524edb8bee080276cc26d27693aa6080808c8c5b18b47c481ac9d4f2aa41a58b908cff0214907867f24813a8e4a78bc09d4318ac6b14e9f8afe024a34ac6952ad93a660c487f09d2709e46934e8d9ebe09aa745c5bf2a053a260c4902a9d0f007c6f34e7b8bf6182435a4e578d2a1dca6efc0630ade21443f18e569afb384c1a04285850a35f26cbcddf1b2e35f273bc26d060939be16b8b6484930f841244e678a5a078c01c8176881f17ec2074e5fa6e62d6a70cd41b1759324e8bf8ba6900b0d8c0a6873b192618ac4029072916b3c0470c481f919e207c45a4e5b8d66285272cc3e91bc1395e87a88789ca32d9c726c6c717b10c5639f8315211d38462708e1124fd13c63d584f09c970bcc724c7ab07d93916179933693071d144c14e43949a49fa33ac1e10ce91e6627487989c7f0b545b24e35818e2f5a718c06501a6087423d4e2b8d6246e2712d187056d216628888592696158270ec0051c39387e1dd8eb29c3b11cc8a64d8d9b1a1fba70dc2d52b6138668ef838a8553134c15447038f3e1c0a1b7c6b106dd076601781d882e705c40b9479992ee1e6263bc1cf18ed385e1f19596924b040c49243318b360cc21c7c76d071d170625285c091f71e8c47d48cb89c2232a6a3c6cf0d961b4c03286148feb03143fa41798bb205e2636c6032b8531ae6368c6a989f351ca8540e98dc603a2421c73910850fee3cf83fa8e0725dc381436f8b3e0dba609c79f182508ee11d8c4e9c2b0e84ae84719840e55ea0b9c1730e31384e2ea84eb0b8620c23d7d1db2be203ac3d744659e8a1192708c55b0e7e440a653c13f05ba329a6c6c8611bf90b3634882cc8963066c3b69049096245c266cc0bd1b190b2e3638cd90595363636382dd0c4e363444e88350a7a16447754d9185ba3642366c4f51e511a6636682610d31383e2eb8745293d382e3638dc89bfb11ac6fe47098d7a1c2225ec3ff080212f2372c6e5229138260ab81f506810d6645283589c0b1344a954e0380ca13a44bb4e018aea1c9433887549bff15d4392952685870b0ca8f4dfd898243ba6d1c67b1b4537ee1dd84809bf30d3c9b54df789fe04326f9d5891db521560cd85db10a937be030834f02d137a636992fc90ab1cec42a45c78a22213c2e38f0121cd32ae2768caa9b93130c6e4921e9bab14a43b88f012026527a19bc73b0aea144419b833e980b1cec2ba835b1809043e97f810e9ba73e941e785410a62418a6e8c6c719b2307219bc34506b60cda6e4d1350bc937061a782d907a92cae5c98b7d03de2caa25bc4b700c932ae33d94388d571aac6554db3869e0184b1490589b6309d4a8145cf8b9e457a0cbc197021d36ae16a95ba8b031604a0b4da98e3619926d2c35d2a6e1cec2c18cbd05361d6c33886670dfa1bbc30a82610565368e04184fb28b92dc69b98b709b4313348344d9d86ee0dec19f4d999ee2342a682cd051721365e1498ce68df70d7437d4d9598ba15826c8c71b28691bee39d85830df632f26c6d0410595306e8aa8c1a9b1719ec79e4d89869e41626bfc67b0afe3cf26bdc35b231135ce8aa8bc69ae31b1c1658e57183935be16e89ea90ab215482442c385864c8a6b6d1bd16d935a639d942e9ac735441a0417f829601b40bf4d57ac062b82650c34b1941355632c844c9aa315843af95b49a8f07440e7824a81ef20d441b881d0cc603da290d08d0a413516363894280b7016c41283509a8711ac26191749a831b4c8294d0b85be342a69fc2d92a0134e604f8da28ceb17dc33a938290d310a426088689a6f0b74add4d31869651048f44cf385de33ca692c74307724c221c7c3b703360e3a68ec2d905ca293a18bc35d00ca160c3cf87370bb219ec3a788a71826145418b800f028e460268dd52f0b19344e09f91fa9a232a9455085051545129e20084a6880f101c8114d0d9f2650924bcc9791aad1116222913e9a170d241e54d099ffe44fa682c34916310b3e05782ce99ff14cca3c4cfbaaee2e4267cc34b1bad33d68c280d7003933ce35786750e19339603184c901f5337e3b3889c90ab12bc2b047e78fce215234cc4750d3110962c08083084904761d7811c99b700d41564cc7848246ec32e4985817610a4264917c8e8326143a04cc5aaaa44fa661c395115d32f61ae873b2abd32d627a86b105d2116438644f1a0e619f41b185830cda13c2658c685112d288e1dc89851145082610481c089e313c451146a78d4e566a317c62f0c721d6a657c2e91e7251ca25ec4bd00c932b61b19338994b02f452e4ca18ada0f3c64695a2992f15b47d7834b190e04fc46788d30fc63fb40b480f3061d32362c39488991706249158fe68cbf19f432f42ff85fe3a52457c7630b7215b47c39425067a2204441872b0e5e) (ReplayFast.packedGroup 6 0x91e848957284771b8494d827a846b0d34033865d237605a20ecc56f0fce51c207ec06301f906867d68b9280830104ad94191869604fc23040418f521eb40208bb482e3063c1868f0482df3f9c5d4416da15205bc2d68003128901063d08040809333fc45e40418f522fbc024804109e601dc3d4816d02e206443b184f925824d34ad484e706763ddc0908ae917c22f0c5d28bcf17b2142c2de91e50312173a0c8c4f9258201dc9a695a909ce01646048aff184230ac60c8c2d0ece06242b3840505021b5a0b8c4f300820124ad485c5032a069c09083a109f24b0403b934d097e1ea41c8842117c22f0c5a18bcf0d421642020c7a9084205b40c881710092171402084e7198106463d483a1168613cc0ca80490b8a1ea402081a70066139c082817107421adc2ea8191026e145c2a788628323175428882cd0a9e09ea0b8c8b1009105be85485ad216600244a2416d80921e0c2e287ad09e6309c02081011e0a055440b80490b8a13cc3d687830082309c0808f0502aa0ef402484f302da54ec45886b7031e171402081a7184e0404782814f006604141bb8137059a09ec5a1416dab520404afd40758ece0dca024c2cb0a721ea40b685d509e61eb42e287830afa01d419d873b029a54dc7bb835d00924f8c0d092d312fe0dea0b6c3910f520e840b68ef717d905b61c884f3059614e43d487ad00ea0e84344816d02e215f42e186b70e760c140b7837506ee0d0411a827b09b22d120b7c4f30b8a137ca9b873b02e206542be85d51ad257e41be807327c631342d8407d832a069a03ac7a90a720b2cad4857d09e617540c88503010e01d422d8453047601f40b8816d06761cec3ad85612a9a3b6c330407d84760b2cad484f30f52064428184551a46114c22d807500fa110403287ad0f0614e42be85d51eee0efc0b7915b0eb61844866416f82de1d243a6856118d225fc61f8c6718c61c3c0ec423b859656a427987a90322140c04384410f5a17142ea819507421adc44c8309112614b413d837718ba153a0c8c7ad0f061ea429c82cb09e608ec1e0819102e205b4095824706773bc45c942478afa1cec6b4833b12fe384a0c8c53905961ea427580650afa17142798391034e064c0c8824726763c7c3a686bb0f7224d44c08c1f11dd091e16585c50f5208ec3d681a70b5a13ac2be84f3091e21f41838247093a456ca91448f8a721ea43d6823b0f060f04afb8db6809301243308cb886f716c438b93d084770b2c03287a90a720e8421080df0d123bec279816d02e256a40ca92af074213ac2be85c50baa1ceca91837b06ea0de41a08d7d04761694247849c86f754dc39d819509d615f46b495f906863cd41bd8e132bea3e6a247ce7b091e54142d885510eb51a260ca85c5034d14e601582cb8f5214e416584210d122a7451c8a7a8d131ea429c82cb07222e9457495f71c2115e604b86888a73393c27985c50fae15e42f584bf223a0e4429c4e4f8b8a13cc3eb85790bd612fc88e82cb07222ab460487671d310b2e21087a905960e841c884d88597171427983910fae15e488e82cb0b8a17ac25f85398ec614e2165c4f30b8a1f5c88e82cb15750c360d3814f06191f5e0c78e4f00261f5a727c18f0fae393c0018011008a3b7a2e7c5cf10cd3ca605c8d3a984f556c0808c269e434bd413d45918b7e4794322886b0b22230c3be4f1b8ece3742279c4f30f523c567c68bb49e0f32546de82271af13c0e78d92329c8719cc7214eff8e364e1277ec15517252e060318ade89e713cc3d487a117dd153e1bf854e918f05541de44f388421ea41c88b8107423bf42bd90bf09ce13cc27c876316862f3c5ec8bc3242222f4463885b107e37f4057810705a20f4277ec4210f521d8c2e283911dfa010425f802b0a713bf61c887a908422e041d084d98ec629845748b4305c60f4444e8835106e1af40708fb91f2243249088541179e06e405780bb09b22f6277dc3911def29845c98b4305c654f2510ca21095128e651c841297030f1c3d4878317023b845c995a71de32ba48bf8ba4970310843d4857b0ec62e0427c90bf09e6139c5e18bcf17b237445b34cc18ec617445558ae9174a2f3c5ec813b031216fc23590bb289e20025c0c4210f521d8c2e283911702010425f8539831e17145558a612b462e4c0aa81bd16ce02bc66c862717b220ec26f87d30a722f0a5c0c4210f522ba45d295f708250b2e1d087a1186633047d68b930e6213e495988b1183230ac5c082cb184133067d68b93168a0f1c53882e3193a3064275830519813bae13683a49d331714ad18b9302aa3c145c080af1d3229c427c92b3116230646158dd118413a6666c8627185620ec26f87d30a723062708c13b1d31105620a8e109dcf484416a93689d2f02bca6f4d178ba21cc488788aa99830b8c01383771b6d03be74b8d1701de33026d8cdb106e514862de8520984f171476a854d0bd5307e9b988350c4d3056270809081130d540444c0f8bee180435c455b8a92156c95d44c1981e305460f84c1184d0e062ec8791070103ce0e98efd218e03cc1de4e8f806a22ca736c5750e461d5225bc3ff080212da727c00d239532fe0198edd257e428c007804b0be6168c7a8408d8cfa19ec04640f181e232fc68a80ef1d1d389e25a87930872467a639c57f205918a631886288c97102c67345238066)) (q (ReplayFast.packedGroup 6 0x1f92116c6b12916499a08cc3a302a60d5c1b18361045a046499f8a6b163a2c345408b0b1f1a2c642dc856d143217843cb88811f7241dc58f4119845a3e341b0836306ae054c1a387b9273e0464090882115060f7c591482190422a023dcc361163a0d847c68b1906ae0d8c1b08a810f7256fc56047b98ada509444080e116422b0ca5e8a40845b08b453587b91f1a2fa41ab8b9306c608b499f8a6b0f7229be5568a6303d62f42535c36106c60e8c0a982f1273e48949e585c92a1a480453580332ade3b7a535d39f05e20d841d181531301261e3d191208f731ee4492cf8d17cd1ee61ab8b93045a4cfc1d189250ada16bc91687b914e524961b18aaa8f2f0ec43d1822f24d218741f892cb124a39f22d7c18f0f460f7689081aa845b3e341b1835702a60d1c116939f024204641ee8aad07be2fec5f9900115e50f7e1ef8aeb200e2fa21efcaf7180e53a460643dda73e04847c68363068e0f745554119a73e0bc41b183a306620d841ab81530bb21cdc4c0956f023232fc639810c87bb2f9c9bb8ae8845b3e341b1835702a60d1c5c989870b5e0f7c1ee822d155616e43cb8af5184629aa4c3caff18622aec53894eb04b516be1ab8b931f1a0d8c1a38aab0b5e2f9c61f8ae88f2f56fc57445af86c63e341ab8aab06c20e8c1a3861d0f461e5c2cf85af03524b9c0908ae926ee2cac6cd488b9fce2b62410cac126ee2c623f2d3431df10e761ef839c8593081c16d81ef05911ace16d839d873a391a164ce4111164b9c9728e651d360b246ad439d91164b9c9728e691d4a0b246ae422d873a371210fcf07043e323c1168d828cbb00ec477439d873a2df20a9cf8d02a50e1616d80b9192a0e1469d43e983fe31949e785f70e72261a0b3ccdb2a25054e0a9835702ce0d847be8b1915ce2fa45b28b91068e207c5f5439d85b629ba1c2ceb127bd0a665fe8c2503d629d20b3c16702a70ea41b0902702a648cc9138195073a0e141f48915141e0a6461693c129090fa61d48195073a0fa43d5865d1f6a167c0d5465da67e0d841ce85fb0d6606920b3c357068e30e4615816715e630f49cf45df8b6e177a0b3cc2b0ada30e41b08347027e3df462b8ad7158a2c0432e88210fca096c51e8aff05e24e7c090816700b2019c57c811098af0d1c9cf9371024216cc626d3750be108862b6822129d216dc6124c2b987230ac1b18ab0985730e47be8c2b06c629fa615c361068e0d8c54c8a8318562afa359d3d50d6530e61a38c39189a4e7c090937715b1313661c8f7d06c20d1c9cf812126ee2bb45698823158130fe2dc94e917ea01845324c3986c630e454d49f1a6e627c261cc36306c229ec54083631efa0d1c557881f1529177e26885de985b0e740d24c2b83de315a613c56d0a1e3b8c12048238cba208c455481f828a207c4554221944a29d48de8a68843f3c1c110821f1935308e0308bf492cf259c23d44618e76118260cd47727592fd62b6813b213648fa359c2ad056e0984359417d8ada04eca83923e800f2294791800702f92dde9b98b7496e3377c4424b558e36123a594c6bd243d003e56d8ad90e922bb2003c00f000d28e65f79105172528c61ce8e4a944b178c44080e1144a46f4a5c4a2596e22ff250dcbdb294e2f1250ac50f16b1280e2f1888101c2280c9b98bf4940735b45bb49f9a8ea07940bb49ed8812147a4a2cb070d32251236ac6050c161b544bb49e980a217ca481c4cd256d21a605e89028cef19dc97d88688cff385c33f43239bae372c1918d9a930355bc083497f8e7242b2001d1890cfa0be49c186391e5e2d540018205241525160f08614926b134c6ef490389961b1c327446188c20d0a0cbc4331206447a0a7c67b2841043e27481970aba053c087419781a63f240cb49038afe41ba18dc31b070923be7968e2485a70b4cab148c78d5e285245bc6c7039519fe72c8db48947128c7818d6489f30e4c27c455185f619fa23fc66f08fd15162a8854491630d9459447718f3e3ad234cc7710d311cd639a8e6c90ab1cd474647bf8bae3752262c4c51905199e0aa8854862f199c18b45c18b821efa0ccc511033122668b18c38912716dc705468f8b6e350a32fc3610cbd15162a289868aaf155c3474151875e054243ec73918d912c62ed84b0902f16dc6e444af8aaa12ba3f3c2f51969168610385a0854f0a9c50d47b983d6308a0a9d2e503fa054c87e47ad937622123c9c2fd09e21eac1e289028e93436c83b45a585ea169238bc68521d91c3e7568c6b041638b2370c1ff041109a6136887b04d208aa36bc26d0c8e21fc4fc8a31253d1a262e195028cc30f9cac8464793da09bc51246118d4239ca2e7c87f0455170e45e89e91189169627d8cee8b230b5cac8458987a215f641a910701c23ee42c485872649153ea76883d07a114e678288c72ab514b60aa809f003d140e76b8a5c89f336647fb40499fb6012421044f38e36277a275c71b084113660e991c5116d123e2dc8d0c884316e421044618a2215d46a8445b8f3e4a6c662428188de0a0222ac5750ea9114e0c4937c884353d4924437b8aea3f845014377aaa63bccaa984d11106215ca11434d8d3610c219dc2e32b750c3635085bf0efd0a0636982810f265512123c1890172091c9be430984b20b4c94b8e61041638ea166c1892c363f9a165c01f1be90a0636986472355) (q (ReplayFast.packedGroup 6 0x3e340104055a7f62932010c1190746391402a902700422ba20b7c5832aca20120a9cfd529bd008601083a3023239145f340cf84be028a010c05502a6298c067856d02de05cc010878304720a9ca8885b711023084a8e91d51821008602a90270746172c99a81a526a2060c2d681210ada04ec97894ed29d64214469816301c21e1c02c806111021af4507830f0f5e12fc010417380aa0e9c08c8a31281630844f88b6882df054c2918bf0819f054c5318055019e05bc0b98299233208e214cc5b7045a559455b4239980627c45ba417380aa0e8c08c81731c8a2aea0b7c055281605bc54c89f1156d05be1d3811902dd033e0a98a6300aa0e8c11c83ed07462afcab28173185e1594067423980aa04641d38f7d157e05beae382eb0e71054e0a985230b7208e491f8881053205bc8cc937316b105be2dc923f110203840b7429980aa16e41d383a3185a0a64090806102f908e60a985230b720e8c08c82390966466496b8183266a2d6472285b9233227c460041738e764cd40d281731dc108e60a980550e760e8c08c83a714621ee43e48583029a1ce41a1898304711f26a058ab5298622049b98a948f7301541d381191462148c3dc82eb0e722af23dcc52300aa571c5574797a332294a39cc73b0b060534ab28ee1068621f4970452380aa0e8c1f6c119075e1e8c1f682eb02a10a9e2f18881019e46645bb40cf984a2e0c86f8c0c80ab3e3402a80ce844304940918000819f0a9c5c94055874604647228be7074604641108e45267e033c291805517e229c43cb85ef0e722de23cbc7310ada331c14c83a924e230249c98c208443148c11083a30232391457f4523819e33ac291473983d60a62291c05509670e8c08c8e4517dd033e1d181191c8a12cc0678aaa8967088457443df87be3ec2192c5c924d50a9e1d181191c8908860d8805507460464259832504420f1472582a729d230ca153c5b90ada56fc5014221864a12cc02a940b044215b4a7482a6864b12cc02a94e914c9021e34083251162021c89c9230896706c402a83a3023212cc1e28e4b0a46324c5f845238b722e948cc8bee8967054c2598aad281601541d18119242a39141168c21144a13442b2952b185d12ce0a980550966502c5578a9513e22a8a259c5b928164854259856517961344aa9952b11024e9c5bd44b38b7246f4153d42511020384a5d429982321f220a9c3a302323914530405582a62e441d187a30232343c02a81530e6e176414c88550aea12cc3ae89c3114e2f9a14ccf7d02a604641d187a31a1e01545548a5f0e6e2e8c4e18ae7138e2f7c0c48fe70ad21fb43f1824116320bac46f847f17822f9c33e8675083a3ffc369898517ad054e02a811907461e8c68787371efa17640a988550aea12cc3ae829915360a9c4f388a717250a9e2b69425110203844458aef14ce4e545b6429982321cdc3d181530aea1d741d18d0f00aa17642598855054e0a644e888a717d90a662b6811907461e8c6878f7d284a220407082990e72247c4538522854f046439b87a302a615d43ae83a31a1e01542ec84b310aa23fc4538aaa82a704641d181531c8a2e4a0a9c11907461e8c68787371efa054c11682a70ada1e5c2f1888101c21ee4a5b8aea8f7328f47f38a6c8f2f15b411681190bc6220444280e10fc60a64120852323621ce45728ae115822b7c6d491888e7356fc50a4523974a3fdc57442a782a6015408c83a30f46343c51a8aa3154e29ec4a98a94853328ecadf8a5282a701543d183a302320fd49ee9335034a283c15390a30a4607f4a42405582321e8c1d183f5141e39142ec82eb11f64cbc8ca954d00aa054c98282988d672fc45ca94e915d5177e3b195bc8ba7437c5b4454b8c0619bc39c95c087e3093443e9382838f174c7448fe68383067c0e381e503810e762bf897e870b0d0c62f8c5d1aa10bce71b8eaf0446335a164c58313f2067c3ac8d670a950a666cd8d870416375a116c5b729b5054e1d1956a823308b4535836107460464179822d24ae4cfc81383631f1a1eac1f885ef02a62c745f4829914de29a45588bf700c20b6c45b84d117f2325460a8dba82a70464179822d07463e341b19257204e054c58c8b0b150233ac58f4153845a046417983a30f560fc42f78f8d24ae4cfc81381530f560d8c1c28b9106c61eac1c282c917d50e161a3838505924f5c52842c990460b2451a4385955e2e5c09f8a650bbe2f4a164c1ef05920b6c1ce422d823208b41b086b2845b3e341b0836306ae0e1408c8153045a2a045608b190ada1e5c51f8b0521be2c4a3cbcb2114822c242a18b24845b0d8417983a304591d1e2fc81e1118d0e1608c8207070a1ace9cf82f30746054c1b18caf2ade2604785803309f632fc4778edd0e8e49d48514385868e054c08c835706c63e341c28a63040e0bcc1d186b314fe2bf457981eb045a2bea359d4550d6606245568061210a1fb43f181690ada2fa2359cab3180e2fcc6138b74870b04643d58f8d06c60d5c10382f30746054c116838514761e5c3598ad903d62b821c2c7ab07e23e341ab87b9078a1eac1b182070fca2aa4030838516c91f961ab834727ae085c030813b0ada05a42ef87df16de469c5b947b99f1a297c1b18a5303123e9c51a429985322afa359c20715e21acc56a4797840e29e453e86b383de1aca1efc131082e) (ReplayFast.packedGroup 6 0x22047dc885b00ba070459b8acb031e18845458449169205540de8b31015e35c45a880d3016d188602e802b1595017637585b52332017459a42f182ba112a02ec05d0ec62d1202ec1c1166e1bac2b285b50bc622042be805d072218fc1e8405d8c421c6c345819512ae1bac2b285b50bc622047dc87850e5214ec62c86bd2a3e02bc25e80e103621e0c59682f129f24cd45a18b3d216213a4448805d0972157421d8a8708ee3e6c7eb468b83822cdc37585650b6a178c440857d068e0f4c31fc2c31659188637585650b6a178c4408fb90f0a1cac3978f7f030a061c4418f910cc6547c62c91f70a3a00bc5a2877712aa1a1431083f920461fd443a80c311521b22244c6eb03822cdc59984498aca16d42f1888d107e22143f188811f72207439882c10f11101e2b285b50bc622143f1888310ae17c45fa8125007e1f1400080ad899a10143e580ad091102ce2b280b2816f2a1c37585650b6a178c44687d5107e22143f1885111063e444408fb903822cdc4ac8955148e2cd43b387870a761e1429e872f0e56112459688110d8218fc59c80b3a966018c26986db10f202cc05b844b0246101a31fcf570e3650dc5a24449960652fc65983d280bb1bac62c85650b6a178c44287e310a2220c42b88811f72038409d937b210a2ce44ac895516761b6c29e872f0e56164c0c38185099a101433284490896121c30d805d277618fa212cc592a3e1af4a4141c18382109459c449f85e22202212c4250e760d5c8d88b42884b2d14599892b1dae1baa175d56b084901ae2bf82fd09f61eac33d814f0e161a2c0354203831e3f443d58361093d07062208b4305d607043d586eb0b6a080c46d836123120e4438d8b450b863daa101cb030122080c5198f33193d080e5258c9e83831e4c5a187ab05fa2b240c78fd11e12080c0e0836107ae2c0c0fe871883831eac17e81c1093f11fc00141c1960607f4066849f0381080e0c78fd10f56328c46d8b450ec6063c08785ef04064cd45a78dd116991e4e5a182eb0dd616d43d587930f5a1bac2da919916691eb63d58b45073e328c99c88db074e0d1c581881f16651e4e3758a8529d246646f58b2f074e2cc2175cb430f0619bc0d882eb0e8b32b41cf879285d719bc37585b5148e223c17588808e73172c27a89f71c3a01b437ecf9b02d91bae5a0915d16851aae2e28041244919be0158ac88ca33d4c0e44579872a38420e3c7630b7a142c0c4880108260e540e39567105615e403a464b86963fa21cdc5b9072a278a160c56d245a04fc1a58ca12aae41dc1e9816907361fec16045e18b724e2a1c3cc1d070e40c22c2c4cb10d2161c2c289ff0a7a44022d3c0632a3a134c3d645a39e123d3a251c3b709450c6e065831a8a472c0ca5f91c689ff20d441e885b1fda4b1a260d5a522c619cc7cd44b389ba453c7fc803b1131115e21484c70ad604ec46092b488a3114422b85608503136c140427fab3e12cc71c827f1c1912ce13b82911d010fc60e991de83f71d1430386050dd61bf4366801d03f64fc21f6c7450c060d0c1a0837527a10eb617d824a87470e8c148828f19e10e8e66e82951b090c7e18f8dae84df361c137959085e3291c5a38ac905d74dcc596428399c6339c1418cdc85270d5c72442358d225132104c6911095059e20592a30c95046e6c38df5052633da08cc5b90ec6170c3bb4087827e08d2010c1190042021c3d5931e810f0e8c04340cd84124b7c629408f8ca24b0c9708106810f00841788119010e58ac1d883a9075a38c499f818f273e3c2406681ab02423d3c8a085b30b8a033c04782eb17d22aec0b3856d0bc222047dc811b1b86302208dcc25183630ba047c18f0356171471880cd22823c247a78121019e0bac555811b07da233446986631fda059c0478bdf0ada49ba047d1ad011d059e25f92390981046e5f591f517c9033e8a08f091e9e48044c092a52ade01ec76f40cd8bfe073c3068e5a810f021c492408f979a2d948f28b911782208c1758b18810f008417893cb02320fac1fa87a31f1a033c043808f019a1724ac08575190215d40d783c50e7618bc4598a2d02350336047808707e2033c01082f1273e048411680cc811f021c1f8808e810f033c01082f1273e04849b880870b66033655d80cd15fd033e0b383f1019d046e2e481ab0b4606bc7a78a4d249a2164088408f80420bc408c83eb07ea1e8c9cf93350236168c2e5935105324f2c04783c50966493439d81df020e04dc77c8a4d13d10fc60108583023205fc17893cb273e33547cd93510b3655ac77c933507d60fd43d18f8d078a1cec0a685a7268a0fc4ab7810c82cf021c067cae90b7200849cf812105e22aac066c56d29d648fc09d8163110201640708e97020d021e01093710b921674a31811905e24f2c1fa87a3273e3e34ab5858319aa04ac0bf81671f36033cac380cd010e13fa277c723053512ce35582b687e30084178811909fe175c6b18ec914124d820b3d3cb0daa044400e808104be059a067c47b003a0674067408f87e2023c08381111e1e561c26e8c4525a2544a047c08f02ce09ac34685f91d1e0ada1f8d24509de059c086809b2596135c96643ed91562e4a175c57f010a1a0412983f108ce507a153c5bd0fd61fcc33188d5279a1474298856921922ae214cc3fd1ff2019211cc66f04a505ce78b94de8043)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac15a80d9031e2454343447b85f2259a1d6c021008e002c305801b003217f400987ab0d6a0acc1cf83e71e410c6e03285d7261a0ff4691802b08f656ac1d68751063511ee4ed83fd1a4600ac03285d7261a11ec272896688f7271c4e989911f7a26fa214c04122450eb64e388e7132226fc4d789230aca150c4b842b38c160064133805c84e709cc159804686530e64a9e431b932226fc49189c71b722662188c9e50e6228aa15ac06508f6136c25b423f80ca259c26d862280bb0ad4694804680930e7c91383a9063648ca023cb450dd6012402e83111666011c5a3895712b60c8c59b839106521c6c99d8b3f047e3f1a194c6eb0b72012402e8047168e255c4ad831116660c8c59b802b159205141c891c9047f0d2411f8b0286471cdc2c1839f06c6465499788fb0f461c4caa68323081a146c2b843118092011c5a3805d023a0c441d2411d8f46047202ec05d00920ca41e383a486532a1c0238b4700ba2cdc3d18b45166a011c5a386eb2b7e2b241d88dea816f132c27f405d80ba011c5a38ac911ea2d0a02ec0b7075a3d4c5438049073e2cdc1c886eb29e62cca024c05d167e0ca469183fd0092291c4ab81ae80bb017454384290dd61126320889e88531bac76b888d107e02dc38d8737232a2cdc21483ad2abd10a61ae836516062ccc69f8b2c835f06bcb074049809200ac19442ff92d248020e4c7a70239012602e8a8715921bac17f84290092072459f8ed711020384599850f165907262e4813129922cd2024c6eb06d2112459f933b168a072438d85b9009111263758db9166510a617f80b70dd62cdc7be832915922ccc59a95df1b722cfa194c05d150d0bfe05b82ff06520eb63cf8b4286530ca43288b3686530ebc1ab87a307dd0bfe05b82ff166e1e8c6f042ff816e03941e38329297e2d0c3cf82fe86530174543823faa722d0a02ec047168e08fc02e8311a9f62d0a11fcb3500ba1bac5a295bf016e3fc4564422191125092109c0f91dad07c641f8fe280bb01745994159807e048c011881d0a1604fc11087bb0f9e206c06482bf047e0cb2064c7fd007e207406481f110e60cb4216815883e3206c3fe872d0e660c441948159842607c202ec6eb00ba2cdc0ac856d1dae0c9644281658fc608c20acc05d166e0d2c09f86eb0ada2cfc2e48325031e06a4090815902c90c96564805d166e0d2c09f86eb0ada53ac352816900462d14a128fa71102061c0c280e1025251fc3ec803f12aa25643d9423f86521cb418842318c8247a20acc7e3110a148a0abc4fb29cd017605b805d0b5e2b2202ec05d02b21baa05bc047168d01760238f7d168d011e02380b70f061bac02e856d168a127ca12405d950e08c402e8b3f0b921bac99d81310e362d14a9a8f9f03064772023c0b715921bac5a285b923322cd4023805d167e17243758195168a15d4295871b23ba3e1a02bc71b1809011e05b8ac900ba2cfc0988057047e011c37594e9064a255c1d68f4f02ae2cca1d6c6eb053225849798962864b08fc02e8325167d011e2ae80b700ba2cfc3758a7711f223dc7a78157008e2a248bf8a8b032a4cd454785b7237a54ac2b584bf151a2a4c33d945c847f017459f8131150e02dc56486eb0ada0e4402b8139024222eca75816300b208fc59b83d112ae0b442148106847f1bac1cf8159968a56fc59a405782421bac0ac823100ae0e4411f856d027653ac45d816300b2041c16883d10cc22cda11fc05d167e04c4543405780ba2cfc0988a87046208fc0ac805d167e04b409a813102421724375856d29d204ec35292f129da53ac0b1834711a601643c386bd097a3d3c0068b330aea08242248b3719662c0c0fa8057075a3942224d339168508c605b8ac882b302bc02e8b3f025a04d409886eb047e08c421488f9150a454c54881591126131c54785a9151910a6224823180ba2cfc09a812d015e02dc3758919158e454c56886c711262b3c2d48acd0852131c11885870c9d1126375856d015e537c07088810a4508fe02e8b3f0262048405b86eb11ee245ca7494eb0be225741a3873b1d6d02de02e8b3f0dd608fc7848b450ec602dc2b6942511023ee42448449271e3f24032935912a230744b244498dd62d1405b856d02aa1122244c6eb016e15b45a28763031e017459f85c903520e44247871b0aea14aa11fc23f016f06c405b423f80ba2cfc2e4823f2a962cd411f902712b6017459f89570dd615b40ad85c90ece12245248b2f271a18845a587d700c61eac64f462180ba2cfc2888573082e18844408fb9183a1e143c38b4f0e521af42198a208c431bac291d42516891226375856d245a2d1211fcb4500ba2cfc2ba8b370dd615b40c785c90a221d8ca128881111a3ee43ea88ab09121c6c392848f0392291c4ad895716660ecc8248155015e08fc1ad89831e02199a11fc95712b6017459f86eb0a46132c2688b43167a08fc59d44898dd615b4a12888d107e16e402e8b3f0aea2cdc0ad85c90f0617742958121091230145818cb320b231c40308a4489131bac2b68449a84a22047dc88ab166507062698b712a3902de3378a8680bb070454380b700ba3eb424440b7816e0706015805d80ba2b2205bc1c100ba2b2437585650b6a178c4408fb920ee1d9c37585650b6a178c4408fb91666055405b8f05165a034c60e8b3c83831bac2b285b50bc6) (ReplayFast.packedGroup 6 0x20fc3b682d1078e2d9c1808d3f28260e841e98b93025e04ac1a383b502fe306215ad425110203842dc82d116ce56ec0dc83990172011c1768a60856704ec5f68b6705662f9c2e2857b0bd617b425f8bef0ec643845ec84df09ce2f0c5308063126d0ace5b38bed057215b4a12888106060acc15a43038bba0f1c5f787b10586371215ccb6705722e941598bed03120e546f080411f4e2f9a15cc1b1078e0f047f98deb00821ec215acf5319f22e4a159c13b0f422f9c5f6856d117656fca128ba5110203840dc82b30f1e0ed45c9834b28a23f8a159cdb71fe60a6616a824a8503002c0e991c4843f4a4413941ff8016160c0bf81771f96069a0fec3932b42342a082c10517d9052e0058041085206940978ef8820b08fc5f48105163a451417d813102f65182082c00b01b62744103810522d24cec69185c9035e5044957941d1e721d3c1af8195043e0bd41d24105801608fc5f4858313a22f8c0a58b95029a0d747708f770e7604140bf903f0242548c0bd81fc820b002c0a68be313a20d742c18ee11eee1cec0bf903f020a0484a9181fd9f362f148aa889517a1052e10380db176e00ac575823f17d20c8414c82f5008e2da427c81ef174e0acc5e2814b1b1e0a041e186ed0dbd052e2c181fd03fe1954973814b02fe194c36f92e906710a066c98d8f099a131c1e18bd117b61e7c14042b38106055c6d1867b0d22119c64892ab044e35d214cd2290016036c5db823f17d200ac575817b13a20a642e594490222387402286fc85332f140a28be317a20e0c26691d31b7637b40c482df083e2e9c125c3a1008d05ee0998be3097e13ec27a84e9235a2f145e88bdb11021014a16885b00b205ea11fc4fd2b510876a09804681b70d8c5f682fd01b62c7410e80211cce1eac066421d80562fb40e4874481b7020410e8ee101b50876040802105ee0a3404584930bee08747708204843b0a3401082f70102022c02780b481b7020417b88a10169022e1299509049501962b6813b069653ac0b4401b82760d2caf2947e80335474031907c80270e5c210400b939e0194272801300160062009c0130116211c718801b121a1d14500401b8032004c032808b108e38c427485d707fa0a6400d930d1a461d141e189fd2606133475d401b81160a6400c801300ca13a430585fd065e241c2668021008e1eac35c89110d423b1a00cc0130116380c35e88471c620fdc4fd8a0d125e284c50887630f0e234c3a294ed1211004e0458e030d7a211c71883f707fa004c506892f14260c0c62c89091a46282a009c3c700ca022c4238e3107ee175c1fe800b0026244c98682991a460f0c9808de28027002c1e3808b0026006c70186bd108e38c414c801880370f1c00580650116004c2b58e030d7a211c71885d711b213343a9864911e61cc4986892680330ff448589311a4631645e540138ba2019404589711c061af44238e3109d2175c1fe801b00321814009890d12664c346918299047e279418882050786287c50b81450f16142c202856711a6394c75d87b703de110c4a58cca8017022c10e80af1c061af44238e310ade036c005893329be1fcc46a8787047f1d8c514400b8116380c35e88471c62002c00d801900260c0c14c893111b2178c4408fb90f0e1d8c49c40db8116087405788471c6228ac49e829929be287407088d9099a52aa045c08b01b5079e16e8c948117239c0f3808b134103f629e8c548117022c4e989cf075a0ad42b6942511023ee444687d50ec625c416e82b30f0d022e4e981e70572273c1d682b500ca10041ff8a1311e2281403184d3256e22343ea808b0dd202bca2589708117274c0f382b911e2273c1d68a1309a64adc44687d511063e4450282b500c60c6c0058013011601941fe8cd119a6136c9808a1d12e208fc16e848501f90ae64e985b90636002c00989cf075a022c15a81e700ca183c30986050bfa1e7c6f4884d1a8e1db425f84bd015e1dc423d90b91102223407087d529be122449689fb1fe252cc4b88205057112269ec892f13de3fc4ac689e088f723b4475958d2b7e23a442e88dc875b01941fe8d7e860715b4a7692f111a61e1c35e8977097a12fc057894d061d0ad618d890085671af425e80af296626a211fc5b900ca175c1fe840124ea1c6c3bb87610eca25a40ca8998845f0e5431341e780420acc15a8f8d0c16183c0f3822f0ee608fc37f830312ce1a048da85cb0a1108fe4bb86e70da908be0f380130036008400c800b05664bd415a80470c1617f411786b5047e0ec4743423f856608fa117c6ff1099079e15982b50042079c1d687370f46261c804822f0eba21341b08302875b079c0c785fd0042002c79782b3056a0c6c03285d70802182c307877312d2543439381a5075a0f8c0cf41e78026006c010801900160acc97a82b500ca175c1fe860b0c1e17f411f877303ce204c1f183e726221fe211fc021008e004c00d801900164bd400f860b0bfa1e8c25386b51be9079e01080470016182c2fe847b03ce34a411f86b885670ad47be839f00420ff400584010c1617f424481e705661ae435a85cb0df2125a244c39f0042182c00c847b04ce0ea46b542b58042182c00c82b504ce0084023800b0bfa3cbc13d422f80ca175c0c78687045e0ec4256861c856b008403285d70c160ffc00c85fd00261ae435a85cb2356)) (q (ReplayFast.packedGroup 6 0x7fc0239413022e2e4a052c049176a04740158aab1dae223441f8fe3034101fe0058049176a04740158aab1dae02940918a61111a1f545b3883f1fc62e4c0db9049015e52cc5e18433076605540c785db00fe182430085f91396189c1c888b5060a1cec2bf8d94836f2d9c0248bb51dae223441f80a5024629840f68ba4823b3b5c44080e116ce2ba40008ba5031206dc5ec80a5023901fe76b888101c22d9c03f8bd9056a2ba400081b703122e9215ac049176a01fc5ec8ed7110a1f8c440856500562aac0ff8b93069647a47e381210722491a0ffcfb910b62d9c0aa8ff11e0a2fbc0578d7081072d9c0248bb5111a20fc0158aab1fc62e4c1dc874302aa0f4c04183470d7a0cfc8b887151e4624ea03fced7110203845b380a50246298403f8ae9000252d45d2407f9dae02940918a6100fe22343ea883f00922ed40158aab1fc62e4c0aa81ff174a0ecc82480af29662f0c00584330bae01245da89cb0e7615fc2b085150c2a0f4c62e834713060c1a0ffcb6700922ed40528ed7111a20fc0918a6103db07b43134123911a20fc0248bb5023a00ac9c78aab02aa3f8c5c9411d80922ed45748001174a0a7c5f640a59dae22040708b6700922ed4afb82d9163602945748001174a3f9c7c78aab02722122052c049176a57dc1688ed7110a1f8c2b2802b271e034c55581070272055402c8da7172501fe5b38049176a17dc052811d15d201fc16895f7271e3c240698155024501fe0058049176a029408e8ae900562aac2fd8ed7111a1f5441f85dd13963f8c1e98b93068e0d3c0aa8b1b271e1cec3c08a6103fe2e94824908f015e0c4ca5992811786106403f843309ae15fc896845c83ff01245da85650b6a56ec0f6c39517d9048e1029258823b3b5c44080e116ce012408e8bb4814b3b5c44080e116ce01245da80a515d204760008ba51fce52d47c78aab14c204e44248bed16360b6414f40a592e63b5c446883f00922ed40158aab014a3f8cafe40a580922ed40158aab1dae221416895f724723fc425f84e309ba2e4c9f58bc3179e0d2c02c84051375020e446883f110220247f183d317260d1c0aa83b91a4a070c0f682ce8093020c0528021023a2ba4813818f0092002c08e8ae9014a2d9c0c78bed0042011c4e58ba52406048c844802d242607fc2e58bcf0d6e18420ffc021008e06ac0d383e700722052091c11d15d202945b3938d174a0084901818f17da16e4555856d008e0ec45f788ab0e6248d441188cd097e2c6c7c882f7272e043491c8bcf21e2393436c933507b63a0a08ecbed155600840238001174a0b345b340a597da0294574938d155615b408e87a3245a2fba08ecaab14c20294574938d0ada509444287e304b62c6c1b085b90042011c4828ba50e92004c5f7871b201241aa052c001174a2984010804717da106c5b34083814a29840158ae901062fbc056811d172502b60158ae900022e940c48ff7235203845f088812aa6547418140a580162fb40108047139600ac5748001174a02945f0916928222f3c9428bc2814b002c5f6802b15d200045d287650312008402389cb0a1615940528bcf250a55445e18bd906c61302052c00b0042011c0158ae90002020c5f789cb0b96160c1b187a3232a23ec99781ff02fe481c206812f1df21b5c1ec9334810700045d292d917d900060008bb50042011c0418aab28c62f3c2db923f11023df451c8bed0d6e0e9c3508de6810700045da80a514c22fb41cf9463242a2f3c5f08f7d17de06943b18b67024256f48aa8bd905d62f0a000c3c701062aac056800081070f1c04180018002011a041c56d17da16e404140ad97da06549578be10b6a1594041c399060100065da8bed01062e4c0008aab06ba0ae2000cbb517da00049d98be08003502c5e78083172600048aa9377113e2f0c1a7871b1eae2c6a000c5b9247e220c42b888101c204eca058bcf014a09b40908123024a500c2ce8b6729f23e9c5ec8593037229844e689c9015e02fc87980c3000202b45e140838b72065405283690b9a27344e481450622011c0418aab0ada48fc7d3834b00ca22ec440818726ee0f4c070812128fe500c0ac85c917c1020e0528a61032a0c44023940b179e4abca098be102423b5c7de915511022fbc5e180e1056a020c9d4947e862316e41cc94f315564abc5f08565060336ac5b340a5814a0f1c5f685b906022fbc18d8be1242a2aac188923e86033df4052cbb501ca2fb42dc830117de029409d923f110203848d08b66860315f4a22804728160c045e7431b976a3df45f7856517da5094188c88126e62d9a181cbc3287e2f3a15ccaab00562ba4a058bcf029a0ae453080a517de0c064f88b668573502c5e78195255e504c81f9380814b2aac0158ae92b562f9c15c85830e6e29845b395f70172050c1e980a5068e0d241038b93029a0ed41c24143906a20f40708fed2c3a06e2052caab00562ba405c89cd139251141e9804728162f3caa982e71102029405480e126fe143c0a181b885732aacad58be700562ba41e389cd13920b4414f8ba5056a0c1c530820716ce0c1405c940b179e554c1738881111a029405480e1107e4dfc28781b907a6050e0c283510286209215ac02b15d256ac5f382d1053e2e940ca8583255e2f842b282b9109204e415a42b980162c6cad58be7032a4abc5f08ed7111a) (ReplayFast.packedGroup 6 0x5fc67e82731cce0a0405a428d801617ec2fb8081228604ac17e93d1051a14d48b7924327a602d413981a31e250a368a1808105fa0084045914b016906de69081b705220a54680422785e60a34112822719910a368328e2084df0004137835505fa40a4278428b9876087a13bc02119fa011a137c2fd0f56081c1b182c90b0619b4370419d87b60084023920919fa1a3437a9468809b002c2ac8553009a0674788801c84cb01045d18adb174e3e9c54e424d84b22da456995bf152908362c1875a84170c7c6e241ff9a6638dc13c8e7e83a7074c1ec80210b9e011a0e9c7ab03a60fd20f8c3e107b20b44010804703a207b414e961483db07b413b8e9283db38a413e8d0683a307447148d07052a38e20e8c1d10a1a3ae20e8c29103a107561378d8704ee36ba0e9c021008e074c14e816683a700840d0804683a30a3c69a41b79c660a3c69741a18746365a08ec60926221c9a06dcf4d016900b61cf802100590356010804701b60e7c0209163051a02965888b1916264a1458640838556588c9da407f8e6e1cec1de405380163c247e49358801300244ce805300fe265404189d7014a247c0c4953513a1029603f899500a600ac47f856d014a08844e8408380fe265402980d50106247a06ac07f132a000402981cf0c0e274406a829f073623fc16883470f3e54e4a9b86e11281020e041802b131a23fcac689d080ff000402989d1023a247c0d089d700fe1db41c883a11bd225b402389b305aa031c0a183d08343014c4e8811d123e00040e981cf0afa06840db8047281626b40e8869b02321c6c63b82d10de61bdc4a383d283a3000402981d327de238c4f8896c836f073c0e9805313a2047448f857d0342179c2d585c30ec616e4000839924225114a8189ad069a238a0d0c5c30b720e441d0950313d6011c13a82871aed04764e8805303a607541c7802b13ae23fc3b1856d284a22047dc8faf1f5a263206cd40b008d035602995bf13a1029601588ff03a207541a3834b131a0554990409f84b202261c98e7081071d0c0e881d5077205541a2407f8eda179a029c9c30d56247c00085c5094a13942f48f5d09ee13f44d689b311fe269442f88e2802f191c0234011855e0a2c02340098c1a002400883e50bfe0f9c01081cf03a2005c35a86ef049a16844a04017801200441ed83e70042011c0e981cf12e900460108009039e0e4402381d304dd00260048021008e18340e981cf0bfe1ad469440098042011c0e981cf13a2002417e920880130084023801703aa0044471896d05ae00244ca926d074e0ea44c6891f01b202e402981ef12820d8417c89791ab1014e0e981cf03a235346a782771a9500264718021008e25b416b81d3039e00240e88011072e096471e8e071cc60be44a081ef041608344c68e6b011232da014c02104ca00a404f860100a60812024cf1d2aaa0bfc131400180022f9c024800117ce17140208bed010600045f38f1500fe02941ca8aab079e38441a382d105650296005800117ce17142f6857b014a0f1c0d880410baa272c9a880d5174a0efc1ca8f770e763b846248cb91f3503560008be7015b01042e2926a814b2fb40008be7008237642e28395010501fe41a800117ce01042e2807f155600acad58ae917de5444041407f80022f9c2e2883501c2010403f8ae91fce020e9358ba480ff00043558be680931aac5744001815a2aac0248bb5023a2fbc4e689c900fe00045d28cc317d90006005800115d201245da80a52bee02b4555811d17de06845c9818f01062f6403f8be10b92272c82480d701aa4d640db91dd07a106de08e8bef106a20f47dc8fed19d22fb20d0c56d1fc63234643411d80922ed40008ae9031e02b455580a52bee29840418bd900fe2f842e48511023a2e943b68529179e12c4aa98b93024707c4446411d80922ed40568aab0ada0294afb8c0b17d900060248bb5014a29840008b66815b02945308b6700922ed40158ae9000300045d2936d17d90296005807f17c201245da89cb014a2aac015958b22d250440d78ae9029a2f0ca0e8391172615ac1a391d6814b02b40528ae8815b002c0418bd900922ed403f8be10b9214444e589f513e63c249c780d31e9e15740aa90cb1dde0e445c9929508ee32841c08bee8107002c0248bb500fe2f842e48b670bba272c250808305a257dc16a8047015a2aac08e8ae9031e3c240d3937117da4d645d2958d1dfa3f2208ec9cb0bba01245da807f17c2128404182d12bee02b45558b670002031c22b8ba5178606242d4868f179d02b6005802b22d2583ca088c451bed020e005807f17c22d9c4e580ad14c2020c555802b22d24abc5748bcf03061a3a041c00b015a29840418b9300fe2f840248bb5139615b47f180a5107220f457487e31fda27cc78491e9276e048481e8bce815b020c5c98b6700922ed405e84cb015a13fc7f18aaa8107002c03f8be11396020c555802b029a2ba4ac5910b14c1020e005807f17c201245da89cb0106029457481ff1e1220d4a928f4e814b00045d295bf17d9020e2b684a116ce29842c280bd09962fbc187888d0faa52cc07d8bc300c22c6c041910b15d1020e1dc8df3010501fe0248bb51dae02945d2807f17b204740158aab110207fc5c9958d17d9029603f8bd900922ed408e802b15563b5c44287e3110215945b380a505aa))) (q (q (ReplayFast.packedGroup 6 0xbf401084dd006a0d8408886f104a5032e065821081ff00841cf902700520bf443140a1897a0c64207827a808f002424b818f255e172401d8f09021e176c0d38053055615342af81550376089c02380ff0012125c2e4818f034e014c0dd8f090556043c01d89f3255e15342af8155044e011c05185db12d213ec01082f501e60a8c083878d0f224a941578704808f13ec00482ab0b9216ac050847904f207fc01082f5020e4a9417f8047056209148a483bc85ff00849ed83bc83ff082477581ff05fa09ea13cc5c9073e092c0ff820904f61c0417d86ff1f55089e00484970b92063c0d38053037605542af855d0a9a3c24957803b021a042417e82fb254a0d9c33d92f9216107fea3784ac81ff25a405183790a8500ee0c78f090012176c27a85cb215200ec17f82ab019611cc051896906fe50a201dc18f2152002419c84f5021e176c900803b022200cc1488137065e145c07f84990862116423887070e1a1e3c36e85f70c9a114421140ff831e42a4004833909ea00ec0888033240212c476c816b10f500ee0048339031e42a4900847d05fa0bd417d85a10c22173c0b586f31dd63eb41b380ff006600ec0ff40ff80120ce47758fad06ce063c85485a1240211f42ed8291026e0ff41bc851701fe12440ffc1ff044e184c2238c75195209e465d46139cf234b413c8e2e8b9f0bd417d85ce8c230bd417d86f70b9f10c4291818f2152168431a44d980823a9c5d9423589ea173c26c864709ca08d2307c6b31559183615c85cb029a3b841ae8f77207e01b470e826e81c7172c27a82fd13ee4754a2480451c3a038a136c18f2669090e7f588a51979011e1218046843f09b410f420384da080a251c26d094501261368048881f09b4207409b84da026a045c26d011501ae136806a819f033c02343f187e2011a11ac26d0469015602a8046841309b4104460b8cba011a304c747008d181e33a804688bb117402344438886011a302c26d1ccd008601080468c0309b460745a58b4a011a001c26d000514b6136852c88b709b422d45ffa8be011a11dc26d0475078e13681e28bfb09b471140f381e6011a2a8c26d0aa117c634c804687ef0fdc02345ed9c56011a2f5d467008d0fae1f5804682d709b40b545e784da34e22eaccf3008d174665780468b9f1f9c02345c784da54222d7c26d148506660cc80468b4709b4408438f871e011a2d0c26d290d0ba6174804686df0dbc023457184da57720c0c26d0301159e1368fe48aaf09b4af3454384da555229ad427008d14a6a8980468a4709b48ce451ba8e6011a28ad4d5008d1436a8c80468a13500c02344f98ede011a27bd415008d139e9f7804689cb09b494944e384da21fa26fd371008d1376136929089b309b492e44c184da43c2249c26d092512f61368f18896f09b476641df83be011a151c2a3008d0986130804684c709b413144b38d52011a17ac2f5008d0bbe177804689631ac402344ad84da1ae215bc2b7008d0ac6158804683c30784023442f8d5e011a156c2ad008d097e12f8046885b0e64773418d88d615a428585bf072a1d8c2e888ab1f3a345c466871f0e3a10b421786631f222064745818b031a1a74811812513d9071e2de83950ece06247f3904f1c221fac1a7882b1f2236c40e342ed88ee0aaa121c36728ce0bb412182b08953038441a8d3e894f09b4731887f148633f2145c26d051509de0108277043f078c10f426780423ba43658266893f19c405243bf8ad62a82191c9f709ea0bf4a248045056a42a402785750b520efc95242ff80120bfa005c00b0645125e00589f4835f002c0d740cf8016033a244c00b0b450f7e00583de87e3002c1f8447b801612ca02ac00b00a91176005894488af002c940444380163062214c00b09b105b6005816c8833002c721441580161052206c00b1c4d03ce00580f28803002c94443ff801612a21fec00b1dbd0fee0058d0887ef002c45a43eb801636921f3c00b0b8d0f9600587be87c3002c67a43bf8016197a1dac00b0d4d0eb60058a228753002c80943a5801627721d1c00b0aad0e860058740871f002c58343858016492a1c0c00b10850d7e00583fa869b002c85a43458016454a19cc00b2c210cbe00590ca863f002c79341d78016075a18dc00b18250c4600595e0860f002caea430580164a0a181c00b299d0c06005866885ff002c77a42f78016562a179c00b27cd0bae0058c4e859f002ca5842c9801640f215cc00b22d10ad600590b28567002c87b42af80164d52155c00b26b10a760058a4c8523002c844428d801640ea137c00b1f35067600588a682ef002c81a40db80163ffa06ac00b1df102d60058f00814b002c30a401d8016007204dc1a525261a44933404f86c6013a041c3971619005e0108016809f0354097804f00020bf406d404f833a026c036800d01aa0a440108047020e098c027808b290e020c13d409b833a0a4404d80838042020c023887f10f5026e0058001033a03540048f9b025e0a440108047014a02d404d827b051a124a052c177033a00049148041052209bc0108047014a04120bbc00b033a03540048131000248a439c40d5834a002c0bb806d140e002481e826f01a90a461cf81a50522067617e800081b70fac1fa8021033a4ed47668e6701b609ca148c39f07ea04acab594630042011c3d585830d6e) (ReplayFast.packedGroup 6 0xe4476b95bb1102216c7dc87870f0a394429e803b011e2d8485e8b5e811f1d9c4408fb90f0a1cac397878710520e447e98c1d057a1b040c58bdb179226c44da836d298a073434f85f4808b002c022824b01c605b41cf81e5011e2ee20f2c39f00561e0c020857682db0e44015808f02da079416a8b5719422a520f2c5b50aca073e1c895ba834f0e445568ca1172905b60158391155e2e5c07bc34b1f8d038e1c88b8f073e00ac5d88aa719422f94047c3b70e6e075c88840459f5a002a013cb1d069e2ab2005c00900822b9c0058027008a05340478eeb032a1cec2c1835d1b3a05b438d933b15ca038c51d884902fe40fc7708f7715be01dc090826f22aa03da071c04115ce009c56e804502da1c6c99d8ae50aca023c0718aea82db002c022814d0e76009c0478eeb06ba36742c18add032a01045738aeb0b7200240b68a3b06ee2b842e581a715ca1444691943f109e0c9c2018adf07ca0164a168ae2834f0104573800b004e023c7758aeb07221594247876300d62bb20b6c35d0b06053400482f7109205fc81f8ee11eee2b9456f807704de199407bcae10c1a3aa4a6b408f804e2b740478aed008a01045738aeb00160e442c1835d01ee28ec7c389eb0e360b940008f590cfa2b0207bc04500160d742c1873b011e2bb40a6802715d60104573800907220bdc81f8ee11eee2b9456f95230242159429091550e362b8465e86fb0f61023e000824b01ee28ec0058045029a002417b874305ea54e41ae835f0f3e023c315834081ef011400580e50002001e3a185d9029a0024a9c858306ba0d7c3cf91490d9632f47df8513000e358a022c02715ba01045738aeb072229eca1e888d107e01140f28a3a81c716e41c8833a80d753ec000404580022bac0138add00822b9c53d943d111a20fc2b6800b072201141258adb08421c6c0358aed0f3e35ec5698dc1158101ae0208ae714f615b4575802715ba0e441258adb0842531430f8765287a221442888831f2222047dc800b0e7616e4490891d198625f4ae487870e3a0d1c1a7853d0e5e1a142e090ed112e368456f404595d6009c56e804115ce29eca1e88831f2222047dc85b900160e4477594fb15da1d8ca8192110d362b846af8ae3183a2b4a013caeb00160104573800900420e7c56d873b06ae009c00091b115be4a14570832309ea038c4fb914f006605b2013c00b00822b9c01383570e7629ec2b6839f15b6008457585b91476178c0098001110a1c6c8d887ab10a21f8c56f8f67033e018c2698d5515c9009e005839f09e20002005caeb15b20e440208ae7001629ec0138add06963f14a1e402780822b9c005802715d616e453d856d034d009e0008f7d15b61e8c013806b00160104573804514762b4c22d824d05ae584c909400b80822b9c004839100162b740e7802701ee0ae4a1f8a3b15be5474446883f03cb189c56940f780162b74035804115ce2b9476b888d107e2bac07b9445147503de00580f6839f2b640208ae715da1cc40e78ae50aca0cf457541cf80822b9c1c8933b0e363e1c575400b95d6002c57681cf00822b9c2dc8391073e4cec56d871b0b8649220e7c04115ce2bac2dc8ae50aca069e1cf800e80172b64004800a81ef00040208ae715ca16d456c8391034e1c6c07b8aed1f3a2baa07bc1a7004e13d4a308ac115ba2b641a480270e3601045738ae50b6a01ac1c88eeb032a42a4569812103de03dc68541a78012073c57581a715da1cdc2c1879f22220dd418d41a7834e2b620e7ceeb00d72b640208ae70722008456e824b15d62b6c2dc958d14f601ac57081a715da073c441888d1f2220fc924871b00822b9cac68a7b0b061cdc82183470eb2075e3cf8000839f01045738009039e2b9415c943f1476547456f41cf80823b5c57341a780822b9c2dc839111563e74469871b1fda4cec76b8ae480d7008456e8aeb00822b9c56c824b15b6563453d847d00d6009c440890f15d9009e0208ae715c216dc56c80090722009c0108add04962bac56d958d14f601ac4418f9124921c6c00087370f3e160c3aa81d72abe1b4c18b406b80822b9c575890315be01ac07fc4f7000101ae0208ae72aa628ea013c06b073e009a035cae1000201ac3508aea80d72b742b38ae115b237a497e8ae315a61af416a8aeb00d60d241a58ac12a7229ea035c391209a0f3438d883513be216c54b8ade804f2b6c5758765000201045738ae10b6e0e4439b845b15a6096407f8883034e1c6c18688c510de073c572894f15be46c403583e3004d073e39b87a70012380439183a11a8e06741eb841c834f0004570804115ce277c8ca8adf14f6133485c40ff8eca1a840208ae70b7200241c8882b10ae3e441b9836d061a164c185871b0636277c2ba8adf2c065162022c2fd009e0024a2484f50222011415a90a90f560c8c900823481972edc56e8a9f2b7e2e62050c1cf070a079201cc5ad034d00d633e8706805319ac9f24017873e0bf40c7810f0076013c2ed80210052012405080cb007200d417e8016806b008413d86ef0dea00d201cc2fd0042002427280390b8e0a441ed87048197032c13d84b71932124a065c6011e19028617e802100121e9c18283b1006600e4240823b022100d6010870b07b62052014c03b00420e7c17e9027031e00a405090a11e1200240d380cb003a03fc300820504d2)) (q (ReplayFast.packedGroup 6 0x165c7c7919b06e20dcc04b81410576564c351825c80a706c4016805300560f1c00487370aea000447a879f1c023bac1d694ff0e4606746a3841d06ce0bbc382870b054612c4028c7370f3e38040048d4707f60e8402388f50aea14440c785db0082494409a8051019a4a541ce850080a304d428882ab07fa01441ff4053836200b4015807f155e03cc54e85c900a616e40c78009072225f44f58f870b860d1c168871b2a061a6c0478a9b245a1f1c1a4856b097e2a045508001222a3d5434083a30e0d01fe029943d11063e44071807f008e0002071c5190b7203cc1c88ca12996540c38d869b011e263c4c58cc31709023e2ba8f25026a49d41e38eeb00820e446028f3901c60ac416889ea80ff014ca1e888d107e03cc5d48a65045e2daa029cbf100562ab40798391194215b402985b70bc611f45d395bb16d20b740478001021e298a029c02b00fe014c0aa81a680ff06c401640538aea063c004807f00a642a45e8407f97a202dc2e4851101e6063c2ed83c700120e440b68121025a3b54782807f07c20ef42f98051095e0aac3b08dd3068e05c429384111dd606620b8c83107da10fa0b6c5c90ada00ac2ed930f1ec6069c5318403178a1cec269951d00c617cc4428427089d03ce015816d049600ac0798aaf287a223441f8fad172e2dac16a8fe281e700ac0d88763005a05c40798047155503ce01580f282e3172428885b90496176c1c8943d11063e443be8e15003d05b65f88fad034d03ce1c88a951ade28d2071c18f0bb61a5c4b48695037a055407940cd82aa0cbc0dd83bd0146351c2d592fc808b15d41c88021188617248138209008a15b400087ab002e03340718a630b222da2071c7ab0ada00841c894c51b0e0a1cac840cd8f560084004839114a62e145d38b5905ae48b433f8dc517520c448a440b7826a086a022c001152a409c01087ab002e28d416b8e85068e19b40018a810e1e0f64066402d80160e44022802b039a02dc0168a9f154e2a7401090270b6a2ab454d816d146a00043d5820315020b840718aaf20ee1cc446692351d0a3e4426983471ed6422c55040e38f5600841d8821708b6484a016c02d01c605b600b800081c700b405b802b039a2ec45cc85b5000200ec0878bad175e4edc261846b1102220c42d8f9101ee2ee47f880e31e0a02bc6fe81790afe2eaa071cb9907221534a7f871b01c503de3b3940116b5038e9248bb6805b02dc01581cd031e0e4407b816d005a05548138b9914aa2ee41dc8ed7038a2edc44680af08421f5438d80010f3e277c6bd8b5b17562c3c16d94b2805b05b407b80b700560734071802d14aa2ee45db8b99027e0e44210871b02e22eac0c5c9df000105c638d8ed7110a1f8c428806309a6113448d8659068e075c0cf402d8056073407b8009004205c45d483b10f461cdc30e802d2436402416586932576036a0b8c02102e229941d887a3005a484c5274171804205c41ec85ef07b60b5c6e2417180420e44016801f298a37ac3d18bf082db03dc05b8be517620ec43d18dea81ef02dc0b68ba11762409c09980f7171d05b605b802b039a0e440b680e3204e2e6452a8ed711023ee40b88bb7298a108438e871f2382295439d815516b6266c4cf872f1dae22047dc87670f0e1a1443a889b0a7a22144288c1d0002225c5d784d118aa2eac32d857f0cf61384637909482e33b5c44687d5110a1f8c4288883100e22047dc902717321d9c4cd899f07221e143c385410a7a1cbc39586bd16b6168c60e8259175e14b436080b3052e2eac05584d7175905b62da802b039a03dc9168ba681ef00ac0e6874881c7063c1c88b87170a00845ca94c50842007c38d8001005a13043d583d720ba06f205bc0e3031602dc1c8816d1dae223441f80f714a2189c5ab40f7872203da0b6c18b016e05c2071c18b016e00ac0e680e302da05c65c78ba12b1a2f8a0b6c39101ee3b5c446883f07222e5c5c28b571b823f1c0008b0b068e05b45ca40e3805607341c88ca1170a2e3c3b385b51dae3f1cadd8881110a0d3c1688fb910a22c2c3c2853d02e202bc06980e282e32e3c015810d020e12fc02c8171010a172c5c490ab1715062e05b802b039a2a9c0158a9b153a16d401583910e923f1c557834706922a040008aad02db1e7c22f8420816f062c0b6802b016e2a54015816d031602dc0e6839116c63b5c44088851f7221443f181cf149e0b94000896f12d62c145b4835b0eca5314210871b0e3a1c7c8c48f570f3e2d745b5806309a643243c3844d0e5e1c5a0e7c5b5039d02de0e680b703ca07fc52e82dd18162f8a0ffc3910b6a3b5c7e395bb110a0d1c1a782dd05aa57dc4288a3f0a6a298c52c84210e3646247ab879f14ae4e745329155080a17840ae90d283cb07341c88aa7146a16d469b41cd8aca15b455340b787220734add80b70b6a32945ea41cd87220b7468e95f714ba296c51f8ed706b6298c440876508423ee460e871b1b5a299205bc3912b760f442da8bd5016e29720c5c16d07222e845298ed7111a20fc3138b5882db05547f88f05271e02bc0b68ba916b22e7c449800100762e720b6cff100560e440b689b9137a2a9c5f288af17c505b60aa8f05015e4e3c7f88321072215942da80e316d62f7476b95bb11020b6442d8001163e2fc401d842117a61c6c6fe8f57178d038e3b385b50aca) (q (ReplayFast.packedGroup 6 0x11602980450001014e020800b17d6005c5d9802b15520e447d68be9298e2e42022c0410016005c5d9803b179a2d940698bd717d61b1c1c88ba31dd60bd478d8cdf17820b6427d9159163100b61b48eea802f00043d58deb07b200046e2800b0082005c5738021005a39bc52f402d801601045b2800b00820e7c5d18189005a2aa409d83d900422fa4229882f105a2f347ba91ff2891005e010800b008217bc16b801714bd00b600087ab0082002c0158ae7073e013c52f8021005a2d9494e80b91cea13046b0402d805a00ac1cf84f1078900b6005804100562b9c1cf8ba3009e297c0108be903922e441238b648017038c05b804500a60104079811b001600b42ed85110aea00ac2e485770cce0ecc0aa837d066d046e05b8053176e16e40718a550236223caa9923f1dae2eac5d68a9f287e2ec208dc053016e03cc5dc80e314aa397c44040f380a602dc5db8053016e038c52a80f3001601143b685b92a3605045d740e38236002c07180008237047c02980b7008a01047d6802b0aed038e05b8053008a2edc08f8bb90b720654125839101c62ec42b28ed71106198c7c895030d361a845d690a9293a5132071c0b700a601145db8195023e2ee40718b870ec616e4125800907221724957857504122a7c84b856d247e123c441871b1f220a6c7929503024204b434d86a1189a046c1158bad068e07ec2a383e681c753a47de80e2823f011402980b70496159c00080f3001637a4a7d86df175e2d6c5c386bd018e50ec3f794a91016131c1698bab161e15fc2c684670aa103ce00088f50089038e54f92af176102de1cf804480e7132c2698a1a808b01cc02280b701c6014c5dc92d9176d038e0eb87370bb202dc02281b100e6014c0008c511bd60eec5db95bf153e160ca9c95e91eee0d741218d62816f000405b87ab004237ac0ea83d703a502de00087ab0042038c17c83e3016d038e01085af00021eac10540cd86ae054205bc2a50ae2067a022c04500160004023802c80af131c02b8121268e52343ca405788d6191434d8676808b01cc02280010042014c0058bb70eca16e40158a9f14aa0024020839116b6015c5d5867b016e15dc39b879f13be262438d82ef05662ebc26580bd21722204441885b1f221dfc34d87050e1a1af4276921f175902de029800b00562a7c2b68391016e2c3c2758f56816f014c005802b153e02dc3cf885d0d7a1b4c0e58bae816f1cec005815500a600ac54f8bb9116e00b493f8bae80af014c0108b5b00162edc2dc802b153e29544478883111a3e443ea80b702aa015c58782db19c252ca02bc053176e002c020839106b602545dc94cb00ae00b204ac79f10ba0254451911b0da60fca05bc02100a62edc2dc888f110a1f8c440885b09a62a7c5c3813f04b647ec58783470cfa0bbc010804116b615dc303879f083a1af436991af175d01160228eea80070d8423f8002811f2d4c447407396b2014c5cc8021174e01140478a9d009e294c16b80b92b0a2e740398ba10aca3b5c44080e126e6143c5d480cd170901ce1b18583009e002409880b7287e44dc35d80730591011600580450059023e2b6815b16b2014c5cc8021174e16e41c881b1247e220444180e11f22023c5d480cd170a0994287943b0b2a294c5cf877d0d361a846af8b9c819b1e8c004839106ae4efc0a887610ed21dac5aa83a4811f3ee45d383910ec630749b9950300022e7c52987870d361eac27482fd0e1101fe1068a9a80a7014c0058391011e038c2dc807f053e153c1e895bb153a2a5441b8143117215ac1258f91015e031c2ca8aa124222a947768aa280ff0004066867d00fd0336071808f00a6002c06695bf152a0b64540407f81e6025c03f80cc81e7038c2dc808f00a6002c1c880f3152a15b4adf94ed29e64bc42478b59118a2d5c38d824b0efa1cec1ad875b0a9a367400f40f381c6023c029800b07220b54125807f153a15b4a1e94f325e2123c4408b850e3603cc1ad8dac80ff038c2dc808f00a6002c1c8839b2b7e466403f8347155e2a9c2ba914881c7023c029800b078e00241c88b69155a038c7758ba703123f9c070883511020f446e094f325e2413c7fa8ed726f248fc1688b1d172a322c1a38a6300022f8c5e885b30cfa1cec185857518fa12c436685ff1c120a74155811f0039038e029800b0722092c16a854e811f014c0058391011e2da40828a6305ba02e40718ba7183e442c5f88bdb0eda05066f4800081c7014c00583911d95023e029800b078e0e442dc808f1102220c44680e110523e4441f83d101c60da40c487652336492477583730e3601fc15d933b16c5038e029800b0722023c446883f079e0f444418f9111023ee42dc815b019a038c10380f316d625bc4b587631f3e43243c38faf2a061cbc395868506a2187c41340f380a6002c16182d504962ea2047c5b900a6002c1c88ed7011e03cc7cf91990e364cec5d0829916c503ce07994250ad63b5c0048be528222f1a079c08f00a6002ca1285330b72160c004839101c606243b28f8f0fd620ac7c8837124920004185871b0635038e06695390001033604b824b16b20b64586409785aa0b7c582408f80a6002ca12856b0a663b5c2dc839113d60f443f888370b2a3e443bd871b26762f940c58bbe80ff1d9414f81890b72159476b8db9298a108444080e11052) (ReplayFast.packedGroup 6 0x176c0c780090a22105c18f8969065e1c441ce838e808b02141b3403b86ba160c39d862f1ace22cc1ac8f58805b1bdc3799072802f16e4344400b80960104005804d14be005c5d9802d008a0d1c01d8aa90b062b9c1c8800122922fac60f8b64809701040058017176601140258d050cfa0002025c00b00820134022834700762aa42c1814d0e76000433e867b16320144097916f2bf202349c381e900960d04620831d0ac10146020800b00762aa40a68045068e3f5a026c00b008200ec5548583008a0d1c0bf8051009a080402880410016005c5d9803b155201140268d051eee160c1a3814d207e1cec016834106860dd445293d11eb217ec341800707810146005804100762aa40228017176601346828f77068e41140a6858310fa0fb2026c00b008200ec5548045068e160c8a28131009a17dc2a5404d8082002c01d8aa91092157c0408583268a01141a3817f040a013433c862f04a10136005804100762aa48a28051010201141a38009002e160c9a2817f040a022c17d8eeb04de068c0978849028e15642a980b50926203c026825108ee11cc772810880a30104005800900762aa42c18045068e05fc8a2826f034604bc0989345172221240a3855f16ca02040168ae7049613e42f58ba30c5e02bc1a2809d0a9655cc5eb83030fde1fcc06d886111aa35c45f54045801601040168ae7002e2ecc1c880451746062402893f717210146000800b008201145d1803b155200b4573801717660e44003901117d5001e3cf8006808b002c020803b155200b4573801717660e44125819517d201140a6835d00a22d941e68835106e3ee47c8800129f62fac60f876314be484460e92af207e2f3423d8bd6808b002c0208b91002e2ecc5f4824b07222d9416a83cd106a20247dc88ab17d600043b6800b008200b4573824b00762aa436f95391bd21af458c8bd7018e0b4a003d5390e6e17642c18009088a05341ae9073197a001c36582f70a263a8201dc0010016010400b80451722056c26c8be900762fac3b180528077005c01d8eeb02b6002c02284d900822e445d9802d15ce0e443b68de916ca386c5eb403b8082002c00b815b008a13645d9802d15ce0e44125803a808b002c020802d15ce005c5d98391008a01445d18fe7209e06243f587f3068e0d3c4158f9111aa2c645f4876506e6002c02080511746005c5d98be90eca2d945f382bd0cfa1e1c5f5879f229235ec2ba871b286e2f7a028c0410016005c5d98e3f049501160058041005a2b9c09d801717660e447088ba304962fa40228beb0ec622741e886bd106a20dc00080e11f22537c90880af179a411c5eb94f916c90116020800b002e2ecc1c8802d15ce38440358ba28077413c5d1402d801601040288bd7002e2ecc0158aa90076297c01684d9172204fc1c88b6505ba0f2c41c87e3205e2f04022824b17462fa43b280530002011e3ce85ab1bd10116020800b002e2ecc0158aa90076297c01684d9172204fc1c8804500a22f5c5b282dd079620e43f1902f178215fc41d87d3015e002400084e10cf6362c7ca803700b2115c0b080f501f605a408980ab014e13542b481290fb62192016c00b008200b47d68ba2805b011c00b802c808f002c020873b00a22f5c5b28017176600ac554803b14be0e441258ba317d21d947f88beb0c4e32140008835106e20e458c85351f723e44428835b179a43242df940f0a6214f42e0871b17823014267804681271e7c369885c80a3000407188f5002e01040058bb30076297ca0c800b00822e8c25080b701c62fa43b280171dd62e445d9802b155204fc26c8045015e00ec52f839103220f2c5e08835106e20e442d86631f221f8c39b879f13be19ec4c4871b05de01445ef85690b7a05a428e877f00b2100c34d8f7908c61c1425f84272189014601d80452b1219ec2bf879f0e6e005c00485111c02105c39a80930502351c38585ed00a1038e0058041002e00ac05b8b9109b22fac0718ba30ece014a071c00b0082005c5d9803b14be092c5f482e3065102de0aa84a1008a00ec00580410e7602dc58c80f301c62fac1dc8f53114621743b492c32b124d6a071c00b0082005c5d9803b14be0e4407140f38016010400b8bb300562aa401d8a5f07221e7c5f48beb0ec63212071ccd916c902de0058041002e2ecc01d8a5f07220d6c04a8b6519b22faa022c00b002e00ac022901f09b1011e62a8bde808b002c02080451746000400b8bb300562aa401d8a5f0722011c5c8815503860ee45f58b650ece0b741e588390fc6250c66c8fa50d7a2f5c2a09053205e2f02023c041001601145d18be90eca011c029c00b0082005c5d983911f462faa023c0470016010400b8bb300562aa419080010076297c1c88b6505ba06445e08d4117ae02f43cf873713120bbc69d4047808a005c77540458016010400b8bb30076297c1c8824b20922fa41718b912a7a2fac1db955a8077000400b8041001600ac0228f0502aa136409c8aa90076011c0878bcd17be2f5c02984fb178210140ec805900ce041c17d8b1880a7005c00584d90082043408482fb00b22d941b38cfb0c310116020800b002e2ecc0158aa9031e0e4405780d317ae01140df8b9109b204fc000803b008e2f345ef8569079e20d441c885b0fc637f40b48bc100b213ec029801711ea3baa029c2f50221))))) (q (q (q (ReplayFast.packedGroup 6 0x260c0a8401382b6004c0fd8200802703940e78b5b0ada0b8c0f28b631ec6004c0908b5716d20e6469841e580161122009c56d0212073c2e58a4f16b614442b985270e362da41cc8013091e2d643b0866703c9080644281ffa87a2da2084c1ff16c6104408441ff826247440fdc00b034a048454a856d10d60424201841116c616d428f4109800213b408441f3949e002c54a81a5024224d207eca4f1d9e221442888831f2213442db856d12de25ac7ed8c0b0442000438d9433068e02547ab8b6b16ba48d407e8cc2836b002c13641b1949e073ca218b5a826300ac5698ed7110202c45ac9511017705b45b540b1839e050c06c402f952a00bc0d895531106198c26880bb16c206d40988b6323ca433c5ae8403016106d60e7818916b2050c26881b50806433c5b181e98b9214220dac1cf03122d640a195531106198c05d8b61015e348c5b191e516ba14242ce911f000102c66bf8000805f554c441885712de25ac0d88593030a02c4054802f1da106c60b68b6b2a6a2da20b6c1cf02da2d6a068c593030a02c405484091da102c6058936480bf073c5ad9379110203847f38b5903ba16dc09d81b12a3e4c8c395872f036a4bc405780d1030a061c0f284a1018a1afc5278e5105ea2da402f84fb02160164042846d17e9017e9bc888101c207747f38b5911063e4433185b708fa25bc4b5800b16ba03d45b185c90a120484305817d24ea017c38d939b2045034656981cf028603645af93791102038409d81b50b264c8c35e951f015e0794527888310ae2d840688b5d16d213342db896f12d6077c24381190806101438d927516c5079656980e7839e2d6c0a180d916be4de444287e31106215c44085b7027615b44b7896b001613440b68b6916d64b5c2f0951f22164c8c2c9872b0e5e077c24580e7209606920efc6850d3e4d8c36441dd839e050c0eccfe716b1075e5ad834b07aa074e1cc8b68839f00040e78ad30bde002c1368b5f00562a548138b5700421eac0018ca3160a07ac52741cf83a62dac0008b690b72073c8cc8b5883a7074c00040cd875e0d4c06641d38f4e00840058b691bc20e5c5ac8ee927621af43698a4f225e2d820e7c00b1efa1eac5b581cf16ae0d5c2c541cfa9d246fc54a921516c5050e0d8800b16b650ac5af814316d62da40e4c5c3100506fe8858b610afa4664a2180010b6e14d45af416d8362050e000804382da06fc0e7814300862d840b681bf039e050c02181c9078e1e7c3698dfa83931db46f48b60808716e400581c92a36293ca1587370f3e1b7c35e8b5716be14dc40b8505028a130c5ae94c30cf63efc27d8881111a3b141a3881d107e22fc1e98043065907261e381c88287073c0b681bf078e050c0e4c3bb0f3e37aa0a1c76d1bd207241cc80d90286054c5c68aa5028a0d2c032943d0ada3e9ca7591e911760f4c440818701c2006c070947f024215b41a589b1136a0da42e685090b9205645ea4153818e01ac55181532879050e0e4839901b21b7c35e876d1bd21e7c2ec85832a720fa40e9814303ab29640358a5a8287442c05c8b8d02862c520e9c2f51b8a366c16c82bf162a205c58941cf82da06fc0e4839529f6073c0048007153a04eca1e888101c253e4a6f8b9f0172071452941cfa9f62d620e5c007152906fe0b6879f15a606fca7d800715b6581453d87650ada123c605871b05b235ec56041bf95a61e7c2ec800b15b206fc0ca876d0dbe37a435e8ae3039629ec2c1953915820fa47a341cb801604fca1e856d06962204442888d103a1f8c41f91e91fc6048491b8ae1102e14dc92f41c98f3e002c6f041bf878e581470f416d95d606fc0b68bda80e701cc2688bd082db1b4c00480470dbe2f145d3856b038a298c0b684db0ba62f420b6cde90b561e7c369870302da12d20e2cde90b561e7c36984e9294a1c0c0b6c55b02d906fe00581bf17a2172c5b4879f038a298ca1584f5174e1454044c25908b602220e2c0c709960b7496487c3058e03ec5f18bc500b232aa0dfc06b16d106e627d8fa880d711ac26180c700d606e4a57853f29e1050e0a18d3e83575094674853321c5010646585110ae649fc707873f082a0c0479e4039869e0f4c41a8839107a3ee43f18fed007214cc2a087852192161c2f18be9069e0f4c41c80590fc605840908040807301641a78161024205a419a85310f12432401c81a7a2ba000201cc56d0002305c35e803918521b1c5bf403983e6167401c4041808206920d1c56b1b41001ea7d8006823b17e408e419d85de18220ccc2ef0c0d065e2eb8196810f15bc0434191aafe03520c5d299002105fe1d38248806300c40ee4171896617c206ad209055901de19991e280db01dc03680d5035505b6206840082a351dc1fb4147818e1b1c1c341419b1a537a053c6d1014d04a667e82b6824b0f047f9405d80ba0ab208fc0b51ed2029208dd20900bb1bdc02e4111873214d2086c2e90fba146a084c4b1093104062df80f510e221ac3e088c30db61eec8118877273503d6202856f0b7e479428e812529b903ce0ef82b681c70b7479440db88de1ab416740b7816e0a0c1448284816f0a0c6da828f1af1029e21c866b222d02768438c44811b1cec106408b9bba33b41478d8080d7038444087ef10c24edc29790bc80a716c43af8479014901463cf83a0809b085408088408097) (ReplayFast.packedGroup 6 0xd9c3cf94fd00be06742a282ef001a0d1c0c7800914c62ab45ca80730ada04fc0258133217247ec4408885178a216c3f189df008e47a43938bdb0242180c05e923707f62ca45e8404b80562ab43cf8737001600242e484550e6a351c97e87050b560dbc93891fb178a3a7c9a8804a80bf013c021802b009a23d4006800b078e1e7c39b94fd068e0b5422d805f0b9215d410484550e36025404f8ba6812b0e64826869b04fd017e021802b001a0b5409981cd00be0e64add405f8086013400682d511ea01241a38a63174e2f8c03983930229013e7f88042809b0274027804d008600ac02487370f3e003404a8fbf0136017a04ec04f0092010c015809d284a223441f85b92b760f3c056834b001a02543138a50815b010c015804900ae28d204ec56b0ada2a8439b8f5a81370e541e48a9d170a294c64e8b9a80bf002c7558395153a2e145298ca71735013e0218049012a013a02bc2dd0019013e5ca804300562ab42b6804914c601cc187804914c6003416e80430056048c556404d91ea010a024c00b0012010c244802b1fe2043c026804900ae013c25183b705ea3fca02bcaad172a2f6c1a584c31bae373c380817a809f010c7f88049009e1e7c0058dd71bc20d2c1ca8b84809f0124021802b00160024244804d04da08b40e6810f153a2a941ca93b711063e4492493970e360bd40d28dad019d0126021802b00160024244804d039a043c7f883c7068e53f41b3879f11ea0bec0278057154e2a9402493b7029e1c144408c7b1541015e0058009091200ac0e6943d044222140b28b84809f0f1c021802b1fe20d9c17d88f50f3e53f40058009091201345f1804902f61c32026c0431fe2002c136802b15462e2c47a8b9d2b1a2f42024c0130092167c00592250085012600580130aca16ec0048049085e12cc0bb93db1dae220c0d286631be233dc09084830a3d0126006800b09c6027c5d3802f87323782009c0130033003400c800b00424ec417e87a707ea0d84145845b04e1006654f8bb70aca16ec00580090e6e1e7c0e28baf276e11ac26188830cc63e4400c8add11ea2e649cb82f5034a015c0908bab09e647da00cc13b018e22b4886876d1731004e2ec800d0012013c015800100262b742c18737000e1e7c0e29539170e0fa45d78b0f03de031c2618e551cba354c1dd8307020602743aa93ab0099004e000802b008500360058009001a293c0098a95005606bc5698b6300322d9401785b516b246646dc8b6b16ae072c000401980262a540068a4f047e0002009c00d149e004c5b2953b0001004e00c8b5f0026038444081fe803300645b581cf0ada0034527805f0b6e0da43b385e323322204569885b1f7214e43c280af01a614f485e8b608033073c5ad8b69287a2204070801316be017c7f3958d15a63fc45ab4013801609b4569942b03b10036006802116b6004c5b2804916b2026c5ab80192b1a2da200cc09b16ae01245ac801316ca2a5400c802b16be2b4c0988ff716c60384a1f88812a3a2d7204dc04916b200340108b5b00262d9404d8a9500562b4c0df80ba8137026c5ae8b6900c6004c5b284d30ada056c0248b59001a00845ad896f12d650f41ca8881110a531421080e110a21f8c30f871b1fce2b4c0568b63036a1c742268b5f0d3a101462a85a70856371a056c01316ca039493a840303e5026e5b4804916b200340108b5b00262d94072810916be3b3c44080e11fce03f4569404981362d5c0098b65005e01247d68ad28137004c5b2802f001a00845ad856d00162da4192943c8093004c0738b64802700340108b5b0d562b4c07295b30f5257dc3d08b6b16d2104c0568b58801b03940068b5f00922d9400c8ecf11022234070883f03ba2b4c00981b116b101260248f8d16b60b8c0068b5f015603940058d1522ba39da024cf8d03a62d6a006c00d0016026c0b3400d81ca002c29180490b9600345b281cf0162138c2d7849b0252155c0e840b1801a2d94024801301622b4a006c049001650ac006404980162d7c0248013032a2b4c079912316c903ce0e78142809302ac072800b16b2138c2d78129001a2d940e784d116b606dc1c985571a4d00361318193001a16bc2718c370012052c2e280490359004e00981a716c9004e0e78b5b05c600ac54a801316be554cac2888d015e20fc82481d716ad004e0158a95039e2d6c009871b05c615b40cd80e5001600040798b6109960c3c446883f0faa075c5ab9049015e52cc5ae85272b3a0692079c5cb0012136c06dd0c101b64272064c2ef071e0044079842880bf16dc5ac802f0ada03245b585e311023ee407d8ad300be4dea07dcfad16ae22ac5b440c98b6e073c5ad8b59005e15b400585e3110a1f8c0b68ad31f5a491c08b8b56807f04ec070856d0b9a0d2c8f4806528fe3b4c1e9803f0046163c0c281870f761ed43e680c8805f073c0058009152a00ac56980b102862d7c00c8a4f035e2d8c10e812122aa03fc5ae4019952a00ac5699553005e2204a8f80ba802700640098b5c803303940e78b5b09a654740318881111a038441f87d500320b8c0ee80fb03ae2b4c0578b57036241245ac4019839e2d6ca8e88850fc621444418f910cc6134c2b6800b034a048443c95e3003247dc09c853f02762d5c1a3834f16c62b4c39d8b0506f61c8c427818f16d216e47ed8b590766)) (q (ReplayFast.packedGroup 6 0x1cc0858085177902265e8806b17b5020603e800e80ef065425c859d035901b6024809a807711942aa8435023d00d60448ac0805b002c1e380430092003c01a802d007601b203ac1a50b4202da036c583032a002410e84df025e04ac2cc859b0b3e064412f828d069a09bc770810702ea01dc1c4403b8016025c01d8db4805b0124021800b05ea01b41ae802d0c0a0682036c3c700160f0c6ec803b8732041201ac00b0092010c17d8081078e0d947709626801f0124021800b00760bec00783c706ca0492007c043001e00d4027d53b17d500d6027800f00862abc0248aed2b7e2fc2007c04922ba00ec0278043078e002c0078aa915ce0624400917f10563e445c8803517d230141ca85790e3601d43bc82570d3609d42734035809e0124072915d15ce2f7c0e38be8801f013c3b3804900760bec103804300da248448e8a7b0ada025457285b51dae003c4408883110a3ee47c888510e760d6c3c387850d7a14f4395872f2c0a2bac21094c50b821c7c34d868515be00d487684f503462b8204ac049123a248428c8cc315d501b60278767007606248cc90752a6a45fc099805d897e457417d8043078e002433e8aad24e22e54a7685a9180a234c5e287230f0e131c35e8bdb0e0e11bc24a83b48077013c0248043012a00ec02e8a7b155e0624a9a8aac80bb00ec0278043001600240d7809d00ba2f946dc8b97029a0d747708f77207e01b40908bc70b9647ca02ec1892a6a041201dc04f012a45740248043078e002c5548ae716322fac0c4880122fe2fa44158b91072a104c03a8ee11eee378416f8257006600ec02e409d812a013c0248043001600245768ac114f645740d78ae715ca02742e884f7034a2b844948ade813b002c00481fd15b205341ae8ee1207e01b45758adf0b964a14570409ba2ba2b9a04ac09b009e012404f8ac122ba025404e409f8092027cadf915d0139027e0ad802726ba2baa04dc04f0092026ca9d809d96322b9c6fc8be88137002c2e8804f0092010c2b692710bc622040708fe715da2b04b02834f12f902561a7856d04422baa044cd89001901ce2669379110a214444186630ada101c8f2840505e1017e1a78334809f010c5d4915d1746012456d800b009e2e7499a81832a6a2e9a027c3c70092010c8ae8ba30016013c5cf84e9078237646f284cd174e2e6c1cc86731196169486c82f504d614a2027d15d1746012456d804b80d60032024c043001609b408780490096013c039876301122e7402f8b9e8113010c08780490096013c039876300160024244826d00560734044809500be2a9204ac395045a572411085c3298a339c3948347090a170420f8dda81131d8c5e48bcb1dae22047dc8c1d001901ce0258043021e0124027800b04da2f445ed8ba70ece017eade800c80a30b541c98259094d013e015800b001212240e6826d17522f745f28bd3276e220c3318f9117e2002c004848904da08b401581cd072a1d94a6881a52936339a025c043009645745f5404b8092002c0158331021e09b400484890bb645745d189c1138a2aa45ef8bcd17ae1d9c2358be9031a2e4439d81551e0a00340578f1b0d8e30745e088d10afe2184a9785608093002c015800d1f5a043c13680090912010c02581cd045a01242f188850fc608c45ca8b8b172e177c5c6404baa76002c015800d1f5a043c13680090912010c5f58aa917be2f345eb8b9117d21d8c28585691046345c4228b19084e2f042bf858c80932abc5518aa518b62a6a021c043009245745f440498086002402483470096013c33e8b191a0a0d3c0038aa8809f002c0248009068e012c3cf873700860cac8a4819f15523a9c2ba871b29f62f7c5d19437072a22f475980e107723f9c573404b8f3e1cdc2e2857b0bd20c1c3ae404980861e7c024800729f64574025404d8f3e1cdc02884810bf24aec31c86ed0315012e005804b17460ee41ca8eb28093010c024802b2b5654e45738b910fd22e8c3b6804d1bd22f5a026c04317222c6400684a9287501260218009009207143d28bd715521e7c39b800b00be2b9c02581952a8a1af436586cf009a537c02787ed0fde2f343f188610b9613d481281ad08d20484255852f20cd013e02487a5008600240e28bd700be01345738aa9009e05042bf8bc0809f16fc0218009009207143d28bd708d61cdc3cf805f0096551435e8b9115ce2aa409f83c729fe1c6c027814129be2f043f78fbf10c2346c1b3405f8f4a1e7c021800b11ea2e8c1ca8de0809f010c00481c50f4a2f5c554800b009a12245ef8f8303490136021804d15cd0126021804922ba297a026c0c700190126024800c80972aa4573936b17450126024879f0e6e010c1e3800b05ba012c3b695451bd2037c02694fd06ce013c5738b9117ae038cad8839905dd013e39b879f2a8a1b2cb16876d1bd206542ec85c5094a17a446b92190dda3d2c1c68c6118fd0136021804d0b8a15ec37285e8809b037c5738bd7018e34f2025c79f078e002c1dd84810da6037c6e6800900a20f1c1b3819d08b60e6411b82c480931e7c02183c70016457447a8b6517460b741ca8eab1d2a0d9c04482ee80870f1c0248043005601341a3804f11ea003402585b900be158c2b694ff146a364454e405fa84a08844468a9d14a62e1441f87208097010c015804d009e002c1e3804911ea) (q (ReplayFast.packedGroup 6 0x227c0168045039a46f45c74045806a00a401f80250016003ca1587570e36048401680490086002409687250e46183c04e811905ea1a6c094827328ea098412f83f10cfa483c1d482ab070a10f40fc82390cae0d1c35e86d10d4a3442014c00f001650ac938803f0242009438d889f005a010c0048055155e2a8c553812d0e4a1c8c55681190392170c34d82f5008a09cc094825f07e251d4050835b00510156007800b006a50ac938803f0242009438d889f00860024626817d068e0d3c02c805517a62f9458f85c90aea1c8c17d867d04a60954104800d03ee01ac22e8bdc80ab003c0058035285649c491f8881007e04840be8059189a0d3c012871b113e547c057805517962c5c17d800d00d6042c2748bd480ab003c0058035285649c491f88812a3e02bc99186bd11063e4401f8025001204b409a87250e4601143cc8080808b1c6c7b5811907321a6c17a82730252097c1f8947527e60aaa01ac0250e3600fc090802d001e0124021800b00122bb453d856d012e227c4408883110a2b947dc8f910fc614442ba81350e4a1c8c8f48aeb15b216e43b18f6b0eee0e6434d82f504e6015404483f11c1e2b8a012c5dd005a012402183c700ba00940228a7b15d650f4440888d1f7220fc4558ad9180a00d2022c02524ea15d400785c900ba00fc0908195001650ac022873b00ca1a941a390b10c5a3d62032c73b0016003ca158135001200b40218aad00d20bd43058419001a53dc5524045801e002ca159271004a49d400485c900ba00fc016804900860f1c307876300ca2a8c54d80692a5643e417a860b097e130c0578045222a0e04552406580ba0124016800f004a010c30785c30ec6002ca159275007e0484a7486a52b922e2c1a38729242242c417a860a804b017401f8121005a003c024800b039a0094032942b24e2178c8de888115362e2c5c78fb90d4a45549bd834717121ca48584065839a29ec56c821315c9009601681cd00ba00fc090804900161cec0128a7b15ca16d476b88830cc63e4428f840300ca355c086944d15d60e64b124065a162055c1a3805918e10096007829b0e7600b40e6805d007e0484005942b24e2178c440888301c23ee4991951f0cc6019444f851f07f2100c312802511fa2a8c8aa8409154210948588157154a2ab44bd80c50d861afc060871d0226408a012c3f9015e1af439d80090d4a05f4842937b068e00940c2872b216201cc2748c47112212e42a48475093e3d62039c07322aa268c3fa8bbc80e726ac3fa8bc880cb017401681cd001e002ca1592710bc62204a8f80af26461af47dc873b007e04845e58aa725e21a949bd8347069e14f48588b17177e19f4266800d1eb231e42a4889117a9017601f8121005a003c024804300162bb4557942b24e22f4c626834706960d3c5cb8b1f0cfa3d5c7ac8bc70aea523a01fc5cd005a003c1b480e50086002c02e809b285649c401f8b27039a01cc2f189d513b22abc5cb8be5110222341a580652352025441f86a507a6061c0ac407381360124016805d0086002c007860f2a6a061c0c285930b861d8c01f942b24e203941e381cd0bc646f419e8881110a2a6c5c5898b131e2e3c39485410a7a547c3f19211015e0bd40228b8900be01ca022c4fb21620114085403f809200b402e80430016003c307809b285649c41b480e50e36027417a85090b9207342f18881110a22343f1883f007e46f4991809f02322e2c5c786bd0e961a6c332870709f62e2201fc1cd007e2aba04fc09b001e002ca159271005a010c02e80490c1e027428485c9039a178c44082f5237a4c8c5c58b8f0d7a19940dc8b88807f03842e689d513b22e5c5f2834b28fe01948f4803f07a602fc0ac409d873201a4a798f9f172d026e02e802d0092010c5768a7b15b215b49168aea80bb012402e8aeb01361af4024805d00862bb40168a7b0ada025c8c1888081370124007805d00862bb40168a7b0ada025c446883f11063e444408fb9001200340448d8915c62b0427482fb014e19f4383869b15d604642dc871b2a060a6c1cc838e812f509457540898092010c576800d183a1d8c575405d801e010c005942b00ba13a40448bd30097012c5ee408980ba13a4007800b285600b40448aa300962a92044c05d09f613a4007800b285649c425f85e5110202047dc90c90e5e547c9919535030e06144418663005a00340a986c101862ef44da89b1179203d40e481e917a90206005800f28560224006405d801e002ca1592710086017435e8081012e48fc440932317e1025e0168aac8103017435e800b001e50ac0168043001a025c5578c590b86020204bc02d0016003ca15815324e20394021923f25e23e9c4408593030a061c991809513aa27645e98bdd015e10b417a8509021616742e48059144e447c5f28bf5084e2f1c1a7807280d30e645578069002d0206016800f15462a9c2e485750a56142477f8aac80bb002c007942b064200b4021800d010202bc04a88351102025c0d58aad008600b4005800f2856025c2b68d8925e248fc9bc830f162601741164097955e4de45e9409581c2547ca6f8aae8103010c006800b001e50ac01680e500ee02042d985c9039a178c4408883111a03847dc8f91107e02240a989b513622a945ea8bc917ba3624978908529be4dec9088b150b2606140c3853d05ea) (ReplayFast.packedGroup 6 0x1ab4217802f172a2fc45e88faf09a202ac8b3402f85c60ddc1cc8bd32a7a2e2a008c0250086003c00886ad085e18a4318863324e20d1c93a803f005e00ec015883d039a45da008c0250086003c0058011006200f4015802f007f29945288a5d1f7a298a017c2e3007e00bc022cb952a5a2fc2017c00b005d00fe5768ad906522baa01ec0250016003c0218011006204cc33885fb039a178c446883f007200ec1a3819f2a2a074201dc2e307a500e65328a51245a298a018c5c90aea08240e840118ce2009402183c7001e177401880110b92380488a8725109e157c0cf836705de1754280927d218e37aa008c0310ce2009409981cd0bc62204442888d103a3ee43f1883f002200cc54d8b950ec6003c52887870a761af46f7870505de2c2a019c731245a1e241608aac80230094099800f008600c40e685e3110a1f8c338800b14ca2e5c5f28aaf069604fc120902f213e2c7c5e3805905de07842bf91d9049e1c149628010806300c4392933a8063160c01586710c2e17ec02183c7001a0f0c75f8ec10066545431b8e2d1d7a00c43fb8833007231ac1b281988073083c01e403380163acc2c1802b001e3b0c3aa819f22a21dd43948347163a298c575823d17290096007915d14be00cc0218beb004a2b9c5f48399183e0032019c04322ba2fac0128ae7001e297c004800d00662e4439d8be90ec64db482b9373028e2e8c1a3883517ae05c401c85110aea13bc6ff80a5014e383c58c814d1b122aa201cd15d00862fac5f48763004a2b9c006800f028e2f5c29a8bcd14be4dcc4339057068e00cc5c880b905ba002c5ef803905de00ec69d893f26ce04dc0d2403b8cfa02342c0871b1d4500e68ae804317d62fa43b1802515ce0034007814717ae14d45e68a5f26e6219c41a936d174600cc5c8873b00162c646c48aa90b060fac0a6871b129e2f0401ac67b2a9e18dc79e4033801a45740128ae7001e297c0218beb0a1e1fcc46a88ab17d100a6882883510190096021915d17d600340078a5f05ba00ac554800b00122fa43b18c871722055439d8025076600a458c835b062a260c8478f35062600b42168399179a33642e583b529822f5a016c18f02a207840644029805245740218beb00562aa40078a5f05ba1d8c6438b910e7605540c7800b1b660d3c0308039024235140f38c35246e2f5c3808bcd2c2e33342678bc08053010c8ae8beb001e297c16e802b1552002c7598e9d07320bbc58c80610072333a012c04322ba2fac5f48763001a003c52f82dd00562aa45d1839519b2189c44e8c8517ae20d441b86c10d8a3ee47c890c90e5600948ae8b190cfa0e544e289c1001614d41778bcd1d22503c30d90ec804b010c8ae8beb17d200340078a5f17460e540158aa905ba1d8c6438b9102aa002c12c85e6801f010c012804f004a01b400781950012457401485cb09ea2fa43b180db17ae051c0064029804a01b4016915d155204ec0078bcd006a04840148bdf0b922fa43b1803300b200ec0b187e11f22484426f403b80b214c42b790c91782233c04287e316320d3c0b04033804a4574004800f00522f7c5f48763179a00d409a812d0aea1724288802d155206540248043078e002c01985310ade43245e088cd09f619ec88a945d08ca3e442aa8435086e484408f80b5088613bc1e14033804a45745e6803500522f7c09a812d0aea1724288812100da00b4554800f032a00243258b9109de00cc27d867b222a00eca2e4033801e4574012802917be17240168aa9032a002c5e080330cfa18b458c9275069e019c3a5874f199100ce8ae802500522f7c0078bcd006a04840168aa900da192c5c884ef00122fa43b1813b007e1f7c45e906700be00cc90883471632050417a825504a62f5c0fb845c807f45740128bcd006a04840168aa900da192c5c8802917be2fa43b180e129be02bc01987e11f22484417a800d0216031c92a4033801e13bc39d8121004a01b40168aa902760024833805f068e2c646ff82fb04aa094c249800d03ee117471a4029804a45745e68035024201b40168aa9027614642b480330052219c43880e11f724c8c3e094df210a419c09e8185030e0d1c1a78b190b2a1e1489d872b0e5e2f045e689c513820034360810117d100a62dd851f23ca100c01440338b760094016915d155215a428c8035024201b409d89c51382016401981631f0204dc3ef87e1022603847dc93230cc6537c842851f23ca1654201862508122f043c2857f0cf63cf439587f517ad00d6012806d005a4574554813b001e06540058be90ec616fc01f83471d4e0d3c58c805d17be00d402a8059008a1c6c7c0405d832a49ca02ac025005a4574554803f02be05741a78b191d4e0d1c005800f17d21d8c0368195008600d40428bc1080a011438d894f054e219c43694df2646214c05786bd28e22f5c2748076808b01e4037867d00123d6400685490a9a051ca508bd728da007201ac02522ba00b4554803f069e2c6433e82fb1d4e0d1c0078be90ec601b4021800904aa094c00681f7028e10b45eb845d09d20a6c38d8034807f00948ae800f17d201b40168aa9027622fc10e40359552042c05794df054e100c202802982ae2f02012c02d001e010c005803f024200d4a159271005200945578b9706963132012c029001e002c01a942b24e200fc09080250e36)))) (q (q (ReplayFast.packedGroup 6 0xbc053805700360d1c0aa818f0056176c01280430016002428c85110b9201043918725014a11d42d88e57007215aca8e888d0faa00cc5568c0b153900ce2e4873b0bba0f1c93994b3114a04d409680af00660d0201ccbc7178a2a844d389a319862e6a017c0250bba0f1c01380110086003c006800b00ae006c39d802f076600ec1e8883d1fda3b5c01c8c050b920d1c0aa818f035a229401f8340807700ec2c28bf1072a2ea201fc01102aa063c005800f0056009c0fa8031037900f655794b3178d00ee5ed8395173d00e65f2858517a900ce0fa8009003a04dc05185110aea301439187250b56014a018d58901ba06940028f50805f0d1c0aa81c313063cd41a189b7005e00c474a8e7105de08cc0f6403180620bbc119811a806309cc06a86f50c8603c2017c02f006209cc06a86f50c8603ba018c2ef0dee347a017ce9d1a5639d413e82ee804f004402b801b004a010c01580270e760d1c0aa85db001a00bc58f8a811ade50f41ca888d161a1f541d99049068611840578f41296621f42bf8b10805f003401580270b721cec1a381550bb60d3c5578d6f072a2a741d99049068611840578f41055221f42bf8aa080370094008801b001a0b740aa8009005e0f4c41a883d1f723fb4a8e8ed719d22f140208be2805f0094015800d05ba010c5578bf10ada40cca12401b8056009400682dd00362a942b683d3107a3fb4a128bda8037003416e8025099602f427f83d2802300e40128043001e00c401f801b00662e2c2688b95005e2e3c76b888d107e221442888811f7215945cb8011001a4dcc16e90c915b20f4c29e802b068e2a6c62a8d8917122c2c2bf867b1e7a0bbc2a59139270500e60128043001e00c401f801b00aa2e5a019c0250086003c018801b172e00fc02a80250086003c018801b171e3b5c446883f172a00fc014d4450a69006e021800f004a00c401f801b007200ac019856b0aca2f945728bbf221600a433d84ed17aa252458b4033807200ac00d8043001e0094018803f0266178c446883f007a00ec29a8033009100f6446883f11023ee401c802b0036010c0078025006200fc01e88ab288a14d402440398086003c0128031007e002c320806e8037010c0078025006200fc099801b039a178c446883f00722fc401e803b006500e601280310266003c021801b039a178c446883f110a1f8c4408fb9007e22ac5f28aaf00d22f4c1a5813f048215fc33d909f163e01648ec8bdd1fc6016444188571102216c07580ed0989006e021800f004a00c401f802b00722f945f88bd315da01242b28ed7005e051445d88811106221440680e110ae1f8c58f801b0b0235ca01cc02b0086003c0128031007e0114032806080630094021803900be00c4035806f02422c9c7b1871b00e601e45f88aad174e1d9c64b4079a4e200bc03c8aaf281a2a7203cc56d2b1a00cc5d440738072017c035806f0242172403e406f804a010c0378bf1155a325c2b691e90b0e479a037c025008601bc55788ab11a623547f6883f255a554ca228aa50a6a2a8a037c56d01f250f2035c06d024201aa036c00b034901ae5ca802500be2a6ca1e88850fc622047dc8043172e15b43b18575007200c429d81631bde016458591d900a900c628c800b00d200c44c5898f172a2e2454d87630ad654740318cc3110222145c28fb90fc6065493981210a76058a018c031178a2ab41a5813f123501a65cb8bf1178e2abc2dc834b1a25017e01c80250086002c015805f00d62e5c5e38aed2a3a220407080691da501ae0158025001601840328b952a6a01a60c18fb080cb15f48bf91051102554ca8e8bc517762e6ca2280d880c32b64575850715bd017e005800907bd0126576910b17b901160129271005601145e88e0515d5011601288ab11a623547f6883f255a554c4068bc90b022c4a01cc0250086003c0058009007215ac2b68a5707be28d2008c025001e010c0088039007e15ac2b685c9222a1c9499d8a368023009402180110b924454392933b164e49d40908403008a01240188b8903822a6a024cbc703822aba022cbc503822ab2018c731245a57241df4011804a010c00885330a6215940e68be517c600ac3b18ae521fe0032008c025026600442fd85f90086178c4408883110a223407088570cc63e443f1883f0062012438d874d2a2a011402f803317ca2fc48fb8fdb0242006c5d48aed0a1a00ac5e98aaf03d60d2c09f8b1f02d20bbc02c82ea80bf00940998043172e2e3c5ca91f71fb604845c2850d171619945c48d7f00ab2e34027c585001900c601281330086178c018888d107e18ec0228403004a04cc02185e3111a20fc440804f172e015456c805da6e6003202ac02b15360154177800d1b122c2a02ac00b0251013e01281330086178c446883f110a1f8c441866310ae2204070800b00662f9428f801b15da00ac5578241163e0bbc094401b93b2275400d8ff71da651fc5d480d101b22f4a019c5e3111a20fc44287e311023ee440e8033237a22ac0158aea8093009409985e30062223441f88850fc622047dc86710c7a01240f0804f172a203458e404f8086013c455880d163d013e0218b9716161d8c17290c90a760f4c3948def068e01fa024c88d107e009402180458076511401ecb95008a0d2c575802b155900c6441885711023ee401280430d36) (ReplayFast.packedGroup 6 0x58c2258c550242100c9888bb0803f134c2e584db0a6a0b5ca5980af208e03a484e401d801e45745d98007153e15b4a664013801e45745d98007153e15b400680110276004c8d04019801e45745d98bb70b72001c54f8011111e42e45d584cb008e2eba003c00d0022003c0158add017200643cf9539000e1cdc5878b870a1e1fbc405960b0d7a257c3cd4019801e2edc006801100562b7405c915d1766009c5dc401381c22204a664011803e003c5db8019003e0044007800b003a2ee43d28bb300462ec4009942b1759008e007801f002200745dc87a5176616e400c800d0016002424481af15ba2a7c91f8881038a53ec0708baf28762e1a00ec00d003e00440078763003a13f427484f517662ebcade8bac803b1d8c00c800d003e0044007800b001200945d985b900522b74a158bad2b7a2ebc00e8bb1035e2a7c91f888101c24c8ca6f86bd015e12ec25c807708760bb200ec01f001e1d8c0068025176600a456e800b00220064a158bad2b7a2ebc2eb8009005a2e1c39d80230afe19ec852807b0ce610cc038829d20e20072011c00f003e1d8c0128bb300522b74005801928562eb42b2800d2b7a2ebc4cf899b175638640a484cd22aa199444088850bc2048438f871d01c23ee442885410a7a1cbc3c381a308961af4360802300ee43b443b80af00ce1ef40d98185024d00b62b2850b0b721d8c00f8011001e1cc4a74917b11922a7c21384cd1b462eaa014c019001a007c008800f00163eb4087826d170e2ebc62d8bac804b54ec0084019803e004400780192a762eca00cc00f003e2e64006801915ba00945dc879f176e56fc54f8583000e54e45c383bb161e07bc6354025803e003c0148025176100a6007801f17320064008800b001206bc0654025803e003c5cc801925aa2b7200cc01f0022003c0058009091209b4015810f176207345d68baf00324edc5dc80f71101007e00882fd0042002c3d583f506c2087c68c4011801e29540088a3b001a002c8138a510056006c5328a3514c6208c46d8a3e8037063c3d383dc8023298c0078a5500223e3452f4011801e2954005801114ca1e9c00b800d0042002c529839704b23acc73885af03e21b5a00bc7a7032a1db41d5905b24760e2c39e801504cd0046006800f14aa00840088a5129d222ac51a88cd11a620ac7f6845314a6485428140118b721e5c0078a55074e003c52a87ab1bd5003e0058043001e009400d8a6514c6004423e85cb005203641cc80171892312c6ec8181003d00a63b185b911c223940058a5323320e542e18a3b249253444f5802b05a228d4a1e95c911021cac3978fb90f0e00340288cb08023009400d800f14c616e40218a6511c223940088a590052294c8cc83950b8628ec745897d00561a7c34e83470e7628d42e0943d2b920d3c6618a57110a14f4395872f21da21440d140298036003c52c8a63004a004439d80291dae4de4a618a5d146a4e74261814d24fe296a014c00f0086006c532802514c629640148a3b2a6a164c0ca87630b72002c44088831f72547c99188570f0a02bc35e872b0e5e003416181d50d8216248298a572aea00b47d88a5d1b3e1992016c025001e010c00d8a6514c600a40e48a3b0afa23844728a351b1200e451f40298022006c007873b008629945318763004a002c004802b02aa0ecc8248a35015e50f44408883111a216c7dc8f91107e48440068d711b12296c51f80a701ae0d6c18a833f062600b200dc01b00522bac0178ae1001a010c57680250b0a35bc0888ae2805f006c021802915da2bac3b18025123a2484268955306ee2204441888d1f723e4441f802f094200cc00682dd21921e1c395872f0d8200d410380398cfa0bbc6dd8dc51b7a1bd4876869f1b7d00d60ca80110e7600940058ac11b1229ec2c1814d07d61c6c01a800b15be3ec43328ae480672bac3b185b9123a2484b0286272a0643243c3872b0e5e077a017c025003600a40218aed009e2b8a014c025008600bc5f8802917a6012c01c8025008600a45e984d1006622343ea883f110203844ec89d500220c8400680b9289600ec04a8059178e160c7cb4039804a010c0148bd309a200cc44687d5107e220407089d913aa0044190803909c22f1c006803b85ba02e49bf938928960f4ca6f91b3030a061c054805a8073010c5e9804b004900a602180250066223441f8881005254845ee4033aaa6547476b943d17a62f1c5f2943f155d00be008873b004a0024885802f17b6175c01995532a3a3b5c5e88bc517c613b4179403380ba2202017c02519120032013d373110206aa00dc05700360d1c008815500560094021800b00121cec013800d005e029c01983b32092423c18a83131e6a02bc016845717fe00e43e887d31f72221ca8e8bc719d22f1201cc039073235bc01e4039955a52cc5e24033805e0044013800d0cfa1cec02b801b068e00ac1e380250bba010c01990b11eb230142b181330072178c4408885111a3ee442887e3107e1f5401d8bf1155a2e9c5e2803f00c6470426990d2807708bc5d48997153a264c5cd833d0ec6150429e872b0e5e1e1c36080b2806700bc00680570056009438d8033039a04cc2f18883111a198c41f8039279a100c6bf803b007f2e9c1c194d30a6a2f4201dc025181651145cd85350cca2e7201ccbe318162e82019c011004e)) (q (ReplayFast.packedGroup 5 0x2c37c86e30de612e410c808b145e2c62002c00700420054008800b001a0b5c009816b000a0a8200ac0070042002c05b400f800e0084008800d05ae002c007801302d6001400a836a802700840d081e305f236d467182951b7d003e2d784e303410026694840b05061bdc9504003800e409c00180130b9600440038f8d001a0d5c8ea87ab004200240b7800f17822fa400b841b097e13245d18bd7032a036a007c5cb0022001c010800b0032003c556841b24d62a7200cc0070042002c5508bc5059a162c5cd40138006001c7c6800d23aa1eac0b78013002202e4003802105ae02ac17380111782133c00bc0110172001c01082d71552018c0b94013800e00840088bbb179a003c5514003800e000c7c68ae68007001c00983550005004e0018007002605fc00b4003800629ea00bc00700161eac1f74013800e0044010801315820b8400582931582008400583a715b609dc145800d04b2138c73092970612088c11282290ffe340a009c0070016236a001c007002247545c08007204e004401091d515be000c2e585c915c2355c5758ae501561a8424640038006004c00380110042002c006800f002e236c010800b00e9005e006800700160be49128ad915da021c5604013800e1eac008844102b60084072800b204e0034007801705f202446f08ccf000e409c0098020802f001c01080110016003416b87ab05263a54009c3a715b60e5c575400f82760b5c05c808f21ba52ca001c00b000e006c00b87a70042003400180cd172a2b641668b848007003400884d3000e00840058321000637840078c27250e3caa007c0831639001e008800f001645745d98007153e15b40098add031e007400c88850fc6007c5d5806300462ebc6f480930b3e2e1c09f8fb702c5008e0078007153e004400f8bab00c645745d984d3003a006444687d51102216c5db85b9001a02f4a168ce51bfa43bc20182d7175a11a42e584b10939007e0068011001e00740238baf017a1e7c6a4800f00262b7400e88f5173245745d9800713be1c6c0068011008e2ebc05e84cb0afe0064440885b0f3e063c072800b00125624791801f00462ec444f8121246e04745d6956d08d639f40bc81bb0099008e0238737031e144474f8030803f1c6c00e80191106198c007801315ba45745d9818f0016100c9e68bb10b9214940d4401d801e004c56e85db000e45745d9800d002200245dc8bb70aee16e439d815510d22ebc00e8bab0afe19ec2708f951afe11440cb80370a2e115a00ec00f001a00445dc915d17662edc2dc8869175e001c00e888d0faa22143f18851153e15b42698063003e2eb4ae485410a7a) (q (ReplayFast.packedGroup 1 0x22002c00700420014272806c800b000c003802100160262001c00f000e0d8c0038021000a0be40f180030bfa148c00581a103b6001c17c80210022) (ReplayFast.packedGroup 0 0x40038f8d000e008400180050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34237 : (runProg 6 (evenMask 217) (s34237,get4 s34237 0) p34237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h56 h64 h70 h78 h80 h87 h90 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34237 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),Z4572,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5728 u56 56),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z7408,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z1105,(R (R Z4939 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1955,Z6737,Z1955,Z1955⟩,⟨(R u124 Z2674 124),(R Z7629 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z386,(R (R Z4072 u26 26) u90 90),Z386,Z386⟩,⟨(R Z1249 u87 87),(R Z5312 u126 126),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2097,(R Z6940 u70 70),Z2097,Z2097⟩,Z2886⟩,⟨⟨(R Z617 u80 80),(R (R Z4406 u56 56) u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1506,(R (R (R Z5582 u56 56) u87 87) u126 126),Z1506,Z1506⟩,⟨(R u107 Z2277 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R Z4680 u56 56),Z1002,Z1002⟩,⟨Z1780,(R (R Z5833 u56 56) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z7452 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,(R (R Z4982 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1996,Z6779,Z1996,Z1996⟩,⟨Z2754,(R Z7677 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z459,(R (R Z4203 u26 26) u90 90),Z459,Z459⟩,⟨Z1360,Z5352,Z1360,Z1360⟩,⟨Z2178,(R Z7003 u70 70),Z2178,Z2178⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u78 Z703 78),(R (R Z4432 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1553 78),(R (R Z5602 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),(R (R Z7322 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z4788,Z1028,Z1028⟩,⟨Z1837,(R (R Z6236 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7504 u31 31),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,⟨Z1155,(R (R Z5195 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2050,(R Z6821 u31 31),Z2050,Z2050⟩,⟨Z2802,(R (R Z7814 u31 31) u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4262 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1410,(R (R Z5438 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2224 43),(R (R (R Z7060 u16 16) u31 31) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z774 u80 80),(R (R Z4449 u26 26) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1622 u87 87),(R (R Z5620 u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2356 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z1077,(R (R (R Z4834 u26 26) u56 56) u90 90),Z1077,Z1077⟩,⟨Z1886,(R Z6490 u64 64),Z1886,Z1886⟩,⟨(R Z2652 u60 60),Z7568,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z3997 u26 26) u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1213,(R (R Z5239 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2081,(R (R (R Z6919 u16 16) u70 70) u80 80),Z2081,Z2081⟩,Z2869⟩,⟨⟨(R Z586 u16 16),Z4328,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1457 124),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2241 107),(R (R Z7151 u31 31) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3105⟩,⟨⟨Z922,Z4480,Z922,Z922⟩,⟨Z1660,(R (R (R Z5639 u26 26) u56 56) u90 90),Z1660,Z1660⟩,⟨(R Z2457 u16 16),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,Z4596,Z990,Z990⟩,⟨Z1749,(R (R Z5748 u56 56) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z7415 u31 31),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1109,Z4954,Z1109,Z1109⟩,⟨Z1965,Z6742,Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z7647,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4088,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1253,(R Z5329 u87 87),Z1253,Z1253⟩,⟨Z2101,(R Z6953 u70 70),Z2101,Z2101⟩,Z2890⟩,⟨⟨(R u45 Z634 45),(R Z4420 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1515,(R (R Z5589 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u45 Z2301 45),(R (R Z7307 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R Z4704 u126 126),Z1006,Z1006⟩,⟨(R u43 Z1789 43),(R Z5845 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z7460 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z260,Z3820,Z260,Z260⟩,⟨Z1136,(R (R Z4986 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2021,(R Z6792 u64 64),Z2021,Z2021⟩,⟨Z2764,(R Z7722 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4212,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1381 u31 31),(R Z5393 u56 56),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2203,(R (R Z7012 u31 31) u70 70),Z2203,Z2203⟩,Z2999⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4436 u26 26) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1601,(R (R Z5607 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2324 109),(R (R Z7328 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,Z4801,Z1034,Z1034⟩,⟨Z1858,(R (R Z6258 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z7525,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z323,Z3880,Z323,Z323⟩,⟨Z1164,(R (R Z5209 u26 26) u90 90),Z1164,Z1164⟩,⟨Z2056,(R Z6847 u64 64),Z2056,Z2056⟩,(R Z2810 u56 56)⟩,⟨⟨(R u107 Z545 107),Z4284,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1418,Z5443,Z1418,Z1418⟩,⟨(R u107 Z2228 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4453 u26 26) u56 56) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1636,(R (R Z5625 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7350 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3359⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z1093,(R Z4847 u126 126),Z1093,Z1093⟩,⟨Z1890,(R Z6622 u31 31),Z1890,Z1890⟩,⟨Z2660,(R Z7577 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z356,Z4004,Z356,Z356⟩,⟨(R Z1224 u56 56),(R (R (R Z5243 u26 26) u56 56) u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2085,(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),Z2085,Z2085⟩,Z2874⟩,⟨⟨(R Z590 u16 16),(R Z4356 u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z7160,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z933 u90 90),(R Z4508 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1669,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1669,Z1669⟩,⟨Z2482,(R (R (R Z7374 u16 16) u31 31) u80 80),Z2482,Z2482⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z994,(R Z4616 u126 126),Z994,Z994⟩,⟨Z1768,(R Z5794 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z7425,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z192,Z3767,Z192,Z192⟩,⟨Z1113,Z4959,Z1113,Z1113⟩,⟨Z1975,(R (R Z6765 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z7655,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4116 u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1279 u26 26),(R (R Z5343 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6967 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4424 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1519,(R (R Z5593 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u45 Z2309 45),(R (R Z7313 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1010,(R Z4732 u126 126),Z1010,Z1010⟩,⟨Z1807,(R (R Z5864 u56 56) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2553 113),Z7474,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3845,Z302,Z302⟩,⟨(R Z1144 u70 70),(R Z5000 u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2038,Z6801,Z2038,Z2038⟩,⟨Z2776,(R Z7772 u31 31),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z498 78),Z4224,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,(R Z5420 u87 87),Z1388,Z1388⟩,⟨(R u43 Z2213 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z724,(R (R Z4441 u26 26) u90 90),Z724,Z724⟩,⟨Z1608,(R (R Z5611 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u109 Z2328 109),(R (R Z7332 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,(R (R Z4826 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1867,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R Z7538 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨Z1201,Z5215,Z1201,Z1201⟩,⟨Z2064,(R Z6868 u64 64),Z2064,Z2064⟩,Z2819⟩,⟨⟨(R u107 Z554 107),(R Z4314 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5457,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2233 107),Z7089,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z5630 u26 26) u90 90) u126 126),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7357 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3392⟩⟩,⟨⟨⟨Z174,Z3715,Z174,Z174⟩,⟨Z1097,(R (R Z4899 u56 56) u126 126),Z1097,Z1097⟩,⟨(R u109 Z1924 109),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2665 124),(R Z7604 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z369,Z4048,Z369,Z369⟩,⟨Z1241,Z5253,Z1241,Z1241⟩,⟨Z2089,(R (R (R Z6928 u16 16) u70 70) u80 80),Z2089,Z2089⟩,Z2878⟩,⟨⟨Z605,(R (R (R Z4372 u26 26) u87 87) u90 90),Z605,Z605⟩,⟨(R Z1489 u31 31),(R (R Z5530 u87 87) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2269 107),(R (R Z7176 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z959,Z4524,Z959,Z959⟩,⟨(R Z1675 u80 80),(R (R (R Z5652 u26 26) u90 90) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2486 u80 80),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3559,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,(R Z4636 u56 56),Z998,Z998⟩,⟨Z1773,(R (R Z5812 u56 56) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2523 49),Z7430,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1122,(R (R Z4977 u87 87) u126 126),Z1122,Z1122⟩,⟨(R Z1992 u70 70),(R (R Z6773 u16 16) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2731,(R Z7663 u31 31),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1302 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2155,(R Z6977 u70 70),Z2155,Z2155⟩,Z2942⟩,⟨⟨(R u109 Z659 109),(R (R Z4428 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1534,(R (R Z5598 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u109 Z2313 109),(R (R Z7317 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,(R Z4747 u56 56),Z1021,Z1021⟩,⟨(R u107 Z1827 107),(R Z6068 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7485 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1149,Z5050,Z1149,Z1149⟩,⟨Z2046,(R Z6810 u31 31),Z2046,Z2046⟩,⟨(R Z2785 u126 126),(R Z7793 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,(R Z4246 u126 126),Z512,Z512⟩,⟨Z1395,(R (R Z5434 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u43 Z2218 43),(R (R Z7054 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4445 u26 26) u90 90),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1617,(R (R Z5616 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u45 Z2332 45),(R (R Z7336 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3324⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1044,(R (R Z4830 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1879,Z6450,Z1879,Z1879⟩,⟨Z2628,Z7552,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u87 87),Z3926,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1206,(R (R Z5235 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2077,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2077,Z2077⟩,(R Z2837 u87 87)⟩,⟨⟨Z559,(R (R Z4319 u26 26) u90 90),Z559,Z559⟩,⟨Z1447,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2237 107),Z7108,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z904 u26 26),(R (R Z4467 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1653,(R (R (R Z5634 u26 26) u56 56) u90 90),Z1653,Z1653⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7362 u16 16) u31 31) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3412⟩⟩,⟨⟨⟨Z179,Z3722,Z179,Z179⟩,⟨Z1101,(R Z4923 u87 87),Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R (R Z6732 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2669 124),(R Z7617 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4064,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1245,(R Z5283 u126 126),Z1245,Z1245⟩,⟨Z2093,(R Z6933 u70 70),Z2093,Z2093⟩,Z2882⟩,⟨⟨(R Z613 u80 80),(R Z4388 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1496,(R (R Z5564 u87 87) u126 126),Z1496,Z1496⟩,⟨(R u107 Z2273 107),(R (R Z7295 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3180 u64 64)⟩,⟨⟨Z972,Z4552,Z972,Z972⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5691 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z7399,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z4576 u56 56),Z986,Z986⟩,⟨Z1731,(R Z5730 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z7410 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1106,(R Z4950 u126 126),Z1106,Z1106⟩,⟨Z1956,Z6738,Z1956,Z1956⟩,⟨Z2677,(R Z7631 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z389,Z4076,Z389,Z389⟩,⟨(R Z1250 u87 87),(R (R Z5314 u26 26) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2098,(R Z6941 u70 70),Z2098,Z2098⟩,Z2887⟩,⟨⟨Z618,(R (R Z4408 u56 56) u87 87),Z618,Z618⟩,⟨Z1507,(R (R Z5586 u87 87) u126 126),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R Z4688 u126 126),Z1003,Z1003⟩,⟨Z1781,(R Z5834 u56 56),Z1781,Z1781⟩,⟨(R u49 Z2529 49),Z7455,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3813,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1130,(R (R Z4983 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2017,Z6781,Z2017,Z2017⟩,⟨(R Z2756 u56 56),(R Z7684 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z463,(R (R Z4204 u26 26) u90 90),Z463,Z463⟩,⟨Z1362,(R Z5361 u126 126),Z1362,Z1362⟩,⟨Z2195,(R Z7004 u70 70),Z2195,Z2195⟩,(R u124 Z2975 124)⟩,⟨⟨(R u78 Z716 78),(R (R Z4433 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u78 Z1559 78),(R (R Z5603 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2321 109),(R (R Z7323 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R Z4795 u56 56),Z1029,Z1029⟩,⟨Z1844,(R (R Z6238 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u49 Z2588 49),Z7506,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3876,Z317,Z317⟩,⟨Z1158,Z5197,Z1158,Z1158⟩,⟨Z2051,Z6824,Z2051,Z2051⟩,⟨Z2804,(R (R Z7817 u31 31) u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4264 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1411,(R (R (R Z5439 u26 26) u56 56) u90 90),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R (R Z7062 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z775 u80 80),(R (R Z4450 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1623 u87 87),(R (R (R Z5621 u26 26) u56 56) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2357 109),(R (R Z7341 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨(R Z1089 u87 87),(R (R (R Z4836 u26 26) u90 90) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1887,(R Z6502 u31 31),Z1887,Z1887⟩,⟨(R (R Z2653 u56 56) u60 60),Z7569,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z3998 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,(R (R Z5240 u26 26) u90 90),Z1215,Z1215⟩,⟨Z2082,(R (R (R Z6920 u16 16) u70 70) u80 80),Z2082,Z2082⟩,Z2870⟩,⟨⟨(R Z587 u16 16),Z4340,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1458 124),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2242,Z7152,Z2242,Z2242⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z930 u90 90),Z4484,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1662,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1662,Z1662⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7370 u16 16) u31 31) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,Z4600,Z991,Z991⟩,⟨Z1754,(R Z5749 u56 56),Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z7419,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨Z1110,Z4955,Z1110,Z1110⟩,⟨Z1967,Z6745,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z7651 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4092,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1254,(R (R Z5340 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6959 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2891⟩,⟨⟨(R u45 Z637 45),(R (R Z4421 u26 26) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1516,(R (R Z5590 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u45 Z2305 45),(R (R Z7308 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,Z4708,Z1007,Z1007⟩,⟨(R u43 Z1792 43),(R (R Z5848 u56 56) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2550 113),(R Z7464 u31 31),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3823,Z263,Z263⟩,⟨Z1139,(R (R (R Z4987 u26 26) u56 56) u90 90),Z1139,Z1139⟩,⟨Z2022,Z6794,Z2022,Z2022⟩,⟨Z2770,(R Z7740 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z486 78),Z4214,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1382 u31 31),(R Z5408 u56 56),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2204,(R (R (R Z7015 u31 31) u64 64) u70 70),Z2204,Z2204⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4437 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1602,(R (R Z5608 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 Z2325 109),(R (R Z7329 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4804,Z1036,Z1036⟩,⟨Z1859,(R (R Z6260 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z7526,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨Z2058,(R Z6856 u31 31),Z2058,Z2058⟩,Z2815⟩,⟨⟨(R u107 Z547 107),Z4294,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,Z5445,Z1419,Z1419⟩,⟨(R u107 Z2229 107),Z7068,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4454 u26 26) u56 56) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z5626 u26 26) u90 90),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3375⟩⟩,⟨⟨⟨Z165,Z3710,Z165,Z165⟩,⟨(R Z1094 u87 87),(R Z4855 u56 56),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z6626 u31 31) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,Z7588,Z2661,Z2661⟩⟩,⟨⟨Z359,Z4008,Z359,Z359⟩,⟨Z1238,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1238,Z1238⟩,⟨Z2086,(R (R (R Z6925 u16 16) u70 70) u80 80),Z2086,Z2086⟩,Z2875⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4369 u26 26) u87 87) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1471,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1471,Z1471⟩,⟨(R u43 Z2247 43),Z7164,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z934 u90 90),Z4512,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1672 u80 80),(R (R Z5646 u26 26) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R Z2483 u80 80),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z4620,Z995,Z995⟩,⟨Z1769,(R Z5798 u56 56),Z1769,Z1769⟩,⟨(R u113 Z2520 113),(R Z7426 u31 31),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z193,Z3771,Z193,Z193⟩,⟨Z1114,(R Z4962 u56 56),Z1114,Z1114⟩,⟨Z1986,(R (R Z6766 u16 16) u80 80),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7656,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨Z1292,(R (R Z5344 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6970 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4425 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(R (R (R Z5594 u26 26) u56 56) u90 90),Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R (R Z7314 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z4736,Z1016,Z1016⟩,⟨(R u107 Z1815 107),(R (R Z5871 u56 56) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z7475,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z303,Z3847,Z303,Z303⟩,⟨(R Z1145 u70 70),(R Z5010 u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2041,Z6803,Z2041,Z2041⟩,⟨(R Z2781 u126 126),(R (R Z7775 u31 31) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z500,Z4236,Z500,Z500⟩,⟨Z1390,(R (R Z5431 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R (R Z7030 u64 64) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R Z746 u16 16),(R (R Z4442 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1610,(R (R Z5612 u26 26) u90 90),Z1610,Z1610⟩,⟨Z2329,(R (R Z7333 u16 16) u80 80),Z2329,Z2329⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,(R (R Z4827 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1870,Z6316,Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R Z7539 u31 31),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨Z1202,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1202,Z1202⟩,⟨Z2067,(R Z6873 u64 64),Z2067,Z2067⟩,Z2821⟩,⟨⟨(R u107 Z556 107),(R Z4316 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1444,Z5463,Z1444,Z1444⟩,⟨(R u107 Z2234 107),(R Z7094 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5631 u26 26) u90 90),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7358 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3395⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1098,(R Z4900 u56 56),Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R Z6722 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,(R Z7608 u31 31),Z2666,Z2666⟩⟩,⟨⟨Z372,Z4056,Z372,Z372⟩,⟨Z1242,(R Z5256 u126 126),Z1242,Z1242⟩,⟨Z2090,(R (R (R Z6929 u16 16) u70 70) u80 80),Z2090,Z2090⟩,Z2879⟩,⟨⟨Z606,(R Z4376 u87 87),Z606,Z606⟩,⟨(R Z1490 u31 31),(R Z5534 u87 87),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2270 107),(R (R Z7184 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z960,Z4532,Z960,Z960⟩,⟨(R Z1676 u80 80),(R Z5661 u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R Z4644 u126 126),Z999,Z999⟩,⟨Z1774,(R Z5816 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z7433 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1123,(R (R Z4979 u26 26) u90 90),Z1123,Z1123⟩,⟨(R Z1993 u70 70),(R (R Z6774 u16 16) u80 80),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2734,(R Z7664 u31 31),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z437 65),(R Z4200 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5348 u26 26) u56 56) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,(R Z6978 u70 70),Z2175,Z2175⟩,Z2946⟩,⟨⟨(R u109 Z660 109),(R (R Z4429 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5599 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2314 109),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z4771 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R Z6088 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z7489,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1151,(R (R Z5052 u56 56) u126 126),Z1151,Z1151⟩,⟨Z2047,(R Z6817 u64 64),Z2047,Z2047⟩,⟨(R Z2786 u126 126),(R Z7797 u31 31),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4248 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1407,(R (R Z5435 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2221 43),(R (R Z7056 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z767,(R (R Z4446 u26 26) u90 90),Z767,Z767⟩,⟨(R Z1619 u87 87),(R (R Z5617 u26 26) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2334 45),(R (R Z7337 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩⟩,⟨⟨⟨Z148,Z3680,Z148,Z148⟩,⟨Z1045,(R (R Z4831 u26 26) u90 90),Z1045,Z1045⟩,⟨Z1882,Z6454,Z1882,Z1882⟩,⟨(R (R Z2649 u56 56) u60 60),Z7553,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z348,Z3976,Z348,Z348⟩,⟨Z1207,(R (R Z5236 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2078,(R (R (R Z6901 u16 16) u70 70) u80 80),Z2078,Z2078⟩,(R Z2838 u87 87)⟩,⟨⟨Z565,(R (R Z4320 u26 26) u90 90),Z565,Z565⟩,⟨(R u124 Z1448 124),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2238 107),(R Z7110 u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3102 124)⟩,⟨⟨Z906,(R (R Z4468 u26 26) u90 90),Z906,Z906⟩,⟨Z1655,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7363 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3413⟩⟩,⟨⟨⟨Z180,Z3733,Z180,Z180⟩,⟨Z1102,(R (R Z4924 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1939,Z6734,Z1939,Z1939⟩,⟨(R u124 Z2671 124),Z7619,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4068 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1246,(R Z5290 u126 126),Z1246,Z1246⟩,⟨Z2094,(R Z6934 u70 70),Z2094,Z2094⟩,Z2883⟩,⟨⟨(R Z614 u80 80),(R Z4392 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1497,(R Z5576 u87 87),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7297 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3181 u64 64)⟩,⟨⟨Z982,Z4556,Z982,Z982⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5700 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z7401,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),Z4588,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,(R Z5734 u56 56),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z7411,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z1107,(R Z4952 u87 87),Z1107,Z1107⟩,⟨Z1962,(R Z6740 u31 31),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7644 u31 31),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z398,Z4080,Z398,Z398⟩,⟨(R Z1251 u87 87),(R (R (R Z5327 u26 26) u87 87) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2099,(R Z6942 u70 70),Z2099,Z2099⟩,Z2888⟩,⟨⟨(R u45 Z631 45),(R (R Z4414 u87 87) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1513,(R (R Z5587 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u45 Z2299 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z4692,Z1004,Z1004⟩,⟨Z1782,(R Z5837 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z7456,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,Z3817,Z251,Z251⟩,⟨Z1132,(R (R Z4984 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2018,Z6788,Z2018,Z2018⟩,⟨(R Z2757 u56 56),(R Z7686 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z474,Z4206,Z474,Z474⟩,⟨Z1368,Z5365,Z1368,Z1368⟩,⟨Z2201,(R Z7005 u70 70),Z2201,Z2201⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4434 u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (R Z5604 u26 26) u56 56) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2322 109),(R (R Z7325 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R Z4799 u87 87),Z1031,Z1031⟩,⟨Z1850,(R (R Z6240 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z7507,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3878,Z318,Z318⟩,⟨Z1160,(R Z5206 u126 126),Z1160,Z1160⟩,⟨Z2053,(R Z6828 u64 64),Z2053,Z2053⟩,⟨Z2805,(R Z7836 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u43 Z531 43),Z4268,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z776,(R (R Z4451 u26 26) u90 90),Z776,Z776⟩,⟨(R Z1624 u87 87),(R (R (R Z5623 u26 26) u90 90) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3352⟩⟩,⟨⟨⟨Z160,Z3690,Z160,Z160⟩,⟨(R Z1090 u87 87),(R (R Z4837 u26 26) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1888,Z6588,Z1888,Z1888⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7570 u31 31),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z353,(R (R Z3999 u26 26) u90 90),Z353,Z353⟩,⟨Z1218,(R (R Z5241 u26 26) u90 90),Z1218,Z1218⟩,⟨Z2083,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2083,Z2083⟩,Z2872⟩,⟨⟨(R Z588 u16 16),Z4342,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1459 124),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2243 43),Z7155,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z931 u90 90),Z4496,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1664,(R (R Z5642 u26 26) u90 90),Z1664,Z1664⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7371 u16 16) u31 31) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z4604,Z992,Z992⟩,⟨Z1755,(R Z5752 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z7422 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3764,Z190,Z190⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1969,Z6746,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7652 u31 31),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4104,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1270,(R (R Z5341 u26 26) u90 90),Z1270,Z1270⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6962 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2892⟩,⟨⟨(R u45 Z638 45),(R (R Z4422 u26 26) u90 90),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1517,(R (R Z5591 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u45 Z2307 45),(R (R Z7310 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R (R Z4716 u56 56) u126 126),Z1008,Z1008⟩,⟨(R u43 Z1801 43),(R (R Z5858 u56 56) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2551 113),(R (R Z7467 u31 31) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3830,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1142 u70 70),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2032,Z6796,Z2032,Z2032⟩,⟨Z2772,(R (R Z7747 u31 31) u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z492 78),Z4216,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1385 u31 31),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2206,(R (R Z7021 u64 64) u70 70),Z2206,Z2206⟩,(R u43 Z3015 43)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4438 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1604,(R (R Z5609 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 Z2326 109),(R (R Z7330 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,(R Z4809 u56 56),Z1037,Z1037⟩,⟨Z1862,(R (R (R Z6262 u16 16) u31 31) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z7530 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨(R Z1169 u31 31),Z5213,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2060,(R Z6857 u31 31),Z2060,Z2060⟩,Z2816⟩,⟨⟨(R u107 Z548 107),Z4296,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,Z5446,Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z7082,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4455 u26 26) u56 56) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z5627 u26 26) u90 90),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7354 u16 16) u31 31) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3384⟩⟩,⟨⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1095,(R Z4857 u126 126),Z1095,Z1095⟩,⟨(R u45 Z1904 45),(R (R Z6628 u31 31) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2662 124),(R Z7597 u31 31),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z365,Z4012,Z365,Z365⟩,⟨Z1239,(R (R Z5246 u26 26) u90 90),Z1239,Z1239⟩,⟨Z2087,(R (R (R Z6926 u16 16) u70 70) u80 80),Z2087,Z2087⟩,Z2876⟩,⟨⟨Z593,(R (R (R Z4370 u26 26) u87 87) u90 90),Z593,Z593⟩,⟨(R Z1487 u31 31),(R Z5521 u87 87),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u43 Z2249 43),(R (R Z7174 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z936,Z4516,Z936,Z936⟩,⟨Z1673,(R (R (R (R Z5648 u26 26) u56 56) u90 90) u126 126),Z1673,Z1673⟩,⟨(R Z2484 u80 80),(R (R Z7377 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,Z4624,Z996,Z996⟩,⟨Z1771,(R Z5807 u56 56),Z1771,Z1771⟩,⟨(R u113 Z2521 113),Z7428,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1115,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1115,Z1115⟩,⟨Z1990,(R (R Z6767 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R Z7659 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,(R (R Z5345 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6973 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4426 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1523,Z1523⟩,⟨(R u45 Z2311 45),(R (R Z7315 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R (R Z4738 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z5998 u31 31),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z7480,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z305,Z3854,Z305,Z305⟩,⟨(R Z1146 u70 70),(R Z5032 u56 56),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2043,Z6806,Z2043,Z2043⟩,⟨(R Z2782 u126 126),Z7783,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4238 u56 56),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1391,(R (R Z5432 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u43 Z2216 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4443 u26 26) u90 90),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1611,(R (R (R Z5613 u26 26) u56 56) u90 90),Z1611,Z1611⟩,⟨(R u45 Z2330 45),(R (R Z7334 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,(R (R Z4828 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1876,Z6336,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R Z7545 u31 31) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,Z3886,Z341,Z341⟩,⟨Z1203,(R Z5230 u87 87),Z1203,Z1203⟩,⟨(R Z2070 u56 56),Z6875,(R Z2070 u56 56),(R Z2070 u56 56)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u107 Z557 107),(R (R Z4317 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1445,(R Z5477 u56 56),Z1445,Z1445⟩,⟨(R u107 Z2235 107),Z7101,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4465 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5632 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7359 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3399⟩⟩,⟨⟨⟨Z176,Z3719,Z176,Z176⟩,⟨Z1099,(R Z4903 u126 126),Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R (R Z6730 u64 64) u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2667,(R (R Z7611 u31 31) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z374 u16 16),Z4060,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1243,(R Z5264 u56 56),Z1243,Z1243⟩,⟨Z2091,(R (R (R Z6930 u16 16) u70 70) u80 80),Z2091,Z2091⟩,Z2880⟩,⟨⟨Z607,(R Z4380 u87 87),Z607,Z607⟩,⟨Z1493,(R (R Z5540 u87 87) u126 126),Z1493,Z1493⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7293 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3176⟩,⟨⟨Z970,(R Z4540 u56 56),Z970,Z970⟩,⟨(R Z1677 u80 80),Z5662,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2505 49),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,Z4648,Z1000,Z1000⟩,⟨Z1775,(R Z5819 u56 56),Z1775,Z1775⟩,⟨(R u49 Z2525 49),Z7447,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1125,(R (R Z4980 u26 26) u90 90),Z1125,Z1125⟩,⟨(R Z1994 u70 70),(R (R Z6775 u16 16) u80 80),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2742,(R (R Z7666 u31 31) u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4201 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5350 u26 26) u90 90) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2176,(R (R Z6981 u64 64) u70 70),Z2176,Z2176⟩,Z2952⟩,⟨⟨(R u109 Z663 109),(R (R Z4430 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1547,(R (R Z5600 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u109 Z2315 109),(R (R Z7320 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,(R Z4782 u126 126),Z1026,Z1026⟩,⟨(R u107 Z1830 107),(R (R Z6108 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2574,Z7492,Z2574,Z2574⟩⟩,⟨⟨Z310,Z3873,Z310,Z310⟩,⟨Z1152,(R Z5053 u56 56),Z1152,Z1152⟩,⟨Z2048,Z6819,Z2048,Z2048⟩,⟨Z2787,(R (R Z7802 u31 31) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z521 43),Z4252,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1408,(R (R Z5436 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2222 43),(R (R Z7058 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z772 u80 80),(R (R Z4447 u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1620 u87 87),(R (R Z5618 u26 26) u90 90),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2335 45),(R (R Z7338 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3326⟩⟩,⟨⟨⟨Z150,Z3682,Z150,Z150⟩,⟨Z1065,(R (R Z4832 u26 26) u90 90),Z1065,Z1065⟩,⟨Z1884,(R Z6462 u31 31),Z1884,Z1884⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7556 u64 64),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z349 u87 87),Z3984,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1209,(R (R Z5237 u26 26) u90 90),Z1209,Z1209⟩,⟨Z2079,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2079,Z2079⟩,(R Z2839 u87 87)⟩,⟨⟨Z579,Z4322,Z579,Z579⟩,⟨(R u124 Z1449 124),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2239 107),(R Z7117 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z908 u26 26),Z4472,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1656,(R (R Z5637 u26 26) u90 90),Z1656,Z1656⟩,⟨Z2435,(R (R Z7364 u16 16) u80 80),Z2435,Z2435⟩,Z3418⟩⟩,⟨⟨⟨Z182,Z3735,Z182,Z182⟩,⟨Z1103,Z4925,Z1103,Z1103⟩,⟨Z1943,Z6735,Z1943,Z1943⟩,⟨(R u124 Z2672 124),(R Z7622 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4069 u26 26) u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1247,(R Z5305 u126 126),Z1247,Z1247⟩,⟨Z2095,(R Z6937 u70 70),Z2095,Z2095⟩,Z2884⟩,⟨⟨Z615,(R Z4400 u87 87),Z615,Z615⟩,⟨Z1499,(R (R Z5577 u56 56) u87 87),Z1499,Z1499⟩,⟨(R u107 Z2275 107),(R (R Z7298 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z983 u87 87),Z4560,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5707 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7405,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z4592,Z989,Z989⟩,⟨Z1745,(R Z5745 u126 126),Z1745,Z1745⟩,⟨(R u113 Z2514 113),Z7414,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨Z1108,(R (R Z4953 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1964,Z6741,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z7646,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4084,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1252 u87 87),(R Z5328 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2100,(R (R Z6945 u64 64) u70 70),Z2100,Z2100⟩,Z2889⟩,⟨⟨(R u45 Z633 45),(R (R Z4416 u87 87) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1514,(R (R Z5588 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u45 Z2300 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,(R Z4696 u56 56),Z1005,Z1005⟩,⟨Z1784,(R Z5843 u56 56),Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z7457,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z259,Z3818,Z259,Z259⟩,⟨Z1134,(R (R Z4985 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2020,Z6790,Z2020,Z2020⟩,⟨Z2763,Z7719,Z2763,Z2763⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4208,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1369,Z5382,Z1369,Z1369⟩,⟨Z2202,(R (R Z7008 u64 64) u70 70),Z2202,Z2202⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4435 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1599,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1599,Z1599⟩,⟨(R u109 Z2323 109),(R (R Z7327 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,(R (R Z4800 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1853,(R (R Z6256 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7511 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3879,Z320,Z320⟩,⟨Z1161,(R Z5208 u87 87),Z1161,Z1161⟩,⟨Z2054,Z6843,Z2054,Z2054⟩,⟨Z2807,(R Z7839 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z542 107),Z4280,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,(R (R Z5442 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4452 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R (R Z5624 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R (R Z7349 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨(R Z1091 u87 87),Z4838,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1889,(R Z6602 u31 31),Z1889,Z1889⟩,⟨(R u124 Z2659 124),Z7574,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z354,(R (R Z4000 u26 26) u90 90),Z354,Z354⟩,⟨(R Z1223 u56 56),(R (R Z5242 u26 26) u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2084,(R (R (R Z6923 u16 16) u70 70) u80 80),Z2084,Z2084⟩,Z2873⟩,⟨⟨Z589,(R Z4354 u56 56),Z589,Z589⟩,⟨(R Z1460 u90 90),(R (R (R (R Z5517 u26 26) u56 56) u87 87) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2244 43),Z7158,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z932,(R Z4506 u126 126),Z932,Z932⟩,⟨Z1666,(R (R (R Z5643 u26 26) u56 56) u90 90),Z1666,Z1666⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7373 u16 16) u31 31) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R Z4608 u56 56),Z993,Z993⟩,⟨Z1756,(R Z5792 u56 56),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z7424,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z191,Z3765,Z191,Z191⟩,⟨Z1112,Z4958,Z1112,Z1112⟩,⟨Z1972,(R (R Z6764 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2718 113),Z7654,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4108 u56 56),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1278 u26 26),(R (R Z5342 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6963 u31 31) u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4423 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1518,(R (R Z5592 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u45 Z2308 45),(R (R (R Z7312 u16 16) u31 31) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R Z4720 u56 56),Z1009,Z1009⟩,⟨(R u43 Z1802 43),(R Z5862 u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),(R Z7473 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨Z1143,(R (R Z4990 u26 26) u90 90),Z1143,Z1143⟩,⟨Z2035,(R Z6798 u31 31),Z2035,Z2035⟩,⟨Z2773,(R Z7762 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z496 78),Z4220,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,(R Z5419 u87 87),Z1387,Z1387⟩,⟨(R u43 Z2212 43),(R Z7023 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4440 u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1605,(R (R Z5610 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 Z2327 109),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1038,Z1038⟩,⟨Z1863,(R (R (R Z6264 u16 16) u31 31) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z7531 u31 31),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z3883,Z331,Z331⟩,⟨(R Z1173 u31 31),Z5214,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2062,(R (R Z6862 u31 31) u64 64),Z2062,Z2062⟩,Z2818⟩,⟨⟨(R u107 Z551 107),Z4312,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5447,Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z7086,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4456 u26 26) u56 56) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z5628 u26 26) u56 56) u90 90),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7356 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3385⟩⟩,⟨⟨⟨Z173,Z3713,Z173,Z173⟩,⟨Z1096,(R Z4894 u56 56),Z1096,Z1096⟩,⟨(R u109 Z1918 109),Z6654,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),Z7601,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z366,(R Z4034 u56 56),Z366,Z366⟩,⟨Z1240,Z5247,Z1240,Z1240⟩,⟨Z2088,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2088,Z2088⟩,Z2877⟩,⟨⟨Z599,(R (R (R Z4371 u26 26) u87 87) u90 90),Z599,Z599⟩,⟨(R Z1488 u31 31),(R Z5524 u87 87),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u43 Z2251 43),(R (R Z7175 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z941,Z4520,Z941,Z941⟩,⟨(R Z1674 u80 80),(R (R (R Z5649 u26 26) u56 56) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2485 u80 80),(R (R Z7379 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3557,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z4632,Z997,Z997⟩,⟨Z1772,(R Z5809 u126 126),Z1772,Z1772⟩,⟨Z2522,Z7429,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1119,(R (R Z4975 u56 56) u87 87),Z1119,Z1119⟩,⟨(R Z1991 u70 70),(R (R Z6769 u16 16) u80 80),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2726 113),(R Z7661 u31 31),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z429,Z4194,Z429,Z429⟩,⟨(R Z1301 u90 90),(R (R Z5346 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6974 u31 31) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z657 109),(R (R Z4427 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1528,(R (R Z5597 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R (R Z7316 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1020,Z4742,Z1020,Z1020⟩,⟨(R u107 Z1819 107),(R Z6044 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7482 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z306,Z3861,Z306,Z306⟩,⟨(R Z1147 u70 70),(R Z5034 u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2044,Z6809,Z2044,Z2044⟩,⟨(R Z2784 u126 126),(R Z7786 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4240 u56 56),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1394,(R (R Z5433 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u43 Z2217 43),(R (R Z7053 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4444 u26 26) u90 90),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1614,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R (R (R Z7335 u16 16) u31 31) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3321⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨Z1042,(R (R Z4829 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1878,Z6354,Z1878,Z1878⟩,⟨Z2626,Z7546,Z2626,Z2626⟩⟩,⟨⟨Z344,(R Z3918 u87 87),Z344,Z344⟩,⟨Z1204,(R (R Z5233 u87 87) u126 126),Z1204,Z1204⟩,⟨Z2076,(R Z6877 u64 64),Z2076,Z2076⟩,(R Z2836 u87 87)⟩,⟨⟨(R u107 Z558 107),(R (R Z4318 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1446 124),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2236 107),Z7107,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3100 124)⟩,⟨⟨Z883,(R (R Z4466 u26 26) u90 90),Z883,Z883⟩,⟨Z1652,(R (R Z5633 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3401⟩⟩,⟨⟨⟨Z178,Z3721,Z178,Z178⟩,⟨Z1100,Z4922,Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z6731,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),Z7615,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z376,Z4062,Z376,Z376⟩,⟨Z1244,(R Z5266 u126 126),Z1244,Z1244⟩,⟨Z2092,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2092,Z2092⟩,Z2881⟩,⟨⟨(R Z612 u80 80),(R Z4384 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1494,(R Z5541 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R (R Z7294 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z971,(R Z4548 u126 126),Z971,Z971⟩,⟨Z1678,(R Z5685 u126 126),Z1678,Z1678⟩,⟨(R u113 Z2506 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z1001,Z4676,Z1001,Z1001⟩,⟨Z1779,(R Z5828 u56 56),Z1779,Z1779⟩,⟨(R u49 Z2527 49),Z7448,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1126,(R (R Z4981 u26 26) u90 90),Z1126,Z1126⟩,⟨(R Z1995 u70 70),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2751,Z7673,Z2751,Z2751⟩⟩,⟨⟨Z455,(R (R Z4202 u26 26) u90 90),Z455,Z455⟩,⟨Z1306,(R (R Z5351 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2177,(R (R Z7001 u31 31) u70 70),Z2177,Z2177⟩,Z2963⟩,⟨⟨(R u109 Z664 109),(R (R Z4431 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1548 78),(R (R Z5601 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2316 109),(R (R Z7321 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R (R Z4786 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1833,(R Z6202 u31 31),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z7502,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z3874,Z314,Z314⟩,⟨Z1154,(R Z5056 u126 126),Z1154,Z1154⟩,⟨Z2049,Z6820,Z2049,Z2049⟩,⟨Z2801,(R (R Z7811 u31 31) u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z522 43),(R Z4260 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1409,(R (R Z5437 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u43 Z2223 43),(R (R Z7059 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z773 u80 80),(R (R Z4448 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1621,(R (R Z5619 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u45 Z2337 45),(R (R Z7339 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩⟩,⟨⟨⟨Z156,Z3683,Z156,Z156⟩,⟨Z1076,(R (R Z4833 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1885,(R Z6464 u31 31),Z1885,Z1885⟩,⟨(R Z2651 u56 56),Z7558,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),(R Z3996 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1212,(R (R Z5238 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2080,(R (R (R Z6918 u16 16) u70 70) u80 80),Z2080,Z2080⟩,Z2868⟩,⟨⟨Z581,Z4324,Z581,Z581⟩,⟨Z1456,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2240 107),(R Z7137 u31 31),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3104 124)⟩,⟨⟨Z921,Z4476,Z921,Z921⟩,⟨Z1658,(R (R Z5638 u26 26) u90 90),Z1658,Z1658⟩,⟨(R Z2456 u64 64),(R (R Z7366 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3432⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z1104,(R Z4935 u126 126),Z1104,Z1104⟩,⟨Z1949,Z6736,Z1949,Z1949⟩,⟨Z2673,(R Z7626 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z385,(R (R Z4070 u26 26) u90 90),Z385,Z385⟩,⟨(R Z1248 u87 87),(R (R Z5308 u56 56) u126 126),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2096,(R (R Z6938 u31 31) u70 70),Z2096,Z2096⟩,Z2885⟩,⟨⟨(R Z616 u80 80),(R Z4404 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1501,(R (R Z5579 u87 87) u126 126),Z1501,Z1501⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7299 u16 16) u31 31) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3183⟩,⟨⟨(R Z984 u87 87),Z4568,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5726,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z7406,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34237 ok34237)
