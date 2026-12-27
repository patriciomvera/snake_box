import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s9417 : Store4 := (node (node (node (node (node (lf 2617368583) (lf 6241820749) (lf 1044938478381236284) (lf 2617368583)) (node (lf 26940786663433) (lf 3359007) (lf 26940786663433) (lf 26940786663433)) (node (lf 93694038668630720082395158) (lf 12214829110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1062970472298815684) (lf 954873077803057216) (lf 1062970472298815684) (lf 1062970472298815684))) (node (node (lf 113261375897743) (lf 13282160193960348811304) (lf 846777889042399268) (lf 113261375897743)) (node (lf 24741897609229) (lf 3547567) (lf 24741897609229) (lf 24741897609229)) (node (lf 137451705688218) (lf 16107143280) (lf 137451705688218) (lf 137451705688218)) (node (lf 53331750363153) (lf 936823494652755976) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 101715631349911) (lf 132507192107185) (lf 846777889042399270) (lf 101715631349911)) (node (lf 26941189349415) (lf 3228009) (lf 26941189349415) (lf 26941189349415)) (node (lf 12819325111) (lf 95665833492520) (lf 12819325111) (lf 12819325111)) (node (lf 729159) (lf 96760244764684) (lf 729159) (lf 729159))) (node (node (lf 10551960982613777399822) (lf 8389615675) (lf 8560226095687728234544) (lf 10551960982613777399822)) (node (lf 132503030849681) (lf 10603986974) (lf 132503030849681) (lf 132503030849681)) (node (lf 1630279) (lf 95665833639982) (lf 1630279) (lf 1630279)) (node (lf 14564368537) (lf 8781496933888400261134) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 40134926016521) (lf 1810637) (lf 114354578309156) (lf 40134926016521)) (node (lf 31339370061861) (lf 3490079) (lf 31339370061861) (lf 31339370061861)) (node (lf 12752183446) (lf 13422362688) (lf 12752183446) (lf 12752183446)) (node (lf 100949364644900102929432590) (lf 116556554731584) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 1220629) (lf 1941613) (lf 936852081955274788) (lf 1220629)) (node (lf 59926403964941) (lf 3408207) (lf 59926403964941) (lf 59926403964941)) (node (lf 68723570860085) (lf 783705504295010320) (lf 68723570860085) (lf 68723570860085)) (node (lf 132505178595529) (lf 846751500763185160) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 101715631349897) (lf 132507057660081) (lf 1044938474622779430) (lf 101715631349897)) (node (lf 61026049777679) (lf 3252619) (lf 61026049777679) (lf 61026049777679)) (node (lf 12819292319) (lf 109957605818408) (lf 12819292319) (lf 12819292319)) (node (lf 974871) (lf 103358119886860) (lf 974871) (lf 974871))) (node (node (lf 10805829785) (lf 2048190) (lf 8560226102284798001212) (lf 10805829785)) (node (lf 33538661834773) (lf 1015848) (lf 33538661834773) (lf 33538661834773)) (node (lf 99135754527527676485877828) (lf 1080959575597514798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 761931) (lf 846758097833050132) (lf 761931) (lf 761931)))) (node (node (node (lf 109961364504713) (lf 12986944728738600517712) (lf 103358119886884) (lf 109961364504713)) (node (lf 57727112224777) (lf 3506485) (lf 57727112224777) (lf 57727112224777)) (node (lf 31339772813337) (lf 786496) (lf 31339772813337) (lf 31339772813337)) (node (lf 1071971074416623758) (lf 1080980467123880020) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 3691192343) (lf 13503521126143666798638) (lf 1098981670956531748) (lf 3691192343)) (node (lf 33538393350157) (lf 3539285) (lf 33538393350157) (lf 33538393350157)) (node (lf 1564735) (lf 819734305340571664) (lf 1564735) (lf 1564735)) (node (lf 696403) (lf 1098953083654127624) (lf 696403) (lf 696403))) (node (node (lf 1302683) (lf 2007157) (lf 846773490995822634) (lf 1302683)) (node (lf 130853696299150) (lf 3383707) (lf 130853696299150) (lf 130853696299150)) (node (lf 4362575921) (lf 95661807009838) (lf 4362575921) (lf 4362575921)) (node (lf 118761350283414) (lf 666610812726706190) (lf 118761350283414) (lf 118761350283414))) (node (node (lf 29140078370853) (lf 8389533761) (lf 29140078370853) (lf 29140078370853)) (node (lf 64324987412501) (lf 11677466670) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663051) (lf 113254932676660) (lf 1663051) (lf 1663051)) (node (lf 1810635) (lf 96767761055780) (lf 1810635) (lf 1810635)))) (node (node (node (lf 43433863667727) (lf 7047274535) (lf 936845484885409828) (lf 43433863667727)) (node (lf 33538393350187) (lf 3391803) (lf 33538393350187) (lf 33538393350187)) (node (lf 12416630936) (lf 13825212494) (lf 12416630936) (lf 12416630936)) (node (lf 53331750412305) (lf 9002677715489687502856) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 12282224791) (lf 132507191861423) (lf 936845484885409830) (lf 12282224791)) (node (lf 59927477723149) (lf 3408225) (lf 59927477723149) (lf 59927477723149)) (node (lf 35738356211743) (lf 1080943083728535568) (lf 35738356211743) (lf 35738356211743)) (node (lf 102762974726248130400632852) (lf 10737762316) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 120958896832666) (lf 16376463576) (lf 1071960072789655594) (lf 120958896832666)) (node (lf 26941189333009) (lf 10201071640) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734412161093) (lf 927837185984954414) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288969) (lf 828740400520151054) (lf 6510288969) (lf 6510288969))) (node (node (lf 31338833174565) (lf 3375385) (lf 31338833174565) (lf 31338833174565)) (node (lf 64324987297813) (lf 786484) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 927841584031465526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126020867216195738) (lf 103364830920742) (lf 1126020867216195738) (lf 1126020867216195738))))) (node (node (node (node (lf 1122313) (lf 8389369941) (lf 96760244781092) (lf 1122313)) (node (lf 57727649128487) (lf 3408159) (lf 57727649128487) (lf 57727649128487)) (node (lf 93696104730989123407855654) (lf 12482773050) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 61028331806735) (lf 954876376337989696) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 97317584773263) (lf 13282160193960214593576) (lf 936849882931986468) (lf 97317584773263)) (node (lf 59926403964965) (lf 3408201) (lf 59926403964965) (lf 59926403964965)) (node (lf 1548349) (lf 79169132494864) (lf 1548349) (lf 1548349)) (node (lf 62128917192721) (lf 1044909887320260616) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 101715094462601) (lf 132507192074417) (lf 936849882931986470) (lf 101715094462601)) (node (lf 25841409253391) (lf 3342697) (lf 25841409253391) (lf 25841409253391)) (node (lf 12819325103) (lf 112155286831144) (lf 12819325103) (lf 12819325103)) (node (lf 729111) (lf 103358119837708) (lf 729111) (lf 729111))) (node (node (lf 10551960982613777367054) (lf 2056379) (lf 936849882931986482) (lf 10551960982613777367054)) (node (lf 132503030833297) (lf 10604216350) (lf 132503030833297) (lf 132503030833297)) (node (lf 5302198343) (lf 927837187193028654) (lf 5302198343) (lf 5302198343)) (node (lf 1777865) (lf 81367216193556) (lf 1777865) (lf 1777865)))) (node (node (node (lf 40134926082057) (lf 794719) (lf 127550328455204) (lf 40134926082057)) (node (lf 26940786647049) (lf 3227943) (lf 26940786647049) (lf 26940786647049)) (node (lf 1515577) (lf 13690830912) (lf 1515577) (lf 1515577)) (node (lf 100949364644899552838074382) (lf 131949717749824) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 46732801155093) (lf 132507057627309) (lf 1044938474622779428) (lf 46732801155093)) (node (lf 33538393350181) (lf 3457359) (lf 33538393350181) (lf 33538393350181)) (node (lf 68723839311925) (lf 783705508321542160) (lf 68723839311925) (lf 68723839311925)) (node (lf 132505178595473) (lf 936823494652772360) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 7969714099905612644488) (lf 132506789224625) (lf 1071960072789655590) (lf 7969714099905612644488)) (node (lf 91277957943850287122137102) (lf 3449251) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12819226783) (lf 112156629106728) (lf 12819226783) (lf 12819226783)) (node (lf 103367511432038938879508502) (lf 129749620178956) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 10805829777) (lf 16779165886) (lf 8781587031169715273788) (lf 10805829777)) (node (lf 64325524299827) (lf 11543248940) (lf 64325524299827) (lf 64325524299827)) (node (lf 99135754527527676485877768) (lf 95665833902126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761883) (lf 1098959680723894292) (lf 761883) (lf 761883)))) (node (node (node (lf 1171471) (lf 843877) (lf 129749620178980) (lf 1171471)) (node (lf 57728186064937) (lf 3522869) (lf 57728186064937) (lf 57728186064937)) (node (lf 35737953542169) (lf 16107044928) (lf 35737953542169) (lf 35737953542169)) (node (lf 44535523156041) (lf 116008006500366) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 3691241495) (lf 13503521126143398363182) (lf 1044949469739221028) (lf 3691241495)) (node (lf 33538124849165) (lf 3473751) (lf 33538124849165) (lf 33538124849165)) (node (lf 35738356244535) (lf 927820693310537744) (lf 35738356244535) (lf 35738356244535)) (node (lf 1745107) (lf 8560136001704948105224) (lf 1745107) (lf 1745107))) (node (node (lf 1532059) (lf 68727329169461) (lf 1062950674377408554) (lf 1532059)) (node (lf 1450033) (lf 9664200720) (lf 1450033) (lf 1450033)) (node (lf 4362543153) (lf 819750793988456494) (lf 4362543153) (lf 4362543153)) (node (lf 6510288981) (lf 78067876003854) (lf 6510288981) (lf 6510288981))) (node (node (lf 30239724216359) (lf 8389402689) (lf 30239724216359) (lf 30239724216359)) (node (lf 33538661720085) (lf 11677728814) (lf 33538661720085) (lf 33538661720085)) (node (lf 5302231115) (lf 131948912050228) (lf 5302231115) (lf 5302231115)) (node (lf 2056413) (lf 103364830920740) (lf 2056413) (lf 2056413)))) (node (node (node (lf 113811198713999) (lf 7449927719) (lf 1044931877552914468) (lf 113811198713999)) (node (lf 26941055131661) (lf 3350935) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531963) (lf 13825441870) (lf 1531963) (lf 1531963)) (node (lf 53331750395977) (lf 74769341120520) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 100066162573463) (lf 16040714415) (lf 1044931877552914470) (lf 100066162573463)) (node (lf 12617908397) (lf 3440993) (lf 12617908397) (lf 12617908397)) (node (lf 34638576148511) (lf 83567179104280) (lf 34638576148511) (lf 34638576148511)) (node (lf 8117540287063797563540) (lf 96767761055756) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1302559) (lf 16376332472) (lf 7674674293757002055728) (lf 1302559)) (node (lf 35737416622097) (lf 10201333784) (lf 35737416622097) (lf 35737416622097)) (node (lf 117111747322053) (lf 954858784151830574) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510288921) (lf 846754799298068494) (lf 6510288921) (lf 6510288921))) (node (node (lf 22542605918217) (lf 3408153) (lf 22542605918217) (lf 22542605918217)) (node (lf 93091568025198314593337364) (lf 1015860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990906280989769924) (lf 1080963973643763766) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 6510321749) (lf 96767761055786) (lf 6510321749) (lf 6510321749))))) (node (node (node (node (lf 22541666230281) (lf 14832804045) (lf 101158828163108) (lf 22541666230281)) (node (lf 57728185999399) (lf 3440927) (lf 57728185999399) (lf 57728185999399)) (node (lf 93696104730989123407855638) (lf 12483035194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 100948774286038799349235726) (lf 113258019799104) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 97317584773257) (lf 16175145161) (lf 1044936275599491108) (lf 97317584773257)) (node (lf 33538124898317) (lf 3457353) (lf 33538124898317) (lf 33538124898317)) (node (lf 35738222026805) (lf 79171279978512) (lf 35738222026805) (lf 35738222026805)) (node (lf 132505178595533) (lf 1098953083654012936) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 101715631349909) (lf 132507057856721) (lf 1044936275599491110) (lf 101715631349909)) (node (lf 61026049810471) (lf 3244399) (lf 61026049810471) (lf 61026049810471)) (node (lf 12819325087) (lf 113254932676648) (lf 12819325087) (lf 12819325087)) (node (lf 974931) (lf 129749620129804) (lf 974931) (lf 974931))) (node (node (lf 86441664369572064459407374) (lf 114852565098911132447113276) (lf 1098981670956531762) (lf 86441664369572064459407374)) (node (lf 32439284441139) (lf 524328) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893181639) (lf 927837189072076846) (lf 13893181639) (lf 13893181639)) (node (lf 14564270233) (lf 846758097832935444) (lf 14564270233) (lf 14564270233)))) (node (node (node (lf 110511187435657) (lf 778319) (lf 96760244813860) (lf 110511187435657)) (node (lf 57727649128485) (lf 3326247) (lf 57727649128485) (lf 57727649128485)) (node (lf 35737953558581) (lf 13825065024) (lf 35737953558581) (lf 35737953558581)) (node (lf 1071971074416656582) (lf 954873080487510088) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 14295441557) (lf 1957999) (lf 1062952873400696868) (lf 14295441557)) (node (lf 26941055082509) (lf 3391829) (lf 26941055082509) (lf 26941055082509)) (node (lf 12685107373) (lf 79169132593168) (lf 12685107373) (lf 12685107373)) (node (lf 132505178579089) (lf 1044909887320277000) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 7969822190145161576596) (lf 1085498367650955440) (lf 1044949469739221030) (lf 7969822190145161576596)) (node (lf 105015240155279) (lf 3391869) (lf 105015240155279) (lf 105015240155279)) (node (lf 860289795624386718) (lf 113256140750888) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1728711) (lf 846773490995822604) (lf 1728711) (lf 1728711))) (node (node (lf 10805780625) (lf 1949886) (lf 8781695117560772362300) (lf 10805780625)) (node (lf 29140480991253) (lf 11543511084) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912455614601) (lf 1080959576402952238) (lf 114912455614601) (lf 114912455614601)) (node (lf 614427) (lf 9002857866071852417044) (lf 614427) (lf 614427)))) (node (node (node (lf 25840603766799) (lf 876647) (lf 828759092217905188) (lf 25840603766799)) (node (lf 57727649128457) (lf 3359031) (lf 57727649128457) (lf 57727649128457)) (node (lf 31339638497305) (lf 1015872) (lf 31339638497305) (lf 31339638497305)) (node (lf 53331750412365) (lf 936849883133509688) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 10671562903) (lf 16175194319) (lf 103358119886886) (lf 10671562903)) (node (lf 59927477723173) (lf 3391835) (lf 59927477723173) (lf 59927477723173)) (node (lf 35738356244511) (lf 79173159223312) (lf 35738356244511) (lf 35738356244511)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 12684894357) (lf 2007252) (lf 936852081955274794) (lf 12684894357)) (node (lf 35737416622125) (lf 9664462864) (lf 35737416622125) (lf 35737416622125)) (node (lf 11806208975238779568176) (lf 900815587818078254) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 5973385289) (lf 846754799298052110) (lf 5973385289) (lf 5973385289))) (node (node (lf 10847144907794660253702) (lf 7584096321) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 64325524299813) (lf 11677958190) (lf 64325524299813) (lf 64325524299813)) (node (lf 13893214411) (lf 8322023476) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 129753110380580) (lf 2056395) (lf 2056395)))) (node (node (node (lf 95668115996815) (lf 1908841) (lf 103358119952420) (lf 95668115996815)) (node (lf 59926672416811) (lf 3375425) (lf 59926672416811) (lf 59926672416811)) (node (lf 94905178124558541550665754) (lf 16107044960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 44535388905489) (lf 792708304429416456) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 10330573028832560988180) (lf 131957436039342) (lf 101158828261414) (lf 10330573028832560988180)) (node (lf 15839133869) (lf 3473761) (lf 15839133869) (lf 15839133869)) (node (lf 34638576082975) (lf 95661806960680) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003002018649834406036) (lf 129753110380556) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 10551960965571011592206) (lf 15571026104) (lf 8560118009296671146032) (lf 10551960965571011592206)) (node (lf 35737416572945) (lf 10201563160) (lf 35737416572945) (lf 35737416572945)) (node (lf 13691846853) (lf 95663954591790) (lf 13691846853) (lf 13691846853)) (node (lf 14564368585) (lf 846754799298101262) (lf 14564368585) (lf 14564368585))) (node (node (lf 57727112241189) (lf 3424537) (lf 57727112241189) (lf 57727112241189)) (node (lf 1499191) (lf 12214337590) (lf 1499191) (lf 1499191)) (node (lf 1062963875027697860) (lf 100063880151094) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 6510321741) (lf 10737827882) (lf 6510321741) (lf 6510321741))))) (node (node (node (node (lf 40133852274697) (lf 1810645) (lf 103358119854116) (lf 40133852274697)) (node (lf 57727112241161) (lf 3473695) (lf 57727112241161) (lf 57727112241161)) (node (lf 12349530262) (lf 12483264570) (lf 12349530262) (lf 12349530262)) (node (lf 100949364644900102929465358) (lf 1080980466318344256) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 936845490254913678) (lf 7449960491) (lf 1062950674377408548) (lf 936845490254913678)) (node (lf 59927477723179) (lf 3359055) (lf 59927477723179) (lf 59927477723179)) (node (lf 33539064504365) (lf 79173159026704) (lf 33539064504365) (lf 33539064504365)) (node (lf 114912858316945) (lf 792708304429432840) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 101715094446217) (lf 132507057856689) (lf 936852081955274790) (lf 101715094446217)) (node (lf 61026049810447) (lf 3482023) (lf 61026049810447) (lf 61026049810447)) (node (lf 12819292335) (lf 6442975272) (lf 12819292335) (lf 12819292335)) (node (lf 581655) (lf 96760244813836) (lf 581655) (lf 581655))) (node (node (lf 105014166282383) (lf 2048238) (lf 8560136028093227171896) (lf 105014166282383)) (node (lf 33538661834789) (lf 786472) (lf 33538661834789) (lf 33538661834789)) (node (lf 13826064583) (lf 954858786836348974) (lf 13826064583) (lf 13826064583)) (node (lf 1777817) (lf 1098959680723779604) (lf 1777817) (lf 1777817)))) (node (node (node (lf 13422952585) (lf 778271) (lf 101158828195876) (lf 13422952585)) (node (lf 57728185999397) (lf 3457327) (lf 57728185999397) (lf 57728185999397)) (node (lf 31339772813353) (lf 14227767360) (lf 31339772813353) (lf 31339772813353)) (node (lf 1071971074416656526) (lf 954876379022393422) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 2080579607) (lf 13503521126143666995246) (lf 1071960072789655588) (lf 2080579607)) (node (lf 59926672416805) (lf 3490133) (lf 59926672416805) (lf 59926672416805)) (node (lf 12685099180) (lf 819734301314039824) (lf 12685099180) (lf 12685099180)) (node (lf 132505178546321) (lf 8560081958509419560968) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 3959676955) (lf 1085497268139327664) (lf 828759092217905194) (lf 3959676955)) (node (lf 131404458745999) (lf 3416479) (lf 131404458745999) (lf 131404458745999)) (node (lf 4362592305) (lf 113258019799080) (lf 4362592305) (lf 4362592305)) (node (lf 1630359) (lf 1062952873400696844) (lf 1630359) (lf 1630359))) (node (node (lf 88521290481808) (lf 8389533793) (lf 88521290481808) (lf 88521290481808)) (node (lf 64324987412517) (lf 11543740460) (lf 64324987412517) (lf 64324987412517)) (node (lf 8560262142083443769480) (lf 109955995140148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 104576584825608356753915930) (lf 10737762340) (lf 104576584825608356753915930) (lf 104576584825608356753915930)))) (node (node (node (lf 43432789811215) (lf 7047258149) (lf 846773490995822628) (lf 43432789811215)) (node (lf 26941055131685) (lf 3408183) (lf 26941055131685) (lf 26941055131685)) (node (lf 12416639129) (lf 13691224140) (lf 12416639129) (lf 12416639129)) (node (lf 53331750412361) (lf 666607514057605128) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 12282175639) (lf 16175194287) (lf 828759092217905190) (lf 12282175639)) (node (lf 59926403915789) (lf 3375457) (lf 59926403915789) (lf 59926403915789)) (node (lf 35738356211759) (lf 927820696397660176) (lf 35738356211759) (lf 35738356211759)) (node (lf 102762089264516544363790356) (lf 10737713164) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 120957017735316) (lf 16443580601) (lf 1062952873400696874) (lf 120957017735316)) (node (lf 35737416622121) (lf 9664692240) (lf 35737416622121) (lf 35737416622121)) (node (lf 1613893) (lf 918829986595995694) (lf 1613893) (lf 1613893)) (node (lf 5973385241) (lf 78068681326606) (lf 5973385241) (lf 5973385241))) (node (node (lf 26940786663461) (lf 3252619) (lf 26940786663461) (lf 26940786663461)) (node (lf 64325524299797) (lf 524340) (lf 64325524299797) (lf 64325524299797)) (node (lf 13826097355) (lf 900819985864589366) (lf 13826097355) (lf 13826097355)) (node (lf 2056347) (lf 10737827878) (lf 2056347) (lf 2056347)))) (node (node (node (lf 927837191354318991) (lf 13282160193960349040680) (lf 134148203626532) (lf 927837191354318991)) (node (lf 33538124898341) (lf 3506497) (lf 33538124898341) (lf 33538124898341)) (node (lf 137451571470490) (lf 1015904) (lf 137451571470490) (lf 137451571470490)) (node (lf 53331750395921) (lf 846751500763168776) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 10330573028832560988168) (lf 1974385) (lf 134148203626534) (lf 10330573028832560988168)) (node (lf 15839232173) (lf 3514795) (lf 15839232173) (lf 15839232173)) (node (lf 34638307647519) (lf 95663954444328) (lf 34638307647519) (lf 34638307647519)) (node (lf 9002984002601856041108) (lf 2818867212) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 10551960982613777399830) (lf 2056315) (lf 8707691961886615994416) (lf 10551960982613777399830)) (node (lf 132503030849709) (lf 10603724830) (lf 132503030849709) (lf 132503030849709)) (node (lf 14228717765) (lf 1080959575597252654) (lf 14228717765) (lf 14228717765)) (node (lf 1777877) (lf 8560136005003482988558) (lf 1777877) (lf 1777877))) (node (node (lf 31339370061863) (lf 3490073) (lf 31339370061863) (lf 31339370061863)) (node (lf 65424633258023) (lf 12214599734) (lf 65424633258023) (lf 65424633258023)) (node (lf 1062970472298815690) (lf 927841587118587958) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8389402717) (lf 129753110380586) (lf 8389402717) (lf 8389402717))))))
set_option maxRecDepth 524288 in
private def p9417 : Prog := (q (q (ReplayFast.packedGroup 6 0xcdc193832b0066035c039801900ca018a00ac2690262005c00a837f06ca0d3c06d828f027d007e104805304c6063401d806d00b609cc2398239003e079c1338269045a04c400a832f06660cb4194832300660064039810f00c60f641c98287008207e415581d102e205840c5401584d204c400b8359068a0de409f801501b201cc032c0cb050d005e1348131002e06640c381c30382083c0f68064807702c416e803b03b611cc13180b10396016c037817b04ce0a340c281c703f600ac153827b044206dc0ab81a70479071e1c882750711061601d828d04c6099c0298209036607e40ba823c807711cc13180b1039605ec01d826703ca0b2409882350472076c0178263030a00ac15382790746018c17a8019063506161b3838f030a00640c3411f80a6098c08f4185871a065c1c7417b822604441be40b1816209cc16c40b188e600ec139826f039605ec1c380b106f505ee2398263007609cc0e5820900b608e403781ad04ce08d40f2847304c606140b8817a830b00bc0e38111009a0e0c1ad8381003206120e3c379038e0ddc0c2c197041d01760cc801703b206e40b182b7030a0a5c02e403b8412014c13184730076015408f403b8366098c0fc817500b6056c0ef803b0549084611b82668397072c13982fa83d3046412d41cb83960dcc1378374839708e4131847306760d44133802f03b6072c116823506e200640f4819706de079608c84748397098c13382c9046a04c40e58370838f0d4c00c8378837b077c0de406180c601840e381e483470cd40d1838a83d705d40c741dd82ea0ad20e6c1750579061614383a305560adc0ee8184830f099c134822d026207a403081eb03da08441518186831b05d40e6818c83d30a1c1d182ab056e07a20c6c175034a063214cc3b5086601ec226429186ae066c1aa426b80a6047a0f7c26904ce08dc0a6417b82be05ea0e2c1c503dd009e0d68026839b07340fc424f80a60afa0bfc22b02fd06be0d7824e8473050c1354147828e11da01ec03d0521059610381f8803708e400d818e812b059404a427f83ea099a13bc13d04fd06d60f981f700ad05a60da816883af0574045404d84a6013209fc033027d02ce0eb82a0812b06cc13b403580d200d2045c2070165020604a82990102102c04583ac816b029405a809e815f078422980af089d078604b80a308bd02ce0f080b2853302541d7841b00f610ea0ddc1df03750a360a182c884ff013c14f420d8002032410d80748393074c159410385360a32080c10303920402101c20700ad02ce01681ba812b02cc0468083012a0e6a059c0b3012201f41d340b384060e72052c0a501660f2405183c2816702a410640a5879e10b40508456813f027c05280b30825027e1e5809f0789083605b84108407021c20141e9830e07760f4821083970064031415b83ba056a0d4c05100ad001e0d0800682f307d40bc4189825211c2026c02b009905ae106816302d502c601581ca80cb0624032404d84060132055c1a901f5026604c80ab0162114405983c68157025c05680ab079102c604f80a10799026604c841707820294206409981320efc05884108133026c04c83c2800f001c15d41b183f606c2060c3fd01820fda0e5c203039506a614c829081f704a407d403d84fe00f20b7c165035205ba0e5c03104a60b0a0c4c1cb03110b0e088804c857b08e415ac1a5031d09ae11b826a856707ec108413f827e005403142a582ce0742151c2ab05790a86101802b04a606c20a2c1450591083e1348267026208b4031818703970aac143416b83960a940b541b5854606d20f2c1ed03090176106805c801b079400641b984160b2a040c081073101861078060830b08340c241b1836206e20dac1b103690196107806480c7083c031418b841a062a0c4c20d0311061e106818685270a8414941ef859e07ba14dc29b058507be15a81ee83970acc0e5405f8066083c02f4211841608420ddc1b3037506fe0d981be857f082402b405d80ba07b40c242bb83b6082c01f82bb075508160178204839f089412c404b82ca0742006c1af001a012c0e7816e853f083c017805e85130a2414f8154853b0a740aa42af846a099a0dbc1b1036d0a3e1438073002a032e163828f01950a9e017803c800b001401f4299857e0aba14bc2d1054d056e0d9815a832306a40c8411d82ea07e2082c04f020a047414b82cf053111be0d8815903690a561688294874b06cc1d242ab858e0aaa165c1d90342084215dc2bb04fb0b2c13e418d846a0632102c1db0416013c237805e837b06cc10281bc834f08240d3817502f511be237803c855b00bc156414b829611de11b826c809b075c0d8804c853f0afc14f447583c6089412e447382820b22238c04f04c2083c01980e50276047414c82cf0506017a166c2cf05990ab61078135009e017a07dc0e501f50a8e15682cf054501360dc803d055a0b3c13d4035806a0132140c28105a20a721d5c1db0421056e102815b03750b26131826884ff0afc13f428b85160b24162822e858301f41d5427783ba07420f8c2c90581060613b828a82fb06040f8817c874b081c0de43a385a20a02152c2c705490e66041807707450e5e1cb839901da0e921cbc0f101de0e5a111c2b904430b3c15642138446084c110419182ca0642135c26304d511be14082d104f1) (ReplayFast.packedGroup 6 0x8c185400f808e029c16f8145025d002618482e505a6003c00483970761011e053812f002a093a006c01305ca079c00e8081008e010c024801b04b2095405f804f001a016c0b682d3061a066403b404f803e059c1578263009d006e0f3801b01dd013e0da81ee8037081c0744013810a007402f806704e6004c05580d5025e0a3417a401380be05440a9814f003a019c139812d05f60c1c00982d701ba0ba2009c0d3017a08ac18b801305ea035c174401383fa082c0a58147046e084400d80d105c60c0412f831b0026013c056819502e60714030405f803a09cc031805f010a08e4183405f80c602140a5805e80c7007413982f500d2018c02fc11b003a09cc17d82e3024a01f4027805f0131018e034801d04e60bec1398063060e11cc180406384e60434183811f04c6048c04282e3055e018c18d4069803a09cc0a28307003a09cc17d803900d2007413980e5060101a601c8069003a09cc180807305d101a600e827305f60074139806900720c02034c10d087a03f41fb80690231007618882f900ea01e400e82e1028a00e418282ff01ca04cc042814b05e6021c0468101052a0a72046c2f300e60b9a043c0db05aa01ac060401d803a0c1413180530242050c179826b025a02ac06a814105fe01e403a8085055e018c18c401d863e02140c482ff016a051c16d82f3003a035c1734039829200e4084407d85ba0c1c00ec113024a007203cc12b063d01d608682ff0226007c16d406f83e605e2033c1510001000e001829905820e82011c0e70446008a02cc0e3044a06ba01dc1450605006e15781f50035009611a826c803b04d4078401182ee019a000c09f0002021412080928003000405d809100030004136801d00b2099a000c097000200ec054809f0492091c04780af0022060c06283da8023027c1238249015e00441b1827f031d00460378079010e09cc0468025009200440c8836480df0d741ac81dd03220a42000c085012e027c123800107b60f741f083d507be086c113821700fa08fc11782c503e2087a000c0e1013e0924123823f012e01bc06480cd00ea112c236842f0002085c04d4075847e025c075844708aa000403a40eb847e060c075834d039a06441a5819d069103ae0c181a101f20b140f881810426083422440cd864a09cc19340c9847e025c1a383230192111c22a800108d601d611380748193067c0cc834303ba0d12047c44b08da01f4217406f813e091c03c808701c20234024814b00dd02160478084818f095412d408f811e09c413a831e811f0c4413783148097010c025408586420c74139831280f3023c042846700f210aa062c3df00fa0f52046c3f307f201f42004085811e021403e842080b307cc02c4087811a031403e8087073d031621583b300f6112205fc1b30199023e2248407011e110204fc0bf013d025e04b844b086a031c1ed40978192025c06283e08193116406483dc80eb086c03a40ad806602b206cc235008101d61458074815b04ec0564003800603aa061c1bd0185017e09c805e815f11a4214807d088d006e0d5801a80470804011409d813a036420a409d815e103c04e842681b3078422740c382ba06fa051c1e3039d00ee01d80c306b9028605183bd07fe02841fa40cd83be0742061c36904e20daa01dc03b04e609d41b640b5803e0bfa046c08d075100f6014803d01f5026600f8300811b023422440978186031c22540938176024604c80aa811b02442034089817a02aa033c1b302c9008e0ea846e803b033401180670039020e04b80d880ff0804079407780fe01dc20c8083086501de03e807708c101fe2268439011a1022036c089016a01b403f80850835022604980f50112023c21d4093880a100c049840a816b01dc03e80f680b307dc02c40a7835a029a04fc0ab016a027a07cc231042a08ca00bc253002d03de03c845c81e707540ac819302c605a2059c0b308b6110c03b8422816702cc20c807f081102ce03c8089087102ae07982ee8057094c01580b3022202aa07ac445011a10da079c2eb04e60bb2074c069035102de129843e815b039408240a986820cf4139833e814702b405480a3076d02b61f780a3814602dc1dc409b843203a204bc09b0772025c1db409b815a026c1f7406185520a0c03040f182aa0a0415640ef84aa0962075c0eb0812021c14c40eb81220a62074c0750206087a073c19b0391014602882de81b30fc41fd80a10775033e10e825880c704dc0aa828100c5032e06680cf0499017e086828900bd02e6131812e814f08ac0be40a58172029405380f501ce0faa05cc0b9019610c4078841c819703a407b841e81730f8c1f280eb07cd029e05283e901de0fb2052c0f901e603b4232409f814a027c05c80a7077d018e00c803300c502c61048175034a05fa038c12701ca01c420e409583760952036c415084a020c20240658366095202dc09504a900ee1b0826f06bd00de17e801f806e045c083401783a606c2002c1150009005601d806d002a007c00b833504ea0ce200bc01f002a005c13a8320802f007c01d806d002a098c02982090346005c1c2811d03660e240e482b70746010411d8361027e11cc1be401784c6010411680168083098c133401f84e600541378312802b098c01d806d00a608240c6801f04ce0a341348473045a04c400a83350662)) (q (ReplayFast.packedGroup 4 0x3641814009810a000c0f38009006a00b4063400980260c3400181e7006e0bdc00e82df00120b94019810f04ba08741258225061207640cb842308c60e54221807b01fe05aa004c013006e000c00e82f705ca043c03682250612065c0598245013a0222001c00d010a002400982e503ce00dc17b8003044a028c00d8065002e003c025816e802f037c14680ab060604bc038400f861a0b7c178802100e600641e983d701da0f42001c01300060c2c0f38309001e0c340eb8013062a0bdc187825504a6033c03f400f80060574009800d010a002400f82f7055e08d40f9826304da03a404a814d014a037c05c400380260074006808500120b940f3801f006e0c540ff800f0366056c0de825700360b7c0198003046a06940f580d9004a032c0a6400386120c340b3819700ba07441698043035a000a006c0850012079c006802d001f095412c80a30496091c121815f00de099a006c013003a021418a82f7005a0c3c12a80a3004500260428013001a0894184825705ca042c0f38037003a0c540ff82f7001200a4022802d061e094c00b802302be0ac4110800f05260ae407d81b906060b4c14680d90042009a011c25300460c22007c03b02960394178808b00e602dc187400980260c2418a82f7003a0294061830f02be094c004800f0047) (q (ReplayFast.packedGroup 3 0x76c00082df00a2021401c803b05fa00ac0888031061e077c10381e904a2001401e8056800b0b6417e803100d60b4c00381e506110006009800305b2007417b80010052021400283030082047c02a812d0156020c12080a0800b021418a818905fa051c17282f1022a04f41024001805e076c18a81ff001a013418781df074a0944042800906060984094818900020bf4097814705ca0bc413b8283050a0b3413e8265007e0014114800b05a60164184400980a60024101400d822a0b92004c263002a0abc0084003810a0024001801303ce0c5417b800d023604a4000812f04b602c412a847503ad003604280090026) (ReplayFast.packedGroup 0 0xe801305ee0c540ff800305b2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9417 : (runProg 5 (evenMask 217) (s9417,get4 s9417 0) p9417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h81 h84 h90 h96 h112 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s9417 := ⟨⟨⟨⟨⟨(R u1 Z100 1),(R u45 Z2334 45),(R Z7365 u16 16),(R u1 Z100 1)⟩,⟨Z995,Z3460,Z995,Z995⟩,⟨Z1381,(R (R u81 Z4506 81) u126 126),Z1381,Z1381⟩,⟨(R Z1995 u70 70),(R Z5755 u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z2653 u60 60),(R Z7444 u82 82),(R (R Z352 u67 67) u69 69)⟩,⟨Z1101,Z3620,Z1101,Z1101⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R u81 Z4714 81) u126 126),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2067,(R Z6787 u82 82),Z2067,Z2067⟩⟩,⟨⟨Z597,Z2870,(R Z7522 u83 83),Z597⟩,⟨Z1149,Z3795,Z1149,Z1149⟩,⟨(R u127 Z1611 127),(R (R Z5338 u84 84) u126 126),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u43 Z2212 43),(R (R Z6934 u70 70) u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R Z748 u16 16),(R u45 Z3115 45),Z7673,(R Z748 u16 16)⟩,⟨Z1237,(R (R u81 Z4234 81) u112 112),Z1237,Z1237⟩,⟨Z1784,(R (R Z5549 u96 96) u126 126),Z1784,Z1784⟩,⟨(R u107 Z2272 107),Z7142,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩⟩,⟨⟨⟨Z160,(R u109 (R u78 Z2364 78) 109),(R (R Z7405 u82 82) u83 83),Z160⟩,⟨Z1000,Z3465,Z1000,Z1000⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R u81 Z4554 81) u96 96),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2021,(R (R Z5777 u96 96) u126 126),Z2021,Z2021⟩⟩,⟨⟨Z459,Z2734,(R Z7455 u82 82),Z459⟩,⟨Z1105,Z3682,Z1105,Z1105⟩,⟨Z1526,(R Z4816 u96 96),Z1526,Z1526⟩,⟨Z2081,(R Z6797 u83 83),Z2081,Z2081⟩⟩,⟨⟨Z608,Z2882,(R Z7534 u83 83),Z608⟩,⟨Z1167,Z3854,Z1167,Z1167⟩,⟨(R u127 Z1617 127),(R (R Z5385 u84 84) u112 112),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u43 Z2224 43),(R (R Z6962 u70 70) u85 85),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u78 Z804 78),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z7782,(R u78 Z804 78)⟩,⟨Z1313,(R (R (R u81 Z4306 81) u84 84) u126 126),Z1313,Z1313⟩,⟨Z1858,(R Z5577 u112 112),Z1858,Z1858⟩,⟨(R u45 Z2299 45),(R Z7239 u89 89),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z2457 u16 16),(R (R Z7414 u82 82) u85 85),(R (R Z192 u67 67) u84 84)⟩,⟨Z1005,Z3569,Z1005,Z1005⟩,⟨Z1416,(R (R (R u81 Z4570 81) u96 96) u112 112),Z1416,Z1416⟩,⟨(R Z2047 u111 111),(R Z5858 u126 126),(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨(R u43 Z522 43),(R Z2811 u63 63),(R Z7459 u82 82),(R u43 Z522 43)⟩,⟨Z1109,Z3715,Z1109,Z1109⟩,⟨Z1572,(R Z4847 u126 126),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6837 u89 89),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z2946,(R Z7569 u85 85),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1197 u83 83) u85 85),Z3881,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u64 Z1640 64),(R (R Z5511 u90 90) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z7039 u83 83),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩⟩,⟨⟨Z894,(R u64 Z3279 64),Z894,Z894⟩,⟨Z1317,(R (R u81 Z4382 81) u96 96),Z1317,Z1317⟩,⟨Z1890,(R (R Z5610 u90 90) u96 96),Z1890,Z1890⟩,⟨(R u109 Z2315 109),(R (R Z7295 u16 16) u82 82),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩⟩,⟨⟨⟨Z320,(R u49 Z2579 49),(R Z7428 u82 82),Z320⟩,⟨Z1097,Z3591,Z1097,Z1097⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R u81 Z4654 81) u112 112),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨Z2058,Z6762,Z2058,Z2058⟩⟩,⟨⟨(R u107 Z557 107),Z2823,(R Z7506 u83 83),(R u107 Z557 107)⟩,⟨Z1115,Z3759,Z1115,Z1115⟩,⟨Z1578,(R Z4899 u126 126),Z1578,Z1578⟩,⟨Z2178,(R (R (R Z6919 u16 16) u70 70) u85 85),Z2178,Z2178⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7602 u85 85),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1207,(R (R u81 Z4082 81) u96 96),Z1207,Z1207⟩,⟨Z1742,(R Z5544 u96 96),Z1742,Z1742⟩,⟨(R u43 Z2247 43),(R Z7085 u83 83),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z991,Z3432,Z991,Z991⟩,⟨Z1327,(R (R (R u81 Z4450 81) u90 90) u112 112),Z1327,Z1327⟩,⟨Z1990,(R Z5665 u96 96),Z1990,Z1990⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7311 u16 16) u83 83),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u45 Z2335 45),(R (R Z7399 u82 82) u83 83),Z141⟩,⟨Z996,Z3462,Z996,Z996⟩,⟨Z1382,(R (R u81 Z4514 81) u96 96),Z1382,Z1382⟩,⟨Z2006,(R Z5768 u96 96),Z2006,Z2006⟩⟩,⟨⟨Z387,(R Z2654 u60 60),(R Z7447 u82 82),Z387⟩,⟨Z1102,Z3653,Z1102,Z1102⟩,⟨Z1519,(R (R Z4789 u84 84) u96 96),Z1519,Z1519⟩,⟨Z2069,(R Z6788 u82 82),Z2069,Z2069⟩⟩,⟨⟨Z599,Z2873,(R Z7525 u83 83),Z599⟩,⟨Z1160,Z3800,Z1160,Z1160⟩,⟨(R u127 Z1613 127),(R (R Z5374 u84 84) u96 96),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u43 Z2214 43),(R (R Z6937 u70 70) u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R Z749 u16 16),(R u127 (R u109 Z3147 109) 127),(R Z7691 u89 89),(R Z749 u16 16)⟩,⟨Z1243,(R (R u81 Z4246 81) u126 126),Z1243,Z1243⟩,⟨(R u43 Z1789 43),(R Z5567 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7191 u82 82) u89 89),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩⟩,⟨⟨⟨Z161,(R u45 (R u43 Z2383 43) 45),(R (R Z7406 u82 82) u83 83),Z161⟩,⟨Z1001,Z3501,Z1001,Z1001⟩,⟨Z1413,(R (R u81 Z4558 81) u96 96),Z1413,Z1413⟩,⟨Z2022,(R (R Z5784 u96 96) u126 126),Z2022,Z2022⟩⟩,⟨⟨Z475,Z2776,(R Z7456 u82 82),Z475⟩,⟨Z1106,Z3684,Z1106,Z1106⟩,⟨Z1532,(R Z4824 u126 126),Z1532,Z1532⟩,⟨Z2085,(R Z6800 u83 83),Z2085,Z2085⟩⟩,⟨⟨Z613,Z2885,(R Z7536 u83 83),Z613⟩,⟨Z1173,Z3861,Z1173,Z1173⟩,⟨(R u127 Z1618 127),(R (R Z5392 u84 84) u112 112),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u43 Z2225 43),(R (R Z6967 u70 70) u85 85),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u78 Z805 78),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7784,(R u78 Z805 78)⟩,⟨Z1314,(R (R u81 Z4330 81) u96 96),Z1314,Z1314⟩,⟨Z1862,(R (R Z5579 u112 112) u126 126),Z1862,Z1862⟩,⟨(R u45 Z2301 45),(R Z7246 u89 89),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩⟩,⟨⟨⟨Z300,(R u49 Z2490 49),(R (R Z7419 u82 82) u85 85),Z300⟩,⟨Z1007,Z3570,Z1007,Z1007⟩,⟨Z1425,(R (R u81 Z4574 81) u96 96),Z1425,Z1425⟩,⟨Z2050,(R Z6114 u83 83),Z2050,Z2050⟩⟩,⟨⟨(R u43 Z531 43),(R Z2812 u63 63),(R Z7474 u82 82),(R u43 Z531 43)⟩,⟨Z1112,Z3721,Z1112,Z1112⟩,⟨Z1573,(R Z4861 u96 96),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6851,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z2965,(R Z7593 u85 85),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1201,(R (R u81 Z4010 81) u96 96),Z1201,Z1201⟩,⟨(R u64 Z1643 64),(R Z5522 u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u43 Z2243 43),(R (R Z7068 u82 82) u83 83),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z941,(R u64 Z3280 64),Z941,Z941⟩,⟨Z1324,(R (R u81 Z4402 81) u112 112),Z1324,Z1324⟩,⟨(R u45 Z1892 45),(R (R Z5613 u90 90) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u109 Z2316 109),(R (R Z7298 u16 16) u82 82),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩⟩,⟨⟨⟨Z336,(R u49 Z2588 49),(R Z7429 u82 82),Z336⟩,⟨Z1098,Z3613,Z1098,Z1098⟩,⟨Z1466,(R (R u81 Z4666 81) u126 126),Z1466,Z1466⟩,⟨Z2060,(R (R Z6779 u82 82) u83 83),Z2060,Z2060⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u127 Z2833 127),(R Z7507 u83 83),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z3760,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1584,(R (R Z4981 u90 90) u96 96),Z1584,Z1584⟩,⟨Z2203,(R (R Z6920 u16 16) u70 70),Z2203,Z2203⟩⟩,⟨⟨Z724,(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7646,Z724⟩,⟨Z1209,(R (R u81 Z4102 81) u112 112),Z1209,Z1209⟩,⟨Z1768,(R Z5545 u96 96),Z1768,Z1768⟩,⟨(R u43 Z2249 43),(R Z7086 u83 83),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z992,Z3433,Z992,Z992⟩,⟨Z1330,(R (R (R u81 Z4462 81) u90 90) u126 126),Z1330,Z1330⟩,⟨(R Z1991 u70 70),(R Z5668 u96 96),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u45 Z2330 45),(R (R Z7320 u16 16) u85 85),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u109 Z2360 109),(R (R Z7401 u82 82) u83 83),Z158⟩,⟨Z998,Z3463,Z998,Z998⟩,⟨Z1383,(R (R u81 Z4534 81) u112 112),Z1383,Z1383⟩,⟨Z2018,(R (R Z5772 u96 96) u126 126),Z2018,Z2018⟩⟩,⟨⟨Z396,(R u124 Z2671 124),(R Z7448 u82 82),Z396⟩,⟨Z1103,Z3656,Z1103,Z1103⟩,⟨Z1520,(R (R Z4794 u84 84) u112 112),Z1520,Z1520⟩,⟨Z2078,(R Z6791 u82 82),Z2078,Z2078⟩⟩,⟨⟨Z603,Z2878,(R Z7526 u83 83),Z603⟩,⟨Z1161,Z3821,Z1161,Z1161⟩,⟨(R u127 Z1614 127),(R (R Z5375 u84 84) u96 96),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u43 Z2217 43),(R (R Z6942 u70 70) u82 82),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z750,Z3183,(R Z7703 u89 89),Z750⟩,⟨Z1255,(R (R (R u81 Z4274 81) u84 84) u96 96),Z1255,Z1255⟩,⟨(R u107 Z1815 107),(R Z5570 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u107 Z2277 107),(R Z7193 u82 82),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩⟩,⟨⟨⟨Z185,(R u45 (R u43 Z2393 43) 45),(R (R Z7411 u82 82) u85 85),Z185⟩,⟨Z1002,Z3506,Z1002,Z1002⟩,⟨Z1414,(R (R u81 Z4562 81) u96 96),Z1414,Z1414⟩,⟨(R Z2043 u111 111),(R Z5805 u126 126),(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨(R u78 Z498 78),Z2787,(R Z7457 u82 82),(R u78 Z498 78)⟩,⟨Z1107,Z3708,Z1107,Z1107⟩,⟨(R u78 Z1553 78),(R (R Z4828 u90 90) u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2091,(R Z6801 u83 83),Z2091,Z2091⟩⟩,⟨⟨Z614,(R Z2891 u128 128),(R Z7552 u83 83),Z614⟩,⟨Z1182,Z3874,Z1182,Z1182⟩,⟨(R Z1619 u96 96),(R (R Z5398 u84 84) u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u107 Z2232 107),(R Z6973 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u78 Z814 78),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z7788,(R u78 Z814 78)⟩,⟨Z1315,(R (R u81 Z4350 81) u112 112),Z1315,Z1315⟩,⟨Z1870,(R Z5582 u126 126),Z1870,Z1870⟩,⟨(R u45 Z2310 45),Z7263,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩⟩,⟨⟨⟨Z308,(R u49 Z2495 49),(R Z7424 u82 82),Z308⟩,⟨Z1008,Z3572,Z1008,Z1008⟩,⟨Z1427,(R (R (R u81 Z4582 81) u96 96) u126 126),Z1427,Z1427⟩,⟨Z2051,Z6545,Z2051,Z2051⟩⟩,⟨⟨(R u107 Z545 107),(R u127 Z2821 127),(R (R Z7492 u83 83) u85 85),(R u107 Z545 107)⟩,⟨Z1113,Z3735,Z1113,Z1113⟩,⟨Z1575,(R (R Z4866 u96 96) u126 126),Z1575,Z1575⟩,⟨Z2176,Z6869,Z2176,Z2176⟩⟩,⟨⟨(R u78 Z709 78),(R (R (R (R Z2997 u90 90) u114 114) u121 121) u126 126),(R Z7599 u85 85),(R u78 Z709 78)⟩,⟨Z1203,(R (R u81 Z4030 81) u112 112),Z1203,Z1203⟩,⟨(R Z1646 u16 16),(R Z5542 u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u43 Z2244 43),(R Z7073 u82 82),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z959 u17 17),(R u64 Z3284 64),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1325,(R (R u81 Z4414 81) u126 126),Z1325,Z1325⟩,⟨(R u109 Z1918 109),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u109 Z2325 109),(R (R Z7303 u16 16) u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z2628,(R (R Z7435 u82 82) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1099,Z3614,Z1099,Z1099⟩,⟨Z1489,(R (R u81 Z4694 81) u112 112),Z1489,Z1489⟩,⟨Z2062,(R Z6781 u82 82),Z2062,Z2062⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z2836 u115 115) u117 117),(R (R Z7512 u83 83) u89 89),(R Z588 u16 16)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z3761,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1586,(R (R Z5330 u84 84) u96 96),Z1586,Z1586⟩,⟨Z2204,(R (R Z6928 u16 16) u70 70),Z2204,Z2204⟩⟩,⟨⟨(R Z746 u16 16),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7647,(R Z746 u16 16)⟩,⟨Z1218,(R (R u81 Z4114 81) u126 126),Z1218,Z1218⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R Z5546 u96 96) u112 112),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨(R u107 Z2270 107),(R Z7098 u85 85),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z993,Z3434,Z993,Z993⟩,⟨Z1360,(R (R u81 Z4474 81) u96 96),Z1360,Z1360⟩,⟨(R Z1992 u70 70),(R (R Z5670 u96 96) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u45 Z2331 45),(R (R (R Z7321 u16 16) u85 85) u89 89),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u109 (R u78 Z2362 78) 109),(R (R Z7402 u82 82) u83 83),Z159⟩,⟨Z999,Z3464,Z999,Z999⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R u81 Z4546 81) u126 126),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2020,(R Z5775 u96 96),Z2020,Z2020⟩⟩,⟨⟨(R Z403 u70 70),(R u49 Z2694 49),(R Z7449 u82 82),(R Z403 u70 70)⟩,⟨Z1104,Z3680,Z1104,Z1104⟩,⟨Z1524,(R (R Z4797 u84 84) u126 126),Z1524,Z1524⟩,⟨Z2079,(R Z6794 u83 83),Z2079,Z2079⟩⟩,⟨⟨Z605,Z2879,(R Z7533 u83 83),Z605⟩,⟨Z1164,Z3830,Z1164,Z1164⟩,⟨(R u127 Z1616 127),(R (R (R Z5377 u84 84) u96 96) u112 112),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u43 Z2223 43),(R (R Z6959 u70 70) u85 85),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z758,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z7736,Z758⟩,⟨Z1312,(R (R (R u81 Z4294 81) u84 84) u112 112),Z1312,Z1312⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R Z5575 u126 126),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7200 u82 82),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u45 (R u43 Z2395 43) 45),(R (R Z7413 u82 82) u85 85),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1004,Z3540,Z1004,Z1004⟩,⟨Z1415,(R (R u81 Z4566 81) u96 96),Z1415,Z1415⟩,⟨(R Z2046 u111 111),(R Z5841 u126 126),(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨(R u43 Z519 43),(R Z2809 u63 63),(R Z7458 u82 82),(R u43 Z519 43)⟩,⟨Z1108,Z3713,Z1108,Z1108⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z4839 u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨Z2094,Z6824,Z2094,Z2094⟩⟩,⟨⟨(R u45 Z634 45),(R Z2892 u128 128),(R Z7568 u85 85),(R u45 Z634 45)⟩,⟨Z1194,Z3875,Z1194,Z1194⟩,⟨(R u64 Z1634 64),(R (R Z5401 u84 84) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u107 Z2239 107),(R Z7005 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R u64 Z3278 64),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1316,(R (R u81 Z4362 81) u126 126),Z1316,Z1316⟩,⟨Z1888,(R (R Z5608 u90 90) u96 96),Z1888,Z1888⟩,⟨(R u45 Z2312 45),(R (R (R Z7294 u16 16) u82 82) u85 85),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩⟩,⟨⟨⟨Z309,(R u49 Z2526 49),(R Z7425 u82 82),Z309⟩,⟨Z1096,Z3574,Z1096,Z1096⟩,⟨(R u124 Z1449 124),(R (R u81 Z4642 81) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2054,(R Z6749 u82 82),Z2054,Z2054⟩⟩,⟨⟨(R u107 Z548 107),(R u127 Z2822 127),(R Z7502 u83 83),(R u107 Z548 107)⟩,⟨Z1114,Z3758,Z1114,Z1114⟩,⟨Z1577,(R Z4887 u126 126),Z1577,Z1577⟩,⟨Z2177,(R (R (R Z6917 u16 16) u70 70) u82 82),Z2177,Z2177⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R u124 Z3093 124),(R Z7601 u85 85),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1206,(R (R u81 Z4042 81) u126 126),Z1206,Z1206⟩,⟨Z1731,(R Z5543 u96 96),Z1731,Z1731⟩,⟨(R u43 Z2246 43),(R (R Z7084 u83 83) u89 89),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z990,Z3322,Z990,Z990⟩,⟨Z1326,(R (R (R u81 Z4430 81) u90 90) u96 96),Z1326,Z1326⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),(R Z5663 u96 96),(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,⟨(R u109 Z2327 109),(R (R (R Z7309 u16 16) u83 83) u89 89),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z2650 u60 60),(R (R Z7442 u82 82) u89 89),(R Z350 u69 69)⟩,⟨Z1100,Z3618,Z1100,Z1100⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R u81 Z4702 81) u112 112) u126 126),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2064,(R Z6784 u82 82),Z2064,Z2064⟩⟩,⟨⟨(R Z590 u16 16),Z2840,(R (R Z7520 u83 83) u89 89),(R Z590 u16 16)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z3763,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1589,(R (R Z5335 u84 84) u112 112),Z1589,Z1589⟩,⟨Z2205,(R (R (R Z6933 u70 70) u82 82) u85 85),Z2205,Z2205⟩⟩,⟨⟨(R Z747 u16 16),Z3105,Z7648,(R Z747 u16 16)⟩,⟨Z1231,(R (R u81 Z4214 81) u96 96),Z1231,Z1231⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R Z5547 u96 96),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7140,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z994,Z3437,Z994,Z994⟩,⟨Z1375,(R (R u81 Z4494 81) u112 112),Z1375,Z1375⟩,⟨(R Z1993 u70 70),(R Z5691 u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u45 Z2332 45),(R (R Z7328 u16 16) u85 85),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9417 ok9417)
