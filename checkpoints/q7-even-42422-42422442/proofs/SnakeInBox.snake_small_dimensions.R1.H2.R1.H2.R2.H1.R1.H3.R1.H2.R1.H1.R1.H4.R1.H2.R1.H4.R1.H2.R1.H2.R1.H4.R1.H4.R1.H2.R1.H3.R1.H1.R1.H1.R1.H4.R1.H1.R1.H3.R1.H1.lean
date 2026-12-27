import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s24545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980517057) (lf 57349) (lf 57349)) (node (lf 1315075283132653572) (lf 139649520484396) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1144019871287689374) (lf 1044928582776586282) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1024093)) (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959791659) (lf 109963645616186) (lf 3959791659) (lf 3959791659)) (node (lf 8560226109437932765320) (lf 7010591503803715354666) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577798375)) (node (node (lf 10035244958226898321416) (lf 3195253) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62125695672337) (lf 1004393987374891044) (lf 62125695672337) (lf 62125695672337)) (lf 53331750412361) (lf 1957999)) (node (node (lf 12282224791) (lf 102264782405656) (lf 12282224791) (lf 12282224791)) (node (lf 106115288604825) (lf 6493992581253686394892) (lf 106115288604825) (lf 106115288604825)) (lf 680007) (lf 138554908754132))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 100066833784966) (lf 138550679928886) (lf 100066833784966) (lf 100066833784966)) (node (lf 12953526449) (lf 855785095008075832) (lf 12953526449) (lf 12953526449)) (lf 1843297)) (node (node (lf 10403045515) (lf 3293511) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 113263120072776) (lf 26941055082509) (lf 26941055082509)) (lf 59928820162629) (lf 132506789388489)) (node (node (lf 97316510998665) (lf 3473791) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080961228892078224) (lf 765699906710355976) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 101553901350691461298487368) (lf 1144046262788374758)) (node (node (lf 7969822186296669536392) (lf 131951999451166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550758555) (lf 855771899660582926) (lf 12550758555) (lf 12550758555)) (lf 1826967) (lf 8389615675))) (node (node (node (lf 1543577607) (lf 3490077) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061861) (lf 131955086458956) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 1071986464424575084) (lf 117111478853765) (lf 117111478853765)) (lf 1925349)) (node (node (lf 95117487743109) (lf 3473751) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 139651802185806) (lf 15906218125) (lf 15906218125)) (lf 130305886822541) (lf 15906726091)) (node (node (lf 10403094675) (lf 1179664) (lf 10403094675) (lf 10403094675)) (node (lf 133053390676114) (lf 8781397851398063046664) (lf 133053390676114) (lf 133053390676114)) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 1279072873453092876) (lf 112161460944936) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 35738356244535) (lf 6789149498030877360148) (lf 35738356244535) (lf 35738356244535)) (lf 15101272217) (lf 1711436586065690716))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289447) (lf 2064508) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035941177416278150) (lf 8707718976887310499876) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 6778560549)) (node (node (lf 113809185431687) (lf 3211625) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600043) (lf 950340894631034892) (lf 7449600043) (lf 7449600043)) (lf 114912858267791) (lf 110016824868412175078228012)) (node (node (lf 116558434312324) (lf 86871619387416) (lf 116558434312324) (lf 116558434312324)) (node (lf 135801968418983) (lf 9002947931467330224136) (lf 135801968418983) (lf 135801968418983)) (lf 1744981) (lf 7852679219)) (node (node (lf 88521357598865) (lf 9298086847040151207976) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228309023) (lf 1098968479770247204) (lf 4228309023) (lf 4228309023)) (lf 1810587) (lf 14093884494345342271550)))) (node (node (node (node (lf 1204357) (lf 139654890127552) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 7527172396562072010796) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 801737501433020464) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 14832804045)) (node (node (lf 6198790635083801870468) (lf 3408193) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102266125508746) (lf 9298086856935755857978) (lf 102266125508746) (lf 102266125508746)) (node (lf 1663051) (lf 7674728333653995716650) (lf 1663051) (lf 1663051)) (lf 16040911015)) (node (node (lf 10035389090457605734408) (lf 3187075) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 91882494649641645356941328) (lf 1004399485067329574) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 53331750412305) (lf 8523735147)) (node (node (lf 10330428896601853558792) (lf 113259898847256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495894168) (lf 6494019602851450667020) (lf 864792845495894168) (lf 864792845495894168)) (lf 581655) (lf 7986896951))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 126456052375686) (lf 131953878499386) (lf 126456052375686) (lf 126456052375686)) (node (lf 1581217) (lf 1071957877122252856) (lf 1581217) (lf 1581217)) (lf 1585320401457348688)) (node (node (lf 13624500363) (lf 3342667) (lf 13624500363) (lf 13624500363)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 100344237589254090412032012) (lf 1080992019110461608)) (node (node (lf 114909770817673) (lf 86871082516496) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466419) (lf 1062937482117349384) (lf 1466419) (lf 1466419)) (lf 132505178595533) (lf 1974385)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 138001260109995) (lf 6789167509130851991566) (lf 138001260109995) (lf 138001260109995)) (lf 9076798002143725928598) (lf 17114833147))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 131955220676686) (lf 57728185999397) (lf 57728185999397)) (node (lf 954875284611965060) (lf 7674593222366639472676) (lf 954875284611965060) (lf 954875284611965060)) (lf 1990891)) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686607) (lf 138553498501216) (lf 3288686607) (lf 3288686607)) (lf 8707800064226900869260) (lf 16040943787)) (node (node (lf 1220629) (lf 102264245534736) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 7010555456314998652936) (lf 31339772796967) (lf 31339772796967)) (lf 132505178546321) (lf 16175194321)) (node (node (lf 10551960982613777399830) (lf 131952670539816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 7010591491709087449108) (lf 4362592311) (lf 4362592311)) (lf 1007709) (lf 16980599021))) (node (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 105565330604086) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 8781695104366632828964) (lf 57729259970569) (lf 57729259970569)) (lf 15638241445)) (node (node (lf 711647915559436422) (lf 3178861) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449403407) (lf 1062965520469164052) (lf 7449403407) (lf 7449403407)) (lf 131405532717199) (lf 132507057823949)) (node (node (lf 1677910023) (lf 7379472332187444281368) (lf 1677910023) (lf 1677910023)) (node (lf 9076626847213796245654) (lf 738678309214519308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 102762974726248130400632852) (lf 16577880243)) (node (node (lf 123705863954577) (lf 131952670539816) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691405495) (lf 855775199403425830) (lf 106115691405495) (lf 106115691405495)) (lf 2056395) (lf 17114816703)))) (node (node (node (node (lf 80273610948740) (lf 3162371) (lf 80273610948740) (lf 80273610948740)) (node (lf 125355601207428) (lf 123156845821996) (lf 125355601207428) (lf 125355601207428)) (node (lf 175926222979120) (lf 936845490254381104) (lf 175926222979120) (lf 175926222979120)) (lf 794719)) (node (node (lf 7379454317793767399558) (lf 3522881) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128655344099466) (lf 138550948364346) (lf 128655344099466) (lf 128655344099466)) (node (lf 15772262603) (lf 7010591507102250238000) (lf 15772262603) (lf 15772262603)) (lf 62129454227529)) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 720652915320127496) (lf 106114751766673) (lf 106114751766673)) (lf 44535388905489) (lf 140203907735787)) (node (node (lf 10330573028832560971784) (lf 138548666662936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11585104751532957843482) (lf 6789194529629104635916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1827033) (lf 17114783987))) (node (node (node (lf 11074117765) (lf 3358995) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1572928) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1071961175657136190) (lf 46734412161093) (lf 46734412161093)) (lf 15101272225)) (node (node (lf 1140957189) (lf 3490125) (lf 1140957189) (lf 1140957189)) (node (lf 15906218155) (lf 9298086866831360507980) (lf 15906218155) (lf 15906218155)) (lf 114912724082829) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 94567664025616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1378164162030911539) (lf 6789140484234552836104) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 114912858284177) (lf 62129856913457)) (node (node (lf 10671579275) (lf 113260301500446) (lf 10671579275) (lf 10671579275)) (node (lf 16980074669) (lf 738678309751390228) (lf 16980074669) (lf 16980074669)) (lf 5973385241) (lf 17114816699))) (node (node (node (lf 11208351879) (lf 3178789) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 1736788) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 6789167521225479897124) (lf 1630279) (lf 1630279)) (lf 7852597349)) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 7449485351) (lf 139654889193596) (lf 7449485351) (lf 7449485351)) (lf 1695823) (lf 68727060930661)) (node (node (lf 5704458261) (lf 9298077826646756917264) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407757334) (lf 7674674271766769500168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8855446076609906933904) (lf 16175177937)) (node (node (lf 105014166282391) (lf 100066832859176) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523358271) (lf 801730904363253796) (lf 8523358271) (lf 8523358271)) (lf 1007691) (lf 2072797))) (node (node (node (lf 84122371432583) (lf 3326259) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521225897) (lf 8265069186607118663734) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877768) (lf 7674638259462424887334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547845)) (node (node (lf 927828394254614662) (lf 3162479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 122606553661476) (lf 4362477613) (lf 4362477613)) (lf 8781650092566125297806) (lf 132507057627309)) (node (node (lf 3691241495) (lf 112160387203096) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 828750301762093068) (lf 35737953558569) (lf 35737953558569)) (lf 8117540287063797563540) (lf 68727329300565)) (node (node (lf 123708011454617) (lf 9372080988917983051816) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117047) (lf 1071947981517602854) (lf 140200686117047) (lf 140200686117047)) (lf 6510321749) (lf 9408965512754617893054)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 6912663591) (lf 102266795671606) (lf 6912663591) (lf 6912663591)) (node (lf 12953575609) (lf 1098975076840013872) (lf 12953575609) (lf 12953575609)) (lf 1843423)) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 7600977402648716738632) (lf 59926672416811) (lf 59926672416811)) (node (lf 1053955576194228362) (lf 8781505964177399201848) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 13282128667113555558440)) (node (node (lf 97317584773263) (lf 3359103) (lf 97317584773263) (lf 97317584773263)) (node (lf 132503030800529) (lf 720657313366704136) (lf 132503030800529) (lf 132503030800529)) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 119307280490633) (lf 9297915704756752678942) (lf 119307280490633) (lf 119307280490633)) (node (lf 16845889723) (lf 738678309348737038) (lf 16845889723) (lf 16845889723)) (lf 1728711) (lf 16577781943))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 1638472) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 1071971071261786192) (lf 117111747322053) (lf 117111747322053)) (lf 942183)) (node (node (lf 5167751181) (lf 3539279) (lf 5167751181) (lf 5167751181)) (node (lf 15906250925) (lf 139651667968076) (lf 15906250925) (lf 15906250925)) (lf 130306960662733) (lf 7449960523)) (node (node (lf 1204243) (lf 8855211853688846254096) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 6494001586253917896712) (lf 133603213631667) (lf 133603213631667)) (lf 123709085556937) (lf 62129454063665)) (node (node (lf 156132396138508) (lf 139648580960286) (lf 156132396138508) (lf 156132396138508)) (node (lf 138551351525548) (lf 828750302298963988) (lf 138551351525548) (lf 138551351525548)) (lf 15101272277) (lf 2072701))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 139653010145376) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 8560081973902582349860) (lf 15503794375) (lf 15503794375)) (lf 7315693637)) (node (node (lf 5301854223) (lf 3514795) (lf 5301854223) (lf 5301854223)) (node (lf 4228210727) (lf 1004399483054063624) (lf 4228210727) (lf 4228210727)) (lf 100949364644900102929465358) (lf 68726792233005)) (node (node (lf 117108257235077) (lf 131951059927056) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 8781532959386884407304) (lf 101717107859607) (lf 101717107859607)) (lf 679955) (lf 132506789224625)) (node (node (lf 8191210140627843104918) (lf 7527172394363048755240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 936838893184614436) (lf 69823216705591) (lf 69823216705591)) (lf 1827037) (lf 2089087))) (node (node (node (lf 84122371432581) (lf 3178809) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 8560226090190170095654) (lf 128106595147913) (lf 128106595147913)) (lf 7449944167)) (node (node (lf 26939175854089) (lf 3457393) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 116012436684880) (lf 4362477585) (lf 4362477585)) (lf 44535523156041) (lf 8855504637150434525356)) (node (node (lf 12282175639) (lf 1245208) (lf 12282175639) (lf 12282175639)) (node (lf 1405158271937331240) (lf 1044923083876270092) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 729171) (lf 1675407238955302996)) (node (node (lf 1008911880453079192) (lf 113261241024556) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200551866527) (lf 828755800662409258) (lf 140200551866527) (lf 140200551866527)) (lf 6241820749) (lf 17114734817))))) (node (node (node (node (node (lf 1161938600137375748) (lf 16980385985) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348923201055662084) (lf 100067101294636) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1581121) (lf 1062942981286101034) (lf 1581121) (lf 1581121)) (lf 15101305045)) (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251147) (lf 112162668904506) (lf 3020251147) (lf 3020251147)) (node (lf 8560262138234951729288) (lf 8560118005998136262698) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638257863)) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 1004399484933111844) (lf 35737416572945) (lf 35737416572945)) (lf 62127843434569) (lf 69826572574799)) (node (node (lf 12282159239) (lf 105563317338136) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 6789140486433576091660) (lf 864792845495894168) (lf 864792845495894168)) (lf 974931) (lf 138554908639444))) (node (node (node (lf 4630683653) (lf 3211529) (lf 4630683653) (lf 4630683653)) (node (lf 126456052383911) (lf 139650191573046) (lf 126456052383911) (lf 126456052383911)) (node (lf 1581241) (lf 936849888300892216) (lf 1581241) (lf 1581241)) (lf 12986944728738600517712)) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 9371873840927309676616) (lf 59926672416805) (lf 59926672416805)) (lf 59928820162573) (lf 128108474212521)) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564863632) (lf 792721504474628104) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 101553901283135817486237712) (lf 1080995317913796814)) (node (node (lf 7969822190145161576584) (lf 1294366) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845856939) (lf 882793497424855054) (lf 16845856939) (lf 16845856939)) (lf 2023623) (lf 8523833451))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 1671244) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 1099008062188847212) (lf 125908377247941) (lf 125908377247941)) (lf 1990885)) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 123159530176596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130306960629901) (lf 15906726059)) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322962) (lf 7231889363602151653384) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 156136825323532) (lf 113260972589096) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592315) (lf 8560054943508725055508) (lf 4362592315) (lf 4362592315)) (lf 14564270233) (lf 1711436585663037532))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 2080894) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 7674728330355460833316) (lf 1646665) (lf 1646665)) (lf 15906709733)) (node (node (lf 113810124972175) (lf 3260777) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436175) (lf 950356288330924052) (lf 7449436175) (lf 7449436175)) (lf 131405666967695) (lf 139104396091627)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8781695088973470040072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 48933972254741) (lf 16577896691)) (node (node (lf 106113677910169) (lf 116559507521576) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341879) (lf 765703206855852070) (lf 8523341879) (lf 8523341879)) (lf 1827019) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1138823) (lf 139654889996480) (lf 1138823) (lf 1138823)) (node (lf 94569275629700) (lf 109962706092076) (lf 94569275629700) (lf 94569275629700)) (node (lf 175926223028280) (lf 828759099197292592) (lf 175926223028280) (lf 175926223028280)) (lf 16980353237)) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128655344107691) (lf 116560715481146) (lf 128655344107691) (lf 128655344107691)) (node (lf 5302231115) (lf 8560172049193664806954) (lf 5302231115) (lf 5302231115)) (lf 16577781927)) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766697) (lf 1004403883113906214) (lf 106114751766697) (lf 106114751766697)) (lf 62127843434513) (lf 8523735143)) (node (node (lf 10330573011789929414664) (lf 116558433779736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532782744) (lf 6789167508031340363788) (lf 105565532782744) (lf 105565532782744)) (lf 974871) (lf 8523800679))) (node (node (node (lf 11074084997) (lf 3375377) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 1523770) (lf 1384489) (lf 1384489)) (node (lf 12953526449) (lf 1098979474886524984) (lf 12953526449) (lf 12953526449)) (lf 1585320401457315920)) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 100344827939109294114947084) (lf 1049465172316979368)) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 63225878470707) (lf 1098966279136378888) (lf 63225878470707) (lf 63225878470707)) (lf 114912858316945) (lf 62129856946281)) (node (node (lf 483355) (lf 102265185058846) (lf 483355) (lf 483355)) (node (lf 9224227823600260169882) (lf 6789194530728616263694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1777753) (lf 16980598971))) (node (node (node (lf 10134560903) (lf 3473695) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1687630) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878649892996) (lf 8560036937906308562980) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 133056612319460)) (node (node (lf 918828891648401546) (lf 3539291) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485355) (lf 139653010145376) (lf 7449485355) (lf 7449485355)) (lf 8707854109071898132620) (lf 16846250155)) (node (node (lf 46730922074131) (lf 109960827043856) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930791) (lf 7674638242969750470664) (lf 34638441930791) (lf 34638441930791)) (lf 132506252353681) (lf 16175194289)) (node (node (lf 10551960982613777399822) (lf 1376296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 747687708834709540) (lf 35738356211743) (lf 35738356211743)) (lf 761883) (lf 16980549869))) (node (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 109963377180726) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 6789167522324991524902) (lf 57729796874249) (lf 57729796874249)) (lf 16443613413)) (node (node (lf 927820697673220230) (lf 3195245) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600015) (lf 90170691575844) (lf 7449600015) (lf 7449600015)) (lf 131405532684431) (lf 132507057823917)) (node (node (lf 3691192343) (lf 94568200896536) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 747685508469276684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 134704738771141) (lf 16846315699)) (node (node (lf 123708011454623) (lf 9298239969427482083368) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 882796797167697958) (lf 106115691405471) (lf 106115691405471)) (lf 1663131) (lf 17114783983)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 131952938975276) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575609) (lf 1044931881311469616) (lf 12953575609) (lf 12953575609)) (lf 778319)) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8560118009296671146032) (lf 13758980235) (lf 13758980235)) (lf 62129453998121)) (node (node (lf 88520417992841) (lf 3473789) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030833297) (lf 7674476113383164837896) (lf 132503030833297) (lf 132503030833297)) (lf 62128917192781) (lf 132507192090831)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325107) (lf 8707655913298387664908) (lf 12819325107) (lf 12819325107)) (lf 1777863) (lf 16577880247))) (node (node (node (lf 13221601413) (lf 3293461) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512800755716) (lf 1062957274937262148) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15101206689)) (node (node (lf 3020038157) (lf 3359055) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125901) (lf 123158993305676) (lf 130303739125901) (lf 130303739125901)) (lf 112713566560397) (lf 7449976939)) (node (node (lf 7674638256168252850316) (lf 7084324422609508073488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1378164161762451474) (lf 7674584199774221926408) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 132506252353743) (lf 62129856716849)) (node (node (lf 12550660251) (lf 123155906297886) (lf 12550660251) (lf 12550660251)) (node (lf 16980123821) (lf 747685509006147604) (lf 16980123821) (lf 16980123821)) (lf 6510288969) (lf 16846315707))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 7010528450110397169700) (lf 5302198343) (lf 5302198343)) (lf 7047258181)) (node (node (lf 2080514063) (lf 3440993) (lf 2080514063) (lf 2080514063)) (node (lf 4228259855) (lf 950340894362599432) (lf 4228259855) (lf 4228259855)) (lf 61028331806735) (lf 68727060930637)) (node (node (lf 5704425477) (lf 113259361976336) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091763) (lf 8560117987306438590472) (lf 105015777091763) (lf 105015777091763)) (lf 8855446076609772716176) (lf 16175177905)) (node (node (lf 105014166282383) (lf 9297978760649094119464) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 828752502127525924) (lf 69823350956063) (lf 69823350956063)) (lf 614427) (lf 16980549869))) (node (node (node (lf 92918464454791) (lf 3359031) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289417) (lf 113261912113206) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 8560081975002093977638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547813)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 116009886548010) (lf 7583703085) (lf 7583703085)) (lf 8781650092566125265038) (lf 139104127393965)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 855771899526365196) (lf 35737953558553) (lf 35737953558553)) (lf 9003002018649834406036) (lf 1675407238955417700)) (node (node (lf 123708011454609) (lf 102266124582956) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 1098969579281874982) (lf 140200686117023) (lf 140200686117023)) (lf 6510321741) (lf 17114833137)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764806) (lf 109963377180726) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691323553) (lf 936846589766008882) (lf 106115691323553) (lf 106115691323553)) (lf 1827023)) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 8855355999663247949896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 7674728344649111994430) (lf 1679437) (lf 1679437)) (lf 13282160193960348811304)) (node (node (lf 114909770817679) (lf 3383707) (lf 114909770817679) (lf 114909770817679)) (node (lf 132504104607889) (lf 7674512142180183867400) (lf 132504104607889) (lf 132504104607889)) (lf 53331750363153) (lf 140203773485263)) (node (node (lf 6789122479188201341064) (lf 7527046288075924013086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824107) (lf 747685508603494414) (lf 12550824107) (lf 12550824107)) (lf 2023635) (lf 1144050111280365750))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 1062977066146562152) (lf 125907840344261) (lf 125907840344261)) (lf 942187)) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185293) (lf 123159127523406) (lf 11611185293) (lf 11611185293)) (lf 121510062301325) (lf 7449960491)) (node (node (lf 3422724115) (lf 94567664025616) (lf 3422724115) (lf 3422724115)) (node (lf 102266796662930) (lf 6789149491433807593480) (lf 102266796662930) (lf 102266796662930)) (lf 132505178579145) (lf 13577312605488510795824)) (node (node (lf 1279072873453092876) (lf 94569274638376) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 16912957612) (lf 855771900063236116) (lf 16912957612) (lf 16912957612)) (lf 14564368585) (lf 14020088513050675347548))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 1966192) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 8707655926492527198244) (lf 13490512007) (lf 13490512007)) (lf 7315693605)) (node (node (lf 87420906365067) (lf 3539297) (lf 87420906365067) (lf 87420906365067)) (node (lf 2886000655) (lf 950373879711924232) (lf 2886000655) (lf 2886000655)) (lf 100949364644900102929432590) (lf 110016824881924623630630988)) (node (node (lf 83572884127876) (lf 138548129792016) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802102669479) (lf 8560226073697495678984) (lf 135802102669479) (lf 135802102669479)) (lf 1745107) (lf 16174948529)) (node (node (lf 8191210140627843104910) (lf 112161460944936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 1044925284241702948) (lf 4228341791) (lf 4228341791)) (lf 1810643) (lf 14093884496544902529118))) (node (node (node (lf 92918464454789) (lf 3211577) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 131953610063926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 8781695105466144456742) (lf 128107668906181) (lf 128107668906181)) (lf 7047274535)) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583834161) (lf 129756533358700) (lf 7583834161) (lf 7583834161)) (lf 53331750412365) (lf 9298240007368015970476)) (node (node (lf 10671546515) (lf 138548666662936) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719529) (lf 1062937482385784844) (lf 106115288719529) (lf 106115288719529)) (lf 729159) (lf 139104664576213)) (node (node (lf 1008911880453079184) (lf 131952938975276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833759) (lf 855777398426681386) (lf 140200551833759) (lf 140200551833759)) (lf 761941) (lf 17114734785))))) (node (node (node (node (node (lf 1106053) (lf 16175079617) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231300) (lf 102266124582956) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 35738356228145) (lf 1071950180540858410) (lf 35738356228145) (lf 35738356228145)) (lf 15101305037)) (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 7181131819) (lf 9298077849736501100602) (lf 7181131819) (lf 7181131819)) (node (lf 8560262142083443769480) (lf 8707691958588081111082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638257831)) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446953) (lf 1004403882979688484) (lf 62126769446953) (lf 62126769446953)) (lf 44535523123217) (lf 8523751535)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 105565532897448) (lf 7010501415318493364236) (lf 105565532897448) (lf 105565532897448)) (lf 778263) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3293449) (lf 4630814725) (lf 4630814725)) (node (lf 126455112851590) (lf 112162668904506) (lf 126455112851590) (lf 126455112851590)) (node (lf 12953460897) (lf 1044936279357980728) (lf 12953460897) (lf 12953460897)) (lf 12986944728738600517712)) (node (node (lf 13624270987) (lf 3408201) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 123158724870216) (lf 59926672416781) (lf 59926672416781)) (lf 59928551661581) (lf 132506789159081)) (node (node (lf 97317584773261) (lf 3539327) (lf 97317584773261) (lf 97317584773261)) (node (lf 1080969475564830864) (lf 936836692550746120) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 114912858317001) (lf 1144046262788374734)) (node (node (lf 7969822190145161560200) (lf 138549069316126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911276715) (lf 1071944681774759950) (lf 105015911276715) (lf 105015911276715)) (lf 1630359) (lf 8523833403))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 138552156323916) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 6494001601647080685604) (lf 117111747289221) (lf 117111747289221)) (lf 1925351)) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288686631) (lf 131955623329876) (lf 3288686631) (lf 3288686631)) (lf 8707854109071898132676) (lf 16846282987)) (node (node (lf 12013756563) (lf 139647641436176) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7674611221371986198536) (lf 1499191) (lf 1499191)) (lf 132506252353737) (lf 16175194345)) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 6789194534027151147028) (lf 35738356244511) (lf 35738356244511)) (lf 1008925627771322520) (lf 2072827))) (node (node (node (lf 79790579942186610048679940) (lf 3359023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 139654889193596) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 8560172045895129923620) (lf 57729796874309) (lf 57729796874309)) (lf 16443580645)) (node (node (lf 113810124955787) (lf 3309929) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228177935) (lf 950373880517230612) (lf 4228177935) (lf 4228177935)) (lf 131405532717255) (lf 132507057873101)) (node (node (lf 1677910035) (lf 92369177608216) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 720654015100207116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 64327135043605) (lf 16846332147)) (node (node (lf 123705863954585) (lf 123156577386536) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216672799) (lf 792724804620124198) (lf 69823216672799) (lf 69823216672799)) (lf 1728715) (lf 17114816759)))) (node (node (node (node (lf 1204359) (lf 139654084690112) (lf 1204359) (lf 1204359)) (node (lf 125355869667493) (lf 112161729380396) (lf 125355869667493) (lf 125355869667493)) (node (lf 175926223028272) (lf 855780696961564720) (lf 175926223028272) (lf 175926223028272)) (lf 16980353229)) (node (node (lf 7379454313395251101828) (lf 3473729) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128654404575370) (lf 123157785346106) (lf 128654404575370) (lf 128654404575370)) (node (lf 12175328513094859710474) (lf 9003056036550084984874) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 15503777959)) (node (node (lf 88520417992845) (lf 3375485) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318390276241) (lf 1004403883784994864) (lf 97318390276241) (lf 97318390276241)) (lf 53331750395977) (lf 8523735119)) (node (node (lf 10330573028832560988180) (lf 123155503644696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 7010528436916257636364) (lf 1531963) (lf 1531963)) (lf 103367511432038938879508502) (lf 8523800631))) (node (node (node (lf 13221568645) (lf 3457297) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953460897) (lf 936853186835775550) (lf 12953460897) (lf 12953460897)) (lf 15101304993)) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 8855365009061525962828) (lf 130303739125925) (lf 130303739125925)) (lf 100344827939107644646129676) (lf 1080992019110232232)) (node (node (lf 6493974569610265067656) (lf 92368640737296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225610002451) (lf 6125057697579801018376) (lf 63225610002451) (lf 63225610002451)) (lf 123709085573321) (lf 62129856946257)) (node (node (lf 3959676955) (lf 109961766567966) (lf 3959676955) (lf 3959676955)) (node (lf 12953542829) (lf 7674638246268285353998) (lf 12953542829) (lf 12953542829)) (lf 6510288981) (lf 17114816755))) (node (node (node (lf 11208302727) (lf 3490079) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 138552290541646) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276696404100) (lf 8781397866791225835556) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1876069)) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259879) (lf 138554572243056) (lf 4228259879) (lf 4228259879)) (lf 8707854107422429315212) (lf 15772246187)) (node (node (lf 5704425491) (lf 9298059812248247402512) (lf 5704425491) (lf 5704425491)) (node (lf 34638307680295) (lf 8560081958509419560968) (lf 34638307680295) (lf 34638307680295)) (lf 8855446076609906966728) (lf 132507191877809)) (node (node (lf 10551960982613777367054) (lf 138549740404776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 765702107344224292) (lf 69823350956087) (lf 69823350956087)) (lf 778267) (lf 2072821))) (node (node (node (lf 79791760605869320014209030) (lf 3227955) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 8265060179407863906358) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 6789194543922755797030) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676933)) (node (node (lf 927828394321764490) (lf 3244397) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328842870677880846) (lf 116009483894820) (lf 11142328842870677880846) (lf 11142328842870677880846)) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 2080563219) (lf 100065759117336) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 765699906978791436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 134704470204565) (lf 9224480056519836713138)) (node (node (lf 106113677861009) (lf 138549740404776) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117051) (lf 1044926383753330726) (lf 140200686117051) (lf 140200686117051)) (lf 2056347) (lf 17114718399)))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 1062946279820984368) (lf 12953575601) (lf 12953575601)) (lf 1040479)) (node (node (lf 2885787659) (lf 3178821) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 8707691961886615994416) (lf 15772278987) (lf 15772278987)) (lf 13282160193960349040680)) (node (node (lf 97316511015049) (lf 3506557) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 720654014831771656) (lf 106114751733905) (lf 106114751733905)) (lf 53331750395921) (lf 140203907735783)) (node (node (lf 101715631349909) (lf 92369580261406) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325099) (lf 8707691942095406694412) (lf 12819325099) (lf 12819325099)) (lf 2023641) (lf 17114783975))) (node (node (node (lf 11074183301) (lf 3375385) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 116561655005256) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910847266820) (lf 1044949473497514064) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8302034753247350751392)) (node (node (lf 5167521805) (lf 3408207) (lf 5167521805) (lf 5167521805)) (node (lf 11879686309) (lf 131955086458956) (lf 11879686309) (lf 11879686309)) (lf 130305886871693) (lf 7315742795)) (node (node (lf 7674638256168252850312) (lf 7379472327789397770256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1378164162030886930) (lf 8560027915313891016712) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 123709085573265) (lf 62129722695761)) (node (node (lf 12550627475) (lf 131951999451166) (lf 12550627475) (lf 12550627475)) (node (lf 12886425772) (lf 765699907515662356) (lf 12886425772) (lf 12886425772)) (lf 6510288921) (lf 16846250171))) (node (node (node (lf 11208417415) (lf 3227941) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 1835104) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736546106405347334) (lf 8707628904894762926116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7047258149)) (node (node (lf 43432789811215) (lf 3473761) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600049) (lf 1004392885984198664) (lf 7449600049) (lf 7449600049)) (lf 100949364644900102929465414) (lf 68727060930605)) (node (node (lf 10182981044251920580612) (lf 116557896908816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 7674701293364533772296) (lf 101717107957927) (lf 101717107957927)) (lf 696403) (lf 16175145169)) (node (node (lf 105014032031887) (lf 102265856147496) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341815) (lf 855774099891798052) (lf 4228341815) (lf 4228341815)) (lf 1007643) (lf 16980549853))) (node (node (node (lf 92919001325703) (lf 3424567) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 116560447045686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 7010591501604692099110) (lf 128106595147973) (lf 128106595147973)) (lf 15369543845)) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 122606956314666) (lf 4362477609) (lf 4362477609)) (lf 8781650092016033906830) (lf 9298240007368016167116)) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 35737953443865) (lf 882793497290637324) (lf 35737953443865) (lf 35737953443865)) (lf 9002984002601856041108) (lf 1675403390463279188)) (node (node (lf 864779649745617040) (lf 105564659515436) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911309471) (lf 792727003643379754) (lf 105015911309471) (lf 105015911309471)) (lf 8389402717) (lf 17114833121)))) (node (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 113261912113206) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575601) (lf 1044932980823097394) (lf 12953575601) (lf 12953575601)) (lf 2089183)) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 112163608428616) (lf 59926403964965) (lf 59926403964965)) (lf 59928551710789) (lf 13282160193960214593576)) (node (node (lf 114910844559503) (lf 3408255) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446778294416) (lf 738678308946083848) (lf 864788446778294416) (lf 864788446778294416)) (lf 62127843385361) (lf 140203773452495)) (node (node (lf 7969714099905612644488) (lf 94568603549726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824091) (lf 765699907113009166) (lf 12550824091) (lf 12550824091)) (lf 1728663) (lf 2056315))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 139651399532616) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1071984265401319528) (lf 112713432342661) (lf 112713432342661)) (lf 1594336947366314084)) (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218149) (lf 131955220676686) (lf 15906218149) (lf 15906218149)) (lf 130306155323533) (lf 16040960235)) (node (node (lf 3422773267) (lf 102264245534736) (lf 3422773267) (lf 3422773267)) (node (lf 133053390700723) (lf 7674593206973476683784) (lf 133053390700723) (lf 133053390700723)) (lf 114912724066449) (lf 132507192107241)) (node (node (lf 156136825372692) (lf 102265856147496) (lf 156136825372692) (lf 156136825372692)) (node (lf 16913006764) (lf 1044923084413141012) (lf 16913006764) (lf 16913006764)) (lf 14564368537) (lf 1711436586065756268))) (node (node (node (lf 22541666230281) (lf 3162407) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716705222823) (lf 138554572243056) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503843527) (lf 8560118002699601379364) (lf 15503843527) (lf 15503843527)) (lf 7852564549)) (node (node (lf 113809185431691) (lf 3162467) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436199) (lf 1004417075240370184) (lf 7449436199) (lf 7449436199)) (lf 100949364644899552838074382) (lf 110016824881924623630630956)) (node (node (lf 116558434312338) (lf 139647641436176) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015642841255) (lf 8707800026287440527368) (lf 105015642841255) (lf 105015642841255)) (lf 1990867) (lf 8892402629997261095088)) (node (node (lf 8191210140627843072142) (lf 9298077839840896450600) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 1062939682751217700) (lf 8523341883) (lf 8523341883)) (lf 1810635) (lf 14093884496544902398014))) (node (node (node (lf 110510650499205) (lf 3277113) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034123400) (lf 138550679928886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 6789194546121779052586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 6912794663)) (node (node (lf 26939175837705) (lf 3506545) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703057) (lf 129757338665068) (lf 7583703057) (lf 7583703057)) (lf 62127843434573) (lf 9298226494919463764140)) (node (node (lf 12282159251) (lf 139648178307096) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 1071944681640542220) (lf 106115288719513) (lf 106115288719513)) (lf 974937) (lf 139104664461525)) (node (node (lf 1008911880453030032) (lf 1409068) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864796144299327646) (lf 882798996190953514) (lf 864796144299327646) (lf 864796144299327646)) (lf 8389369933) (lf 17114603713))))) (node (node (node (node (node (lf 1138821) (lf 139654890127584) (lf 1138821) (lf 1138821)) (node (lf 1315106069726666756) (lf 8855301941074556616748) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1441187619047669808) (lf 1098971778305130538) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16980386013)) (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736881380184383498) (lf 113262180548666) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8560262142083443753096) (lf 8707718980185845383210) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911047)) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62126769446929) (lf 1044957720103157796) (lf 62126769446929) (lf 62126769446929)) (lf 62128917192783) (lf 7584211023)) (node (node (lf 31337759285257) (lf 112160387203096) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897432) (lf 8707601870102859120652) (lf 105565532897432) (lf 105565532897432)) (lf 974919) (lf 8523800691))) (node (node (node (lf 9463472261) (lf 3326217) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999046) (lf 113262180548666) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1581233) (lf 1062950677867495480) (lf 1581233) (lf 1581233)) (lf 1585320401457348696)) (node (node (lf 11476885643) (lf 3424585) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 131954818023496) (lf 59926403915789) (lf 59926403915789)) (lf 100344827939109294114947140) (lf 1080992019110461640)) (node (node (lf 114910844559501) (lf 83572547584016) (lf 114910844559501) (lf 114910844559501)) (node (lf 8855301943827363070096) (lf 1044923083607834632) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123709085573325) (lf 1144046262788341966)) (node (node (lf 1269787) (lf 139648580960286) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 6789149494732342476814) (lf 102816351084699) (lf 102816351084699)) (lf 2023575) (lf 8255266875))) (node (node (node (lf 2617368583) (lf 3408159) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 139651667968076) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 6789149506826970382372) (lf 125907840311429) (lf 125907840311429)) (lf 1990887)) (node (node (lf 774698310208405636) (lf 3391835) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259883) (lf 131956428636256) (lf 4228259883) (lf 4228259883)) (lf 8117504253868195217548) (lf 16040943819)) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 6789194527430081380360) (lf 34638441930803) (lf 34638441930803)) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 10551960965571011592206) (lf 123156577386536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 7010555462912068419604) (lf 69823350956091) (lf 69823350956091)) (lf 761931) (lf 16980599029))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 8560226089090658467876) (lf 44535120437257) (lf 44535120437257)) (lf 15638241477)) (node (node (lf 113810124955783) (lf 3342697) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600039) (lf 1044951121959649300) (lf 7449600039) (lf 7449600039)) (lf 113813078204559) (lf 139104396091621)) (node (node (lf 2080579607) (lf 6862963498122637312024) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925142) (lf 720657313635139596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 102762089264516544363790356) (lf 16443662515)) (node (node (lf 106113677910161) (lf 9298167911833444024360) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 828753601639153702) (lf 8523341855) (lf 8523341855)) (lf 1728667) (lf 17114816751)))) (node (node (node (node (lf 1204363) (lf 138554573062336) (lf 1204363) (lf 1204363)) (node (lf 1026915284316102788) (lf 113261241024556) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1441187619047669808) (lf 882802294725836848) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1135030266232471756)) (node (node (lf 7379454317793297612932) (lf 3506497) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944578930204810) (lf 131953878499386) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893214411) (lf 6789203556619568693296) (lf 13893214411) (lf 13893214411)) (lf 1908841)) (node (node (lf 97316511015053) (lf 3391869) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833321) (lf 1044957720908464176) (lf 132503030833321) (lf 132503030833321)) (lf 62127843418185) (lf 110621361578709332567834702)) (node (node (lf 10330573028832560988168) (lf 131951596797976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751532957909018) (lf 8707628891700623392780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1777875) (lf 7986798647))) (node (node (node (lf 10000375941) (lf 3522833) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 139650460008506) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1062953976402378814) (lf 1613893) (lf 1613893)) (lf 15101272273)) (node (node (lf 1140957195) (lf 3457357) (lf 1140957195) (lf 1140957195)) (node (lf 11611234445) (lf 113263388508236) (lf 11611234445) (lf 11611234445)) (lf 130306155323595) (lf 1080992018976014504)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1378133375436873746) (lf 6493992579054663139336) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 132505178595529) (lf 62129856946225)) (node (node (lf 10671579283) (lf 112160789856286) (lf 10671579283) (lf 10671579283)) (node (lf 16980123835) (lf 8560117990604973473806) (lf 16980123835) (lf 16980123835)) (lf 5973385289) (lf 17114816747))) (node (node (node (lf 13355786375) (lf 3522847) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 139651802185806) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276964839556) (lf 6494019616045590200356) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315726437)) (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288653839) (lf 139654083887216) (lf 3288653839) (lf 3288653839)) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 1677893637) (lf 112159850332176) (lf 1677893637) (lf 1677893637)) (node (lf 93696104730989123407855638) (lf 7674647250169005228040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8855446076609906966672) (lf 16175177961)) (node (node (lf 86441664369572064459407374) (lf 139649252048936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 792723705108496420) (lf 4362592287) (lf 4362592287)) (lf 680011) (lf 2072813))) (node (node (node (lf 79791760605869320014209028) (lf 3309875) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716705222793) (lf 112162400469046) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135164195684672269221896) (lf 7010555472807673069606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676901)) (node (node (lf 927828394321764486) (lf 3309933) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450033) (lf 90170691674148) (lf 1450033) (lf 1450033)) (lf 8191291231262545068174) (lf 139104396091565)) (node (node (lf 2080563207) (lf 109961363914776) (lf 2080563207) (lf 2080563207)) (node (lf 1515577) (lf 792721504743063564) (lf 1515577) (lf 1515577)) (lf 9003002018649834406084) (lf 2007157)) (node (node (lf 123705863905425) (lf 139649252048936) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691372703) (lf 1062940782262845478) (lf 106115691372703) (lf 106115691372703)) (lf 9224371956932425629850) (lf 140204578824383)))) (node (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 3691323431) (lf 139649520484396) (lf 3691323431) (lf 3691323431)) (node (lf 1581247) (lf 1071953479075741744) (lf 1581247) (lf 1581247)) (lf 778271)) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 8560145030894435418160) (lf 13893197963) (lf 13893197963)) (lf 108807456308923179341512744)) (node (node (lf 114908697059465) (lf 3539325) (lf 114908697059465) (lf 114908697059465)) (node (lf 132504104607913) (lf 7674485120582419595272) (lf 132504104607913) (lf 132504104607913)) (lf 62127843418129) (lf 132507192058063)) (node (node (lf 101715094446217) (lf 92369580261406) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325083) (lf 8707718963693170966540) (lf 12819325083) (lf 12819325083)) (lf 1777815) (lf 17114783927))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565911115702276) (lf 1062963872007028816) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 843877)) (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686285) (lf 138552156323916) (lf 11879686285) (lf 11879686285)) (lf 114912724033677) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 7527046280379342618640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816619585683) (lf 8781388844198808289288) (lf 102816619585683) (lf 102816619585683)) (lf 132505178595473) (lf 62129722695729)) (node (node (lf 12550627467) (lf 138549069316126) (lf 12550627467) (lf 12550627467)) (node (lf 16913006778) (lf 792721505279934484) (lf 16913006778) (lf 16913006778)) (lf 5973286937) (lf 9372081034555501134010))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 138553498501216) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 6789194542823244169252) (lf 13893181639) (lf 13893181639)) (lf 7852630117)) (node (node (lf 5301739535) (lf 3490145) (lf 5301739535) (lf 5301739535)) (node (lf 7449485327) (lf 1004393985495842824) (lf 7449485327) (lf 7449485327)) (lf 100948774286038799349235726) (lf 62129722466349)) (node (node (lf 117108257235091) (lf 123154966773776) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 7674728314962298044424) (lf 105015777091751) (lf 105015777091751)) (lf 942163) (lf 16175145137)) (node (node (lf 8191075032088930599054) (lf 105564391079976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 882795697656070180) (lf 34638576148511) (lf 34638576148511)) (lf 104576584825608356753915930) (lf 16980484317))) (node (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 8855446061760190873654) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 8560118003799113007142) (lf 110514274869385) (lf 110514274869385)) (lf 1892455)) (node (node (lf 26939175854093) (lf 3408241) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 122607358967856) (lf 3288670225) (lf 3288670225)) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 10268893319) (lf 131951596797976) (lf 10268893319) (lf 10268893319)) (node (lf 11511056563710617518104) (lf 936836692819181580) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 9003002017000365523092) (lf 13724936101522781798484)) (node (node (lf 1008894837821472912) (lf 112161729380396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866551) (lf 801734202898137130) (lf 140200551866551) (lf 140200551866551)) (lf 794717) (lf 17114833089)))) (node (node (node (node (lf 2483134469) (lf 3326211) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 1490998) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575585) (lf 1062947379332612146) (lf 12953575585) (lf 12953575585)) (lf 1826975)) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 8855365006862502707272) (lf 59926403964941) (lf 59926403964941)) (lf 59928551710733) (lf 132506789404873)) (node (node (lf 88520417976457) (lf 3441023) (lf 88520417976457) (lf 88520417976457)) (node (lf 1080969475564863656) (lf 747685508200841224) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 62128917192721) (lf 9372026984762366017742)) (node (node (lf 7969822190145161576596) (lf 105563719991326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845856947) (lf 792721504877281294) (lf 16845856947) (lf 16845856947)) (lf 2023647) (lf 8523849851))) (node (node (node (lf 1006706695) (lf 3473693) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 113263388508236) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 1099005863165591656) (lf 125908377215173) (lf 125908377215173)) (lf 1892581)) (node (node (lf 112709673787531) (lf 3359063) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 138552290541646) (lf 130303739076749) (lf 130303739076749)) (lf 121509793800333) (lf 16846266603)) (node (node (lf 82814444134824463330082835) (lf 131951059927056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133053122240658) (lf 8560036922513145774088) (lf 133053122240658) (lf 133053122240658)) (lf 132506252353741) (lf 16175194349)) (node (node (lf 156136825372684) (lf 105564391079976) (lf 156136825372684) (lf 156136825372684)) (node (lf 1564735) (lf 1062937482922655764) (lf 1564735) (lf 1564735)) (lf 15101272265) (lf 1711436586065756252))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 139654083887216) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 8707691955289546227748) (lf 13893165191) (lf 13893165191)) (lf 7852564517)) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228210703) (lf 1044957718224109576) (lf 4228210703) (lf 4228210703)) (lf 114912858300559) (lf 110016382146554406048989228)) (node (node (lf 116558232961156) (lf 86871619387416) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841239) (lf 8781587002582412951560) (lf 105015642841239) (lf 105015642841239)) (lf 1728659) (lf 1990771)) (node (node (lf 8191210140077751713934) (lf 113260972589096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 1071946882005975076) (lf 69823216705567) (lf 69823216705567)) (lf 2056413) (lf 14093884496544365527102))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 139650191573046) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 8707655929791062081578) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040927463)) (node (node (lf 44533509398541) (lf 3178869) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 130856044986478) (lf 35737416605713) (lf 35737416605713)) (lf 44535523155985) (lf 9298240007367613317292)) (node (node (lf 10671546503) (lf 100065759117336) (lf 10671546503) (lf 10671546503)) (node (lf 101717107875993) (lf 6272631652368769122316) (lf 101717107875993) (lf 101717107875993)) (lf 729111) (lf 138554908754148)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689398) (lf 936842191719497770) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 761933) (lf 16980517089))))))
set_option maxRecDepth 524288 in
private def p24545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2414686c30d922d7c3ae8a0707d20b5c6b08b169ac733e412d8b5b0556011c5a58737065e2d726b0c051051a1914114441f883e2c926adc0471696348467c821504fa356c36482cd16aa357e33f87451a4d356e0238d5b1695357633786f69ab70b445af4d4383a62c92690ccf904ae2cf40238b4b1a4233e412b8b3d072a350a699cd0f16ad34460238b4b052634cc320866f16ba0a9414c8b131a222d12699c293008e2d2c6998b5d054a356a365c6cb0bdd34ce1498d331ab72c4c6acc0310425355e3eb87c9013d2406480890b11c134ee32e8565086d34ce149804716960a5c5a286c31a660a3267ccd3b052633e26aac90910d1354e3f683fe9aa3350c59e4d4f889e2d5a6a6c0570b51352e47989029a8f1d8444d881b12061dd269dcd3916ae351c3378b5d1a922c4c26484a51a7627da6a4c0310576082a6a3c20d1a770aac69d4d4580a208926a1c04716960b441678d4196be2c5c69fc0a30e4d34f63428b5a9a772d140238b4b16b20b2469d8051162d34ee5a2804716962d6416582250d122d7a42ec90910b933ce04a84a519e60a1a69cc0390cea084269bc67f0d5134d647486de9a670a4c0238b4b000e02741098b130cde0a945ae4d318936129466a8b569a5f014c275868708c134b60238b4b05aa0b4c5af8b170d92028c155828c9a570e6c5a24d298e52349e3f687209a37346c5a546c18d7e1b042f74d25968a2d2c5ac82c706ba2d52691c18306d534861668b549a3f1f3c37e4d1d8ce61d9c1098009067d346e1c98d19858e2d52682c6bd16b9011e02382551a09344e0028007044a341e322828c9a0b0ad467ccd0316ae0834683820a99e319cc106432f8d860a32173c13b065d011e15a8b3d008e33c45a28b5505ce0b9467c4cf1808e217e5aa82d91679011e0238b6110be2d7433982b50426001c018803916262d5c26484a513ee0a7c5a283950511217e59e804716c219cc15a87530f96344a023cb3d056a34145a8885f169e011c1a2834b19e22d52687c0390cea112a67fc675089920ce1d28726808f343c58d82b5008e159440e4047967a0ad4023881d96ae1abe01c84878cea084a023c81d04ce2d6c33d82b50ca208ac0238729062e1a54470881512021de43dc83bc808f343c58d8023085e20741338b5b0cf60ad46828651045620cc409885d090e011c58b8cff10f621f440a881b112e240447184350ef21abc34a4cff96a20de42018d1916491abe15a87b90d5e2d7436a89fc8d5f19bc37b86bd0d861aba419c651112a237c47f84370d2a1de424d86d30f7220ca40ecd0f16360ad46828b511a062d5c32e80230aca346c5ad867b047a34743bc87b9103a2174409889511be10dc34a849b0e521b4c419c6fb16b920765a8823d0cf6121c0238b17103a1ca434a88e3103621f41bc8b250806046418e481d99fe0c820aac155103a20ca68ec23d0cf6240440a887b11c20de434a84030e520c7a68dc2b510d719a4106485f9a1e2c6c15a8d0516a204ec3b08349066621a440988ff10be340c5ab865d0aca1dd242fc2b51a0a2d441a487611a1e2c6c09d833310d6205442f88691026237c43c822b04ce2d6c328867b090e0de434a8047164a100c3948b171a3304641914d0f856a00d46878b5d1a2b19bc1094d138dee1af43618b5f05ba2d12687cd0f162600d415a820b04aa2cf46898d151689345e30583bc9a2b345406381251649345604c8cfa9a270ad46508d0f1626344604e828c9a1f1b3c01a82b5015a084c33a8b57099212945214d0d80160a32267c59706d5132626785dd099107d60e981f49a1715843bc4899920a2262684c767068134161318d0316ae34141068d07806a2c6c0188b130026001c320864d0cde19cc5ae8b61094a159421b88951132204c40c886111da0a345a286b7012a0a7c14386e1071a1ee41dd4d0584c6082a681c0390cea083a680c3230837106c5924cff82322c9267ec6cd01520a3a67dc2db162d33e658b8b5f19ef028c67ac6c9051933ce36f8861121223a2678c39306760cf40048643042533be30185b90c691bfe16086fb8df6190437f4ced905633ae48d884499d3199c35340ef8bd6131a076c0ed001603ba673c94112f2017c51c4ce593761a4c5054ce384fa09d433486a696b32cf45a582c516892d0e30c85bf0a8e18d2357c6af05ba2d7c2328b588d5f2d142328b428d5b1abc31f86ac99c31d6c1924cdf8c32156c2dc85a8999b08e41168b3488f7186c666447588f611d42d44cdd8d921c8a66dc7b50f66192a66cccb703be335e0d88010890f19ec10d4481890e164c2404cd58ada19c422746c58d8e1b142f74cd38b86068234ec5c303451a6e48888bc8c6f1a7431b869a99a320f4667c91111a116162c585850fb9333622b84f28a5b115c30c852d09dd332e24784c499930e044cb4cc78ed60d02662cb39168e08f45a647278d920a42392c7270c8a1c92661c845123620d2660c7dd197f213446c8922997b06ac1c741a58d9a17ba0cdc1a50b2e066a65dc3a1014e0a3a65cc6b70db932de0bd81af03bd32d633286a69967185c0d48cae996306cc0ec4caf8796329a656c19d033e02041c24cab8c2216b42f88626995325e45188373143d329e0b881c8994b17cc28a84a899472d7c5ae872f1695027e04d809f0bdd32863208c9f806a084a64ec143067d) (q (ReplayFast.packedGroup 6 0xd86101810f10d10ae61c98202819f080c1988b51008e2ccc1178249167a0de45ad40cb8196001c06742038572080a1afc757063d080e1018b4516aa07d459282df05c22c5c5af81190e960c8a101c39b04050ade34486c91a1a08a2101cb5503ea080c4f983c3084e27d2101c1f504060ada1a9c6c305150ae62168b24856f2d7421387cf0771080e0238b33053a0a9c5a28813162507d61988b51008e2ccc14981f5030a0aa415c82b7168a2d74589865b0d6e007c04a835316b60924101885110a62424485886110f60a1c1af8b5507aa0f0c1bb435f85522d1415b8b13012a0a4c0238b3305722d7435b801f0cb60cc45a8835316b60924101885112122184143838d10aa2414476841508ea101465c8b5f0e521fb41ff84010e4a0d7459e827b05b621f40718b1686a70d841548b45056e2c4c0238b33003e0ae45ae86b70cb607d4149833116a22b6c56e8353072610541bc8b3d045e080c42a890505ba23b45af87470cfe0d7c1fe8b57094a1b8423ac7b9076d0ff6333847486f30d74342826104450d4e1548b4516aa0d4c59e82df06f10d861548b4503ea0cc42ca85a70ed206840a18341193a0e4c1b0885e86bf05d41af83fc86f3106c58b43438ce21dfa103c2e3162d07d60fa8b3d040e01441bc834288371a141308d4486f30cc45a88047166608ac1248d3d04490d0e1548b45056e2c4c04a80471666007c15c8b5d0d6e196c149833116a2080c42888531212242c430887b050e0d0c5aa83d507860de21a1c2a9168a0ae45ae86b705260adc589809510c20a1c1c688f103ea2cf4103805106ba1054110822907fe0c3413086470cee1a243ec8b5b06862d7c395800f0e1e1344075420783ea2cf410382a9168a2c5c16f82e316aa2d7c3448819061e349a0fac2a9168a0d4c67d841b03ea2c9243ec74b083a0c92103c207056e2c4a40cc35d0445081e10382b916b9081e1548b45012a011c599801f0d621914149865b040e0e341c9828716aa218c482885504060b7c16c822b162e351459e420785260aa45a28207084b19241a041f5823207d2103c0471666196c04a801f0d6200240a18207164a214442a84251212241443088ed050e0e341db80471666196c358864115b61ee4370849b094a20645ab860b089616ec3e6857290db180c2b94819893612946a7405780ae089223ac4750d4d1c86051828c86a70b645aa433186620d5459e835316aa1c841cd88188ebf00bc0668d5707790cc6390833107360e4c3af48699a8603a2433c5ef013e12cc066475f968a2d5416f82d90ebe2c5c0288b3c9067233444e4815808e2ccc14d8d2a8eef18fc69344b5896a130c2f7475f85b22cf412e82208e430cc40238b33102a20cc19e833b0c861d7c3b3800902862d8458d865f0042081c42a8857120a23cc476890308420ed41db82a905721ee45a28b5d0eee1adc2b085650dc21c845ab483386620d4c1aa8b55167a10841da82a910312076017815a90371d5c354481985b22d1240ac331052610841da4813813a0a22390c49b089d101639584048dbf116c00846dd8aca10d2198cb4b083e0cc41aa86dd04521a245af82cb168a0e9416a8b548dbb014458b82c9168a0e941698b548663107c1aa833116951ace3228649045200341a14331866218ee005800f0452191c1a143318c7608a4006805106862c5c32482c9066118ee322868905222d7c1658b44883f2d2c59e82cf16b20b441668b1716be2d540518832880b1acc36e433185222d12184c5bb0b51096e02b822683a700dc66a4047883e33e4499825b16b6095c5a88405168a3444115804716960b1c5038b55068a34140e98309050a0af415d8b5d1626193c1bc887b10fa205440d88eb11c61b7c31b849b094a118c699430983a6011c2028a071a4a2d3c499834519f2095c5a8822b061218ec198872110d10c260e98405140e0d1467c841f1266095c5a88b451a2208ac18482bf1626025414388610e43204c43c83788613107c15d8405168a011c5a582c716aa33e4499825b16b62d7432781d31a0a34441158b13012a0a1c430881310ce23a418480b50dbd074e0238405140e34945a78b4516960b1c5aa8d05068a0b2458b82cb16be33e420f82091266096c5ad8d1103a60e3415e82bb16ba2c4c35b864f012a0a1c430886310262064474886d0dbe0cc41738761163634c45b0441f926610145a28d11008e2d2c20f86b10d6e1aec5ae8b5f0cde1a24109800504520a1416389f316aa0fdc39f8720883f10145a280471696346467c893304b62d6c2028b451a22011c5a582cb059234145af8b1713f6107c0e982f9164a0e34498873f021a2d74589864f19e6207220fcd11083e27d2503c933080a2d140238a071695348635e86f69a0b24cc2028b45008e2d2c1658b5f0d1233e412d8b5b0e6e34146944ca3836e06d40084a0785960b245af8b170d1224e60288228926710140238b589023204400141d388062c940e987ed080110160238b4b1a422d44499840516aa0e546a88d2116a2011c5a58933080a2d541ca82ab1a2233e412d82890516027405186c30d922c4c0988b1719461d7407b893892670aac6888047169634b45aa8d5b167a281c005809d01462c4c0988b1701ee24cc16b8b5f0d921a2414583e90451281e6968b551ab62cf467c825b055634440238b4b1ac6) (ReplayFast.packedGroup 6 0x122405684ca9b7b186430285390c6936ee3008b1a9b7306a46794db7922a22c646c88b090bf184442f4db581b6037c0084845923621146674db382ea32c2313c6110c4d36c60d48cce9b5f07944304dad8c3207941bc4dab8c2e059c0e44da98bf6054458d4da787861032483c14916bd229e0a4819e8dcf241c45346e38dce1b8a449c8db1636210e44988429a1b16d468646e38dc6192a6d2c17503c2020c0ce49199236185448c87dc880f0dc42034d0d835617dc30887a51a1a189a41ec7a507ba185441e4da38f4a18541ec878d0fb936862fb8d9f8f4a36760d583df11db23b42bf857d1981366e05a8b7696c3187c22b853116c10bde17b821717c935be3d286151add366606180108acf15542b34d97816a06fa3a1c1510e8511d630b84749b2b19dc4444d93910e10326c8c45308e1363e0c8882a9b1b07bc5a14d8b8bee06a4688c6171a21329e30b83e5194d353e0cd819d02f20e12667c6171a9d2d0622b8cce966f170c0418137026a02640668033005e11fc2d2819c905f224c417496980a603aa459cb63166e08cc5a04191923622ca030c05d00c225a20c4c1910afe06226c4c3e31af1361e0a48d858baa17240de4d839072222a6c0c57f0afa0d425aec55b16b935fe05a84ff02090d6e2ad835a880f0bd41e4840691f323ec47c456f887e15ba6bec2f507a2103a6a8c5b11aa133166398253198935ee17a84109af3085c1a84d778a5e11ea6bac15103792d6630b82f901a62d642064d73902a2222660c6151981215630a88549ae3187c0c081b303bd35be1ee87dc9adb16942d183669ad7123c2f74d4382ae00421b2c6110bea1e7c6a1436386c6169c1b24d699082236448a4cc1998207226b3c1790b7a067a430c61f10c111d60e48475081d3596216840c91e717842ec88f29ac7020c34e4d6180f201c4008488192222202439c91b10e522fe48d88bf0b19357e3c887950c9521a62ea88689123224c4484d5b924222de47d88b69aaf1bb42a184ca9aa7017c0c74d5182a20632679c61707ca33ca6a7c3e1194d350e3ee88a50c4d35061e0840a9963187c1fc8cb09a7b18541f3883c8c4716cc28c86229a6715742f74d318a6e13ca696c79f10d11aee0d4879f07be0e960de83a50d7534ae1d289189a37187c68d4d298c3e0fbc693804903b9349e30f83ef12060d740d7801099e71e7c6798ca69a4b16cc28d86249a370fac6584d199236246443e485f8bee217a4fac7a51a19235e443888f1236236442288d713ea0722436c55b10d934361e386151a19344642f816711b60724427c893109d343646788d71236236443f8919111e0e443ef8d0585961032680c6050a8218d243ac90710e933ee2fb85b510be33e60c688d31073241c41c4cf3997e21a2677c79f10a53356443888f1236236442288d70392172c3134853879a214c43e442d885a2462599c6150bee2cca667c71909d9243e30881ad0c4a233c48d816707b6243a498c9311089330e2718722917b00bc0ad800f0199213642688bd081932e630e87b107f21fc25b0c0e309dd15ce2ad86090ae52d7e2ad857296bb10e42b74b59911e1a340e54b578cc61bda5a8c2fb08212d3e2ad856e9697236446b4b4582860cea599c5b511c6189a58dc1ab03792c5e33b8836962706a40b383d503912b76661818c8127059c3bb4091812200140494adb85f21032503c61701a607324fac57f0c4d27ce17d840e92731e843df49338e221c5432548ed8c2a23b2498c91b119d1aee30a86ba921f21140e449038c3e0fbc479c18103b123b631388cf12361aee42289190d751b8630086e091d706c406d81d68e8716c42aa874291d332ac471c40b11ae22f646c888e914b233c44ec91b123121f630a878d079a1f7243dc8cf195521a630a878d07ca1f72430c3f5030232c2370c3d30dc1217e2da862690ab1f74429c9191236221c205483d8e0a1f7a414c2fb0819206622b8484902b244448747778c2e0f140d681c88ebf11cc45e891111491d1e487891112391d0e2b4818d0df322f448888368dc318543cf8405121e2444423891d0d7707242c587dc8d67333c48746b18ede1efa346c8d910991a2e66881bc8cef244441e463b879632cc2058475908a10b648d8886883f05e43cb8366880b1e7c3df43fd835232cc1eac1bd077321141d2c91b10750de60ba8cb086c31864677435d836207621adc609087215c2198c09d19e90ae6346868b0b51096e346825a84f70e141ad80578b521a3402b41458c9205141a04207805e0332101cd5510a1080633186a883eb199435440bb821e031a023c2c10ebd007e00f841f0176007c198804703ea2d541ae86b30c7608041488b17168a0b8c5af86890446357c13f420180a2033c13f822083eb007c5a581f5058e2d120fac0bb003e2d2c16a82d31a8102ee05d8d2a819f1a1449c40bb9a36007e0238b33040e2c4c00f80cf040607d413d838d074a20545a28201012a214442a8909120a218441482870d621adc35d8b5d16be1d0c15c849b017603cc68042b98eee1be213dc20303ea10541da420783ea080c15c8813168a09ec5af820701322c5c16d8b3d06ba18ea13dc20303ea0ae44098b45082a0cc40238361167a0b6c58b810f06460c743a3827a86c3080c15c841506ba354a103c1f50572204c5a2820703ea043c1b08005018d))) (q (ReplayFast.packedGroup 6 0x36c66758db09d13165c2d284829ba33a246e84ed388be03842774ebd810a3af2768c1af02f607626f6c5f11bd91c7638e84329d9f152409b4dd3835e374a74cc0b11d313b3641288e49d97234442f4ec989f63b1e24584d89d8b034c17e81049d6305ac7584de382fe378a66cc50f0916114c66c4add82a216c40d48adc8e8717ec0b587429b5706a46d54ec38da61e843e04ec1893217ba56ec17115ba3742078c0f10a6a03a275fc6d90f813af6352854909013aee01a8eb98ce6084a75bc78d12fd3ad62e48626958705c40b589608ebf143c3af498b931616d456142bf8cde0afc109418d82d60632759c00705193ac60b389a885670acc1974eaf92f2287c0b58d509d5b06ac30081be9d572d9458a80fd173d3aa622b852f09093a9e28f86289d4b021c1bf81790d393a0e0b88e8282c319dc0df415d82c200240ae48fb82a223ea751ce3f09b53a8634282289d3f19dc6dd4e9d8a8604c274dc00701153706653868d12460f943c68dc09d3302d405784330007227c0014e9781460042422c845119d35763618d5c9d2b05442fd81a90d16217a749ccd110bd3a460d48ccf19d6233c42f4e8f90d2233a504c5150a362822746c82f020d281e1f38a069d1717c43124e89926232aa743ccbf0fc13a1617e80d3020d370e3c68dc29d070f845034e8187ae06b44678ceb1ba139fe36680a9051939f60d68e7b87b6072a42dc7a511d91a8e351843b08f91c7644f885a8e371c7438d864a889719b42254e79836203940eb4ca78352329a71bc7030f3e227471b87df01a20efc0ee4e778352072273ac4610b51375e0b88dd69c7b1e8444241c79c7a071a739c09f018d32d63328cb51ce3191c3bf4e6f9cba33443134e6d9696189a735c7650efd39a601f80029ccf02640634e658f621fc2731c1790345398622b84ec9bbb19dc40a8ddc9cbf17442554e5d835206f272dc48b110939662ca85a70339395e01984489cab114c6984e5381c200426f6cded0ad13946226866d0995332e2948cca9a6b18f469a4e4f92621892726c0810335392e04081a29c930ce43b64e478b2616940d04e458f1a3782721c675089d39062d381a29c7f22dc46a4e3d8b12135a71dc4fb1a6138e61eb81ad1ba138de44e81910f3e1c0c3ed858709b538d602682769c670fec0ec4e31916e24843f0475f886217e43af85669c5f00cc225481f8c2a05ac3c6881f12461f6a716c4d51ab61f6a715cb4104fd38a604c80c89c4f1b9c2374e25885e05242b8418f8b12063a711c79707f61fc2710c8ad107d375e0d68dd69c3f01240454e1d8116386e006815a9c3322dc4254e178ba612a270ac02f018d384e2e887da9c2317543ee486999d622744348ca69c1f192c706c4950e2613b2705c1b303bd3826007815a920f1dbc4834e078d8a13a424c4e058926131a701c45309ad00b601684489c032d040454dff85fa041a6fec66b0ded37ee24885ee9bf30264066491b8306246a6fbc3e71b1537d60b381a9038d37ce2fb8627035237c64678ceb038d37be45286269bdb1a6c46886269bd7356c26a4de989b6356c3ef4de78ace1a6c6f2c8d10c49378e0bd80109bc31e7c3ee4ddf83ae06cc1ff4ddd9b0a1efa6edc6710895376624784ec8f071c1c26d47818f06190c3c04dd78f4a0f5c6604dd58ba6135a6e9c17b028d370638287e09b13180449c4d23843a348a698c48b09a934a62e887c09a4f00dc2254d25891e13ba67dc70507c61f8266cc70309a9335622b847c999b05242b94b41805200b42b84b13829215d248dc17d0021244627e86d3121f129c26a81911155242e2de8dc0921306046934905830234a235dc6010d7523ee3088cfa91e3184466a48e78c2e2c4a46bc61111ad237630f8cd891b31e346c448cd8b6a243a465c52f1681232630d8d30918f184469248c58c021012457c2371999072e30b81ca8c57184431544d78c26135a2b4c5550ad118a630886288fbb18543ee41cf8c2e073a0e3c617038d073630b81cc8fbf18543ef47db8c2a1f6a3f1c6150fc5137630984dc89b7184c26d44d58c26135226cc61309b1207e46c881e908323644204817920a205a44bc90b112d22b647d88ae905b23ec4164831922220c2450c9111159221648d88a0827f246c09f487f923621fa432c91b10c91236442848c91872214473489f910a227a22ac8cd08a9209646688248c7b242431e481192122042460c90911e118f646e863c8baf232c2eb48a99192175a450c8c50bad20c646385d68b1b23042c6481f91861632246c8a9091911564508454827f20c409f4003903e000a40bc8170005188e30886229ba305c40e4c61703911896308862496bb16ec3048b5c9b9f05d40ec47e18c2a1f82657c617195d15be305856e9a0318646804da58b8636921aec61f06b90de630f83789a77008c69d4dbd8d1233723b6c55d0ed9051e2af81468c6b186431a45778ab615da2b8c55b0ae115d62ad857489df186c27744f18c3613c2276c61b09d913ce30d84f289eb186c27a47f18c3a1fc20eec61f03b9075e30f81d683b3187c0ec41db8c3e076a2dfc5bf1b7935c61fa8d70996f187c65b4dcd82e606720efc61f03bd116622c85a89b97123c2654dc987f623ca6e3c6470d5115be2ad877d0add371630d84570b51370e1f183649b83067c0d181571ac123ae30f88ea9b7f) (q (ReplayFast.packedGroup 6 0x38422f80589d8f13f406c81cf1c323b1a7d7c48b032222142c0c5811a613e2638c8f888dd719043758fad85220b0a738c63f1ce1033e13a80cf04fd3eae0bc836a9f530dac1b1879306813b3e0418ece9f4f22743f04e438072390a7d2c03504213e8e0a183409f43343c5964f9f8ec61dfc31f879a9f3b0884111805505713e6e2dc886d1bb62c3a22dc22500aa0d9a184c45b06113e66361828e89bf137c2f74f978b2a165c1b34f958c8219243bf4f9381aa135a37ac6f51de11ede3b287b70c8239aa7c8cc271f1f2efc0c38b289eff09dc7bf827e9f1b16442f74e3d8ece3e0237ac6430c921bd230bc6171c7938c624584fb0e1a38c43f04e5389f63c1206ec0dd1ca53e2e33982109f1314dc2784eff8c36115c184445588aa3bfa71ace3504fd3e1e3598938899f16542674e359c6a022a7c2c63f04513e0e026808c9f0319cc3bf4f7f809a08a27bec28107213dee2ea81ca9ef32d040ce4ec78e0e3b1a6b9cd7308193dde002800701d13dd670c84d69ee71f0472fc5c91cbd3dc61a0836c9edf1b4c3de48fd916223f27b6c6d70e753dae05e80c1002137362de81571b99051e0b981469ed3163c2ce819e9ecf05dc02c436982f20da40d145f988b60162227c48508fe199c227406f8b8606740cf8087070901b62aa85f910610006036800100dd38f60d68e3c9ecb05e4040837f03453d8e0bb807703393d863cb8791067d3d7e29a86350b26165c2778f5d8bd6075a761c5f71d1d365e2fe8ec296b317fc6cb475f8b5e1d7a54dc3cf16b12a6654c8a9a9cbb199469b4cc38492330a67dc78d19f515662fb8e5c827f156409f46e183521b82586c67116193c7e3cf887c8e7b19fc39e4f1182ea3c7a719c02b1e21379e051828891970604719476b8c3a232a3b4c7690c92191c391876b0fe117c62d685f11bcd3d5e0ba8f56961f16e4587456f8b7615ba797c37d02f23cba77bc7031dee1f7a7adc79f07a623b27acc84d03953b7e27984f108be3b7a7abc1e31a350c262ad83089e9f140422984d49c0f17bc0528e0688ef013c23b8460921f122c4874911891617f44884e6f8366075a6ffc05f1bfd31ee0f08175034631a64758d60989b17c42d68e6e86d316541b44b2d8b72180c5a748b3965a22cc11f824b18992d8e0c985a8965b2d8c63d823118d122be5968f4f115e312c1218b3e9d133a2434e43df87be1f747aac58b03913d4e7a88c85054631f27a8c295053a325279dc7971e752e565c88b9505322e2a7a7cb2d169a31641188c729e9b17c478c8e8a841f099c1074f3b82f216a2688c18106d5125e06e849709dd2c3e3018570961b15b422647c386022c323dec7bd0b921f0a586c6d50e75229642f88a51b452c2e0d48f3a961318a449881ca960b17242ea8d1095b32c1456a42b3813a0aca044c04d01112b5656a8ad895ef2bc457b829515e9083e3348031041d2bf65788afd05462bda583c04d025d2c16342822296071d8419a42038406081256fc66904da00ac1074ad595aa2b7c1218b0695ab091456a42018e9e080256ccb0315b2092c5874b0196022c34581822f16112c065828b0104822c2a582c235045a2c127a5c76102760cca7a4c04d044d2b561288ad49e8f1a241114f4580a2088256bcad716122b641188b0295af2b5c116823715a92b5e56b824316013d0e014808c9e8301341124f3f809a088279ec03f00d1375e3c68dd69e771e7c4764f39835627d46554d9d8c021e846ce421b8086086a745c5ad1d15276625089d89e6f1a246a24cc3848a092c5a347418d7a1a243a08cc29e6b01a444f88269a0317040f78d009e671c343ef4f3188a6140426b4f2f8b8207c40cf4aad8b662a9a54dcf2f153614045564a998a26141c28c8a989e5f13ec2868a9e8097012c0c98f2289db1c5c22e84ec9e5b182424785290dd2110c2624f2b8b66140431240a1828202840084f298b6618aa793c0511df13c962bd85890c4a24c40e44f1383020fbc0f381dc9c63248449188b7169613542bd862498831c0c66c878d1c6130f62de807902b2067259cc5f711c6189a597cc41182e1cdc61e4b2d965e091411c825116592cbe597824b04662ce2597cf13165d33966728a129e4700a4047473d8e7a0802790c82f11b53c7e0f181d89e3b00c4105416182c2211a78dc09f1c293c6666881be9bcb19dc6f2468b8d16189a78bc07f00ea004278ac29d177d3c4e11f8c449e2309941054f0f801e057a786c09f1db6031a785c0e30e453c26337820c838700bc0af41b98372172c0e146818d021e6a783c4d90b8e1892754c6a51d513c162f986249e070fcc6da4f018ede2d7277fc8e50d2d3bf601a85769df700d401c85709df308a43ca86890fe13af621c8ebc9d1f3a3c31349ff93fe1b5436989f693ff291436b89fe9def174426a4ef5924222dc66c4ef38b72180c7748767193a3baa4afcdb912bd3bc6335877e9ddf2d3c7738b5e9ddb18242bb4eeb8efe19c42b84ee996be2d3c0a18ee7806e056a743c3e51d0e329a772c5490d4a1212771ccb71dc2077c46e85eb08be13ba770c5a502fe13bc76fc49700213b7627984f10b4a17ac0ef435b8b760d6a5f8c2cf17e13b6e01780330ae137ae3868453091637ac3f14db59da236d466bced103ba076c0bf8cd69db301ec0398010857f00c415f4ed7813203aa76ac1b303b5) (ReplayFast.packedGroup 6 0x3be4793817f03bd00ee2dd803a953f142454f504d919e236c43f8891071e102c194904c92331e7c1e981a9109a10342c58918a127064444e9070a123180433b88151b76406c49c508f907624346dd8d892037052480d4eeb8b7a18247758572a11b33d40058224a117013412c808ea113315c62e8239188d421e5e78bd3049e2f6a842d085048a0904612508598260924605508397c22ec42b28bd6a1030ae473a507f880632a283ec78d06a141ee0ba81e30d3933562928cd4a0f317cc28a86289cb7184c2f98e5a9aff122c27f80d709b2363c6bf50778282056a6efc1e502ea377c2124dff8a3a37fa713c51b1c4d27ce1e489f2a0eb0f0c59c50738f2e1fc2838c4db09b2161c709506f866e0d54008820904f134163ef8d05072113be0718f5f03d217742f084ef20db16940eb506b86fa358a6adc1cd039616242c585d30baa13746ad87e2884b05d40f281dc851f0024003839b055610941475069802a193c252906788d210ca832c3cb02e2418e0d4884ca0c31b0c390505f83da3d9282ec5f70c4d116e1b186470f26116a82dc18306cd41660a888e6a0af06b41e281ca8b0b0f4c44e8ceb0b091a862fa86288b8f142435088cf0b8d40fe4688815207717d481d4f9388460e1a7afc1e91ebd3e1e0da903e9c931e4c7244f638b863d8a72ec7451cb93c362ad8f0c9eb717d47ad4deb89f237aa770c17b1dc12a7e28f851b153d3dee2fa8f871fb13866467862b87ce18aa1efc1ad113a33ac3d283de9bb30f4c3818eb4940f05c46ec462b99d63dec50345c781aa142482b862b0b96171c2bd81cb1c323e4a253c0a3094d3dee0698f7a8a531c642944fed9fda236a434c86920a916160e581cd0baa1612794c51b1e51415e28486290d42233a48cc919110d3ad6675889d0fbe1f842ea8f5491e30f4c443888f11e222745a58eb50b09281e44e8ceb07ce16145035055919e18a2741ce8320a724c431450518cd2327a562ccab0c562b1428f89549fe73ae47f98212a09f1e7c3e0455d8abe157419f4d338c3a132c263866d1a653f9e1b8840e9e0f3ff43b94ef78fc2161c77b4cc18e1a14247834b058b6a059c1f2878d1d1e2c142e58cc09bb31e346604dd587ce288a350c19119d603540e681cb0b123752294c61b091e14a47f38dd88d3f1a8434f504d86de0d9a34fc69f0c95412e0bb81a0a093170c2a8504785e21032822c51f0c553e9e7d388cea0871e141845041899a13242478550a07f0cdc0a3503d891e13c281dc7a120731b543e04fbf891e14a42654e0d80b60682276c55b0c36123c29484ed1c1935ae30d8d6a9edb11142b84f2d912e2382180c3011ed9355e0d68d569cf7123c2928e609c4f017c0834e0d9e5a3efa665c529091e13b430d84571c1a34cc374843b199534ce3258cdb1a65071e24580d5038d2ac64a885091561355e0698e7a8ed7123c3b54c798c1a355a633c5011c4e3caa422c8450c492d6e5ad8c67046231e2227c5a5089e00dc23f4e318be638c2720c5951c8115a60a8856889ab140c26a503787b6362a81acb5f0aee16ec68750338032196c102503190aa40742054b0d806e2c32817c2a7182940b646b840ca057146431550298c4220326edc5711bb62d7a813ce6d111d3fbe30680c50de63fba812c0350415408e298847ea043170c0ac803aa03f05e43cb83f71cca18743d5855b0c1616f42d48ca30d0e118427285eea03b222433b8d84a0371dbc436477b8ef6392280cc7ed18593f9629e8fe49f9b059c7e6501787ce072a72fc79707ee39941b68dbd075535e60b883e11af13886336866b169d35a66928ffb1c42397a692c6010db23fec6b487c08a5714ac69250158ede15d2809c79707ee24cc7324e939d263ab2808c6450ded403e0a48e4c99771b0c65d500d8d9e2e5414f82a518f9402e22284c68ea71d4c37d50098a8604da803c40d1b2a06fa802c5c11fd1400e201880a9ca33944263500185960e4223ac3cb02e211d27ffc54106c13ff631e88fe9ff717fc05c81be99db33b40e54ff98fb2202a7fbc5430991055609d81549feb0f3c6c54ff3888615da7f8c4891e9d3fbe247852b09953fb6448840c90df181429f863482ab05544374fb785fe10327b9c0b3037d22b620188088f77021409b44a780a203a2220c4a71f6e1eea01dc44116823b6c77d803a909b21340e4483f8da6180405a8517037e20fc42188ad122e3dca72ac4f91ca93fae1e780d905f63d62254c48b1c4212a27f4c6050c6a14fc4044fe78b3217ba7f2c0c5026d3f8e46b8828927f0bec17c893e9fc3149c31a4fdf8a8e0d82713ce2711a53f7604c81369fb71e042f485df1cd6110c33584c49fb317d43134fc99f92203a7ebc3cf05f611d27eac49f0f810d0e2b8834316bd3f4e1e781ca9fa3100c4074fcf8bfa1f042e884a6922723e44894a9b83522a6a7e6c1a9079e07227e5c7191f8d11f621f847c88b31e6422c4fc990161d247e3c79707ee39927e2c17906fe06827e1c3131d9d3afe2fe8ebe8d9b12546af44998d9a12627e0c30708213efe66d85ee895b36dc2564fbd8c7e1c8a436c5b910d9198e336866308f93eee28b80b70dae12aa676cced02093ee629a8ed29f6f10bc3b78b2c9f6b14d41b0406d891601b2039c07300213ece3ca87f08efb1df45af4fb18322137223dc53108f501ce48d821d00e6)))) (q (q (ReplayFast.packedGroup 6 0x5441e288e6a1570df43cb836a9d0b18ac4158e849e9f114c28284da9bd31c346f44f2b8ba2137250eca1d1b46289a709c78d1e561c344678191113a384c7a74e598bee02cc17f8e588acf05442b350a987a6362a7d3cfa710bd25a665883f90f62169c4b481da9b6f36dc3e050a79ff6175475f45698bf615a2852cd830311428e0578811112a10da01dc149007542862fd815103753d6e0d48f5aa13f20ec33b889d11a21f7484ec57d0c4d39be0ba81e11cdd426e201880ca13306a41e981bf107633ac44e8e770b16378280bc0d3202d425e3d28d6f1d8f0f7448e88811d8d396672c86289c1b1044083836f1c19421e1b7819ea10b02040d04e3187a238c221ec5eb0bc214f421e80c3098d419e27187249f4b19cc7d244798b5211e40d146538ca6419a7d9c2231e8e3eca83dc60908721312824c3e71a7a32fc73b48e3810e1a722a8c8e310bd03d607a818a8a9f153c5ae855088eb06a423a5043833a09bc0cf4f4382f20dac0d1819f009b01347a1503d814a03aa81dcb6f01ea2c8a81cc89f104e019a79dc61d1e75409e8138bce989f0a7c62750118c7e4042813cbf505362dba7fec3c313551bfe25e86fe89bf1d6c19141d583aa137a7f2c5b703193d962e081ef1ec93f860718f129f87099c4354e618e2639827cec4eb01d93e260f08db28ca3005c32884690aca10d47becf2d0d310ad615a8e3284f709ec7ce4f7582ea07947374f678322227469885870fb53d8e3028fe09e4b180481c47478e8e365a782c6b31e093b1e0d58f7c997b1e8465e4e6d8b663846813840c9c0b15f47364dfb9ffa1dd26f8c3cf20c513762c384dc98cf1e7c6334dcd9bf6192a6bcc527207925a670387f089c307942e081810c321e5c1fd88cb1b9210941ae85e70c6a16a427089689aa71e946334d39907a24944488cc985f6369a478c88711e2235c44e857d1c2131c63828eb498cf0dcc4294c4987a63ad46c94bf18dd2192a5d2c5b308a6319a59ecb411bb5206e333844c8e5b1284233843289a71cb4269452397322f5416f8bcc89a7134c2914359824e032a13dc35904f50a1e35b82868d0b1a1440d425b8de2132202ac25b044e01542d44ad995b2305c5f88ba495b32b6416b82e917c92b665cf82d117350236005800701192b5e3b083328cbf197c01082048cab19541024ad586922b1253bc3731a8129c61e988e6831b0dcc0c64a6d8b6e354a03bc5c30dbe004403b847e93bf03447c4487782ea068c63d81170ce306bc0eb45f987de060478881e306fa06bc3db8fa90b2a35141b386470681071e0c88ceb0352071a277c53509dd12a606c83cf03963c947ba448382ee078406f81d688f7020c2e1860908720d6c29e902108fe055c36f80bf1c090116022806a87c319c47174211801a003c07540bd817a07b404184230d3a066c0b984830182057a0e6c1a91be218a2070c6770ab102f61d985c3010607b46e684831ed6030405e86df02ee358c1c0821106223f9407041118cee234431440e183da05dc6b1837d07023d8c0a480ad0ab6020c2e18a7114da03847a380511f3a088c23d85d90c321a147388b4f15aa10bc1f040e182ee358c1b78f63029202b404185c30bf2034408880e108fe0d8421783e109522b5c82181cc895329bc53c8a7309f62f64608824316490f864f689db13be27942fe84fb095215620e6c17107c235e443b868d039929c630f80df1f3a3d9a536c1ed02ee358c1be83810ab6020c2e18cc9135226bc10b8a6d15b23e72536c5f9022203841b089b1136613ec59e8c49048631c2241c42314d9084669c82110cd2120a536c3b3010607b418881370a62151c27b812d01a23f0c7f2869d033641ec0b1817902920eb44d18a7114de29e453385f307b629b2538c3e114e22afc55b8acd03523b1a538ca71151a17d45844a71a12e211c33b855914a929b60d48b0914e229b47638a76961306a45844f4d83d22d0a745d0791cb33c8408246b18d6221b2660d085210d2b1642e8d55043618e4199490999a236ea19ec7fb03c605d41f981d90bc20cf452885550ffa29543fb8a610f4217b42f581a706ba3b440688a5b121225040718d611496141c3838e8b119e23440c88e5b102a136c521903b08a627f451c83111fc9242652a8a5b14a216b42fb87a101a203cc28f82fd158a3d346f288d111b602b45218677102a20bc6dd87c1020e0524367805b1cb2132c0ce87f109c641223dbc1a3033e012401480a08e8300ac33482108abf157c2ad815e8af7131c26687410ea21fc4403433d82ea078c7bc85bd067a24141be81a2867b05d40f18f79067a25044758db50832242a19eca1f02ea078c7bc85bd213615ec1ae8909067915ee0688f57145605d40f18f79077e07541f9909914c61edc19e87a50f1a200c0728a5514961c3428487e31242248c45b8b4b09b615ec660509b82ea078c20b81dc9213078c0ba8908a13316f40f1817503ae2426024842303451ede0ba81e31ef23d5c5158a610f4216f42ad861f12120cf450f81b106ba075c1df83f301ca02945318a4b0bde1e3438687b70fc62d7c48e8e9f82923a7a7bcc5bd02b23de219ec5bd03c63d5c4848011035e055c0a38b5f0ece0cf23f6c7ed182d425e0d6817107ae073a6f2c5fd016a3794756509581460a42793c5090d413be600380ea88e315fc2c4847083bf) (q (ReplayFast.packedGroup 6 0x9ac5f18c010cf611a439b8696813f005c1498019179a1b3c85f90bd00623ae460386570dba11a460086690425008600c8bcd0d9e0a4c0158021217e2fd485e809f04b22f8c1678b9d016f042c733409f8526026e015820a804300645e682931c65006614982a3053a0a9c5fa8b6d00322c840908021084209bc18e4065893610ca01ec7c70faa39ca010c1ff10421b3c32d829d05462fd41538b6d00322c8401e80210242009c57a8af30526032c0638065097e027c3e290c280cb0a741538b6d05260a8c5fa8019164204840658027018e124c36784c50c1a430a010cf150242009c57a8af303fe0a4c0108afb0196031c24d84b70976003c04f88230aca34ec6a38cc717ed008609080271e2a008457a8af30526032c06384bb013e1d943e383bd07761dfc20a838d073e19945fd8bf7218a0d1c124820305cd00f6151829d17ea0a9c5b68019164204840138af50d9e2bcc14980cb018e399c007809b02be056c30485bd0326027c0eb803d096e2d3c3e390c2807b0a741538b6d00322c84013829305462fd409086cf018e2bcc57a80cb0c12027c7338b9d092641ec046825f17c60ba41728c0517f60e6420a87ef0801006614e82a716da0a8c5fa865b0d9e07fc149801900ca208c05b8821048e00f45da837717fe0d7c3964377805e049c06580c70936003c0af8561086e0d7e419885904090c9e1a4837708060c8a118c427064d02de151829d17ea108414980b703a709c41af40b78d9e07fc032882300320a741538b6d05462fd432d90c5049611a40e9823107c2126c05b43e188d2092c00c865b1e5a10ca118c0f3021e049c5ce8bff007e3cd439641d385460a745fa8421054e2db414987350965019614986cf05460a74118806517ea074c78a818717f210841f0844d15f512ce5ff812709bd113632f88511aaa0a741538b6d00662bd43678af305260ef41da838d0f5611345fb839d0fa2219a226c13b16050f863e683bc83a70a4c3678af305460a741538b6d04620194019801900b62fd457a865b040a215c6a583e103a6301a1f0c18502ba056c2b0814317ee1d843ba423197ea08ac125823118022f8c333868483a700cc0e9856d161a12fc259815f02ba05cc0a0869d0bde10843e383bc80cb0a741538b6d05462fd432d803300320a4c1028859104a0f8403280f30066032c73384b7173a03ec5ff43e1807e2e7405dc099017500f60ff8821048e40cc42c88251066052402d819b030e008414e82a716da0a8c5fa865b0d9e0a4c01e8afb07c230cc019844d103701ac000803f01e6399c5ce444d853a0a9c5b686cf0526196c1518bf50042061c123903310ae21644198afb07c230cc0198963104a352c0a48463089a12dc5ff846b1802098440d8be310da010c4ba851b00c9113614e82a716da196c4b88e570db2342a1f0c72d1a762ffc24d8358807b20840c382470292016c0cd896320662164412883300420a741538b6d05462fd432d86cf007a3004332826117c6010c035806507c2208c3968bff0eb225dc36a87cd12f50f8623183e10066113425f84b70ad618d45ff851b12e900f60a4805b03360084149868f007a118c234846b18662ffc25b83e0807b016c035800112de00f401f80f3173a399c76b80cb00661494240482398662f5a410cbd3053a2fe204ac29319e23aec3398eb91ab208ac00980390056208c85f8b291f8609541318b6718062efc4aa8c3b1f222fbc04a867b008601ac410885d1022086c09d83451a3a307a5b3c29f176a2ff46008bf917c611a483481870086230e44f882700d5208e115829316ce42f45bd8b7516223f0c12a82630cb22de45b58b7108d219ec021818700d6208c4138897118610cc36b869695f7301c14e8c4295e72bcc14e8afa986730cc14e8bfc9e2b3c545da50c598020a7461d40b79a3e1f5c14990c5053a0a4c06580b716f543160658b6c96532ca414f8b208ea70e740a240b78f9e1d4a00ac293193e193433782931f86005401a820b045609547be829f187630cc4aa8bef0cf6010c34c88e111ca225c4128433016e01a27becc0318022ff45f1906908d219ec7be50c3884e0ef268fc0b31a3d255661d846918651f5e86180e91a361f5c0158955052e2c8407e8d1f8172253a4aad0c301d2346c4aa90c09a37346c5b6829516d1346e1508297179925565b6866f0526347c35e82cb16f91f5e86082931a2903a686190c105262fd45b7829b179e431407480391a2903a6149829b179e19bc64f8bb70fae1bf47ca8c190d7a305c607856512aa0a6c5e782930cde327c3eb85750b2e34541de83bb1a36001c00282e301d13cb67968636a18b2dbc14d8bcf0cde0a4c86290c98fa61dfc863c6490df94316149866f193e2edc68a8c191dfa00e4607856512ab02cc4aa40e981d22e7a861c2930195430614990bf019642f2663c39f198d42fe85f82a5053e2fd285fcc03052e305285ecb6f16f60a645b64fe79b2a3322181c3031fcd11c644586e7107211c453650bb837a00440d38482a05b06a42fb902ca173340c2ba50b783d2218285acb3d034141c684888889d6b0f4c75a4f198bee06ac0598f190c51405e4278925109622dc06a870320e134f680b8cbf1a7941360d5904c9dfb00e477e50b3884e3032858c8cb0bda388a857c1fd03f605d47054add87960dcc56e50ad8bf6) (ReplayFast.packedGroup 6 0x8c5d88b19056a2eda011c019002a008c009846508d20a7c5b48bd905260a645e780170435008e009846508d219642178015053e0a643678293012a008c2b2804516de2c8c6088d49024608ac12c90c117ca126c33d8d3b113620cc6a588e50ef21b5434a4045856a2c4400b8a51008315dc30480ca8047306415a8b2a802f04840938b248027005414f82990032005c0098bcf1a922dba009c017002a004c217829f0d9e0a4c0208d49004613245b98415063a150c18f404185060a7c35b8299052635240118b73082a0c7418f804116d619ec16d82dd16ca0454588801b047e027a020c02316e601045b282e316fa1a243a68b0704490106347842f1e8a045408e8357162212045bb804516e1008e16c82e105be2dac5be8f3716c9004e00b868f085e005414f801905262da40098bcb00822e6401182e30a462f7c20a8f47063a0d5c090812710422c745ec8481008b094c4ec40238936005400c8293002e0a7c5b48013179601045cc802301e604840938b1d17b2006c01f8653113e226441388bb00d2134c1298bdf17a63d1c1ab852280470a4c00b80228083043c011c4270639004e00a829f0d6e0a6400c867b0026008c58e823f05b60a0c16e809e8047006400a829f16d2048414f8b69004e0a4c02240138032005414f8b690526004c00d8064802f005414f80190526005c009801b0046080c0208b6900cb2c7409080459cce0b6c5cc40418046080c14f829904ca0b6c0a54023853e0a645e78b2304b202dc16d8be4802f005414f829900320a4c01186390cf6005c5e78b6f17ca00c412b82591d72302c0208b22802f008c33d8639002a0a7c00c829304060114131825517ce2dac0188eb9002e2fca022c019002a0a6435b829f0046011433d8203007e025c115865905262da45e5825d10420194219872d00d7126c1ac8bd880cb225444f8811104e04e40358185030e20745d840458cf219ec32c8045040601945b48b9917962f7c08780511dae13442718bd90e6a12843968833113223bc45d86db0a421ee431084270e96203a032c67b052609545b5813f1735011633d863905262f3c5b780b717ca00c40a582571d72302c020c0171831008e1158659002a0a7c14c80190526008c0208bcf16de02dc018814b1d723064328869905d22eda020c023032608ac32c8015053e0a4c020825516d62e6c34c80310132043c47080c9112e0192020c0190046064c101822b0cb2005414f86b705320a4c5b48b991796043c028825d10423b5c02084331066239434b8729084e0c8a020c4d116d22e6404c8aeb15de1964149849b09421b5c1038bd90d2e2ec427188df11c223940c38bdf118218f444b882500020114387843500d604143c38563008222fc41540238456196400a829f00320a4c16d802311c2239444b88250866126c0748203007e01a4079822704aa032c5b4422781962daa074c22b002a0a6400c8bcf17ca03a412c80f31e7a2c8a011c22b0045086e21384de8407080c58f82551639080e12f8265179502de1498bcf16de2e7c01580b6832708ac32c8015053e1adc14c801905260a0c16d82dd05b2027c0a582030d2e238444b8433093612840c980e916de048c60842038e521cd4101826516d22f545ec8121082a137a101cb9f182e303460887ed20cd064e1328b691732009c0908e2882970a4c58e8b2316222c5409fc0310175027e32c80430046237c47088e510ba18f44088897104a086c2ab872d0ca610d4035806902d60cb43c486d7093a16c40a58105105620b40c8813f09b2173422a858c8047196434c40178cb2006c129801708661b6436b8773120218da00bc89b1066352c47287730daa18da00ac20317f2027c5fe8659002a00645e686cf05260254011826904c609ac59090bf17ea300400b90bd04ce064a011cc070cb2118c1058d49041a001401a802b16da18fc3348bb5164212946008565004622546aa8c0704de08fc5f18227068a0d547a58bf684df27045ae89c48407027c00a8019179a0a4c1b782030416083401a802b0cd22ed45908e891802094c0c38962840708ac04f8bfd0cb200542318019179a1b3c1498203012a3f0c15a8255180e30045908be30cf63df434c865116da099e4708bb500620b9a101c019179a027c5fe8659002a118c11586cf052642fc5fa90bd00623ae46038d590cd2300439b863711c2225c0118bb504062c84042808721822d740ae402380461b7204fc01900422f3200ac019179a00545fe802180720a4c2434015813e00645e682e504ce300412a8be30cf60084327826304562c84234842f052609bc01a80150d322db4174c8e105cf225c10142e5813e00645e6829305ca3f0c60042e580322f34149902500422c8400c8bcd0526340c5fe8469176a3c745b684a5041633c46038565146a28cc3048efc84df2ed45908bf90336061c4b7409f80322f343678293217e42f4018820b052600645e686cf217e42f40188bf51d72301c32b8021164208ac04f8c9f0cd219d46008bfd08d21cdc7968203803611a421a86530ac2126c0af800f040d027e1498019179a1b3c85f90bd006200845908bb5002e2ff46878cff097e3fca00bc01704560a4c00c8bcd0d9e42fc85e803117ea3ae46038657013e20cc44f88e5104e064c5fc8187103611a460081ff8cd235620c9c22b04ae))) (q (ReplayFast.packedGroup 6 0x397a312c6131f5d17363048ff28603145c180458d8b6640aa2b6c0851dc915a63c9877a8ac700d40ad43b987722d62193c5f7064d155e28a8e8a8a4706a47b94521911e2d2c75344ed82ea30f46da4267940202cc4a280ad0172291c3768c7919fa42fa127c7b31c9108fe67890b884771d4c362423985460a945b442379486296c28b8940846b18247b6422d845a08d4662824f049a2cfa11ac22d167631b41288c76845b08b411a823704722d4a11ac22d168e08fc649422d846a08f411d8b4c8087010c1169089046a08f462c404384ce010c120824918e5099e6238c45049e312a116c22d0466099a0edcde703b5137e59784df0e5e1cc461d44df982a1cac60941db83b606c414444d383023ea225fc6431b8d0fae65885a7197106ee1f580e31da9054e0af801102ee242a058c5fb0162054c0dd44bb81b23f4a034c37d02f216f403444b78636201a259c167209112a624584fb095112c62fb80d9079e2c22250c1511bd9127638683d10fc1121e8578ed48327142c0c941cb8352072a234c3cd1e3e24944488ada88cf000c60a4463a126415222ac4fb0be615f42c386251c7e34c2227c08319a50cb62d98e5503220cb2226c6931b2110de1b988fa886b05440c6443386e60f242a844218bee35d21efc1490ede0f7a20dc3f31e2110060f083e182ea358a1efc6011b76210c48b893887330f0c826425b8a86031412d43778a761bc483d436983d23ffa1afc54b03d20d821accb0f1d762cb2196c8cf1ca50c9e7278e76864713ec72d88cf0d410c7e3d287030fbd09b61368740863b0f9c585407d80fa04da174cf211c4d0b9e3058b4e85cb0ebc1d686fa85b3114c218891080cb019416c82c718d90b8e07b8b1085c3057c0028ef885bf2e445c1829517150b767ec857d1bc10ad63b4833e850709d4750827e845308a46714273913a19dc6c2887c84df0bec0b0426b924222dc72a4269911627ca033c51700cd099e1178c9284cb15a42b3865d1e0d098e38282fb1891097e3d2816084bb001c10942578a960d82129c2f91b4d08c63c9833906cd03260649078844f02d483c8cd10371086e1be8e62841f3ad443d42038c4e15fc3bb41ff87be364a0e9c89d03221c0c2858ef6839322ac25541a59fbe16fc2e08547166e020c21581a3089e066a0c9c703202e03546ad41879c0e39920b0cd650fbd052e3948808807f1e341f18dea805b00fc016819a827f38ac71a41399df63ae2093c5ff016a06a40b08cae82433534840410f86e61d0a033c1a901a6019a07dca09126e143449a40e9835215641dc81c8819333445ac40bb834a0eaa05bcbed04922f2a04fc6470f320d041b340978052387204ac5f703522112045c37302d601ae6d48b171aa101a60f68e4a80cf0bf405a8cec80cb32441628c7480c30fc41b5404398ee091463640418912277a01fc037089100f630484ec80673d14110800519ad008e32386aa80370184593401983d6218200accf11dfa082a009c5fb20b1000e1498019002a0a640098bcf2186006400a801305322f3c2138019002a0a7c0098b6900062f5c14c8bcf052600cc5788aed01760ed43d5801b0fa200cc433401b872e148a00bc6671c5d004e001801500420a4c14c8c0f053e2dd401880bb1a922e8c12a82db17d5000e00a829f0532006414980130006005c00d8b6f03fe304a00dc2631f8635245bc4017979e2f6c21081d28007005c02d8013002a0a7c14c80190526008c5e78b6910422f6c0018bb10336061c01e8bcb04c2106c5cc801b17b21d640938230803700fc00d865908ce1cb407d9038807b2ec40c3829f16d20a645e7801b0cb210bc021823b007a2f6423388c30e5900f65d8818715e22bb41498759024e01945e8803d210601044b9403d8cca032c3b384b109761dfc3e3803d0bde00241ce8d0880cb08ec0c3813b00ca21e4149832680cb01a45cc841b179608ec56a40038032008c00a829f16d20a645e78017052600bc05d8b99007e000c578801b0cb210bc032818502be15842de806b113e209c045860b169e1f1c78680f3024e019c2338bd881170ef420a852280d7006c32c872d00d610da034c097007e2042001c01b0cb2003c09c80c7021e049c5cc8bd9012e00fc001872c80cb00bc00d815d117a056c2b0849b001e04e421b80c7113e043c5cc80971cd1008e00b801b00b6004c32c8015053e0a64149802318262de461280311d72019464f86431a9208ac12a8bed00d230741a4808b02ba22f40ad8561093604e421b8ac51129022e5f68c25183a0d2402d842f1d120da450d8467186a049c06580c70976003c022815e80d3050c64e8fa302b60e4c7208faa80cb0a4c0188eb9187e309402d842f177a066c0c3856512e615dc2138d168047005414f86cf0526008c7e190bc80470a4c0ff40178026005414f82990526005c0118b231622083c593402385262b7c15a8c12802f006458e801900262f6c149801505322f3c14f8b6904e60484118801300322f6c00a82990eae2f3a009c42f002a0a7c14c80190526004c231846908ca008c0328bcf16d22c7400b802f018e399c0468b9905b6080a032c0351d7601945b78b231822048c06580c70976002c007808b02be06645a740659d7600d415a8b11164a005c06580c70976003c0af815b008b16f45a74023802611a400a82990032) (q (ReplayFast.packedGroup 6 0xa2420a8bfb06a609744098c2f17aa0a9c5b9428988520ebc1d9828906a60974409823987c208e45ee82a116f50f865e7902f16dd0a2639581db04ce0a04214841717f5099e1ed83dd134d076e20b872b08520ebc1d9826703b60a042a6426787660ebc214872b07c2109c40187f712f229640d585f710be0a044688677037e02cc133894514be36d4179800705122fd214dc70f05350f8620b83e0814f029c0eb43e1900629540ba842903b207741d7872b0fee0d741d9828908461edc2e1828107c2146c2a6c3dd17f5146e4a28a3d0a363c621f0c17508520d740ec85eb0bc2077476888031b6a13b46b080e307c209340e18037084e10a440087cf026e13342a643e188460f82395c3af14550b9e30586af02720b9a145c02b04b2082a12ec28b0512190412e47218e561c82470c139169d0a761ee8a2a85370a6c14e82a7189d0a765c0829d1711237e1ee83e314310a667a98c510532317a461c85f13011eb60078009018d1d8e0038f0e8ce70274103465b8ce635622cdc59d0b360d9a1f6cf5118f90a9641590771d810a8e214842718290a5e1d689fc84670eb4119423d87da1aa469b87951cc908ce4fe87f707da08cc617823d052e1fec1564297847a0fb41198c2f17f60afc5b98297216508f61f68bd5047a2fec14a90b2847b0fb45ea8233185e0acc5b982a1216508ce1f690b300060a4c15182a517aa2dcc04e828d0c823562117c3f10cb502de11780b717cd08be1198c25045e2f6a119c233047a2f4a32fc3630d12197a3acc7ad0ec61fc215cc2b91e811ad60d689ec8cbf088c112879720b5027e768818103ba134c04f8d44849b07b403c819a848f197c123824d18b1197e649824318b9160e32b8d34893f0f4c6f087870f16160c3cf86150c0206a437089190eb2426442388151062197c35a8657054a127c69a475983521d623a3c7471b450ee61dc8ca6835b265c4ea89e513a217d41eb81ad02e203a471c8dd10292211c67589e30cee205446781bf0bea1e846c486270d421f043b785ab094615cc4ed42e184220b82460c5170da612aa45dc31b201122c61c08f170335227e5ae835b0ede0524419401f9c02007a44dc1f31ffd22663d883aa85371c3c62d8c7f05362e4a44bc0b5108222c470b8b58912b1034443888f112722745a582dc90fb29e453a85f7112632aa43dca79195629d243cca8d19562a2a433c28d1cfe0a2c0db85ee90bb42fc85e429f90ba219c629829f1709219e153829d171921765cb8c610536321a42cc7e906ea0dc44bf477d8c161df2422c1ad078a235c20548338c023772411cb2d1a4e21b2134c373031a20e4134418f8b6e1b9c41c818f08dd208605180ea81fb304459280fd16ed1fa64b289d706e627423f3cae909462b92306c60d09951ebe0018b7b18060a6c5ee47a98c1235aa15ec66f057a327a088c5f7022206e2255c5d30baa36dc255441b931616b42d8898c87ab05241ea42cb8f8e1ff420d8823059629542f6c9790356217c468867708422942165c7c70ffa295416587af0f8e0fcc3d48823035617b43f387e91066165c0ec81e712811fa620d89788fcf0fcc0d585ed1042165c21481d88f5f211452d42cb8f8e10a43f4885910461ebc3d887e713460f6c6068c3105960b5c5fd90951741216621387c690af16e477747318e621ab242ac22510a3001470d48458ff61f1a1eac1ab07aa355a20dc7c70ff6106a410c51f10891cce05e83ba88371ea441187c70fd2215439983db0bda106c4d147e58a263c146cb47338fca1f9c21485ed083606ac3ce873302f20df441083670b560ca41c7888316964172399ca1f134606ac6e890b31862296c528873310a121563e387fd14a921462de88458c0218a43c488d086d7087c1b548338f123b2a415c0071c11209e7c08fa0904b05e4090836c90471ec451548218f5a1ec41f8817906fa107c7d1819e84f709ec1b646678cce19945a7481d87ae29f204ac5b30a32025240dc8cf20b920666758e7c85d30ba479446958d2a3ca2408c1ed02f241aa3f7c5b506e60f0459c47a98f522982290c52115b505566b987c082770dcc2a8401d827600740aa8ad68fdb35840ce47e18f52203a3eac5b906851f1e3d487b1076d1f162de83428f6705d40f281d88f1318043ce85df0cee20540de89070f7d1dfe20183b684f70dfc13d477b90fe221a3bcc1ab200d1d661e98f551bc11d5e3d283c708162154702888e8ea71fe44ac42b185620d4a3a6c277008626ea3a1c6bd0cd61f2c37b474184b23d0239ac859106634ea095c12b02460b0a398c66708fd1cbe08e8ce08bcb09244e545db805e157a224c5e50ab6176c72884488e5b163c7c6472ba01a2e5414b8c848e43403464a470f8e1e0a84152829718a91c3e3878b87052a2e3a387c29905462dfa36ecd0f1f4a2d3a187c30f07791b6e1d889fc8daf35cc462469983521e7c69e469786ea272a34ac9311aad021e2e180871031186e0d48f5889cf186c2cc84e70bdd1a3e529843114750b7e16f868f18ae0a5c628468f85420a6c63e46859a36409a33dc3d311e119e60f38f02839b17dc0e646758a2a3792250c5ad0941197e300904e8cb705e485545678b62159a156c2ad1ab9125624a8e608cb300ac84545698f6615a2329c0e31ebd19461588cba893302a424c464f9a8a191439046398f62) (ReplayFast.packedGroup 6 0x3a0a1c7c77b071d03fe07f86288bfb003411245cf8bee3a9a17fc0b305fe401a101c83b0cee33ac46882028b27222412944ed829222c2273c3db197912ce2d588a68933414c71c447180be2e9222ec1ab1ee511261ed8447919e234443f86770883205400e443b83c22182207c6e517e10c0e1e4821706e20c0c443888f10e62d2c6c0862688130f3c7f1435785ea40b218ec7971f8e1cfc4998ff70876111c2e28d2f089216a2176c70d0a0e424a16fc677059f234482e42c385fa0bb2152c42910c1091e21481bd034e240a0ddc3e711cd063e2fb831c831302fc6cc41879ee61754792414f83ce06ea08fc3cd023d04ae05981b882130f9c63840f187f21ec40d985a50b4616640c38e0a809f3f04446882d111620e4183805f009e29b40c48109031e1a440b28169029e428a047ccbf093d01560f285c1043624140148f2e803b32f46c48dbb003a3ab2027c05f08e21042025c1f31fbe16e4301889b02560b7c21381f31fbe180c402812b1136200c2dc82a50096001c5a08edb025a013c301842300aa0eb41618f951f59015635686fb0c9e0a6c4dd8ce5048e2d345a982411669013e30185b900962d040f98edb025a00241528fdf100a04ac35687fd1136200c211841700aa1bec3a6829b1bce0e6c0274055882e108c3fe8803075a3424027c36300a9012e0f98fdf11363e6c152812b059e1ff440180f106ae012c047804f1f3e337a1abc0f103e63f7c152880502561ff440180558d5a16e42ad86191ce23e7c02a88af139503c60f98fdf11363e6c15282cf0c060d8429a88030ab618641c180f11f2a0d5a078c1f306c214d43fe88050c7e190438f8fdf11363e6c09582cf1056056c00680f1044a2b621c1c3ef1b690a9620485b9113607cc7ef88230c8618fc402812b0d5a0b3c1b0853509ee1ff4401855b0c320a947c9879b14c6015411689cd139227041c189c2854b10242dc8603113607cc7ef88230c8218fc5a7886d006e201409586ad059e0d8429a87fd0ab618640ad9077054a0034481879d044a22bc4ca89c9139e12cc4b1440983e6180c7ef85b9169e21b401b812b059e023c0068eee825707cc7ef8603100a0c5421182cf06c214d444d88030b72156c30c840f08823e6c095840886af39ac152412b83e63f7c44d85b90c06108c18a8803100a103c2208f9b05860b3c1b085350ab618640918357105641dc22e83ad02561264365829088bb180c40182c306c213dc3fe823913ee27ec5008a15070627e21abc1f306c23f7c44d85b90c06108c18a8803100a103c2208f9b059e14d42ad861906ad102613f83579a1e0d5c41342cf83e63f7c2dc8361100a1ff440182cf0a6a13dc531845d149229744d08a3708a61e7c204445d9136290c0f988030ffa0d8429a8a6309ee29841c18a4a889b056412644419df638aa04fc861013d103e30185b9196a199c411440987ce03646f443939c5a173c40f43838e061e7c2fe86d309163d9c455890d0881018e2db806308990d5e59686490eca0a9216fcefb0dba3e2c81a42cf89da106443b42c38b721bd47108822833b17040f2817503390aee3028d6a8533014c2cc85ef09ce40f208fc85f11b62244467887306e605ac3c6907d081e0b447d3405981c6016429b872b00e61d2c3b64073826a009c09940598f92078402c80730e960c4c1de80e31ae214dc18c87d309de3b7427888c90bba164c3e68ca9077e0bbc777811f12ca27bc4eb8b3313c9047e20d829908122a5c54a905d119e21cc534811f13050a6620d8887111e21cc5a5905d131a21ec565811f82d62362060c74f058501ce3e480730fa613bc405407380b2038c29b83b100e60a3473f871309e101ce02c83b103c21f2429b80c1023e0a2400880310a6e0ec414480e31ae201cc1c3828285133b4c247861280e70ec40718d7107060a647a3807307061f3c65482888533038c6b88383076214dc76e88c90726168c22e82991952074614489fc818301641d880e31ae207843e4853702623b6479f809b01823b7446483930b46117414c829b13f903061c18ca905be01ce3a2874c80b31f240718537076a0edc18986ef00b23b8c76e80c10e4e04c401582c280b31f241da83b7062607843e980e30a6e13bc0e886eb0e2e1c9c02c82bb02623b643a0838b0d2e01cc5d48c6b059e31f2039c07317560b6c6364073858a0b245d3405987fe1c9c1da83b70dde0c4c161811f01823dac039845f00b20d5c3a28697102623946618b3104a2315a472c9bd139e258c4df8d0d138d204e5d78c930592320a375c6ef0626038c29b8edf1aee23243ae80c108ba04c403d802b0dd61aaa3e9c0e30a6e1c6476e83f90fe60eda3e4c0e30a6e0c6c0f381350266009c395476d81c614dc27888c90bd641b2395c0e300223b847ae8ed28d2f25e434b8a308e1f16f40cb8b3c8047190c01146e383da0e047264613800a002c066454d813a1532036c61300d9157e2868326865b292c5218a55065a28e2007c00f001203322a6c0270199146e32387991ee110566a4820b005604b214cc7d30f920a621f6c549166d0a663b686e285130a6414443e18332157c5b14353801a00140af42a784ba027411c42a1806a0a6a144c3ed18ad0a06105902504990976001826704ba3052133c0031805097614a8bdc83b71fdc395828103b610a41d783b304ce))))) (q (q (q (ReplayFast.packedGroup 6 0x11ae4da893f20c910de349847288370dc431d43b5950618142df8f630c6a2a0454384f70717114c06b878286ab07946d9431d940632cc4ce431385e22852166c3c30792299a138c2f905e224ea08cc3c905f23842004c9790012046411bc4030fea0eda08cc1190eca268a08cc1190ac200243fa8781049e1fe420187c702ba05443cb861d030242dc4308d71036618b43188633127e0a642d48ae315ca0c9452d89410a3a142c11b8a390d46292a0c6c94915022a1c17c8f4f1b1e041a009c013031a26d47f389aa84d326d466489aa831b05442fd8da9037a06a44d541318786252208cc97900121fe408c81510bf6268c1fe8a1e823315840ae907f08060e1c0a88bb9001207a40a885b11282287c0c68a5a82272b0c1e582fb20c501ae2938dca801325e408c81510012100c3e3806b0ac205743f98781076e388c3a4873f0e8a1fcc0c0861d036621846b8824f03fa044c086831d0c1e163c2cc8ae715c22b94569848508d61f9c54e406b92f2100c1c3907f0ac205740048151177207e40fe806b02520c4c1da406b880615840ae838720fe05445e2806b080615840ae838720fe2ee40fc87c707f206cc5e481df059a2f02094c74b04e104660a880090ac2106c20185fb04d204643f98fc702623f2439f87651366189c46886770d3620540dc8d850ace02b43e0842f094a13244d7411982a2158420d81291d62046467c43418fe62642035c1510ac20d040b5837300d50d0643e8a66801300244bc89a31d2a2952196c2fb0352235c6d3426984d217ec4d989ab0d6e189a134d0ad1d2a2a32035c8fb00d509861e783c9135104c656489911d2a26da094c561195621ec4c68add136504661b98a791d2a26a2004c1310806002408c8531001100e62fd8d510df2159a004c1b30012100c09488611f8e06046b881fd0e02036c07180df0236044c086863900720e2c1aa906f04f21abc3ba8260807306cc201812910c207f46b880df01b6038c0c08639066e0044086811302363f1c38080090f861a246a2872304fe1af401c826189921204196412983660fe43d88009080641fc1c381df0f9204a41f58727022609f411689ca825341fc201838700121f2413486c907f2100c1c381b30f62077c130880f02520ec41468007041504a63648403070e098413e83b1025109a600483f9080641fc1c381b30f62077c13087c90c3a13fc7e8855d03660ec41c387d10d8a04a413e89fd1a9210da094c02b02523ef4109412981c6382c0948ed484c3100c02182770fd227a44e882fb07923242004c4030f8e002417785f104d20fec71182610cfe0e2c25f865f0f8617f41a045f18012100c2f8811990c204646b845f1801214c6177907f0822222c41c8eae80130024098c1310cee0ad423fc1ab14550ad62fd81bd04db05444bc41318ac22224468887919563324563400988061f1c1fc81b300121e3c3bd83eb0e4e0e1c0ef880f0b2a168c3ca81fd02361aa40898ce304ea11fc1d886ae801306cc20187c70c3a19fc00488611ae207f4086811b101e038c089872319ba190435e86c70d4e18343e883b101e21cb423f842f0d5e0a6c508896b1426283c28381510be1002633f81b307f2100c3e3856120fe0e1c0ef87c9001233740718e0b0b2e1694407852b026209b43348e4320461a9a098c67f19ba038c76a8e0b02621ab45b081d1876239fa098c0e304ea01ec094c1291dc1002683f8403070e1f241fc81b30f8e077c33f84ff1fa20ec40e8886b04da19a467181310426038c00482b483a319fc298873d03a114c6390827482630fe465b833f101e1da41d885311ab204c23e4c40303fa24fc6054721810a01ec3538db50c86044c65b833e886f1dd4390427187d61c9c08cc11903f9098613882610f8509a621b83c304d11f0e3cb83fb1a2109a67f68268886f299c4c0843715191e3e3cb83fb0ef51aa665c83eb0b2a168c3ca811302361aa2393c72719711dee3f087f08eeb1f3c407406b80d62a32134c561083617ec3138ac7131a09a453c472787f2169c70544ff87f206cc1d541c7932a24b44e089c309fe071a053c7271a7e029a3b6c00d02e639d21a4c349181106b60d689e6831b0dcc0c68d831f811d961e7801284d305442d882688a57038c29545039fce2c6a1ccc7a10731018e28180628c1f183c703474185f60f2420646d185f6419221bc16b086d1ade6688da882ab0bec36981548a0b205445086d31ede15947e740e79cf2039c008410780be14140834581891613f42ff87050c2a06ac41e87a50b0118f606b8f4e878306ac0df432b87f2121a180c30111fa3eea10cc60103561e841e08d41110e2224439887f102a32f41c88d890f820cac35b86d10eea23fc31e878f04320d42395c7070a16035c39d84d9020a1b3c6df471f8e7623d447b8191102a34a426c46a98e621aa2351ce7b08ae1a8c38d444191021102027c51d009d1c5e0b3871385f637c2317c3fb03021e5c30e85390c66232c85881dd0bce34bc31785a88deb188440346ef82ee068a375cfdd0269069605e81a4883f0df420f46b38a261a843598d9687cf33ac1f38daa83930f9c03341c7816a17fc24581c70391160648e8921106222dc2c04557816a155a175c8150cee429a169c5130da60b4c175873a8dbb3c9448987c28d971e94763883c8d2f3a0482246918a3e) (q (ReplayFast.packedGroup 6 0x427c58d4273910e09cc44442dd8f3e17dc1e38447213e0b74220891c80b3125c02c43258e1a09ac799432388aa38c2187c17503c223ac0d984830021097e59c8889112215e433b88150bae3f5475642199c7e18a20eac3751af5072e33b88a1102a04ba0a6c7a109f60c8c3148579119e384443f90010c4904be7b7876f0da61f047e78d85085e2c4a08bc43314f503de21f857481ab0d6c1ef8b5c811f00241b9816b043100fe36086f6802720f454140098026002401f80d5060e166409785fb14b600e43ff8a60807f166400480130bf600e453083b109f900e61e99099123203dc183808f0395002609781170c0e00244d180390b8207943ff825f0c6900e62cc800907a2004c4bc8a2b00720532004c1170026166409780090ac200fc2e087ab0c0e03cc30c8403134636b47ba817503ca0be43ff863514b6419c3828c1715fe0c9482181d505c100fe1368117002616641e883b1007d045e20189a3076e045c0098599025e36bc0ffca6108d2287a08bc9a304da15840ae80130b32100c530897903fe045c1e882f905ae0fd452d89cb061e2f1a12fc0130b3204bc2fd8a2b14b606ac1e3830704be401c38180b5056b292c2938a4283ff16642018ca919de287a0a5c403029503562cc83d30352004c09785fb03fe31247ac90070e02034406a80b5150e35e45414237879a0f1c533412b829206e208bc37500ba42946be403f93fa04ac6ca8fb6802725040098599007e04bc0f78d010b8217ec08b86070ffe363431a84f70a6a290c52d8a39149616bc2188dd90e06114c48788a318921cdc23641178b3200fc0978a611b72246450f82f51eca272a01fc12f03de34042e08599007e045c30387ff0c6a14d45158a431496160452d41178efe00fe09781ef0b8216640048403007e181c3ff8635134605d421d8e6f06f232b408b811d077e05240d1838f06de08da01fc9a3025e34042cc84ef0876290c5308a4b143e1e7c01f8cef14720dbc200401384da16642fd801314e225e2009c26d025e0ad43ff8012856b15840ae840313460edc85b8ca905690e2620189a914f60e2442c81e909de1c143928c28871f26a453d81e909de0bec3828725182d004e2cc85b10026260469c898e8027166409785f109de0e3c00945f18b3217c45478abd07a21e946d48d2b1e6517c60a882d70b3116c62cc812f0b62263c4b083d105f613bc85b89891d6e043a2d8c12f02a200e42c290b705ae26d201ccc670071161616b8a7a80d71bcc03542b583d242dc1c38bb8825f29542cc812f1e7228aa09ec67100b104be52a85991956233c1e8813d0b5a17ec708812f134504f652a85ad0bf616641e88cab1c22233c17c889d056a04f421d8940827b04f42c28940827b292c09e8a1e856b29542cc8cab11a219dc467889d07a223a42018ca9056a21846b885d503fa3ccc0718a4a8b3300245314555943e3b0c4d1448d879a0f4c4d4420f84de2522097c12f041d0e564d58f5b15210e3e1e383d31355022e0d481ab135500e6045803883ff0f4c0ff4357816a401a1a7c39507360d9a199c0811f89094e1e78356829b0be43d281ab0c2a17ec2aa842d04a60e3c12f90070f0e221c44487090e1a02d405788850cee123458d8871029a0cca196c3cd200e0cb4206426f87a22b6a09ec78d0939043e6b2849c800318dc7668000807318542d88555021e05ac13783730f1a0f3401c8835106e20e445f865d10e6227434d907d027a0d3a2a3c3d10e1a151c24e458f85f222522c2c0e31cdd10b6129842d1add151e79587de8a5b1e34743450599f610b43a0413d8cfa04f227ec1a907a609921c7c1ab0f4a0f1c1c7443582ee01c40d1433595123d8c542426585fe27f209ec7610b6218542fd855504ca1dcc3d188ff0fc6355435c8335027a22a2196c8870baa3462095c12b13f90c161e48ada80db1e940d58da3123a29140368a4c85b321fc44e88891a090b5e17d83d100824074206426f8b6210d211bc78d206104be16b8584808f1c141e8879f04dd010638283d104dd00260048237008100260238941001201041aa83ca808f002402081ef1a021fe41aa85c11346296c5218047149614d431a85dd079e0bec30d80d10a5a13c451c850f2031011e00480410ff2296c0f787f514c2340452186d306aa268c20185c10c3a17ec27e832d143e3f1c7b2870113960b641828a390e3e020c2a380d11a9e04bc57c8047186d0cb60d485fb195e0ff4282884682330f3c19640418232268c1e781a914aa01042fd88d70fe620a452d44bb8762280a08cc0090082295465588db112204643f98a5b199228ac21d8d711282034428f8e590db5046652a8cab11b6224450f83c9080e272c08c8adb1281046665588d10cee00242fd81e11f1228ac4748b1b06de403a020c041128204641e5ca9b1345046608c82cb0806203c711874b0e321d24380800902f201044a0856114aa292c65582f90a12035c46788db175a0644448882f05c23d3c70685c31471046650f8041128217ec52a85ad023101061e58fd10b1e268c25d87191f8e17ec2aa8a5514c228ac6558041119d12ee0d48a55149632ac49884ba87970f2c2c7c403001215767c483b68797268c0d48a1f0796374452a45318d261d7a1c7c38f0819129617d82f513d1121625d8aba808333ac30b804120ad11ce4d48a9b128d) (ReplayFast.packedGroup 6 0x19600e806514aa42a44d14065803a00044dc8ff5159500764bc8001003a29545318d0d1455007600e861f00020024528855b080621840d98d7103fa03440718a5510be233c0c8889d00ca182c3d585ef0912298c525870d09ba1272032c001200500760008a55143e047c531400180ca00041a28a550bee0294086808b012626044b083c311ae369c1a085f704060f0c004840907820074164881912190436032800114aa17dc0048a51014a3f1c38c810d12c226240d483cf095212c407489870a0205241ad8984821b019408d8a5480cb100c00080a503020fec3cb8a550c3a0024528855b00ca04340fe90b106ba0774380871901a203ac0298051061216a43e185ab06de41d40c68980821b1fcc0c083fb0f2e0d142fb861d001229442ad810d130226441e183c1088e32f431383290b5616cc1b3836d130a0dbc02b8ebd04be261a086c7f303020fec3cb8a6110be0e645154065814a295400084030fe61e5c0c085f70c3a0024528855b1f8e21841de8fc91ae21c0438c871503fa034406f8065131210cc4c3825b088610e48098461049e15ac2d4406590c235c408680d11f8e1c5438887190e0206cc2fb885f119e236c0c8889103aa292c4e584331486182475e8d331fe228e2000ca55014a100c00081f904c20f1413d813b063225fc4b0841b12c9000652a80a5080611b4000806502320be42fb800914a209cc70881ab0b6a16cc064900705fe26144c380ad12d614ec37886108233249c4a387ef129101960fe87b107f206cc24383eb196204640ef871902fe2fa441082c517f5000652a80010c2a287a000c0a508da29542fb84030f620fe409481b303be01946378e1101e61ca42da85b312fe261410b8965010a1a945a48001192d019617882f508060194654855080cb1ec41fc81b303be25944b58ca9070e31d403282d11902326415587150e8a3dfa236c3c9143d11a64c8837314f909ee13d83c4881306ac3d0839107831e842fb800914a2220c43f8b4b1082243442f86270c520f046dd89390f8216ac25181490ede15cc4c343c5827625fc4b080ff124d0a7e4c88d8b136d09ee2fb813b12fe258420d81a9196625944238ceb0cee233c0df86270c5216cc05684f70f76261209dcd8b027626a2139c9810276299a134c9b108a626b208cc3f902523032052c403014a203208bc2730b09036e4a4837512b9029652d80db001229440528403022e05e43cb827b011629542fb829f0232022c2fb829f05ce0024528826905f6223c7088b4b0b6618a44d685071dfe26c2173c3c51ff90a7e20489aa84f7156c2de8f3b0f2e05e430e878f07f61a1c407860b024a11a439184eb08be32dc46e8d0902b22d7a092c17904f60d9a08bc0a50012294408b80db059a002452880a50b7a100c52a85f70a4204944a081d182ea07846564125859a17dc290814902b2055c281817514ce25243a081e1111223ac33b90ba81b7296c0048a511fa2182c06d861d014a16f42ad811702f23f1c79d85690d0e04943be8b5f0ae21c6c32587cb08ee1b1436381a11f8a069c1b784a50822221c444888f19d619dc5a581d10bee18a40df84f70a0e144c05684cb155d074624289b2824b002452880a501b63f4408b8fc70ab616f479d868707ee1e5c305861d02b2055c09287230d8a06dc36f839d104904962ad85bd1e761e5c0bc8dc508be407a08bca550bee268c50f8cb30d2233ac4a088cf0c5216342898a3908f6290a06dc3f90f6206cc05281751c163e2430e800914a216f42ad8fd10c1617bc14c8f3b0b521e4406d8f61193a08443be86cc81b71ec40e884fe8127217c4678ceb1346024c51540a5814a036c2fb811702373fd44d1411792c2263c0d4840881b70294563898d0e2e26ca052c403101a100c0048a5101b607f4052811714a9029630f855b03660cac3d883eb1962203c0bf860b0bde029427480ea81b7426c52a80db022f17dc0048a510c2a11b40c08797022e263c4c082fb07863324708888f0b662d2c4c286291dfe141c4c4411794b6217c46d8891199228aa06dc403001229441658fd10c16036c1c38ca90ab6187c0d985ef07f229542fb811712fe263c17d83c91c22308464885ab07621dd409282e712d639fc14f411794aa045c42f88db1122185a06dc1b30c3e156c0c088611ae21e3c06f80db01c6046c0868e070c720cdc00884450eea132230bc40319522d4230ac9790fde28aa236ca7b12fe0b3417d846c8c2310e4264460f8f4a0c9216cc1ab05b118360f78fb48bfb0f4441445f18bee080c58d45d785f239b22e9c76f199903fe2fb81a91966211c33b81bf19d6233c07f906489f313e470145b19c5e15d2256c6d90172349475f85d3095916be0ac823484bf1e840d585f70c22097c20542cf8b3229ea074c55901d219dc2bf82ce8b330dcc31d4593911209ba2c7d0910b250b6684882d9211d16068388cc88af30efc53d4211842232da139c3cd04e610322abc3d10b1d13f683c82270192135c277c8d1029217542178815202a1efa26bc0b520f2032446885d311423292236c5b51c210d5e1e1835688d30514362445599b63732220c5f70c52233c46881910862135a219c4fb04323b22218c55b0ba612243c485ee87bf3a8c31443c785f2155a1dfc0b5118220fa18fc3c71dea0c7a1bcc3cd18810dd61e385f70f4a))) (q (ReplayFast.packedGroup 6 0x5344d740dd803a0b9c00085bd011617dc46b85f1081a052419982f51395030e00e8001068a17dc0c280c301da037207fc01d01fe28aa092c1490666275207fc0a50fe617dc4d180ed9b3e298a06ec009136e0b744dc40c3872a2a4a049c01d0bee21141b780930d6a0dc450f40938be205242fb8001014a02040d08e4702c615b43bb8ceb119e189c043c5b3147101de515801d803a2a6c076401d803a00040438179023616f42018a550bee01dc0fd892b03520f3c07488d70292421c205407781ba29542fb801d0002021c0bc811b014a03b40618a4b1f96298c1e8867b00ee182c04940c381ba046c05280ff0186292a07fca55003a037403b811b014a03fc3f980c3158103fe05285430236182404380010b7a156c201812704b6031437884430996372c2f18125158103b600e89a281bb295400e80870806134406e81a901fe07ec07683cf01b22e847ac83f704e20ec440540ff835217dc000811b01fe12a4521412587ee3f1c3cb893306720492093c403077903fe258847b0a0228e206eca550bee0074043811b00020294201892b01ba26e438680ff064626ba07fc70d07a211ec4d685b30a02384423182ef05e20434068899d0102031474e40dd8bee16f42ad861d07ee3f1c3f987971e761c0439f812508a20ce480980dd135e13ec10c8e3a81bb11ec7758443135a05247fb8501015a0442061c60b0a6e1bb47f78dcb007a030c1448ca2812716f4074840b02920dbc22790b480ef268c7ad8a60803b00740438d7101a2000430f8179023616f42ad80a5012617dc03b80dd01fe049c1e882f9078e155c7088ab70b6615a454e84590a5e12542b7864a824f0f1c55740ff81ba01dc04985f7003a06cc08d855b0c1203fc4438889111e227433b8b4b0c4e3ca42be81271ad61e741e887dc824f2a841e8835b1b0e1f7207fc07704de007206ec077012617dc00e80871ae20344067c5090e1a118a03bc0930bee00740438d7101a20fd4000843b0c3e05e408d85bd0ab6029403b894f01ba254c07f84f70a1a252c22c8eff08ae12543c980cf0c9503fe00080870876007404985f707a2100c31488db1122411c49d83b11ff10376386843280ef03440d98609007a08444a9870d08c613dc280894b0872408408c80770132131a049c01d010e35c40688001087606cc0bc811b014a255c1e882f904de221c444888d0322227433b882d0a8e2aec01e8ab3016a2d6408285d50a221f7455287851dfd007600e85f7010e35c406880010236029404983c7010e046c05280dd01fe3f2c55c40ff836600f206ec0a50002046c043801d0bee024c6b880d10b7a156c06e8ab9155e3f1c79d85090e0211441ef40dd8002021c6b8811b003a02942fb809301a206cc30f85bd0ab6182407f8ac10a12396450b80dd07622b4206ec5091cb2285c30480010b7a02947938441119e2344229819101ba2aac0ac811906ed03fe6b8843b0366187c3d882991e75024e6b880d1087606cc30f85bd0ab625743d88fc71e761c0438c829912a61824219894e803b021c6b88001087606cc30f811b0b7a156c0528acb12ae1ec47e38f3b0e021c6414c8abb05f2182400e4087810e03fc0498a5508e625042fb848d1346155429688690b8e16cc3808515149628e473d8a4281ff021c08d81b30126029407f8a79128e17dc1e8855705f209bc53e8e11111e182c2be85b31696043c535907914e6332c53740ff810e046c0d9809314aa156c07f87ab0c1617dc4a082f9079a1e34196810f016a292c6b58a4281ff07fc4a04093943e024c52a85f7010e000408d85bd014a268c33d8e8f0a5a16cc51c84070e1a020c4e58ea91495024e000811b0b7a100c094408794c602943f980870126000408d85bd014a295407f812708e503fe23985f7128203fc4db89af07920be41828e11111e16cc5a589ad1e4e1dac4d841278bee250409390790192135c11384ef136d021e049808714c50466249835b087214ec0ab807681bb18241ad84311e622aaa043c0a508060cac0688a550fe6021c1e38940819f1a7c23e408794aa17dc201832b0236000405280cf129e2adc53782f907920c0c1828e1113b6223c2d98b4b153a18a479386a509ee021c55740cf83660fe43d881df1b6605d430f85bd0ab6100c3048529053217bc10885a90922124c7b087911abe03ac27f87c50cce01241de82a90556065411680cf1395024e000811b0806295409d8a631346024c52183cf035217dc46b8001023616f405280e9081605241b780dd023212a40408a730342391c38c85371d5213cc0b18a6b01a214340e640dd879e06a42fb88d7081a0bbc205836f014a000408d85bd083605fc4e585a502e605dc82384a901020a0c4fe8a4b04121c6429b80dd09e5024e05287f3014a150c08d860913460f3c0d485f711ae187400085bd0ab603a4205814906de3bac11a835b0c8e1e4404986f1018a372c265876d092600446b0904a82ff18ec20d83fd06de272c0a49084827716f4094c1750366078447581d1090630f46a1411f891613e208dc00914a104664d4825313a1043617a8996812717dc04982f104c2103470888870b6633ac4d68cb314d5024e18e8a0b19d616cc40d406582ea078447587ec803b35fc559400180020074032898d12c2264c2fb8f5b0cf60f4c6cf829f130210341d882f112d5) (q (ReplayFast.packedGroup 6 0x64444e882d11f220f4568862f0f2e0fec270872b19be264455f8eff08be2aa428e805f1c022d5200fc0010072019c1b481810c061864094879719be007c0d98d710f620a6200fc06703020004094879719be114401c836909c20fec31780c3093604ac2c78a8f1302007c54380d70e0e142c26d818d113e22d200fc9810002337c30185b900123bfc22f8a81009e147402f836f003e0d9a095c00112b216044a44129814a22b4061c0a501862982093cabf01e31c341e882f904de043c0b088870b0e17447d840c380ce000401c83690ff21ca40c0849b018606cc6b880f1024e298a083c889111a20b4083889f1555049e300853f0c0618641e8879f04de221c444889d102a03746f0904f015a1e1436784cb19be17a414c40f180ce00e424d800106d21ca43fc85b9018606cc1fa860110de079429f895d007a0f443cf895304221c347998161123a09c440a80dd0de21ac40568ee70991030e00080c301e2163c54940f185f2180400083d10f3e09bc0b0888711121c24385889d102a03746f088c5209e02cc3c38582818700044ae894902621e7c16c4067814a030c4db806701e22a6c4ad40f183520294566813b0001030e30080670072000430185b90ab602944d181a9079e2a6c456879701e224fc4ac9063200e10347f58163015a22244a98cdf21221e24247852708be0aec061894881e30294000803900ce268c45681a91a0203c43d88a5b0e263fac0b380c5131103c61e7800101e20bec389840d02ce2224086d091130103c6000898f151e3f34675908e818b1504301855b091e0aec7dc81b50312030e8058ca280cf00e40008603014a1fe40338ad1136e06a41e880011536256c680899102ce3f34426884b109e0c4c45b89250de203147df8abf01b2151a033c0010ff2298c000803900ce2a6c30086e112821dbc680886d12f2052453840678c0200e400087f913720f4403382f9021a24ac7b2812680cf00043fc89b90f3e0f443008603081a0584444870d102a03744d8904f015a1b3c7df40418da6180439d81cb11ed00e601c80010c06029430c8067030201040618ab715722ad43cb8cdf01e2160454140c3800202940338041030200e430186190bfe030c5688acd0f2e0bec66f80f102522a444ad81ab06ad030e2ff804100ce060401c80010c06186409582f9016a0efc567879719be03c454781ab018504ae02080670302000430180a50c32100c404879719be03c40948959026201da094c3fb030207a47a690b11a5e0772092c125200d019e01c8001014a04a44db8ab715a206a41e7812b159a019c4ad813b85f60f3c4268feb02ce2afc306899082571fe40004129800201040948ab5135e1c4c0d48a9b02ce3fac4a789870c1a2aba094c0410002268c1e78a5b00ef0bec3008155081a17544448677102a06f480d8f6e808300e400087f914c500e603b80a5007204ac3cf812900822ad2095c9b704c62b32094c5ff07a21e7c0aa8a5a807301dc1e880a500021ca401c89410a960d840f78129156e26bc4c3849f197e3f32094c00100ee02941e880391282152c1b081ef0bfe2984093c9790f3e000409388150d62052453889a2824f211c6d589a28073049c55b89af0c0200e2093c5ff00020be405a8a9b081a401c4db8125911204662ea80dd8c02037203bc7d9014a100c40480a500020d7c08c8077148504661e880010292250443682f914c21dbc36b407780ee250207fc79f0bfe000405a826f1112037633b881502561ac2052c00914a2029400087f514c5029606e8001014a1ffc1b4893f00d70f4400087ff0c0e296c4a085fd0082221c2ea85c903a6401c1328a4b015a01aa052c0a501bb037413189a281bb00043ff8a5a814b000405280dc81db296c2fe8041111219dc2ea8b59148502960768149014a000430383d105ae2ad44ac86531e9a42dc55e8aa70c1e2a3a076c0a502920b5c55a8077816a01dc0dc40dd8f9a21b206dc7f51371004e17c801315262ae40d580b50bfe030e1e1900680270f4420688871112227433b81b9016a004c55a40a58ffe00060008a5480ef19dc2c9401d8e1a18f2000c00914a2007420183b7000216f403b85f7003a029430587f301b6252454980c30ae210bc26b8a8306b60372061c01d014a1fcc06d8a9300ee252400085f7029205641138a830186037654088c711b6224410740db878602943f980db01ba03b40d585f713ea427421640ed835603242fb8ab906b6175c55540dd80ee250206dc01d000201dc2fb80a50292056406d8b1b06ea089c33b8ab911a2030c4638aaa81871bb4049c53b023241ea03bc11b003a030c16685f7000202942de807703c205d44758c3d0126299c485836f0816221c44788731696189c2d98d811502085c6d289d502ae1b7c2b640938806007406182cd000201dc2de85f703a205240ab8b1b0cee2224205836f18f501de00085bd0186037403b80931345037605287f3003a28ac00e808b01860b342fb8a6310b6268a061c11b000205e406181e1187a03741fd8db481bb00745158001018607842de81790bee03740a48da5033e0dbc3ab8aab0b6641d206ec37514c501966e98064818700042de801d018626ac1e7902d01d20bd409240c3800203fc0618797003a022c0bc83450bee061400482e701ba26dc2238fd90b6626b477f847b1362) (ReplayFast.packedGroup 6 0x1d0a047c5fb0acd01de2de85ae80df3d5c2fc406b8b8611e2033c66b2191017e3008522809f07cc0d240479d5640ec07c82e280831d9c3e240398b461e4c70740138d5e0d62000c0010235002606980d71361000602380010ffe100c004806b009e0ffc020806700de0b3407980010b7200e449f805f03ca05d46ef8361002630343978149208501be00482cd14de299c2ff80b505f21de201cc06700d60104037807700ce010400086030b7200242018ca90072290a037c00914de29fc5338a7b0bfe02d411b81ab060e401a035c04700021ffc027806b07920104079893f00ce000430185b90012100c206805f111219dc0618149011e07940ba819d033e01bc38740c381e624fc0048117037202d455c408f8082019c0048403195203b4033804f0082000430185b9157200e4567406b8082019c02780470f560004301855b001218645378a7f14f617fc0e48705135206cc2f78489060212ea033c04f008203cc00080470ffe24fc0358a6280bf24fc832846b0a0a26e2027c04f008f1dfc02380670082000430185b90806023c0ba81e506aa3dd47bc8361101203442a285331bb6052402f812715a1017e020805f148602d40dc883b113a3c7c531408f808e010400086030b7200240478a7d156e11a42ff80b500720be4566832d0ff22b42047c0470082023c061898701fe264a061c05f07921804020800118ce0dcc55c840b016a0be4092405f808200240008a6f14fe02d43cf805f04dd023e3008047008200043fc808f130e0efc4c7408f8012010402380010ff2023c079893f06e61044444867701862ad405a811916b1030e02080470c0202961df8a42811f18042bc8a6e808f126c033804101e600042dc8009011e0b3402381e506c221bc2df8f6309ee24fc2068887111206440529091159a2aa41c58abe814b0ed4547404780820be4004808f059a011c206888914c20004086804100020dcc0b584111112222c848883914da227c540408f80ce00042dc8403011e07941aa8fe8811f019c0d98047008203cc00086030ab6002406183c9011e11a4568885305f21e343ce810f1ad62afa047c001001201040798067008e030c0d9814b011e00f402080c506e626240528992818b0f240208cef0816264c56082f901ae041a061c1b308061fe43d883f9127e077c65483871de613fc1de82a9192231b41a68c8e811f263c6338ace808f0104000800914fa011c2c78a66808f002453e860100ce010400081b3018629ec023808f14fe0d544bf40c38ff200f453f8a73014b035c078408f85f2180c2ad8619008e29fc3d885ef1ad6122453980d70e0e142c38f84d90d9e22e44178dff020a29ac05684390a721322033c3cb008301044a0404f8fea0002020c041009e000430185b90012100c1b4835f0ca63d340f487f5014a05d47bc8cad02ae0c3c033808f14b502960208001009e1fd43018f4d0ca60d7c1b481c5014a030c5678ab5157a2a9c3c6870d04d61272061c0410002013c3fa836906be180c3298f4d038a0294047c741110e06442828ab91582023c55540a58012000453d8a6f14e629ac53f8cd907a20e3c1c488b5064a0c3433b85d51ff6280a03bc98f159e354c547406794f629bc5398a6b14fe0c7c5334041809e00042dc8009080601040f2836100ce251c4ad83c900ee20244ae886f0a8a14cc3cf878d129e252c6f5895280ef013c02080670002256c1aa87f90255019e000840306be15744044041809e250400086030ab61864201836906be194c7a681e906c213dc404804100ce01dc5478acd131e42444448a7680ef1d044438889032201dc55b8abf1552023e3838e5480ef180400085b90cee228440a9091025e2a0a033c1b312d1010600085b9001229ec53e8a6f14e60bec3838040809f00040278067128234040948a4300ee04c2033c0090002013c03383cf0ffe023c5618cb3109221d43fa80a5159e263c3c6852d06e60d441688474814b0004004804f00ce023c3fa8cb3109e249456181a91fae33ec1b98992811f00241e781a900021ffc53d897f05f63ac442640678ffe26a44da896106e627cc443889d19f6036a027c0090002013c03387290252251c495895b1b721d4c4ae4067809e00240338077128e1b444ac4077800218340d4800900ee419417d8a5a80ef29ec7f58a7280cf013c0048001125626d44db82611a0201dc4d7404f8002019c3fc804e80cf023c4db813b00ce24aa047c0dd022600244bf8eb10e25019e0048001135226d44db896104c2023c3008373081626ac03b88871112222c3d889af0322205441c80c501861c1c052814906b61ac403382690ba21352052cfe510663c04052412983de095a027c009000204a4027813b801226a44b08c67137104c60008603001224ac4d489b50c1a36344d887f5135a0de4531404f809e29fc2cc89928253002453e89b70b32264206ec009136a0b3c4c740c3801229cc4d88599131102964c28067801229ac2cc89ac80bf03744444039816a145c2ff8fc11112223c33b8038809f18040d483d30dc21e7c3b7886d02920e9201cc8971c4a06e200fc1571f0d00260048a51000200e403383690302180c05286190186007c0278a91036635c445687970f620a6466f404f814a000401c806706d2007c4ad80c3159a24fc0c086030b720f0c6648887111a)))) (q (q (ReplayFast.packedGroup 6 0x4f204fd0290dea027c4bc83af14b607a4531409f83ce21847898fe101a2027c52d872510be233c0c881eb149e1c1c28381d31872136c523853d08a628f20f5c85f119e2274176883d150d027e7f087250dea263c4c981e70e0a21841f781db0766027c4b341e990be233c44e81eb114a07a20f5c83d143107a667d8a2e833b16cc0ce41e58ff62b420f0c8011429049e09389da83930724549408984b202220a9c15302b500a601483e083ab172c25540bb8f6a02ea0e9c5f3086507463008f7282030ba474c8100839f37bc6d141cd844a0d8a016c175005a373a0e5c18f135507266e18a6681db413c32b83dd1ade03b43c3878b1bf5071614986851f3208e20ddc4270d0906c64868893122901f62a4807c834316b40d041a583ce0e0a0d0c151033106760a4819992123f620cacda11339064e2d9869681731b5405c85131ad1063652881ab0841061e09c880e82ab18040aa417fa02208020bbc0e30a5616940ee41738006119c13382c7185d05ae17982a282c310a461340f78b7603da0aac5cf11a219dc40a8186829b40fc42f414b82f20dfc0cf4145898a0b04263413b9646304c1258bce807f156c01f413981fe18843fe8012826339fc2f7412f9ee636c441d412b9ce21c8a031ca391496018c4e54129914220547e74039887e00e2093c6010959049631f86450df9031e45e8574804f009c063811b10560d6a08dc00b1d350466344908c806300c43d6815b0b99045e2d9855e821b001408641138442088c0058d06821f1824333408980560222086c63f044902ce05980b912a1041e32186490ded015601780291175006671086f68027006400981db01fd004e02a80190026295414983bd100a10a42138a5102a206140ae8bb705e6296a009c01914aa0a4c1de8429084e0eec30c86030b72012c0098361100a041c07886ff07460972083c55b05261a1411c83a1007f388401f4105896a1bea02ac05514a903e604d820b006a066a06ec1db077503660f388608183190c86340bf82e6242a052c5bd0d5e04e4022405594c6006407f880300aa25e40d480a514c21e7c6928a42814b34044028a5b14c21e7c79289151082017c4a04055900625e405280bf13463d5c02a8a1f0f1a037484b8a2c817f0a4c0608805134102960f885c10c0a34047b1863509ee02fc530879f1e4a2434052889d03e205d47ab80551c6e2872060cf57077502960528928817f201452d40a58f3e1b7438189b0812702fc485817302ee0622036c077012500b63db81dc803303fc00c802d14c62954036880314c101b630081bb02920544528886d0ede23141f3890c805b00b452a40418b7a01045af402d818200b2027c3e5140d00b607f8a6312f2006405289fd14a200b4797814900da0eb406c85c103e2086c02d8f2f0292256c680804f100a3d9455b8aa9159a14c44f640d98d7628aa036cf2f029229442fd80f8805b29440f885c1020a03641d68943144228b4680804f100a0f940368a450d1e28ec52e85350a1e105c211802d1935041606c83ad100a041206ccdb9143d029600c804b014a256c2e081f101b2086c02d836109ee20147428acc820b297451081a907ca375c1dc8193066903664028acd1b8229f2052c04b003202946dc8a031e5e041449d40a583e2201402585c1014a086c02d8107075a1e7c300836109ee180c0d48959129220f41ed891d123e248c40a86e70d1a23143e08d970ede03644a78045039e16fc217857f0b1211bc4a54107814a3cbc082c1490c0203e60d480f9037902960f88361100a012c052879f0c0206a44a3817107ca34b448e8923102a1a343e081cf01b3256436980d9129e149c4a940a5900a029207cc62b107503ae1cb839d06cd02960d48cf30d3229ea00cc01901fe200c075401d891e41ea00cc01d01fe29544d18a6103d6180400c88050b7e27f407c83ef11e62d0c05240f983d616fc4028a1f14b60eb453180dd94861d1c51540a59282029452d401983d603741f78019030a03e4528815d02a22eec14e8a6281f307ac48185e7034e0fbc76888f3003206040c288570ede34242dc86010c32298c4628915108206f40a487d50f260d9c1b6837b00ad037653189fd03d6061406e8a5102ba054450f83ad082e28ac1ec8bba81bb1e7c30081eb00960d8440284f71472287c4a08a5b01ba0efc15a40dd8b6e1e3438184530725007600e80c101ba03ae1d98a1081bb00740608048807314bc01c8efe8183200c07f409f87ba30c200ec01d13f9014e2de81790f8a2d7c3c9876706cd007600e80dd00a6263402489b306fa05e40f183ef12063b441ae809f03ba3ea4185821d100e03ac45887b70142070c0cc8f97006a051413f8291018103ae2de87b680a72634029804881bb25e407f80551345007600e8a5480a73d5c4d9404980022a5200ec105009225e450f8a63100a298446f81f10c021e7c722891d1242205445b87c10b82296c3698a431a0216fc7b18941147200745254049800203e44cf83ff084a1ecc2e081e50bc218d40d885e702ea186406e88090a9615143ad85330eaa03ac3db805100a601241c285a9033a09e47cf8fa105c104161d680ff800228c207cc001130503ce3cc836a81e3032c3048f0c81db1e9c142839081bb079480240dba04a08fa030c79700c1035e1f8841e818b0abc33940c38e7e) (q (ReplayFast.packedGroup 6 0x298a01bc033134500d62fb84fc806703fc006c039001a3d5c515400d8072078c0ba800d07e60cf40ee400d8846003440080391eae00ec01980371292078c0ba85f714ce2a4c01a8a9107c616ac2d685b30362067c5288a81080a05243b7822716ba2a0a01bca630f4a06ac01d803903c605d42fb83dd143e427c0e784b3037900d60e48a908067003401d80391eae078c4008059006617dc3998034806706ac01c81e3001a016401d831b0bee298c3d280331b4a3b3c1ee8149015a427c0e0403594ce2a045498e13150d00ce50f85f71472298c7098a4a801b105c01c8f11034e078c0ba835d1da200cc1c088e3001a00d403f84ed0072078c78881a702ea077476885f7037a19dc468862901ce2a7a01ac03902ea17dc0d1819b0b5605243454033884600cc20e800d007600e47ab81e302ea00d402d8f3f007a0bdc01b89e8807b003401d803714f500d60d1819b0d3a16f45a286ad06a6088411689e905fa2744605834917c900ce01d803903c605d430f86211e22179c01a8033084e201c0ed83b31376026c660403380661ab201ac03903c605d41ae8ed11eae18840d1819b0d3a16f4356815f038600d421381c51982201c1d989ba806f00e47ab81e302ea173c28f82fd11b63a340688be515b20b6c0538bf4806712fc340806a801b250437a803b0072078c0ba88eb001a00e40f18175006e00f4019811503ae06bc6344033807200dc04186ad00763cfc01989c900a2026c021403780ba10ac02e8311006600dc4e4405d8072078c01d80331392108c0ba88eb0802066c356822d000a0882019c03902ea078c47586f5007600cc006c38111c6020418a8e4d000a0a0c01a82290c7e0ecc1094005800a00340a94033806601461d986f4807b106401e4033884600e40f1817500a200cc08a841d03b900ce028803b0072078c0cd902500ba107401940378072078c0cd9025007605d40d185bd08021ab4037403383c6066c0ba81a30b7a10043568f111da207740198db50bc217ac0e180e3023a00dc2638725153227bc4598b5b0e0e1a4c551405d8072078c0ba81a30b7a066c81284010d5a00ec7ab806f00ba26ea037c07902be00340374079800a01be11080b680a300e420086ad00763d5c0288f3f0136010c3a689ef00bb1b2c4ea40518072100435681e30dea00ec0cd9025082e00cc0ed874c807b01e40f18db4807700e40f1817507de07744798ed106fa240c7ab84d300a200ec6b38f79014100ee2fb803914a232ac468867700760524123403b83c605d41f781dd1da20d74458806e807303fc01c87fb00721fdc53080df0076296c0aa8296807700e43fd8a5b12f200e442f87f70076250401e8a5100ba01f44bc80390fee027a03ec5f7011e05244688677084e01f2047c8d10cee11fc0de407d8c1200e41f987f7059610a403e85970b4e0d0c11a87f10c8e19246f18cd701ca1c8a03ec42906b6182428f855b00720fcc3fb82cb0076187c2fb862103b207740d385eb037e02b403e8f951ce232d404787eb1a5e1c8c2d484e30ad60512047c4df0eb23bc203ec35b0c1215cc2bb8595088a1fc470f80fd09c6153a02ec85f11a219dc2fb805d145211744fd405d90be234433b89fd0bee055422e8a2c807b01f453040398072200401e83af007100f64bc8a6310be28ac467889d107a296a01cca6114c6036406f89790b6a1bd46e18a1f036625e442f88db105e00ec30f85f7030235c406880cf011e29442ad8a4b007a290c05a85150206339c02e85bb08b200e2047c5f7019e1e7c42f88db105e234c41c88d10d36233c44e85b502a212840478a4b0ee210bc02e818b0b1605940b483650fb60b54080405d80b6017467389cb0d4a14bc24040df8076250206cca610dea25e401d80d901be03b642f88d1102a19dc2da85f7145e01f433a819908ba3ab46c48a51148e052450080ad0ede182406a85770de23efc51e842f08e2293a06fca2b00fa217c4688815119e227443f85f7035603b46c440d9928a217c4688815119e227443f85f7127a06ac6c481a101d901f60d08a2a80c7156c3d4403b81fe00ec03e83f30ff625e40f38ed10fee0b2c30f806303660fac658814f1daa08cc0ef87010b2e058c2ce80d101b2037c52581d314850366528815d02a223ec5d9834b143d018e03e87fb12f21fdc0318a5b013f29842da8a2b0fca290a031c07d0ff6296c03e897900763e4c3fb8a6103ce0fcc0bb8ed10676217c46886771496141c031853d185a306c6118347143203540c6406390be079c1f9817711a61b9c5158063029a19e418a807b13fa00141048282807701f43fd897907e61fdc0f382cb0c421e5c4658dc9216203647898fe10e02027c06881a510be234433b88cf032216d408f81d3148228945228507031a36ec01d812a823f293408f8a488257074c26d84531465047e51387e5147d037e30486c502563bba04fc181034a3c4c06f85eb0bce03640f38ed10c3e062421e8d2f0b52171422284cd0af61af428d8f0a80fb03fc04f897900fa200453185b514c2370c50f407d83ce3c4c06883ef11e6036442f88d1102a233c0c885b500b20c6c400813d14ca28bc5278e93034206646c481a5015a29440a4876f00fa15dc51e8445023e291a09ec85f119e22745258a610e1a1e7c14e87de80b314dc09e85a502f6016209ec0e311d6) (ReplayFast.packedGroup 6 0x24ec3dc803700760fc400d837b059641cc3cb861d0c4207dc213801d0b2e16ec7cb80f301d6014406580fb0aa6366c50640518ab618246b5823b0e45007649d862103ee1ee40788035141a18240288b5d1ce23e54061801d0e45014609f86210cfe33a43538cb5021e15d407d8553012e03f200dc05300ae18840fb8079137624ec02880db013621ac2dd8ce50035014602980790076015c3dc80371276108c1f882cb20e618840fb80791376109c6608e5d00a21ab45ae81490116089c46880e1133502ae2cb80a780f2029c1dd409180f202441dd40618c123882029c03b0f2e0fc402b862103ee1ee403c803700a60dec05586af00c2165c7cb84cf066e38f412a834f0ac63bb43eb40618c4207dc01b807906f60fc416590730f2e109c01e8231069e01847c08b5d0fad00f635785a502fa158c2ba85711ce23e5475c8e3d0bc21c8c0038f77007a0eaa030c7970c3a156c0308121069e03ac03187d68157014c1bd87b9006e00ec16587970c3a015c31081f70ab602442cb80a7884e0d3c075825d0fae028625a86848123187403c80f1084e00fa029c4230f7200dc01d83f10596187402b862103ee01e404880a10b76014a048c0db0416083408684ce80a7015c04886ad0f7200dc01d83f1059641cc30e862103ee17d403c80a10b56133c7ec811911a2000c33b88150f8217540e8892d084e014a050c07901e20c8401fc07904721a1417283a10c1200fa03fc09d1c29015e02b807f08523a9203fc7b9006e0fa41be817900ae16f482f801f00f2156c01d861d05961e5c79d822f1f8e03c40908d231f3a139403f81b7069e02aa02bc7b900ad023e019808f12f5027e7778ee902fa0d9a04ac6090089023e5328df71349022e2e7907915690076292801c80f30ecc03c407580ea1bba03fc55b0b7a004479d807f02b2391a043c95d031e24aa03ec037035901e609c83ad006e295202fc13b00be2c741288bda80a7014c02f8bda80df2ac428a850d129901ae02d89e480bf04ec1228243164d015e31085bd0ab6201c0bc861d0f2e015c117405d8672116a029c9cb14b61a4c51c40518d5a08f431f823d03ea03da01ece7f19ea13d201bc037007a014c6d08051006e0792028c037006626dc02e8053006e01442fb8ab7159a29f4289849880bb00cc01b89b700a606ac01b805100b6156c55b8da115a201742de80790192256a02ec03700a62b340288ab70a2617dc466899080a72a4401bc03700ba014c028805f0f4206a45218a1f1a4a03241eb817113fa250408b80bd1471017e1be8d9d0f4206a402d805f0ff62ae469280c9142e257405e81ed155606746b3405f868a016c2de81851b3a06a42ad856100be01e40358ab5129e11242e7405f959e1acc55c4053811e014402d805f0b7a2a0c0298a8e80d71acc064895880bb01743fd805f206e01ac359898e80d7014402f9037130d017e02e87fb1302017c46188cf19d637d46c588d511f20b4c547405f80a22a0a02ec07d1b3a017a029c5130da61a844688677102a15643de876f029215d4217812880a328ac02887fb00dd014602d806b006e01742fb805101160d6c0a48b1b01d219dc1eb88d10b9e29ea028c05d006e01bc028805b0c1217dc1be83f107aa014a037c06b010e00da035c0371b3a017402d80d500d601bc2de809480df36743fd80ed132501ae02d805d01aa027c2de806f00d62ab43b785cf0ae63a7c468409f80ba00dc02d80d50d2a40dc4b7409580de16cc3fd8aaa811f1fec03e408b959a2aa40c98a7c810f3684568407d831e2a4a035c06f1b122ab448a8b4b0b9d017602e87fb00ba016c2ad803300d616f403e8949151e26ac23d807915020254533407d80b616f42ad803300fa256c4db8acd08f601e45548a7d0b6614640b883d7064d01f602d85bd01aa021c03740798c3a05e4117879720be015a035ca2b00a300dc019806b00a2207414f40518066022c02d80d50bee0f6c6c5898f00a22614498862280d700dc019806b07b60a7a035c345006e016c2b080d507b617dc6c5898f088e188c4c2405d80b601ac2de805d12ba2b44549847b155616cc037cf7b0ba60662035c03300ba26e4549805fa06e264a02ec05d152200cc0e5405d806636844d1405b8072200402cc05b007300e43fd8a5100b200dc0358a628073298401b86f514b600e402c8a510b5a17dc31388d10cee06a4058805f11aa23e446d882f119e219402e851f01a61a447628df3015e05bc0b68a1f05fa147c1c68fc7045e1c0410a82c30e760a1c40b886280d716b42fb8e190c4d017652885ad00b200dc655897911a620e44688677119e33ac0d4815102ce37d407a90a080b3250402c88010ff600dc530818f14c5016602c8a51006e32ac4678ceb0352333c50f405980b2016e3fb8a51006e32ac4678a5b0212298a02cca511956234c373803900b20eb4408837d00b62944626803680b707b43c081490dc6066c07c805b00ba1ab46158be10bca30fa02ec5ad14b6159451c89cb0a3210da02cca51006e32ac46880e104da2942028cccf12fd00f601989b6807718843dc8806807328ac01b803b0ff600e201dca2b00761fdc528803b0bda00dc65588cf10fe00f465588cf19d638e450f403d81ae0ca42738a60807700f401d8a511956233c5498109151d00f601d8033135500ee01b80399b42))) (q (ReplayFast.packedGroup 6 0xe4213837b054a07dc3d88fc700f21fec3fb83e9009a009c00d885d0cde3482026c37b0f2e18742ad80ab012100ae00a82a50c4200640fb80090fee27b421180790fee28547e387fb064200761f48079003a00ac01ecf09011900ae12e817f198100662138018803f1d8c67a4019801200543fb87970ff63f1c00f8079142a0064117837d02f2015c12c805b0b7a10a410d401f80f21bec06186bd0dee19b404a803880330df403c87fb0fee0c8401e4015801201e402881e100a2200400f8051084e00cc31081f700b60fa403c801906f600ac00a4019884600cc31081f700b60fa4004807913da006406d80271e1216542cb834f10b90066660874f0031007e028800900f20784028880100a20134214831700b616f41be83e900f2398c00f8053007d007e02d837d1ace05640a4831707d216f403a8ea502f203cc0048231003e01e400882a70ea21cfc20780b30fae41840888edf00dd013602d8051085216f403c80db06fa01b4065804c80a30ebc37a40098f72002401c403d9f8e0b2c3cb861d00f208bc08c817900f210a407c80a70d0a176c7b44009801200c603c89fc80131ee403c80090775009e01880ca80130a940044015802a006657e823904ba0e8c1cd8f9701e100563a8874f04ee09fc10f8026801310a40048019002a0c5c1bd83e90ff61ee403c80510057006c1f48317005605ca00dc6af07420e8c1cd801b1f2e15d44158ca1051900ae03c86af07d20dec18b87511a2a0afc3a78007005609f409b821f065e1f5c30480ef007901462ad87b900a22bf411c825d07420e8c1cd809d1ada3e5c14680f10c823e5405d856d0c1222f42d840518bea1ee436787510e9e09dc13f821d043e009c03d8085194600f4033844b00a222f42ba85ab1fb2234440a82eb209e2ae2028c68520c204ca01ec55b0c121ba4372840f19b60142013c0270fae0e6c361832f1ada3e5c37e86630235009e2ad86090dd21b94013840f19b61a1401e8230801310a41f4801506f605e40798231003e16f482f8019062e1fec03c8075033e398c0ac8009014a014e145860906c60e6c3eb4009801208e403f825c80131d4439f840f0022032c3eb80a9014613c40438d1f00122d9200ac4230852006402e831b07d201e400a80db04163c246a48f97051e217200ac0190ff6014c02e801507d20c6c03c8097117a02242cb809b04ba0e6c04e83631a26246a044c0190ff6017418d85f5013e16542d5834f00ae3f64001874f11a2330440a8088813f014c00c805d002a01e43fd83e9012e22f4309831b0136097402b839b0f32073204dc0670e9e15d4660842f13de1e7c093409787d20c6c03c823903761d441cd81330c9e0d8a029c01900ba00543fd807902f216f461e80f9033e398c0a4805280ab16f473181790ab60e6c1a783630b3e0ae2029c01906361ee42fa807900aa02b46fc854d0372014c00188430e9e245c6608089a09e27ba02ac3e9063601e411c81bb024a1d441cd81331a8a0d8a00ac31b0f7201e43048089002a0fa418d855b00aa16442ca85971f2e03ac1a78057073e028202ac6090a860fa42ad807900aa16842d3818302fa027c0c48f951fb6219c0dd40558c12150c18d83e90ab601e4118834300aa056c83b814306ce167c3cc8455081e043c12e801d0eb902262a181790b7a30f400f843501f200440c4813301461a1202ec01900f2188402e80cb011207dc21383e90f7201e43eb839b003a35b47cb836301b6129c11c86cf024a1d4410084f31982071a044c01900ba10a403c85bd01b6032c3dc804d884e398c0bc819f07d201e43eb823907361b0c3a88d6d06c61bf4331804c80bb10a4304801907d21ee403c806d0112165c2d380db013e3e5402e83431de220ac70a828d0f5d022600c87b9084e0fa4118806d0c12156c0448f9706c60d9c1a1879910a902261f4823107360e7c044825d011b352442e408980f23c242078af70f32029a036c60907d2156c03c81790b7a03e47bc8231011201b47788b5c81130fa40bc82311cc6067c03c8f431f0602342cf879906c6385420787af07520e9c09840198f7201e41dd82a50031015e214834f04b900d6214803480a701e4214841504b9006603c801913f9014619c8231075600f62d08866803310a400c401b9f2a38f475c8eb30755006600d8019062a0dec3dc803707d21884403861d0f2e0b2c7e3803d0b2e3e5c079834f01d601443dc80790df600dc1198267058e119a01ec7b9006e006400d80570c4200d603c83e906f600d418a88071f8e00f4357803f0c12014c32d80c680a721741cd8cf706c60964096403f8d5e238201ec8071f8e187403c803f0662097200cc07913fa10a400c40358df6182408390111de238847748eef0c96336c0da86c30755006621187b9006e0fa400d85f500f200ec30e8fc7003216ac2678fd902323cdc46880030cee20543e085d5037e02b40dd809b084e04b200cc07901b61ee401b842707d201e401f801d04ba0b9426186bd003100761cd811906c5006e00e807900ae014c49d87b9006e006c1bd803b07e20b2c83987970c3a18840fb8427006a165c2dd8f97099e03cc075808900a2032c07d855301f900d603c801d00ae014c49d87b9006e006c1bd803b07e20b2c83987970c3a00d401e8a0d01e60d9c045c0eb00a1007603c805700a6) (q (ReplayFast.packedGroup 6 0xb7a001c03313463a440018a1e8017000c50f8a630066268c001803103b600540038b050015005600a8033134600c40ed81a9003225146798942803300cc4d181a90bee04bc01840158066268c001803103b6288451185f703521e7c6ea88ec8027007407f4011852600fa007c29301e1002e4bd896d12fa00cc4af400783da003c1c080811c820c54371807913fa005400c800b02f23d9403487630026001c00683bb069e0fa400840138036002a008c0110282050c44c8806802300440c482a08017002c007c423002a008c009800f003e008c012804b089a07b42de8435082e00b401d89e713d627c44cc8003006e17dc0d489d3194614b4434804f0e06144c3ce89e100c62772012c023003e01640094023803e00342138079077607b4680861d003e003c03c89fd0f620a04002801900d6156c03b86090126328c14d85ef0046124c01c812c803f003c402806b03da007c01284230125009600f860900ee16f42a1880510020c6c00781ed117604cc038802506fa065c2b980411fb6019403e8ca3028e3a5c20983aa804b07b400f88bb00e2150c18d813300ee01e44fe80270d0a008e05180bf1d2d007e0118805003d008e211831b004a008c013c1ed00f203e2011c1ed00f227f415382390046081c1264025884607b418d807907da16f44008025049a112c2ba807901823bc2012c0791002030400d8c9d084616f40ab8c7b10022014007807d082e16f40f6843502b2328c3fd831b00f20fb4225815702a62004060812500ce1e6c3a8873f008a1bac2ec85dd0bbe00a41d584611d2e13c2011c07913fa0a9c0668238803f01ac007c4270846105c11580790502007c021800f002a01e41dd8139100e008c001802480471ec47d9401f801e00540f6822b00f20a0401581390776201c356823d0b86358c29e80830b4a1cc2007c00f0037000c00bc7fb0025003e3fd8079005e014400780991bf2081c211824c801f00f418d801f005e105c03c8027045601440f683ed0036011c0078023067e005c309803500e6014c65186ab075619942ef80450099014e013803d003e00bc20b80510456006c023868300f20c6c0f683ed001e008c19f86810c2601cc09a8ca308460eac580804d0bbe00a42de8b3c803701e4309801a808f0c6c0234051805e07b421180930099011e2118042805f00f4013802e807b009c18d822b03da01e401e89fc806b1d5409188ae804f0c6c11581ed00f2108c07c87fb009a00d40218755004e04cc09b80a3007302fc6b040278126009a01ac0790456044a017c07913fa07b418d8684803f01e440083ba800f061c002c079000e2d5c3618107000a003400f86af057a015200fc42900f2007a012c13914a9001e03c8107001a04e400386af057a014a003c079000e0014214801f837627f2003c2b10272201c03c86c30dee19b415680050852109c8088107001a001c7e3801f004a41847bf8f49025a011c02f892c803f003403c86c30dee105c09c8807000e39942ca80610ec60cba003c39b074601e436186f70cda37f432882ad000a105c2148427020e003467b80071f2e0adc0218277004a007c3048b5d012a1cb442884af1e4604cc023892e804b00d40124007805e10a4328841700f20e6c1d186c30dee19b41568427001a018400f80251b7a046415b8cf51ad633540a58d6d000e12e424b8e34804b04e4012401f80f2007a017c41700f20e6c15684270272156c2cd82b7004b010c13b806a800b0acc15f800d098212f4214842700f2015c6fe8b570dee1934002800d093600946078bcf1822302c01c8c12804b003424d807913fa014402e829517fe00940178c82804b0a54120802500722f0a012c0250072081439a8c8c80bb2f6452d873917b501460288c65005e318a028c29519163224017c73914b5001609c80050596201a002c0790776176c01782bf001a130c214842700a2001202bc6bf001a130c2148079020e109c15f83bb00a2015c01785db000b3c6c25a80051945015e26080558272014e01a805b14a9014603c8af713f9013602d801280731984012824908ca1c7432a40358c123bc42bb400d80f227f452d800d05e601e44fe81db13fe0a8a015c00d0012003452d8423006a00e403c89fd085200ac056807913fa076c4ff88bd009a3e3c2a6825c809b04e44ba897112f6144c0ea80b8807301e44fe81db14b627fc00682ef054500d60068a5b084601e44fe81db13fe0582015c25d004f03142a6819a803b01e406e89fc801b01e400686fa8037002c110401980e200140cd400b83da01e41c083150dc60204002801905063e1464f40058016001200cc27d20a209d2004c4270011005603c800d83b627f2004c07913fa10a411c40038012076c006800900f21fdc0018a05032a285a004c0370007108c001801b0fee00e2001c01b0f2e10a400a801d062a01e400487f7142a1ec47e387fb0c3a0fa4310855b00d200d42cb85bb1f2e133c079834f0032022c32c83370006158c37d8c271f1e264200ec01b084e10a403c80090fee28547e387fb003a27b200dc3af0012023c00a801b00d200e200dc0150c4212dc00a86f5001200e403c8a1506fa07b407c83e9012e05e42ad85bd00aa086c57b825d02161cfc15c8ad880330d3c075807900ae2bdc0828684802b002403c8621002a1fdc50a80190056) (ReplayFast.packedGroup 2 0x4e40008049000204e401881db14ae000c52d86d5084600140b54003802e00060008a310006002400389788013002c00487fb0019002600587fb0062004c01989a3001618743d8805b001e076c00484230009002630480310272002401080110b764102007c1a90bee02b400781bf0b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24545 : (runProg 6 (evenMask 217) (s24545,get4 s24545 0) p24545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h23 h26 h60 h64 h78 h87 h90 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4457 u26 26) u60 60) u90 90) u124 124)
  have u81 := (R (R (R (R Z4458 u26 26) u60 60) u90 90) u124 124)
  have u33 := (R (R (R (R Z4459 u26 26) u60 60) u90 90) u124 124)
  have u97 := (R (R (R (R Z4460 u26 26) u60 60) u90 90) u124 124)
  have u14 := (R (R (R (R (R Z5124 u26 26) u60 60) u78 78) u90 90) u124 124)
  have good : Claims4 f s24545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3305 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z5442 u26 26) u90 90),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R Z1622 u87 87),(R Z7327 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u45 (R u14 Z2339 14) 45)⟩,⟨⟨Z184,Z3591,Z184,Z184⟩,⟨(R u23 Z1044 23),(R (R Z5722 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1886,Z7589,Z1886,Z1886⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z374 u16 16),Z3843,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1217,Z6296,Z1217,Z1217⟩,Z2054,Z2787⟩,⟨⟨(R u107 Z557 107),(R (R Z5009 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1456,Z6934,Z1456,Z1456⟩,(R u43 Z2216 43),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5596 u26 26) u90 90),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u94 Z1662 94),(R Z7354 u16 16),(R u94 Z1662 94),(R u94 Z1662 94)⟩,Z2435⟩,⟨⟨(R u65 Z231 65),Z3649,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,(R (R Z5799 u60 60) u124 124),Z1107,Z1107⟩,Z1955,Z2666⟩,⟨⟨Z391,Z3884,Z391,Z391⟩,⟨(R Z1250 u87 87),(R Z6766 u16 16),(R Z1250 u87 87),(R Z1250 u87 87)⟩,Z2070,(R Z2835 u87 87)⟩,⟨⟨Z615,(R (R Z5243 u26 26) u90 90),Z615,Z615⟩,⟨(R u94 Z1500 94),(R Z7060 u16 16),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u107 Z2237 107),(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1000,(R (R Z5628 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1772,(R Z7392 u16 16),Z1772,Z1772⟩,(R u113 Z2507 113)⟩,⟨⟨Z285,Z3721,Z285,Z285⟩,⟨(R u94 Z1141 94),(R (R Z5851 u60 60) u124 124),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z1988,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4835 u26 26) u60 60) u90 90) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6803,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,Z2090,Z2869⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5344 u26 26) u90 90),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1573,Z7205,Z1573,Z1573⟩,(R u107 Z2275 107),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z160,Z3517,Z160,Z160⟩,⟨Z1022,(R (R (R (R Z5650 u26 26) u60 60) u90 90) u124 124),Z1022,Z1022⟩,⟨(R Z1833 u97 97),Z7464,(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2532 49)⟩,⟨⟨Z333,Z3794,Z333,Z333⟩,⟨(R u23 Z1163 23),Z6034,(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2029,Z2759⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4934 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1401,Z6872,Z1401,Z1401⟩,Z2155,(R u49 Z2902 49)⟩,⟨⟨Z808,Z5401,Z808,Z808⟩,⟨(R u23 Z1589 23),(R Z7305 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u109 Z2317 109),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R Z3312 u124 124) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z5473,Z921,Z921⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7332 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u109 Z2360 109)⟩,⟨⟨Z188,Z3615,Z188,Z188⟩,⟨(R (R Z1089 u81 81) u87 87),Z5736,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1890,Z7612,Z1890,Z1890⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z379 u16 16),Z3866,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1227,Z6356,Z1227,Z1227⟩,Z2058,(R u23 Z2802 23)⟩,⟨⟨(R Z586 u16 16),(R (R Z5039 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1464 u124 124),Z6959,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u43 Z2223 43),(R u43 Z3015 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5604 u26 26) u90 90),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z7359 u16 16),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨(R u65 Z239 65),Z3670,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1123 94),(R (R Z5814 u60 60) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1965,(R Z2676 u124 124)⟩,⟨⟨Z397,(R (R Z4771 u26 26) u90 90),Z397,Z397⟩,⟨Z1254,(R Z6775 u16 16),Z1254,Z1254⟩,Z2078,Z2840⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5255 u60 60) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1510,Z7097,Z1510,Z1510⟩,(R u107 Z2241 107),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R (R Z5634 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z1779 u97 97),Z7405,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2515 113)⟩,⟨⟨Z296,Z3737,Z296,Z296⟩,⟨(R u23 Z1151 23),(R (R Z5866 u60 60) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z1992,(R u113 Z2720 113)⟩,⟨⟨Z459,(R (R Z4856 u60 60) u124 124),Z459,Z459⟩,⟨Z1362,Z6821,Z1362,Z1362⟩,Z2094,(R u128 Z2874 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5348 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1577 23),Z7249,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u45 Z2300 45),(R u94 Z3193 94)⟩⟩,⟨⟨⟨Z164,Z3553,Z164,Z164⟩,⟨Z1029,(R (R Z5669 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1853,Z7480,Z1853,Z1853⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z347 u87 87),Z3810,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),Z6218,(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2038,Z2772⟩,⟨⟨(R u43 Z521 43),Z4957,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1410,(R Z6917 u16 16),Z1410,Z1410⟩,Z2178,(R u113 Z2934 113)⟩,⟨⟨Z812,(R (R Z5412 u60 60) u124 124),Z812,Z812⟩,⟨Z1599,(R Z7312 u16 16),Z1599,Z1599⟩,(R u109 Z2325 109),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3317,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z933 u81 81) u90 90),(R (R Z5500 u60 60) u124 124),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7337 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u45 (R u43 Z2383 43) 45)⟩,⟨⟨Z192,Z3619,Z192,Z192⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5750 u60 60) u124 124),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u109 Z1924 109),Z7644,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2640⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨Z1241,(R Z6715 u16 16),Z1241,Z1241⟩,Z2062,Z2815⟩,⟨⟨(R Z591 u16 16),(R (R Z5054 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1490 u30 30),Z6972,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u107 Z2227 107),(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3401,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,(R (R (R (R Z5614 u26 26) u60 60) u90 90) u124 124),Z992,Z992⟩,⟨Z1742,(R Z7374 u16 16),Z1742,Z1742⟩,(R u128 Z2480 128)⟩,⟨⟨(R u14 Z258 14),Z3677,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u94 Z1130 94),Z5821,(R u94 Z1130 94),(R u94 Z1130 94)⟩,Z1973,Z2681⟩,⟨⟨Z402,(R (R Z4800 u26 26) u90 90),Z402,Z402⟩,⟨(R (R Z1276 u17 17) u26 26),Z6783,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,Z2082,Z2847⟩,⟨⟨(R u109 Z659 109),(R (R Z5295 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1554 94),(R Z7173 u16 16),(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u43 Z2246 43),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,(R (R (R (R Z5640 u26 26) u60 60) u90 90) u124 124),Z1008,Z1008⟩,⟨Z1784,Z7413,Z1784,Z1784⟩,(R u49 Z2524 49)⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨(R u23 Z1155 23),(R (R Z5872 u60 60) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z1996,Z2745⟩,⟨⟨(R u14 Z472 14),Z4881,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1385,Z6842,Z1385,Z1385⟩,Z2100,(R u128 Z2880 128)⟩,⟨⟨Z756,(R (R Z5360 u60 60) u124 124),Z756,Z756⟩,⟨(R u23 Z1581 23),(R Z7296 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u45 Z2309 45),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨⟨Z172,Z3561,Z172,Z172⟩,⟨Z1033,Z5688,Z1033,Z1033⟩,⟨Z1862,Z7506,Z1862,Z1862⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z352 u87 87),Z3818,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1203 23),(R Z6236 u16 16),(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2046,Z2776⟩,⟨⟨(R u43 Z531 43),(R (R Z4983 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,(R Z6922 u16 16),Z1418,Z1418⟩,Z2203,Z2963⟩,⟨⟨Z822,Z5417,Z822,Z822⟩,⟨Z1605,(R Z7317 u16 16),Z1605,Z1605⟩,(R u45 Z2330 45),Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z954 23),(R (R Z5587 u26 26) u90 90),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u128 Z1658 128),(R Z7341 u16 16),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u109 (R u107 Z2409 107) 109)⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,Z5789,Z1099,Z1099⟩,⟨(R Z1939 u97 97),Z7745,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R Z2652 u60 60)⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨Z1246,(R Z6748 u16 16),Z1246,Z1246⟩,Z2066,Z2821⟩,⟨⟨Z606,Z5206,Z606,Z606⟩,⟨(R u94 Z1496 94),(R Z7053 u16 16),(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u107 Z2232 107),(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z996,(R (R (R (R Z5622 u26 26) u60 60) u90 90) u124 124),Z996,Z996⟩,⟨Z1768,(R Z7385 u16 16),Z1768,Z1768⟩,(R u49 Z2496 49)⟩,⟨⟨(R u14 Z267 14),Z3688,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u94 Z1136 94),(R (R Z5836 u60 60) u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z1983,(R u49 Z2693 49)⟩,⟨⟨Z406,Z4809,Z406,Z406⟩,⟨Z1293,Z6794,Z1293,Z1293⟩,Z2086,Z2859⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5311 u60 60) u124 124),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z7178 u16 16),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u107 Z2269 107),Z3158⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨Z1018,(R (R Z5646 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u107 Z1818 107),Z7429,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u23 Z320 23),Z3763,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1159 23),Z5984,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2020,Z2754⟩,⟨⟨Z500,(R (R Z4898 u60 60) u124 124),Z500,Z500⟩,⟨Z1394,Z6866,Z1394,Z1394⟩,(R u45 (R u43 Z2115 43) 45),Z2885⟩,⟨⟨Z773,Z5382,Z773,Z773⟩,⟨Z1585,(R Z7301 u16 16),Z1585,Z1585⟩,(R u109 Z2313 109),Z3211⟩⟩,⟨⟨⟨Z178,Z3581,Z178,Z178⟩,⟨Z1038,(R (R Z5699 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1873,Z7552,Z1873,Z1873⟩,(R u49 Z2576 49)⟩,⟨⟨Z359,Z3829,Z359,Z359⟩,⟨(R u23 Z1209 23),(R Z6270 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2050,Z2783⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z4988 u26 26) u60 60) u90 90) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z6927 u16 16),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u43 Z2210 43),(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R Z826 u78 78),(R (R Z5436 u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1614,(R Z7322 u16 16),Z1614,Z1614⟩,(R u45 Z2334 45),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u128 Z3306 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z906 u17 17),(R (R Z5451 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1625,(R Z7328 u16 16),Z1625,Z1625⟩,(R u109 Z2356 109)⟩,⟨⟨Z185,Z3595,Z185,Z185⟩,⟨(R u23 Z1045 23),(R (R Z5729 u60 60) u124 124),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1887,Z7592,Z1887,Z1887⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z375 u16 16),Z3847,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,Z6304,Z1218,Z1218⟩,Z2055,Z2795⟩,⟨⟨(R u107 Z558 107),(R (R Z5018 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),Z6936,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u43 Z2217 43),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5597 u26 26) u90 90),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z7356 u16 16),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,Z5801,Z1108,Z1108⟩,Z1959,Z2670⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R Z1251 u87 87),(R Z6767 u16 16),(R Z1251 u87 87),(R Z1251 u87 87)⟩,Z2072,(R Z2836 u87 87)⟩,⟨⟨Z616,(R (R (R (R Z5244 u26 26) u60 60) u90 90) u124 124),Z616,Z616⟩,⟨(R u94 Z1501 94),(R Z7061 u16 16),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u107 Z2238 107),(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R (R (R (R Z5629 u26 26) u60 60) u90 90) u124 124),Z1001,Z1001⟩,⟨Z1774,(R Z7393 u16 16),Z1774,Z1774⟩,(R u113 Z2508 113)⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,⟨Z1144,(R (R Z5854 u60 60) u124 124),Z1144,Z1144⟩,Z1989,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4836 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u81 81),Z6811,(R Z1306 u81 81),(R Z1306 u81 81)⟩,Z2091,Z2870⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5345 u26 26) u90 90),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u23 Z1574 23),Z7222,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u107 Z2277 107),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z1026,(R (R (R (R Z5651 u26 26) u60 60) u90 90) u124 124),Z1026,Z1026⟩,⟨Z1837,Z7468,Z1837,Z1837⟩,(R u113 Z2549 113)⟩,⟨⟨Z335,Z3797,Z335,Z335⟩,⟨(R u23 Z1164 23),Z6186,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2032,Z2762⟩,⟨⟨Z512,(R (R Z4939 u26 26) u90 90),Z512,Z512⟩,⟨Z1407,Z6875,Z1407,Z1407⟩,Z2170,(R u113 Z2921 113)⟩,⟨⟨Z809,(R (R Z5405 u60 60) u124 124),Z809,Z809⟩,⟨(R u23 Z1590 23),(R Z7307 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u109 Z2319 109),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z5478 u60 60) u124 124),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7333 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 Z2361 109)⟩,⟨⟨Z189,Z3616,Z189,Z189⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5740 u60 60) u124 124),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),Z7613,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2616 113)⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨Z1238,Z6364,Z1238,Z1238⟩,Z2059,(R u23 Z2805 23)⟩,⟨⟨(R Z587 u16 16),(R (R Z5044 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6961,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u43 Z2224 43),(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R (R (R Z5605 u26 26) u60 60) u90 90) u124 124),Z989,Z989⟩,⟨(R u128 Z1669 128),(R Z7360 u16 16),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨(R u94 Z1126 94),(R (R Z5815 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1967,(R Z2678 u124 124)⟩,⟨⟨Z398,(R (R Z4781 u60 60) u124 124),Z398,Z398⟩,⟨Z1267,(R Z6777 u16 16),Z1267,Z1267⟩,Z2079,Z2841⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5265 u60 60) u124 124),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1518,Z7108,Z1518,Z1518⟩,Z2242,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R (R (R (R Z5635 u26 26) u60 60) u90 90) u124 124),Z1005,Z1005⟩,⟨(R Z1780 u97 97),Z7406,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R Z297 u78 78),Z3741,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1152 23),(R (R Z5867 u60 60) u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z1993,(R u113 Z2725 113)⟩,⟨⟨Z463,(R (R Z4873 u60 60) u124 124),Z463,Z463⟩,⟨Z1365,Z6823,Z1365,Z1365⟩,Z2095,(R u128 Z2875 128)⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5349 u26 26) u60 60) u90 90) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,(R Z7293 u16 16),Z1578,Z1578⟩,(R u45 Z2301 45),(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z165,Z3555,Z165,Z165⟩,⟨Z1030,(R (R Z5677 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1856,Z7491,Z1856,Z1856⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z349 u87 87),Z3811,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1168 23),(R Z6233 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2041,Z2773⟩,⟨⟨(R u43 Z522 43),(R (R Z4963 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,(R Z6918 u16 16),Z1411,Z1411⟩,Z2195,(R u113 Z2937 113)⟩,⟨⟨Z813,Z5413,Z813,Z813⟩,⟨Z1601,(R Z7313 u16 16),Z1601,Z1601⟩,(R u109 Z2326 109),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z5503 u60 60) u124 124),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u94 Z1652 94),(R Z7338 u16 16),(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨Z193,Z3620,Z193,Z193⟩,⟨Z1095,(R (R Z5751 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u109 Z1925 109),Z7647,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2647⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨Z1243,Z6725,Z1243,Z1243⟩,Z2063,Z2816⟩,⟨⟨Z593,(R (R Z5055 u60 60) u124 124),Z593,Z593⟩,⟨(R u94 Z1493 94),Z6978,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u107 Z2228 107),(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,(R (R Z5617 u26 26) u90 90),Z993,Z993⟩,⟨(R Z1754 u33 33),(R Z7379 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u128 Z2481 128)⟩,⟨⟨(R u14 Z261 14),Z3680,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1131,(R (R Z5829 u60 60) u124 124),Z1131,Z1131⟩,Z1976,(R u49 Z2682 49)⟩,⟨⟨Z403,Z4803,Z403,Z403⟩,⟨(R (R Z1278 u17 17) u26 26),Z6787,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,Z2083,Z2850⟩,⟨⟨(R u109 Z660 109),(R (R Z5304 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1560 94),(R Z7174 u16 16),(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u43 Z2247 43),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,(R (R Z5641 u26 26) u90 90),Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z7415,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u23 Z308 23),Z3760,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1156 23),Z5962,(R u23 Z1156 23),(R u23 Z1156 23)⟩,Z2006,Z2748⟩,⟨⟨(R u14 Z477 14),(R (R Z4886 u60 60) u124 124),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1387,Z6843,Z1387,Z1387⟩,Z2101,(R u128 Z2881 128)⟩,⟨⟨Z758,Z5361,Z758,Z758⟩,⟨Z1582,(R Z7297 u16 16),Z1582,Z1582⟩,(R u45 Z2310 45),(R u94 Z3202 94)⟩⟩,⟨⟨⟨Z173,Z3572,Z173,Z173⟩,⟨Z1034,(R (R Z5690 u60 60) u124 124),Z1034,Z1034⟩,⟨Z1863,Z7507,Z1863,Z1863⟩,(R u113 Z2557 113)⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨(R u23 Z1205 23),(R Z6242 u16 16),(R u23 Z1205 23),(R u23 Z1205 23)⟩,Z2047,Z2780⟩,⟨⟨(R u107 Z542 107),(R (R Z4985 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1419,(R Z6924 u16 16),Z1419,Z1419⟩,Z2204,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z823,(R (R Z5432 u26 26) u90 90),Z823,Z823⟩,⟨Z1608,(R Z7318 u16 16),Z1608,Z1608⟩,(R u45 Z2331 45),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u17 17),(R (R Z5589 u26 26) u90 90),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1659,(R Z7347 u16 16),Z1659,Z1659⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,Z5792,Z1101,Z1101⟩,⟨Z1943,Z7797,Z1943,Z1943⟩,(R Z2653 u60 60)⟩,⟨⟨Z388,Z3881,Z388,Z388⟩,⟨Z1247,Z6758,Z1247,Z1247⟩,Z2067,Z2827⟩,⟨⟨Z612,Z5214,Z612,Z612⟩,⟨(R u94 Z1497 94),(R Z7054 u16 16),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u107 Z2233 107),(R Z3047 u124 124)⟩⟩,⟨⟨⟨Z87,Z3451,Z87,Z87⟩,⟨Z997,(R (R Z5623 u26 26) u90 90),Z997,Z997⟩,⟨Z1769,(R Z7388 u16 16),Z1769,Z1769⟩,(R u49 Z2499 49)⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨(R u94 Z1138 94),(R (R Z5844 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1984,(R u49 Z2694 49)⟩,⟨⟨(R u1 Z414 1),(R (R Z4810 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1301 u81 81) u90 90),Z6796,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,Z2087,(R Z2864 u64 64)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5324 u60 60) u124 124),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R Z7180 u16 16),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,(R u107 Z2270 107),(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨Z1019,(R (R (R (R Z5647 u26 26) u60 60) u90 90) u124 124),Z1019,Z1019⟩,⟨(R u107 Z1819 107),Z7430,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2529 49)⟩,⟨⟨Z328,Z3764,Z328,Z328⟩,⟨(R u23 Z1160 23),Z6006,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2021,Z2755⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4901 u60 60) u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1395,Z6869,Z1395,Z1395⟩,(R u109 (R u107 Z2129 107) 109),(R u128 Z2886 128)⟩,⟨⟨Z774,(R (R Z5394 u60 60) u124 124),Z774,Z774⟩,⟨(R u23 Z1586 23),(R Z7302 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u109 Z2314 109),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z179,Z3582,Z179,Z179⟩,⟨Z1039,(R (R Z5702 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1877,Z7558,Z1877,Z1877⟩,(R u49 Z2579 49)⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨(R u23 Z1210 23),(R Z6278 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,Z2051,Z2784⟩,⟨⟨(R u107 Z551 107),(R (R Z4989 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1444,(R Z6928 u16 16),Z1444,Z1444⟩,(R u43 Z2212 43),Z2978⟩,⟨⟨(R Z827 u78 78),(R (R Z5439 u26 26) u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1617,(R Z7324 u16 16),Z1617,Z1617⟩,(R u45 (R u14 Z2336 14) 45),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3310 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z907 u17 17) u26 26),(R (R Z5461 u60 60) u124 124),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1630,(R Z7329 u16 16),Z1630,Z1630⟩,(R u109 Z2357 109)⟩,⟨⟨Z186,Z3613,Z186,Z186⟩,⟨(R u23 Z1057 23),Z5730,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1888,Z7593,Z1888,Z1888⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z377 u16 16),Z3854,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1219,Z6312,Z1219,Z1219⟩,Z2056,(R u23 Z2796 23)⟩,⟨⟨Z565,(R (R Z5026 u60 60) u124 124),Z565,Z565⟩,⟨(R (R Z1461 u90 90) u124 124),Z6938,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u43 Z2221 43),Z2999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5600 u26 26) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u94 Z1665 94),(R Z7357 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,(R Z2457 u16 16)⟩,⟨⟨(R u65 Z233 65),Z3653,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R (R Z5808 u60 60) u124 124),Z1111,Z1111⟩,Z1962,Z2673⟩,⟨⟨Z393,Z3886,Z393,Z393⟩,⟨(R Z1252 u87 87),(R Z6773 u16 16),(R Z1252 u87 87),(R Z1252 u87 87)⟩,Z2076,(R Z2837 u87 87)⟩,⟨⟨Z617,(R (R Z5245 u26 26) u90 90),Z617,Z617⟩,⟨Z1503,(R Z7065 u16 16),Z1503,Z1503⟩,(R u107 Z2239 107),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R (R Z5630 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1775,Z7399,Z1775,Z1775⟩,(R u113 Z2511 113)⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨(R u23 Z1149 23),(R (R Z5857 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z1990,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z449 65),(R (R Z4837 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z6812,Z1360,Z1360⟩,Z2092,(R u128 Z2871 128)⟩,⟨⟨Z724,(R (R Z5346 u26 26) u90 90),Z724,Z724⟩,⟨Z1575,Z7228,Z1575,Z1575⟩,(R Z2294 u124 124),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨⟨Z162,Z3536,Z162,Z162⟩,⟨Z1027,(R (R Z5652 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1849,Z7469,Z1849,Z1849⟩,(R u113 Z2550 113)⟩,⟨⟨Z341,Z3799,Z341,Z341⟩,⟨(R u23 Z1165 23),Z6210,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2034,Z2763⟩,⟨⟨(R u43 Z516 43),(R (R Z4949 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1408,(R Z6885 u16 16),Z1408,Z1408⟩,Z2175,(R u113 Z2924 113)⟩,⟨⟨Z810,(R (R Z5409 u60 60) u124 124),Z810,Z810⟩,⟨Z1591,(R Z7308 u16 16),Z1591,Z1591⟩,(R u109 Z2322 109),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R Z3315 u124 124) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z5485 u60 60) u124 124),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7335 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u109 Z2363 109)⟩,⟨⟨Z190,Z3617,Z190,Z190⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5744 u60 60) u124 124),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1913 u33 33),Z7625,(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2617 113)⟩,⟨⟨Z381,Z3873,Z381,Z381⟩,⟨Z1239,Z6456,Z1239,Z1239⟩,Z2060,(R u23 Z2807 23)⟩,⟨⟨(R Z588 u16 16),(R (R Z5048 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,Z6963,Z1466,Z1466⟩,(R u43 Z2225 43),(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5606 u26 26) u90 90),Z990,Z990⟩,⟨(R u128 Z1671 128),(R Z7371 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,(R u128 Z2477 128)⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1128,Z5819,Z1128,Z1128⟩,Z1968,(R Z2679 u124 124)⟩,⟨⟨Z400,(R (R Z4786 u26 26) u90 90),Z400,Z400⟩,⟨Z1270,Z6779,Z1270,Z1270⟩,Z2080,Z2843⟩,⟨⟨(R u45 Z634 45),(R (R Z5282 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1547 94),Z7112,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u43 Z2243 43),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z5636 u26 26) u90 90),Z1006,Z1006⟩,⟨(R Z1781 u97 97),Z7408,(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2522⟩,⟨⟨(R Z298 u78 78),Z3756,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1153 23),(R (R Z5869 u60 60) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z1994,(R u113 Z2726 113)⟩,⟨⟨(R u14 Z466 14),Z4874,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1371,Z6824,Z1371,Z1371⟩,Z2096,Z2876⟩,⟨⟨(R Z749 u16 16),(R (R Z5350 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(R Z7294 u16 16),Z1579,Z1579⟩,(R u45 Z2305 45),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨⟨Z166,Z3557,Z166,Z166⟩,⟨Z1031,Z5682,Z1031,Z1031⟩,⟨Z1858,Z7502,Z1858,Z1858⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z350 u87 87),Z3813,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1171 23),(R Z6234 u16 16),(R u23 Z1171 23),(R u23 Z1171 23)⟩,Z2043,Z2774⟩,⟨⟨(R u43 Z525 43),(R (R Z4979 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,(R Z6919 u16 16),Z1412,Z1412⟩,Z2201,Z2942⟩,⟨⟨Z820,(R (R Z5415 u60 60) u124 124),Z820,Z820⟩,⟨Z1602,(R Z7315 u16 16),Z1602,Z1602⟩,(R u109 Z2327 109),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R Z5506 u60 60) u124 124),Z936,Z936⟩,⟨(R u94 Z1653 94),(R Z7339 u16 16),(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u45 (R u43 Z2394 43) 45)⟩,⟨⟨(R u1 Z200 1),Z3632,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R (R Z5780 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u109 Z1930 109),Z7648,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2650 u60 60)⟩,⟨⟨Z385,Z3878,Z385,Z385⟩,⟨Z1244,(R Z6732 u16 16),Z1244,Z1244⟩,Z2064,Z2818⟩,⟨⟨Z603,(R (R Z5195 u26 26) u90 90),Z603,Z603⟩,⟨(R u94 Z1494 94),Z6997,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u107 Z2229 107),(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R (R Z5619 u26 26) u90 90),Z994,Z994⟩,⟨(R Z1755 u33 33),(R Z7383 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2483⟩,⟨⟨(R u14 Z262 14),Z3682,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u94 Z1132 94),(R (R Z5832 u60 60) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z1979,(R u49 Z2687 49)⟩,⟨⟨Z404,Z4804,Z404,Z404⟩,⟨(R (R Z1279 u17 17) u26 26),Z6788,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,Z2084,Z2852⟩,⟨⟨(R u109 Z663 109),(R (R Z5307 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z7175 u16 16),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,(R u43 Z2249 43),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R (R (R (R Z5644 u26 26) u60 60) u90 90) u124 124),Z1016,Z1016⟩,⟨(R Z1807 u33 33),Z7419,(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u49 Z2526 49)⟩,⟨⟨Z309,Z3761,Z309,Z309⟩,⟨(R u23 Z1157 23),Z5972,(R u23 Z1157 23),(R u23 Z1157 23)⟩,Z2017,Z2749⟩,⟨⟨(R Z483 u26 26),(R (R Z4891 u60 60) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1388,Z6857,Z1388,Z1388⟩,(R u45 (R u43 Z2103 43) 45),(R u128 Z2883 128)⟩,⟨⟨Z764,(R (R Z5370 u60 60) u124 124),Z764,Z764⟩,⟨(R u23 Z1583 23),(R Z7299 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u45 Z2311 45),(R u94 Z3203 94)⟩⟩,⟨⟨⟨Z175,Z3575,Z175,Z175⟩,⟨Z1036,(R (R Z5695 u60 60) u124 124),Z1036,Z1036⟩,⟨Z1866,Z7523,Z1866,Z1866⟩,(R u113 Z2558 113)⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨(R u23 Z1206 23),(R Z6244 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2048,Z2781⟩,⟨⟨(R u107 Z545 107),(R (R Z4986 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1430,(R Z6925 u16 16),Z1430,Z1430⟩,Z2205,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R Z824 u78 78),(R (R Z5433 u26 26) u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1610,(R Z7320 u16 16),Z1610,Z1610⟩,(R u45 Z2332 45),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R (R Z5591 u26 26) u90 90),Z970,Z970⟩,⟨(R u128 Z1660 128),(R Z7348 u16 16),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,(R (R Z5793 u60 60) u124 124),Z1102,Z1102⟩,Z1949,(R Z2654 u60 60)⟩,⟨⟨Z389,Z3882,Z389,Z389⟩,⟨(R Z1248 u87 87),(R Z6764 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2068,Z2830⟩,⟨⟨Z613,(R (R Z5219 u60 60) u124 124),Z613,Z613⟩,⟨(R u94 Z1498 94),(R Z7055 u16 16),(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u107 Z2234 107),Z3105⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨Z998,(R (R Z5624 u26 26) u90 90),Z998,Z998⟩,⟨Z1770,(R Z7389 u16 16),Z1770,Z1770⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z276,Z3708,Z276,Z276⟩,⟨(R u94 Z1139 94),(R (R Z5847 u60 60) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z1985,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z423 1),(R (R Z4827 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1302 u81 81) u90 90),Z6800,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,Z2088,Z2867⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5341 u26 26) u90 90),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R Z7183 u16 16),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,(R u107 Z2272 107),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z158,Z3498,Z158,Z158⟩,⟨Z1020,(R (R Z5648 u26 26) u90 90),Z1020,Z1020⟩,⟨(R u107 Z1827 107),Z7448,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2530 49)⟩,⟨⟨Z330,Z3765,Z330,Z330⟩,⟨(R u23 Z1161 23),Z6008,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2022,Z2756⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4902 u60 60) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1397,Z6870,Z1397,Z1397⟩,(R u109 (R u107 Z2140 107) 109),Z2889⟩,⟨⟨Z775,Z5395,Z775,Z775⟩,⟨(R u23 Z1587 23),(R Z7303 u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u109 Z2315 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z180,Z3585,Z180,Z180⟩,⟨Z1040,(R (R Z5705 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1884,Z7568,Z1884,Z1884⟩,(R u49 Z2591 49)⟩,⟨⟨Z365,Z3831,Z365,Z365⟩,⟨(R u23 Z1211 23),(R Z6280 u16 16),(R u23 Z1211 23),(R u23 Z1211 23)⟩,Z2052,Z2785⟩,⟨⟨(R u107 Z554 107),(R (R Z4990 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1445,(R Z6929 u16 16),Z1445,Z1445⟩,(R u43 Z2213 43),Z2989⟩,⟨⟨(R Z829 u78 78),(R (R (R (R Z5440 u26 26) u60 60) u90 90) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1619 u87 87),(R Z7325 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u45 Z2337 45),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R Z3311 u124 124) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z908 u17 17) u26 26),Z5469,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7330 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u109 Z2358 109)⟩,⟨⟨Z187,Z3614,Z187,Z187⟩,⟨(R Z1067 u17 17),(R (R Z5735 u60 60) u124 124),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1889,Z7608,Z1889,Z1889⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z378 u16 16),Z3861,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1221,Z6332,Z1221,Z1221⟩,Z2057,(R u23 Z2797 23)⟩,⟨⟨Z579,(R (R Z5033 u60 60) u124 124),Z579,Z579⟩,⟨(R (R Z1462 u90 90) u124 124),Z6942,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u43 Z2222 43),(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u81 81),(R (R Z5601 u26 26) u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z7358 u16 16),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u65 Z237 65),Z3654,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R (R Z5811 u60 60) u124 124),Z1114,Z1114⟩,Z1964,(R Z2675 u124 124)⟩,⟨⟨Z395,(R (R Z4748 u60 60) u124 124),Z395,Z395⟩,⟨Z1253,(R Z6774 u16 16),Z1253,Z1253⟩,Z2077,(R Z2838 u87 87)⟩,⟨⟨Z618,(R (R Z5246 u26 26) u90 90),Z618,Z618⟩,⟨Z1509,Z7085,Z1509,Z1509⟩,(R u107 Z2240 107),(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R (R Z5631 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1776,Z7401,Z1776,Z1776⟩,(R u113 Z2512 113)⟩,⟨⟨(R Z294 u78 78),Z3735,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1150 23),(R (R Z5863 u60 60) u124 124),(R u23 Z1150 23),(R u23 Z1150 23)⟩,Z1991,(R u113 Z2719 113)⟩,⟨⟨Z455,(R (R Z4846 u60 60) u124 124),Z455,Z455⟩,⟨Z1361,Z6819,Z1361,Z1361⟩,Z2093,Z2873⟩,⟨⟨(R Z746 u16 16),(R (R Z5347 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,Z7230,Z1576,Z1576⟩,(R u45 Z2299 45),(R u94 Z3191 94)⟩⟩,⟨⟨⟨Z163,Z3545,Z163,Z163⟩,⟨Z1028,(R (R Z5660 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1850,Z7474,Z1850,Z1850⟩,(R u113 Z2551 113)⟩,⟨⟨Z344,Z3800,Z344,Z344⟩,⟨(R u23 Z1166 23),Z6214,(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2035,Z2771⟩,⟨⟨(R u43 Z519 43),Z4955,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1409,(R Z6901 u16 16),Z1409,Z1409⟩,Z2177,(R u113 Z2928 113)⟩,⟨⟨Z811,Z5410,Z811,Z811⟩,⟨(R u23 Z1592 23),(R Z7310 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u109 Z2324 109),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R Z3316 u124 124) 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u81 81),(R (R Z5491 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7336 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2381 u78 78)⟩,⟨⟨Z191,Z3618,Z191,Z191⟩,⟨(R Z1093 u81 81),(R (R Z5747 u60 60) u124 124),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u109 Z1918 109),Z7633,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2628⟩,⟨⟨Z382,Z3874,Z382,Z382⟩,⟨Z1240,Z6476,Z1240,Z1240⟩,Z2061,Z2808⟩,⟨⟨(R Z590 u16 16),(R (R Z5051 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1489 u30 30),Z6967,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u107 Z2226 107),(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,(R (R Z5607 u26 26) u90 90),Z991,Z991⟩,⟨Z1731,(R Z7373 u16 16),Z1731,Z1731⟩,(R u128 Z2478 128)⟩,⟨⟨(R u14 Z249 14),Z3675,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u94 Z1129 94),(R (R Z5820 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1972,(R Z2680 u124 124)⟩,⟨⟨Z401,(R (R Z4796 u60 60) u124 124),Z401,Z401⟩,⟨(R (R Z1275 u17 17) u26 26),Z6781,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,Z2081,Z2844⟩,⟨⟨(R u109 Z657 109),(R (R Z5289 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1549 94),Z7132,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u43 Z2244 43),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R (R Z5637 u26 26) u90 90),Z1007,Z1007⟩,⟨(R Z1782 u97 97),Z7411,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2523 49)⟩,⟨⟨(R Z299 u78 78),Z3758,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1154 23),(R (R Z5870 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z1995,Z2734⟩,⟨⟨(R u14 Z470 14),(R (R Z4880 u60 60) u124 124),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1383,Z6833,Z1383,Z1383⟩,Z2099,(R u128 Z2877 128)⟩,⟨⟨Z750,(R (R Z5351 u26 26) u90 90),Z750,Z750⟩,⟨(R u23 Z1580 23),(R Z7295 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u45 Z2306 45),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨⟨Z167,Z3560,Z167,Z167⟩,⟨Z1032,(R (R Z5684 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1859,Z7504,Z1859,Z1859⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z351 u87 87),Z3816,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1201,(R Z6235 u16 16),Z1201,Z1201⟩,Z2044,Z2775⟩,⟨⟨(R u43 Z530 43),(R (R Z4982 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1413,(R Z6920 u16 16),Z1413,Z1413⟩,Z2202,Z2946⟩,⟨⟨Z821,(R (R Z5416 u60 60) u124 124),Z821,Z821⟩,⟨Z1604,(R Z7316 u16 16),Z1604,Z1604⟩,(R u109 Z2328 109),Z3252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z941 23),(R (R Z5507 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z7340 u16 16),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1098,(R (R Z5787 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u109 Z1931 109),Z7662,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2651⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1245,Z6742,Z1245,Z1245⟩,Z2065,Z2819⟩,⟨⟨Z605,(R (R Z5205 u60 60) u124 124),Z605,Z605⟩,⟨(R u94 Z1495 94),Z7012,(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u107 Z2230 107),(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,(R (R Z5621 u26 26) u90 90),Z995,Z995⟩,⟨(R Z1756 u33 33),(R Z7384 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2490 49)⟩,⟨⟨Z263,Z3684,Z263,Z263⟩,⟨(R u94 Z1135 94),(R (R Z5835 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1982,(R u49 Z2688 49)⟩,⟨⟨Z405,Z4805,Z405,Z405⟩,⟨Z1292,Z6790,Z1292,Z1292⟩,Z2085,Z2853⟩,⟨⟨(R u109 Z664 109),(R (R Z5310 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R Z7176 u16 16),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,(R u43 Z2251 43),Z3153⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,(R (R Z5645 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u107 Z1815 107),Z7424,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u23 Z310 23),Z3762,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1158 23),Z5976,(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2018,Z2750⟩,⟨⟨Z489,(R (R Z4895 u60 60) u124 124),Z489,Z489⟩,⟨Z1391,Z6863,Z1391,Z1391⟩,(R u45 (R u43 Z2114 43) 45),(R u128 Z2884 128)⟩,⟨⟨Z772,(R (R Z5379 u60 60) u124 124),Z772,Z772⟩,⟨Z1584,(R Z7300 u16 16),Z1584,Z1584⟩,(R u45 Z2312 45),(R u94 Z3204 94)⟩⟩,⟨⟨⟨Z176,Z3578,Z176,Z176⟩,⟨Z1037,Z5698,Z1037,Z1037⟩,⟨Z1867,Z7526,Z1867,Z1867⟩,Z2575⟩,⟨⟨Z356,Z3827,Z356,Z356⟩,⟨(R u23 Z1207 23),(R Z6248 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,Z2049,Z2782⟩,⟨⟨(R u107 Z547 107),(R (R Z4987 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1434 u26 26),(R Z6926 u16 16),(R Z1434 u26 26),(R Z1434 u26 26)⟩,Z2206,(R Z2971 u26 26)⟩,⟨⟨(R Z825 u78 78),(R (R Z5435 u26 26) u90 90),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1611,(R Z7321 u16 16),Z1611,Z1611⟩,(R u45 (R u14 Z2333 14) 45),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3327,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R (R (R (R Z5595 u26 26) u60 60) u90 90) u124 124),Z971,Z971⟩,⟨(R u128 Z1661 128),(R Z7349 u16 16),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5798,Z1105,Z1105⟩,Z1953,Z2660⟩,⟨⟨Z390,Z3883,Z390,Z390⟩,⟨(R Z1249 u87 87),(R Z6765 u16 16),(R Z1249 u87 87),(R Z1249 u87 87)⟩,Z2069,Z2834⟩,⟨⟨Z614,(R (R Z5237 u26 26) u90 90),Z614,Z614⟩,⟨(R u94 Z1499 94),(R Z7056 u16 16),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u107 Z2236 107),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R (R Z5625 u26 26) u90 90),Z999,Z999⟩,⟨Z1771,(R Z7390 u16 16),Z1771,Z1771⟩,(R u113 Z2506 113)⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨Z1140,(R (R Z5850 u60 60) u124 124),Z1140,Z1140⟩,Z1987,(R u113 Z2712 113)⟩,⟨⟨Z429,(R (R Z4834 u26 26) u90 90),Z429,Z429⟩,⟨(R (R Z1304 u81 81) u90 90),Z6801,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,Z2089,(R u128 Z2868 128)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5342 u26 26) u90 90),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1572,(R Z7184 u16 16),Z1572,Z1572⟩,(R u107 Z2273 107),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z159,Z3500,Z159,Z159⟩,⟨Z1021,(R (R Z5649 u26 26) u90 90),Z1021,Z1021⟩,⟨(R u107 Z1828 107),Z7449,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2531 49)⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨(R u23 Z1162 23),Z6012,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2026,Z2757⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4924 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1398,Z6871,Z1398,Z1398⟩,(R u109 (R u107 Z2141 107) 109),Z2893⟩,⟨⟨Z776,(R (R Z5400 u60 60) u124 124),Z776,Z776⟩,⟨Z1588,(R Z7304 u16 16),Z1588,Z1588⟩,(R u109 Z2316 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z181,Z3589,Z181,Z181⟩,⟨Z1041,(R (R Z5706 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1885,Z7574,Z1885,Z1885⟩,(R u113 Z2602 113)⟩,⟨⟨Z369,Z3842,Z369,Z369⟩,⟨Z1215,(R Z6282 u16 16),Z1215,Z1215⟩,Z2053,Z2786⟩,⟨⟨(R u107 Z556 107),(R (R Z4999 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1447,Z6933,Z1447,Z1447⟩,(R u43 Z2214 43),(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z883,(R (R Z5441 u26 26) u90 90),Z883,Z883⟩,⟨(R Z1620 u87 87),(R Z7326 u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u45 (R u14 Z2338 14) 45),(R u128 Z3304 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24545 ok24545)
