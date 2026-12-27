import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s41424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 140750643003460) (lf 57349)) (node (lf 10551960982613777399822) (lf 954870336271843392) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4899528711) (lf 7600923348458071916596) (lf 4899528711) (lf 4899528711)) (node (lf 2089183) (lf 6051162634893771505672) (lf 2089183) (lf 2089183))) (node (node (lf 9740205143287027277828) (lf 3195187) (lf 8707691958588081111082) (lf 9740205143287027277828)) (node (lf 1400875) (lf 8265042144118633463824) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 8265006138411358617658) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 6272532573176966791180) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3211631) (lf 8781587035567761784900) (lf 113809185431687)) (node (lf 3557187605) (lf 8265060162915189489688) (lf 3557187605) (lf 3557187605)) (node (lf 114912858284177) (lf 116009215262728) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114734831) (lf 140746883989516) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516071190675) (lf 109964249595932) (lf 99516071190675) (lf 99516071190675)) (node (lf 532509) (lf 1144026463994478620) (lf 532509) (lf 532509)) (node (lf 9076798002143725928598) (lf 134155385176180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147507) (lf 6567779561946705330196) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1335443) (lf 3211529) (lf 8781415881189735350308) (lf 1335443)) (node (lf 106113677910161) (lf 1144026468625399884) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 1008905280631341108) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445746397716005191840) (lf 765699906710355976) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13490135177) (lf 3195205) (lf 1153052357899960362) (lf 13490135177)) (node (lf 7315267621) (lf 864774695634042904) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898132620) (lf 1008908579166224442) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282196222757368004680) (lf 1153002877862707212) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175854089) (lf 3375481) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 1144001175226662940) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 116007872364556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 1153029266142167052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563219) (lf 13087522846) (lf 2080563219) (lf 2080563219)) (node (lf 17114325179) (lf 7084360459103108497438) (lf 17114325179) (lf 17114325179)) (node (lf 15101272217) (lf 122606955397162) (lf 15101272217) (lf 15101272217)) (node (lf 8523833459) (lf 9002812830075578630164) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 8707718976887310499876) (lf 13221601413)) (node (lf 417827) (lf 918813493921284112) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 12885884992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3457359) (lf 1098982770468175920) (lf 1155085)) (node (lf 16040583335) (lf 98966247473176) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 8265069192104676802624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 7010501415318493364236) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 88520417976457) (lf 88520417976457)) (node (lf 11511308769138242387992) (lf 13825064988) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 134704738771141) (lf 950350790370050062) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 936836692953399310) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028832560971784) (lf 878307492533633076) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1153027620231119008) (lf 7527109338470707314718) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810635) (lf 116010825220144) (lf 1810635) (lf 1810635)) (node (lf 17248985309) (lf 1062940782262845478) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 1062940778772693030) (lf 11208351879)) (node (lf 15503515783) (lf 113259361976336) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 131955220676686) (lf 13893197963) (lf 13893197963)) (node (lf 15638241445) (lf 1153019370268934152) (lf 15638241445) (lf 15638241445))) (node (node (lf 112159649513604) (lf 3375457) (lf 1099008059235991600) (lf 112159649513604)) (node (lf 11289920812058490978322) (lf 7084387477402337886232) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535388905489) (lf 8265069196502723313736) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676941) (lf 7231889365801174908940) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 864780748853870616) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 927847081589604380) (lf 102816351084699) (lf 102816351084699)) (node (lf 974871) (lf 122606956314666) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 1098956382188994574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 16107044899) (lf 1946378259) (lf 1946378259)) (node (lf 117111747322053) (lf 9371900839435329765406) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 17181597744) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953151) (lf 130852622024752) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1071984265401319528) (lf 1106053)) (node (lf 105014166282395) (lf 1080971125838446656) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 864790092555223092) (lf 13893181639) (lf 13893181639)) (node (lf 12986944728738600517712) (lf 7674476113383164837896) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268778631) (lf 3178809) (lf 7674728333653995716650) (lf 10268778631)) (node (lf 15771984011) (lf 8855355968876922372112) (lf 15771984011) (lf 15771984011)) (node (lf 121510062301381) (lf 7822320309438543102010) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 8707502790911056789516) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3375473) (lf 8781695128555888640080) (lf 10671480971)) (node (lf 3825639445) (lf 8855392002071987912728) (lf 3825639445) (lf 3825639445)) (node (lf 123709085556937) (lf 950373879711924232) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943823) (lf 1153019370537369612) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235077) (lf 116559171977244) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 113257751363612) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901717) (lf 1004396186398179364) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1153011674492731412) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3195149) (lf 882795691481890852) (lf 872488965)) (node (lf 123705863905425) (lf 1144030866671910996) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485877768) (lf 113262180548666) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 876647) (lf 882793497022201864) (lf 876647) (lf 876647))) (node (node (lf 5033271307) (lf 3162439) (lf 1062947375842476080) (lf 5033271307)) (node (lf 303117) (lf 954846689523630104) (lf 303117) (lf 303117)) (node (lf 61028197556295) (lf 7600959383852160712768) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789388489) (lf 828750301762093068) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 828761849185206420) (lf 900818886352863260) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 679955) (lf 1004407179904008204) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 9002947933666353479692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 918821190502735902) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 102265185058846) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 1004407181917274154) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 1153052356423565332) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 1153029267752779812) (lf 7231862348606289805445)) (node (lf 1466531) (lf 79172890492944) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 116561655005256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 3375445) (lf 1062957271447273520) (lf 15944059559941)) (node (lf 130854635782310) (lf 7527082313574408159256) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535523156041) (lf 8265096213702441074752) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250155) (lf 8707601870102859120652) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 13087408144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526425) (lf 983068) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 1004403881503293454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 140748226936846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715631349909) (lf 12483584058) (lf 101715631349909) (lf 101715631349909)) (node (lf 581699) (lf 837756400163045406) (lf 581699) (lf 581699)) (node (lf 2056415) (lf 116011630624816) (lf 2056415) (lf 2056415)) (node (lf 140754267570412) (lf 936842191719497770) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1122313) (lf 3195173) (lf 801734195516145706) (lf 1122313)) (node (lf 15637880999) (lf 9664659472) (lf 15637880999) (lf 15637880999)) (node (lf 42336231399437) (lf 131955623329876) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 8560145008904202862600) (lf 16443547845) (lf 16443547845))) (node (node (lf 43431850270731) (lf 3490145) (lf 9002839868166017318962) (lf 43431850270731)) (node (lf 133602810945683) (lf 8264979098121896673304) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192777) (lf 8855446071655795523656) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 8781415867995595816972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 105561169854492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777863) (lf 122607493185586) (lf 1777863) (lf 1777863)) (node (lf 66528305913909) (lf 8560226076996030562318) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671579283) (lf 983075) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 112162266251316) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 1062965522885083192) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 1098976176351641650) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1099009161700474990) (lf 1597573)) (node (lf 8191075032088930599054) (lf 918844288233209928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 8265042163909842763828) (lf 13893165191) (lf 13893165191)) (node (lf 141302345474257) (lf 720654014831771656) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731907717) (lf 3162431) (lf 8560226092389193351210) (lf 9731907717)) (node (lf 3288686605) (lf 8855364976076177129488) (lf 3288686605) (lf 3288686605)) (node (lf 121510062301325) (lf 7822347331036307374138) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3482023) (lf 1153052360450097232) (lf 113810124955783)) (node (lf 7852171301) (lf 837756396002066460) (lf 7852171301) (lf 7852171301)) (node (lf 123709085556881) (lf 1004384090159480844) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718415) (lf 9002839847275296391180) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 131952334995484) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1432213955031851066) (lf 116556286296092) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6510288921) (lf 1004407181514620964) (lf 6510288921) (lf 6510288921)) (node (lf 66528306077753) (lf 801722100888240148) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 1071946878650023972) (lf 4630683653)) (node (lf 1008894837821472912) (lf 6641512492847125954576) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035271) (lf 12483231802) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 140748226887688) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3457353) (lf 936849882931986480) (lf 11476770955)) (node (lf 11068532859376584917004) (lf 1143997876691763224) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 100949364644900102929432590) (lf 900825486644019264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992019110461640) (lf 1044923083876270092) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389090457605750796) (lf 3416479) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296204436) (lf 1008905279020367900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728659) (lf 1044951121422778380) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 1153049057351761932) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 12080930868) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 113260301500446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1007699) (lf 1044951123436044330) (lf 1007699) (lf 1007699)) (node (lf 17114816747) (lf 882795697656070180) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1543626759) (lf 3375389) (lf 1153035864822644772) (lf 1543626759)) (node (lf 1026919682161262724) (lf 98965710602256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7181279307) (lf 139651399532616) (lf 7181279307) (lf 7181279307)) (node (lf 7852597349) (lf 828737101985349640) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167620109) (lf 3539285) (lf 1071971067906097200) (lf 5167620109)) (node (lf 4362477585) (lf 102264782405656) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412361) (lf 1008911877701107776) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 6272640659568023879692) (lf 7584194637) (lf 7584194637))) (node (node (lf 936836693155233928) (lf 918841536031588368) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228341803) (lf 918836583665713180) (lf 4228341803) (lf 4228341803)) (node (lf 778329) (lf 116008409235476) (lf 778329) (lf 778329)) (node (lf 1990771) (lf 1153011674090078222) (lf 1990771) (lf 1990771))) (node (node (lf 6789122479188201341064) (lf 13087801408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 7600923336363444011038) (lf 1613893) (lf 1613893)) (node (lf 1728667) (lf 127557509644336) (lf 1728667) (lf 1728667)) (node (lf 140753864851676) (lf 140748898172970) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 40133315338245) (lf 3260711) (lf 936842186350526506) (lf 40133315338245)) (node (lf 15637717129) (lf 8264979093723850162192) (lf 15637717129) (lf 15637717129)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944167) (lf 1153029265873731592) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593089371192508422) (lf 3195235) (lf 8707800052675719594040) (lf 9961593089371192508422)) (node (lf 1089970077883973778) (lf 7600923333064909127704) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 101553901283135817486237712) (lf 8855446073854818779212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541573198) (lf 828739301008605196) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 29139004497941) (lf 107212987154460) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362559541) (lf 954873077803057180) (lf 4362559541) (lf 4362559541)) (node (lf 2023635) (lf 122608701145156) (lf 2023635) (lf 2023635)) (node (lf 16443662549) (lf 765699907515662356) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627467) (lf 17046683715) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172896167502018) (lf 131953475846196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810645) (lf 1062965524495695952) (lf 1810645) (lf 1810645)) (node (lf 17249067249) (lf 1044936279357980728) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 6789167521225479897124) (lf 1597575)) (node (lf 8191210140077751713934) (lf 1144024269602144328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 8265069185507607035956) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345441441) (lf 1152999579059339272) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13490004101) (lf 3440961) (lf 9003056036550084984874) (lf 13490004101)) (node (lf 352269) (lf 711652306021744664) (lf 352269) (lf 352269)) (node (lf 130305886822541) (lf 8855392020763685584954) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 7674512144379207122956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3277173) (lf 1153052362329145452) (lf 1187857)) (node (lf 134702591025331) (lf 927828389891653660) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178546321) (lf 1004392886252634124) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 1153025967607234572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 139651063988252) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1144037459110920220) (lf 12953575583) (lf 12953575583)) (node (lf 15101272277) (lf 140751649669156) (lf 15101272277) (lf 15101272277)) (node (lf 113643491687329514818043960) (lf 1062930883168043028) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11074084997) (lf 3440913) (lf 9002812838871671652388) (lf 11074084997)) (node (lf 1008911880453030032) (lf 9663905808) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107668906181) (lf 113262583201856) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3457357) (lf 936853181466918960) (lf 13624270987)) (node (lf 12819193999) (lf 7379409281792660979736) (lf 12819193999) (lf 12819193999)) (node (lf 113813078204559) (lf 8265060184905422045248) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255299691) (lf 6272631652368769122316) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417992845) (lf 3441023) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524279119897) (lf 12482723868) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632900) (lf 1099000914021089292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 1153052355886694412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573011789929414664) (lf 878304193998700596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197695649) (lf 10604183582) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007643) (lf 1098994318964588586) (lf 1007643) (lf 1007643)) (node (lf 17249034485) (lf 1098968479770247204) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 1153052357497307172) (lf 10134560903)) (node (lf 1324114368157466630) (lf 102264245534736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893214411) (lf 13691191372) (lf 13893214411) (lf 13893214411)) (node (lf 6778560549) (lf 1044909887320358920) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174300680324) (lf 3539287) (lf 1071984262045827120) (lf 79174300680324)) (node (lf 1369155863667154960) (lf 123155503644696) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750412305) (lf 7600977402648716738632) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726093) (lf 765688905688498188) (lf 15906726093) (lf 15906726093))) (node (node (lf 82814444134824463330082835) (lf 107212584484888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015911276699) (lf 1080966172666970140) (lf 105015911276699) (lf 105015911276699)) (node (lf 680007) (lf 116009483894820) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 882783596853985294) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822190145161576584) (lf 13826023502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926090784102505085681668) (lf 9371864810638310735902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956932425629850) (lf 130856044576816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 107762877497392) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 1098971775351783466) (lf 79791760533807327459983364)) (node (lf 127554490237064) (lf 8265006115321614434320) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827939109294114947084) (lf 7379562422871689527354) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986864231) (lf 9002947931467330224136) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 3211625) (lf 8560226103384309628990) (lf 9731956875)) (node (lf 3825639475) (lf 864774699392434200) (lf 3825639475) (lf 3825639475)) (node (lf 132505178595533) (lf 9372026969911710318676) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 1044912086343614476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 102265520603164) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857181) (lf 954875276826345500) (lf 3959857181) (lf 3959857181)) (node (lf 1826967) (lf 129757338665068) (lf 1826967) (lf 1826967)) (node (lf 16443416757) (lf 1062937482922655764) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 1008913531397734458) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 7822257255745224917044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1040479) (lf 1099008065611399276) (lf 1040479) (lf 1040479)) (node (lf 141304358772929) (lf 140750240350270) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 155653) (lf 1157564758318907584) (lf 1044949473497514064) (lf 155653)) (node (lf 10551960982613777367054) (lf 1008911880586788928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 7822284277342989189172) (lf 6912860231) (lf 6912860231)) (node (lf 1826975) (lf 6272523563778688778248) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 3277107) (lf 8560145027595900534826) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 8855337954478412857360) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871749) (lf 8855301948771138011194) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 639588116121894924) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671497359) (lf 3285391) (lf 1153049061109858372) (lf 10671497359)) (node (lf 7852171315) (lf 7822347312344609701912) (lf 7852171315) (lf 7852171315)) (node (lf 132506252353743) (lf 950352988990685192) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 6789203536828359393292) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108257235091) (lf 112161125400604) (lf 117108257235091) (lf 117108257235091)) (node (lf 434205) (lf 954876376337989660) (lf 434205) (lf 434205)) (node (lf 1777753) (lf 17181179987) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 6789140490831622602772) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3260681) (lf 1153014974101405732) (lf 1597587)) (node (lf 123705863954577) (lf 1008922875703066708) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 105565599039546) (lf 57729796874249) (lf 57729796874249)) (node (lf 9445746397716005126304) (lf 87970057420808) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 828760191729549360) (lf 7379382255801213173892)) (node (lf 401421) (lf 900803493189877784) (lf 401421) (lf 401421)) (node (lf 8707854107422429315212) (lf 9371954898024021098554) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 738678309214519308) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898505) (lf 3408249) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 12080021532) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906933904) (lf 122604942131212) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 8560226075896518934540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563207) (lf 837756396002107422) (lf 2080563207) (lf 2080563207)) (node (lf 140200551866527) (lf 7527082316872943042590) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564270233) (lf 950357389318963242) (lf 14564270233) (lf 14564270233)) (node (lf 8523833451) (lf 1153019371074240532) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 1351843) (lf 927820693310242832) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 139650862661696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990891) (lf 1153012773199069192) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3490127) (lf 140750239547440) (lf 15944059559947)) (node (lf 16040386703) (lf 6862999526919656341528) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 8855365002464456196160) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 7231862344203410636812) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697043081) (lf 107212047613968) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526453) (lf 14227767324) (lf 12953526453) (lf 12953526453)) (node (lf 119311307415701) (lf 950352989393338382) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347153) (lf 1044923084010487822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88520954929301) (lf 1008913530995081268) (lf 88520954929301) (lf 88520954929301)) (node (lf 140750441873568) (lf 7600896314765679738910) (lf 140750441873568) (lf 140750441873568)) (node (lf 2056413) (lf 122607894986800) (lf 2056413) (lf 2056413)) (node (lf 17248919773) (lf 93469226172458) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 140748628820006) (lf 13355835527)) (node (lf 12416508069) (lf 116557896908816) (lf 12416508069) (lf 12416508069)) (node (lf 15772246155) (lf 13825409102) (lf 15772246155) (lf 15772246155)) (node (lf 16443613413) (lf 7674674271766769500168) (lf 16443613413) (lf 16443613413))) (node (node (lf 112159850864772) (lf 3408225) (lf 140753326932016) (lf 112159850864772)) (node (lf 92487031319405306755432466) (lf 7379535382582227583000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 8855365006862502707272) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 7674611223571009454092) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 864774695835664408) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 954868679756480540) (lf 138001260109995) (lf 138001260109995)) (node (lf 103367511432038938879508502) (lf 14161281072) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 140747018207246) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 16107462768) (lf 1946378251) (lf 1946378251)) (node (lf 125907840344261) (lf 102266661453876) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 17181696048) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887615) (lf 134151156957232) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 140753058922600) (lf 1138821)) (node (lf 88521357582479) (lf 105564055994432) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 9371810779537410097204) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348696) (lf 8559919828922833928200) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370119) (lf 3211577) (lf 8560172049193664806954) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 918813496874467344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323589) (lf 8265042167208377647162) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1152999579327774732) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3408241) (lf 1153049061915164752) (lf 113810124955787)) (node (lf 7852204085) (lf 954846691940007960) (lf 7852204085) (lf 7852204085)) (node (lf 132505178579145) (lf 1004417075240370184) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452495) (lf 7231952416195958210572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 116561319460892) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956063) (lf 1144027563506122780) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385241) (lf 90165523906596) (lf 5973385241) (lf 5973385241)) (node (lf 139654554599654) (lf 765693303735009300) (lf 139654554599654) (lf 139654554599654)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 936838887815643172) (lf 1409359877)) (node (lf 123708011454617) (lf 1080987068958376032) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485861384) (lf 116560715481146) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 942183) (lf 936836692550746120) (lf 942183) (lf 942183))) (node (node (lf 1812062219) (lf 3211591) (lf 140749434142768) (lf 1812062219)) (node (lf 892965) (lf 1008889885857382424) (lf 892965) (lf 892965)) (node (lf 100949364644900102929465414) (lf 7822320312737077985344) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145189) (lf 855771899526365196) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398541) (lf 3539321) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098979476296319140) (lf 918833285130780700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1745107) (lf 950367282910494732) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 1153035863212032012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546515) (lf 954852741804097566) (lf 10671546515) (lf 10671546515)) (node (lf 4362592313) (lf 105563719991326) (lf 4362592313) (lf 4362592313)) (node (lf 1007709) (lf 950367284923760682) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 765702107344224292) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3473689) (lf 8560226089090658467876) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1143993478645252112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443753096) (lf 123158724870216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1597603) (lf 8560054936911655288840) (lf 1597603) (lf 1597603))) (node (node (lf 1946296333) (lf 3391829) (lf 140750642249776) (lf 1946296333)) (node (lf 130853293572238) (lf 8264952076524132401176) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412365) (lf 8855392024062220468288) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 8781388846397831544844) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 864780748316999696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105565532881048) (lf 17046683676) (lf 105565532881048) (lf 105565532881048)) (node (lf 9003002018649834406036) (lf 116009215361044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837136) (lf 6272631653468280750094) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 119307817394325) (lf 12482797626) (lf 119307817394325) (lf 119307817394325)) (node (lf 1614019) (lf 9371783745845017919518) (lf 1614019) (lf 1614019)) (node (lf 1826971) (lf 122608700391472) (lf 1826971) (lf 1826971)) (node (lf 140754267570396) (lf 1044928582776586282) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 828755793683021866) (lf 13745036271623)) (node (lf 15637733513) (lf 139647641436176) (lf 15637733513) (lf 15637733513)) (node (lf 59928820162629) (lf 14228062292) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547813) (lf 1153025967338799112) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 3514795) (lf 9003074055346641010738) (lf 17043571204103)) (node (lf 133603213598867) (lf 837753101628162072) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750363153) (lf 9371954905720602493000) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 9002776796880513089548) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15944596496403) (lf 1008913529116033048) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004372998013082) (lf 1144019866924613660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023641) (lf 122607895838776) (lf 2023641) (lf 2023641)) (node (lf 13724918087124272316468) (lf 1153035863346249742) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10671579275) (lf 983107) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 113261777895476) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 1071979319209607224) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 140749435043890) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 140753461575790) (lf 1138823)) (node (lf 8191210140627843104918) (lf 954873085252239432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 9371846808334429126708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890896033) (lf 639585917098639368) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110510650499205) (lf 3211583) (lf 8707800044979138199594) (lf 110510650499205)) (node (lf 7315267627) (lf 8855446040869469945872) (lf 7315267627) (lf 7315267627)) (node (lf 130306155323533) (lf 8265069188806141919290) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 666609713886167052) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3506545) (lf 8781713156148537688168) (lf 13892706439)) (node (lf 7852171285) (lf 864777994168942620) (lf 7852171285) (lf 7852171285)) (node (lf 132505178579089) (lf 116009215295500) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 1153022669072302092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087250813074) (lf 131954482479132) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953575611) (lf 1144030862041055260) (lf 12953575611) (lf 12953575611)) (node (lf 8120901705) (lf 1004417077119418404) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164312) (lf 828743699055116308) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 1098968476816900132) (lf 4630814725)) (node (lf 1008911880453079192) (lf 83572547584016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147913) (lf 139650460008506) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925349) (lf 6272631650169745866760) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3342667) (lf 1044936275599491120) (lf 13624254603)) (node (lf 12819194023) (lf 86871619387416) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644899552838074382) (lf 9371846814931498893376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1925227) (lf 1062937482385784844) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750792) (lf 3359103) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1515577) (lf 1080962874132037660) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 1062965519932293132) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 8781713105571002810380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 12080144436) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115691389089) (lf 116558836432926) (lf 106115691389089) (lf 106115691389089)) (node (lf 679963) (lf 1062965521945559082) (lf 679963) (lf 679963)) (node (lf 17114816699) (lf 936838893184614436) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 8707908128071660404772) (lf 2617368583)) (node (lf 161630826807302) (lf 7084360451406527102992) (lf 161630826807302) (lf 161630826807302)) (node (lf 5167996939) (lf 113263388508236) (lf 5167996939) (lf 5167996939)) (node (lf 7047258181) (lf 855758700152225800) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 1098992666072973360) (lf 81000833945388945089052676)) (node (lf 7583834161) (lf 105563317338136) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434569) (lf 9371954901322555981888) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144652) (lf 747674507178983436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936836693155217544) (lf 1008913528579162128) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3959840811) (lf 927843783054671900) (lf 3959840811) (lf 3959840811)) (node (lf 729159) (lf 122605479002132) (lf 729159) (lf 729159)) (node (lf 8255348851) (lf 765690005200125966) (lf 8255348851) (lf 8255348851))) (node (node (lf 7969714099905612644488) (lf 13422362659) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 7822284265248361283614) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056395) (lf 127558314950704) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 97867272699952) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852209157) (lf 3309863) (lf 1044928579018031146) (lf 40133852209157)) (node (lf 15637880969) (lf 7379562399781945344016) (lf 15637880969) (lf 15637880969)) (node (lf 100344827939109294114947140) (lf 16107110512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986815079) (lf 8560226073697495678984) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961593097067841052682) (lf 3309923) (lf 8707908139066776682552) (lf 9961593097067841052682)) (node (lf 8929061900174174208146) (lf 7822284261949826400280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 101553901350691461298487312) (lf 8855446074954330406990) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503584177088541540430) (lf 855760899175481356) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 46731190542357) (lf 98966985670684) (lf 46731190542357) (lf 46731190542357)) (node (lf 532539) (lf 1008916274136809500) (lf 532539) (lf 532539)) (node (lf 1728663) (lf 122609506451536) (lf 1728663) (lf 1728663)) (node (lf 16443662517) (lf 87970862727188) (lf 16443662517) (lf 16443662517))) (node (node (lf 837756402512576650) (lf 17047249022) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 12080578612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810637) (lf 1071972723750453328) (lf 1810637) (lf 1810637)) (node (lf 17249067233) (lf 1062950677867495480) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7674611236765148987428) (lf 1204363)) (node (lf 88521357598865) (lf 1008918479804039244) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259986953) (lf 8265096207105371308084) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345375905) (lf 7674512142180183867400) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10268844169) (lf 3506497) (lf 1153049059365027882) (lf 10268844169)) (node (lf 892971) (lf 810731499300290584) (lf 892971) (lf 892971)) (node (lf 130306960629901) (lf 954865383637680186) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528037642313) (lf 8707529812508821061644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 954849988058529820) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 950350790235832332) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 7674728317161321299980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677910035) (lf 10603487262) (lf 1677910035) (lf 1677910035)) (node (lf 17114341567) (lf 131949449314332) (lf 17114341567) (lf 17114341567)) (node (lf 14564368585) (lf 140752454975524) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 1071938082557001748) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 1153019372147982372) (lf 13221568645)) (node (lf 303139) (lf 837748699420655632) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 116561118134336) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925351) (lf 8560027915313891016712) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3490125) (lf 1044939574134423600) (lf 11476885643)) (node (lf 16040583339) (lf 8855148807692109463576) (lf 16040583339) (lf 16040583339)) (node (lf 131405532684431) (lf 8855355995265201438784) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 738667307924226060) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 3473791) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023577) (lf 12885426204) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762089264516544363790356) (lf 140751649472524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 1153055654421626892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560988180) (lf 864790088797028387) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624272032) (lf 139648580960286) (lf 106115624272032) (lf 106115624272032)) (node (lf 104576584825608356753915930) (lf 140751649718314) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249034477) (lf 140748495519780) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 1153055656032239652) (lf 11208302727)) (node (lf 1368199) (lf 105562780467216) (lf 1368199) (lf 1368199)) (node (lf 15772262603) (lf 139651667968076) (lf 15772262603) (lf 15772262603)) (node (lf 15906709733) (lf 1062924286098276360) (lf 15906709733) (lf 15906709733))) (node (node (lf 918813498284261508) (lf 3359067) (lf 1099005860212703280) (lf 918813498284261508)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 8265060189303468556360) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 6567806579146423091212) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 878288798956634136) (lf 10134659219) (lf 10134659219)) (node (lf 138001528610995) (lf 1144016568389681180) (lf 138001528610995) (lf 138001528610995)) (node (lf 778263) (lf 122606553661476) (lf 778263) (lf 778263)) (node (lf 16846348531) (lf 936826793187737614) (lf 16846348531) (lf 16846348531))) (node (node (lf 7969822190145161560200) (lf 14228414548) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 8265096195010743402526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810525) (lf 130856849883184) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 114359947362352) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205138888510980100) (lf 3178801) (lf 140748897255466) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 8855301925681393827856) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939109294114897932) (lf 7527136375461634375738) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927751) (lf 1153052355618258952) (lf 7449927751) (lf 7449927751))) (node (node (lf 113809185431691) (lf 3309929) (lf 8707908142365311565886) (lf 113809185431691)) (node (lf 31339638579221) (lf 9371810764144247308312) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858316945) (lf 1144030862041350228) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192058063) (lf 1062926485121531916) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83417800140907063963435012) (lf 107214866432028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483357) (lf 1008918473160097820) (lf 483357) (lf 483357)) (node (lf 2023623) (lf 130852622024787) (lf 2023623) (lf 2023623)) (node (lf 134705544077493) (lf 1071944682177413140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 34636696838159) (lf 900827140743299136) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 778271) (lf 5239505895649074839560) (lf 778271) (lf 778271)) (node (lf 17248952545) (lf 936856485370658884) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 140751448309840) (lf 286725)) (node (lf 88521357615255) (lf 1008913531800387648) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302181895) (lf 8265006135112823734324) (lf 5302181895) (lf 5302181895)) (node (lf 1843297) (lf 630578717843881992) (lf 1843297) (lf 1843297))) (node (node (lf 9731907719) (lf 3309875) (lf 8707718980185845383210) (lf 9731907719)) (node (lf 12550758539) (lf 7600977371862391160848) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 864793391090106426) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 6789041407241773760524) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3309935) (lf 1153052359644790852) (lf 113810124972175)) (node (lf 64324987412501) (lf 8265069170114444247064) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 74772361117704) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 8707664920497642422284) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283283) (lf 112163272884252) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1008919572671741980) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 17181696160) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 8707601874500905631764) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 828752495148138532) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877828) (lf 109963645616186) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9445746397715736690848) (lf 828750301493657608) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1138699) (lf 3260741) (lf 936846584397054000) (lf 1138699)) (node (lf 892977) (lf 918817891967795224) (lf 892977) (lf 892977)) (node (lf 8707854109071898083468) (lf 1144016568390189114) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145191) (lf 765699906978791436) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398543) (lf 3424633) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 837768490630152220) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609772716176) (lf 950360685840629772) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695729) (lf 8707800028486463782924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 837756396606275614) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 7822230222052832739358) (lf 17114325151) (lf 17114325151)) (node (lf 1008925627771322520) (lf 950360687853895722) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8523833403) (lf 9002839851673342902292) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 1368227) (lf 1008885487810871312) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 112163608428616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925315) (lf 765686706665242632) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 3211601) (lf 936856480001851440) (lf 42332338626571)) (node (lf 16040583311) (lf 7084360455804573614104) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 927847084408291392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 7674584201973245181964) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 9663963152) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115288703129) (lf 15033171996) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704470204565) (lf 116008006582286) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 1062937482520002574) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715631349911) (lf 1144021519816441908) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 8264979101420431556638) (lf 1597507) (lf 1597507)) (node (lf 1810587) (lf 116011227922480) (lf 1810587) (lf 1810587)) (node (lf 16443613405) (lf 828755800662409258) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 1153029267886997542) (lf 13356032135)) (node (lf 11208532105) (lf 123154966773776) (lf 11208532105) (lf 11208532105)) (node (lf 8634004080183119200394) (lf 139651802185806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 7231979435594699227144) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3440993) (lf 140753461166128) (lf 1171471)) (node (lf 102816485367955) (lf 7527109335172172431384) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 8265096218100487585864) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 8560054939110678544396) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 878307490654584856) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 1008911876090232860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777875) (lf 14966587440) (lf 1777875) (lf 1777875)) (node (lf 66528306159701) (lf 7674674275065304383502) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959660571) (lf 16107044931) (lf 3959660571) (lf 3959660571)) (node (lf 112713432342661) (lf 105565196386356) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 1004407182856798264) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388927) (lf 17181179952) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1071986464424575084) (lf 1204357)) (node (lf 105014166282383) (lf 107215269593152) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512007) (lf 7600959377255090946100) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457348688) (lf 8707493781512778776584) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490004103) (lf 3277113) (lf 8707746001783609655338) (lf 13490004103)) (node (lf 3288686629) (lf 9371864802941729341456) (lf 3288686629) (lf 3288686629)) (node (lf 114912724033677) (lf 8855337977568157040698) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 720657313635139596) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3441009) (lf 8781713142954398154832) (lf 13892706443)) (node (lf 64325255864341) (lf 1008889887468552216) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 950337596096102412) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718439) (lf 7674674273965792755724) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 123156241842204) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705567) (lf 1008922871206674460) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288969) (lf 116009482977316) (lf 6510288969) (lf 6510288969)) (node (lf 66528440393785) (lf 8560054943508725055508) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 1044925280483147812) (lf 4630585349)) (node (lf 123708011454609) (lf 1144037463741677664) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 123157785346106) (lf 128106595147973) (lf 128106595147973)) (node (lf 942187) (lf 1062937482117349384) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3408201) (lf 855785088431358000) (lf 9597722763)) (node (lf 7315169293) (lf 1080947480969052184) (lf 7315169293) (lf 7315169293)) (node (lf 100948774286038799349235726) (lf 8265042170506912530496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638241481) (lf 882793497290637324) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476296319124) (lf 927840484519739420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728707) (lf 1004410478438940684) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 8707908114877520871436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 10671546503) (lf 10671546503)) (node (lf 4362592305) (lf 109961766567966) (lf 4362592305) (lf 4362592305)) (node (lf 761883) (lf 950373881993625642) (lf 761883) (lf 761883)) (node (lf 2056379) (lf 90170691289124) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 8707800041680603316260) (lf 1006706695)) (node (lf 12148056197) (lf 86871082516496) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 131954818023496) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 8707628889501600137224) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3424597) (lf 1044949469739221040) (lf 42333143965709)) (node (lf 130854635782286) (lf 8855247886883911794712) (lf 130854635782286) (lf 130854635782286)) (node (lf 62127843434573) (lf 9371900858127027437632) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 9002749775282748817420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 878307490117713936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1531963) (lf 864793387331960860) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 122606285127700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731804368) (lf 738668407435853838) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 101715631349897) (lf 13087752250) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 1728715) (lf 116012436029488) (lf 1728715) (lf 1728715)) (node (lf 140754267504860) (lf 1062942981286101034) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 40133852209159) (lf 3162407) (lf 855777391849898026) (lf 40133852209159)) (node (lf 12416491657) (lf 7084387473004291375120) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3539297) (lf 1153055656971763762) (lf 43432789811215)) (node (lf 837768498751226002) (lf 7379562404179991855128) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62127843385361) (lf 8265069198701746569292) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324303) (lf 1153014972490792972) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509587) (lf 1080971123154092056) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126002723126591642) (lf 918844280247222300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777815) (lf 122608298491966) (lf 1777815) (lf 1777815)) (node (lf 13724904574675183108148) (lf 1153052356020912142) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12550660251) (lf 1597560) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 116560312827956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 140752455139384) (lf 1843421) (lf 1843421)) (node (lf 9445881518900173848766) (lf 855785095008075832) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 765702099828031524) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1008916280780783688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 7600977391653600460852) (lf 1646665) (lf 1646665)) (node (lf 141302345474209) (lf 7231763262812585050120) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10268778629) (lf 3350935) (lf 1153035865225297962) (lf 10268778629)) (node (lf 352293) (lf 1008885489422041104) (lf 352293) (lf 352293)) (node (lf 130306960629957) (lf 8855364999165921312826) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642343) (lf 6567707499954620760076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892837519) (lf 3178869) (lf 1153051262549065832) (lf 13892837519)) (node (lf 101716973740197) (lf 900806791724777500) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 122606285062156) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 7674701295563557027852) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 10939727900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691405471) (lf 1080987063388209180) (lf 106115691405471) (lf 106115691405471)) (node (lf 5973286937) (lf 1062965521542905892) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164280) (lf 936830091722620948) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 140748494602276) (lf 9463472261)) (node (lf 1008911880453079184) (lf 8264825971336519286800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 109964048269376) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3375437) (lf 1062950674377408560) (lf 10403045515)) (node (lf 11476983951) (lf 6862900447727854010392) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 7600977398250670227520) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976939) (lf 1098966279404814348) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605734408) (lf 3383707) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737953542169) (lf 98964099989532) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327403610181) (lf 1071972719187050508) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363565) (lf 9003074034455920082956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759285257) (lf 13087703092) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197744825) (lf 123155906297886) (lf 141300197744825) (lf 141300197744825)) (node (lf 1007691) (lf 1071972721200316458) (lf 1007691) (lf 1007691)) (node (lf 16846315707) (lf 1044925284241702948) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 1153049058962374692) (lf 4764852231)) (node (lf 161635054706722) (lf 7527082309176361648144) (lf 161635054706722) (lf 161635054706722)) (node (lf 5302214667) (lf 116561923440716) (lf 5302214667) (lf 5302214667)) (node (lf 7315693637) (lf 882780298319101960) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3424599) (lf 140751447654448) (lf 112709673787531)) (node (lf 7583703057) (lf 109961363914776) (lf 7583703057) (lf 7583703057)) (node (lf 44535523123217) (lf 1080969471739166784) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177963) (lf 8707610877302113878028) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 954865381221548060) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 1062965520469164052) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 8707628892800135020558) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161576596) (lf 13423370312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55530505183301) (lf 8265006123018195828766) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663131) (lf 129756532932656) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 101165807632432) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 1062942977795948586) (lf 40133852274697)) (node (lf 101166211170440) (lf 7527136352371890192400) (lf 101166211170440) (lf 101166211170440)) (node (lf 100344237589254090412032012) (lf 139654083887216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274567) (lf 8707800026287440527368) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961593097067773902854) (lf 3342691) (lf 7674728344649111994430) (lf 9961593097067773902854)) (node (lf 1089973376418857106) (lf 8265006119719660945432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858317001) (lf 8855446078252865290324) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 882782497342357516) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 1335324) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362559517) (lf 1144024264971190300) (lf 4362559517) (lf 4362559517)) (node (lf 1827015) (lf 127558315409512) (lf 1827015) (lf 1827015)) (node (lf 16443547861) (lf 801728704534691860) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946329101) (lf 864793393975787578) (lf 1946329101) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 139650057355316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 794719) (lf 1071984262045827155) (lf 794719) (lf 794719)) (node (lf 17249067201) (lf 1098979474886524984) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 8560054952304818077732) (lf 1335435)) (node (lf 106113677910169) (lf 1080976073842098252) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 954862085102796852) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191888) (lf 1153002877594271752) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110511187435657) (lf 3547567) (lf 9003074050948594499626) (lf 110511187435657)) (node (lf 401445) (lf 10200776728) (lf 401445) (lf 401445)) (node (lf 8707854109071898132676) (lf 9371900854828492554298) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860044900) (lf 8781316788803793485836) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 26939175854093) (lf 3342709) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 1008893184392282140) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609906966728) (lf 950352989259120652) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913489) (lf 8560172032700990390284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 10940039198) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117023) (lf 139646433427484) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564368537) (lf 950352991003951142) (lf 14564368537) (lf 14564368537)) (node (lf 13872496542763149099064) (lf 140747420860436) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 8707691955289546227748) (lf 10000375941)) (node (lf 319523) (lf 864770297587531792) (lf 319523) (lf 319523)) (node (lf 128107668971721) (lf 123158187999296) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990887) (lf 8707601867903835865096) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3359055) (lf 1062953972912341040) (lf 13624500363)) (node (lf 16040419471) (lf 711652312061558808) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 9371864829330008408128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 6567779557548658819084) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 3506559) (lf 88520417992841) (lf 88520417992841)) (node (lf 1405158271937314840) (lf 13422362652) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 102762974726248130400632852) (lf 140752454778892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 666610813397794830) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84628054252196339615170568) (lf 864790095440904244) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140750441922744) (lf 7084387480700872769566) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827037) (lf 140752455024682) (lf 1827037) (lf 1827037)) (node (lf 16846332141) (lf 765703206855852070) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 765703199339659302) (lf 13355786375)) (node (lf 1892519) (lf 109960827043856) (lf 1892519) (lf 1892519)) (node (lf 13758980235) (lf 116562057658446) (lf 13758980235) (lf 13758980235)) (node (lf 16443580645) (lf 140746615554056) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 3391835) (lf 140753058463792) (lf 918813498284261508)) (node (lf 11289668610479358230546) (lf 10201530392) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750395977) (lf 8855355999663247949896) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 6789167508031340363788) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 900825483422728220) (lf 105015911211163) (lf 105015911211163)) (node (lf 974919) (lf 122606687879206) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 1044913185855242254) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 8855392005370522796062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321749) (lf 134154579509296) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 127554087092272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9740205143286557491204) (lf 3244337) (lf 8560090984400371990570) (lf 9740205143286557491204)) (node (lf 127555698213000) (lf 864770301345923088) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912724082885) (lf 7600923351756606799930) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3342697) (lf 8781695118660283990078) (lf 87420906365063)) (node (lf 64325255864371) (lf 7822320290746845429784) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573321) (lf 950336496316022792) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194343) (lf 1071933684510490636) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840614172431630340) (lf 105564055535644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532533) (lf 1080976068271767580) (lf 532533) (lf 532533)) (node (lf 1630359) (lf 130856850292846) (lf 1630359) (lf 1630359)) (node (lf 1103514964915290292) (lf 140748226986004) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960965571011592206) (lf 918839888039215168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302198343) (lf 7379562419573154644020) (lf 5302198343) (lf 5302198343)) (node (lf 1843423) (lf 5460866824533992112136) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 1044942876427747396) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1062977066146562152) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 1080969474624847936) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 6789032397843495747592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3326259) (lf 9002866885365735079978) (lf 110510650499207)) (node (lf 15772115115) (lf 8265060158517142978576) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871693) (lf 7600959380553625829434) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 7674485122781442850828) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 3342703) (lf 8707908152260916215888) (lf 13892722831)) (node (lf 3825639461) (lf 8265096191712208519192) (lf 3825639461) (lf 3825639461)) (node (lf 132505178595473) (lf 116007603929096) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718443) (lf 9002812825677532119052) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 113260637044764) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356244511) (lf 1080977167783411740) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385289) (lf 950352990869733412) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 9002749779680795328532) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3326217) (lf 855774093315014692) (lf 1089541)) (node (lf 106113677861009) (lf 1080980471888609364) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135164195684672269221896) (lf 112162668904506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 843877) (lf 855771899257929736) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3342661) (lf 1044932977064558640) (lf 1006739467)) (node (lf 7315267597) (lf 927825091356753944) (lf 7315267597) (lf 7315267597)) (node (lf 61028331806735) (lf 7527172407557188288576) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638257865) (lf 87970325856268) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 864790088797028380) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 950363984375562252) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 8781587004781436207116) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 1144019871287689374) (lf 810734802398773278) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778333) (lf 950363986388828202) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 8781587009179482718228) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 1400995) (lf 1080943082922541072) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 113263120072776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925283) (lf 7231889363602151653384) (lf 1925283) (lf 1925283))) (node (node (lf 1946263563) (lf 3293521) (lf 1044942872669356080) (lf 1946263563)) (node (lf 104465014505614) (lf 7379508360984463310872) (lf 104465014505614) (lf 104465014505614)) (node (lf 1712209) (lf 9371873836529263165504) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 8560027917512914272268) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817673) (lf 9664225296) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416622745) (lf 16107044892) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 122605076348942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731837160) (lf 1071944681774759950) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88520954912905) (lf 12482723875) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 8855274911780210950174) (lf 565315) (lf 565315)) (node (lf 1827019) (lf 122608297689136) (lf 1827019) (lf 1827019)) (node (lf 1153058959936815324) (lf 882798996190953514) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 1153049059096592422) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 131951059927056) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 7674701293364533772296) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 3473761) (lf 140753863868464) (lf 17043571204107)) (node (lf 133603213615283) (lf 7822257240352062128152) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418129) (lf 9371900862525073948744) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574827) (lf 8707628891700623392780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 1080969471201902620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827033) (lf 97867272970290) (lf 1827033) (lf 1827033)) (node (lf 66528306045013) (lf 7674728318260832927758) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959676955) (lf 16107724912) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 109963242962996) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241755165) (lf 1004417078461595704) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 1071954578587369522) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 140753327358060) (lf 1335429)) (node (lf 87421577519247) (lf 1144021520621748288) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503843527) (lf 7822320306140008218676) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401457315920) (lf 1152998479547695112) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3326265) (lf 1153029268155433002) (lf 84122371432581)) (node (lf 401451) (lf 8265069165716397735952) (lf 401451) (lf 401451)) (node (lf 130306960662733) (lf 8265060181606887161914) (lf 130306960662733) (lf 130306960662733)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3457393) (lf 1153051260938453072) (lf 10671480967)) (node (lf 3557072917) (lf 10603446300) (lf 3557072917) (lf 3557072917)) (node (lf 132506252353741) (lf 950340894631034892) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911055) (lf 8707691942095406694412) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 123158389325852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1432179870104240158) (lf 1080980466318344220) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 8120967257) (lf 122606552743972) (lf 8120967257) (lf 8120967257)) (node (lf 66528440295481) (lf 8707628896098669903892) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 1062939679261065252) (lf 4630618117)) (node (lf 864779649745617040) (lf 1144046259834699888) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 110514274869385) (lf 131953878499386) (lf 110514274869385) (lf 110514274869385)) (node (lf 106994141370981130044981282) (lf 1098966279136378888) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3424585) (lf 882806686598234160) (lf 10403029131)) (node (lf 892941) (lf 83570937004056) (lf 892941) (lf 892941)) (node (lf 100949364644900102929465358) (lf 8855337980866691924032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145161) (lf 936836692819181580) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035389073414974177288) (lf 3219847) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098977826827436180) (lf 954862082686615580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990867) (lf 1004417075508805644) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 8781695091172493295628) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 711652314142883974) (lf 12080021539) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543153) (lf 112160789856286) (lf 4362543153) (lf 4362543153)) (node (lf 680011) (lf 1004417077522071594) (lf 680011) (lf 680011)) (node (lf 17114816755) (lf 801730904363253796) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 9002947946860493013028) (lf 2617319431)) (node (lf 15369412773) (lf 8264852992934283558928) (lf 15369412773) (lf 15369412773)) (node (lf 5302231115) (lf 13422755912) (lf 5302231115) (lf 5302231115)) (node (lf 7315726437) (lf 1153014972222357512) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167521805) (lf 3473749) (lf 1062963868517138480) (lf 5167521805)) (node (lf 130854635749518) (lf 810731503863889944) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535523155985) (lf 8855446067257749012544) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 1153011673955860492) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233932) (lf 900827137522073616) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228341811) (lf 900822184887795740) (lf 4228341811) (lf 4228341811)) (node (lf 9003002017000365523092) (lf 950352989795991572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011597586640) (lf 8707601871202370748430) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 119309428072601) (lf 12886237248) (lf 119309428072601) (lf 119309428072601)) (node (lf 1663171) (lf 7527136360068471586846) (lf 1663171) (lf 1663171)) (node (lf 2056403) (lf 122609505796144) (lf 2056403) (lf 2056403)) (node (lf 137455329968348) (lf 1071950180540858410) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 13745036271621) (lf 3211559) (lf 882798990016774186) (lf 13745036271621)) (node (lf 15637880997) (lf 7527109330774125920272) (lf 15637880997) (lf 15637880997)) (node (lf 59928820162573) (lf 131956428636256) (lf 59928820162573) (lf 59928820162573)) (node (lf 1892455) (lf 8707745983091911983112) (lf 1892455) (lf 1892455))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 8560226100085774745656) (lf 9961376916589078724614)) (node (lf 1089973376486105250) (lf 7527136356769936703512) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 62128917192721) (lf 8855365009061525962828) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995278) (lf 801717702841729036) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 15944596496389) (lf 1144021517937393688) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227823600260169882) (lf 927851479636181020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 116011631378500) (lf 1728711) (lf 1728711)) (node (lf 13724918087123332661300) (lf 738678309751390228) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12550627475) (lf 17046683683) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182341) (lf 123157382692916) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832804045) (lf 1062972120357503038) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 882806692772347960) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 6567806592340562624548) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1080973874818842696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 8265060178308352278580) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709622460577) (lf 7674485120582419595272) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110511187370117) (lf 3375425) (lf 8707908131370195288106) (lf 110511187370117)) (node (lf 7315218469) (lf 9371954874934276915216) (lf 7315218469) (lf 7315218469)) (node (lf 121509793800333) (lf 8265096210403906191418) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642341) (lf 6789068428839538032652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600770206283894702214) (lf 3195253) (lf 1153052362060709992) (lf 7600770206283894702214)) (node (lf 101716973740181) (lf 918821190502694940) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085524113) (lf 950349690724188172) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 8707718963693170966540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087250813060) (lf 13087211548) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 140200686117051) (lf 123153356161052) (lf 140200686117051) (lf 140200686117051)) (node (lf 8120901657) (lf 1062972118612672548) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466033208) (lf 1044916484390125588) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 6789203550022498926628) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 810727101253779472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 7231862342004387381256) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3391821) (lf 140749836845104) (lf 11476787339)) (node (lf 16040419495) (lf 7084261376612771282968) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717255) (lf 7822338327135587500096) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742795) (lf 140748226920460) (lf 7315742795) (lf 7315742795))) (node (node (lf 79724190736521) (lf 3408255) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023605) (lf 1144013269854748700) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327135043605) (lf 1098994316951322636) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1153051256375050252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330428896601853558792) (lf 837768497676632116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197744801) (lf 131951999451166) (lf 141300197744801) (lf 141300197744801)) (node (lf 614427) (lf 1071979318270083114) (lf 614427) (lf 614427)) (node (lf 16846250171) (lf 1062939682751217700) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 1153051257985663012) (lf 9597689991)) (node (lf 1324114368157466630) (lf 8264952072126085890064) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 131955086458956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852564549) (lf 936823494652854280) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3490135) (lf 1062977062656868400) (lf 112709673787525)) (node (lf 62126769446929) (lf 116558433779736) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 9372026958916594040896) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 1153012773467504652) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 1144021517400522768) (lf 3422724115) (lf 3422724115)) (node (lf 105015911276715) (lf 1008908577555300380) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 1098994317488193556) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 828740400520232974) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 13691805772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 9371810767442782191646) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056347) (lf 129757338239024) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 104464342564912) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 1071950177184907306) (lf 9739988966106397196292)) (node (lf 127555698213028) (lf 7600923328666862616592) (lf 127555698213028) (lf 127555698213028)) (node (lf 100344827885064449117683724) (lf 17046683768) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274535) (lf 8781587002582412951560) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3178857) (lf 8560172060188781084734) (lf 87420906365067)) (node (lf 1482805) (lf 8855301930079440338968) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 1008922872817385556) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 936825693676109836) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509573) (lf 1597468) (lf 46731190509573) (lf 46731190509573)) (node (lf 483381) (lf 927853678659469340) (lf 483381) (lf 483381)) (node (lf 2023647) (lf 129756533358700) (lf 2023647) (lf 2023647)) (node (lf 16443547829) (lf 936836693356052500) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164980977407000588) (lf 878307492936286266) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 7084387492795500675124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778319) (lf 1071986467847127148) (lf 778319) (lf 778319)) (node (lf 141304358904001) (lf 140749837697080) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597579) (lf 3178761) (lf 8707628904894762926116) (lf 1597579)) (node (lf 123705863954585) (lf 112163273244748) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 9371900851529957670964) (lf 44535120437257) (lf 44535120437257)) (node (lf 8302034753247350751392) (lf 738678308946083848) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13490069641) (lf 3178821) (lf 1153051258388316202) (lf 13490069641)) (node (lf 3288637453) (lf 837753097467166744) (lf 3288637453) (lf 3288637453)) (node (lf 8117504253868195217548) (lf 8855446063959214129210) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960349040712) (lf 9002677717688710758412) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 1080950779503951900) (lf 134702322573461) (lf 134702322573461)) (node (lf 8265082710607389065360) (lf 1004396184787566604) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856913457) (lf 8707745985290935238668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910023) (lf 10603749406) (lf 1677910023) (lf 1677910023)) (node (lf 12819325087) (lf 98966650126366) (lf 12819325087) (lf 12819325087)) (node (lf 15101272265) (lf 116009885630506) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 6789203541226405904404) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3391763) (lf 9002839860469435924516) (lf 11074117765)) (node (lf 352291) (lf 900799095143366672) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 131954281152576) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 1071961172301299760) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 9371657641756916432920) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 7822347334334842257472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 6789140486433576091660) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (node (lf 1405189058732695604) (lf 13690830876) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 102762974708232082422267924) (lf 122606285078542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347177) (lf 87970460073998) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988168) (lf 864790088998453300) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140750441922720) (lf 7379535385880762466334) (lf 140750441922720) (lf 140750441922720)) (node (lf 1810643) (lf 116010422517808) (lf 1810643) (lf 1810643)) (node (lf 17248985325) (lf 91270202916902) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 1044926379994775590) (lf 10134610055)) (node (lf 15503515783) (lf 112159850332176) (lf 15503515783) (lf 15503515783)) (node (lf 15772278987) (lf 123159127523406) (lf 15772278987) (lf 15772278987)) (node (lf 15638241477) (lf 7674647250169005228040) (lf 15638241477) (lf 15638241477))) (node (node (lf 112159850864778) (lf 3318163) (lf 1071986461069115440) (lf 112159850864778)) (node (lf 11289920815357093109794) (lf 139648178307096) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 62127843418185) (lf 7822347338732888768584) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 7010528436916257636364) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 864774695634100248) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 918839882200645660) (lf 138001528610987) (lf 138001528610987)) (node (lf 581655) (lf 116009886548010) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1062927584633159694) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 15033983072) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115943859833552900) (lf 954849990474891294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321741) (lf 134155384815664) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985975) (lf 129753110380592) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9740205143287027277830) (lf 3162419) (lf 7010591503803715354666) (lf 9740205143287027277830)) (node (lf 127555698196616) (lf 7527172381168909221904) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306155323595) (lf 7822284280641524072506) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 720654015100207116) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3195245) (lf 8781713133058793504830) (lf 9731956871)) (node (lf 3557187621) (lf 8265042148516679974936) (lf 3557187621) (lf 3557187621)) (node (lf 132505178595529) (lf 1004379691844468744) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 1098955282677366796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83418980840616371454885892) (lf 107215269134364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362510365) (lf 112158239719452) (lf 4362510365) (lf 4362510365)) (node (lf 2023575) (lf 134154579869812) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 738671705970737172) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 918841539252813888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6912811079) (lf 7527136372163099492404) (lf 6912811079) (lf 6912811079)) (node (lf 1827023) (lf 720652915320127496) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 1071964474192019524) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p41424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182a900c603073e44a28ecd1d910b547fe3d887af0c9947f601e818f23f7006c07051f98a5e1ebc3b051f78c021ecc1d187eea3eb041425f51f38a5617bc2a551f18a56152a8f7c3e10a8d47b627d8459093d3fb67f683af1fad47ae0608148a3d314ac2a351e791d623a2739c6bb0e6639ca8f2c15f05d9218e43181baa3c710342c051e18bda1f2a8efc6e50e5d4776383870d0c99476e03a842691971c043f346f98bba149c0ce85910bf6232a37ac6f50df219328dbc5f9236d476649a88e0a36f182c470893510b624cc8db51d783d603dc10851bb8b16149c8dd51d591c2474e49a8932a3a3046c0fb51cf8f5a47362f986df0f9946fe0bc91bea397164430551c9881211228e3d15b0a7947162fd838703ce07fa465c53d119624c442e884711c607f40dc81230c11470e46591c1926222b2466c927119946fe2f291bd8a4e161429e915b224d46ee29e81bb2373232c4988846a36f07fc2b087d6a36b19fc3f348539262214a8d9c797236323a44758928a35f216c49a8896a35b216c49a885088c707c423185d8a2fb17f48be51a787fa109a8cfc5ef07c215228ccc33b0b2e06fa436c46122811a3e436892d103d1a36347868d0b0146360018e39053a395a8c2c03d01c1213649488eb109939d605880d89ce7196c3714e6d8d8202c414540e38176176206fc0df0016038a1a0c19103620d02733c003060e38e218fc24902be0c7c8c24e638bd2152a72fc5d9223e12140704e4184920c643ac82f09a170384684c4870936176248ec40b0891220e0af8881807a063a43fc40d0049210e1e3853707b920a632d82789033206448e481183e207bc012480f87260d92405c92f105120262f987ca900b2014003480783de0da212ac23d05bd001640480068007395c8cf91991cae090c151828f054a38247248e75007e02c4360825105160d348d58e6d00060f1c0028e79064e0c8c18e8e1b1cc6397c1d7824102ae0954720826705660ad415b8e731cce385c73b871f05ba21fc4408883100e202c408887b1126203c16c838f01ce03ac00342558482466416e8881101621bc12a40059cae0a9473a828f1c921b0412182a31c1200fc12880b105160d348d58e6d2332195c0028e6304c609bc18a83211c82111472f8e1b047a46343aa815705c621fc40389150ed9001605886c1235639b432b824305160d3401f825123320014403886d10fe342472f831b1c36469c12a8e4104ce342c73988f90f22210a12ac23d04aa094c33e80531cee0af470b4d0b9cae099c15b8e731cee1e44338871f0d393426120875505bd001672b83af1a1202c436091ab1cda195c1e38243007e0944145834d000646646858889113e0384233849b090e246c1ef8e1b0a661eb42ec815d032206c419e4003a332000400180050062386c193831b064239e472f8e630cae1d54171887f1102201c405891510de1dac3c88e7304ce094c72051ab807e126407051a9922e24bc47c519ba3360b628d3c5330a6e39b41fcc3cb09320fe248dc3c70cae14dc1ef484f8b36152a24ac4950906176240ec92d10fd205640e884e82ff1db40bf87d1902a246a3e4c7c90b861f42031c0630b0146961e583f8a34701942c04919878e0f7c3b688a5914a240c48c5181848646028bfc24322fd4686496886c91eb18bc40c88f4a3330bdc72b8243233209448cfc667054a39d28cec6bd0d7e17628cdc86d125a21ea8ccc03f1c120a8c72b5197848619ac3ac8251001a0bc28cac15705b9464e4088882a3230f2c023866d07e9463e3f18802a31b14cc29b8e6d23170f2c023866d07ed210e40589170edd205640a884290ef24b443b518990de461e4978880894b17cc25248a38b461122415c82b123e228a8c2c75905e5460e36580bd05154606335875905e60034128517f85da0bbc006863504a145f62f485990c3d095e11f805304ad45ee49a885aa2f319fc89751778cfe1ac28bac6650f8d45ce3ac831d0ef9112e027844aa2e309f413a86610d6145be05e85d8a2db159c2b280b50172176244cc3b1124a249c44c48b1922222c28b5c5fd0b3e145c30f51698bfa13dc22c84bea2cf17fc8a1442d887210b42c04d279a4e34a42c050f38eba092417a835706b202fa859d0b30e521c9c87950b3a1661c8c85a46c58d8a1c4a3adc5810bb21d6c32687b10f1545963db87b50c99458e898821922c307ac012444b8cee0962222c44b0ad211123f0c7e110051b1636286c30bb1457e2d181d6a2bb168c0ec515b91c6456649888caa2af07ac05f51558bca14ec0fb9153919a45464938854a29f17840fb8609229b214c49888e2a297113c23a514988c21312461c243048a09ea40dc81b1185451e1a3818b03ad156e2b0855b0fad45162ff840908b213d425f51438812130a8a0c409227f17f427e84bea27b1ecc3f5513b8bfa14242f5861ca2731eb43e7513788b2127289ac2bd06d544ce0df886390b624d442243678bf6079c3d2820103b71f5c43188eb127907460ed856d03a10d961b385d706c944c60d581e9043144be32e86b0a25b1b64370864ca2570e041b98b56a25307b410945a7868e075a2a8c5270aa2169c29e51278bea16142ee860a866b2b74620833517e544962ef84e508e9448e2fa84ef0b22183a890c5910c0d447e05780b30bb1447632386330086094288dc15f05e1) (ReplayFast.packedGroup 6 0x24bc4504869925e21a246dc92f11fd22e648888b89077244441d48a9924e22a245bc927124922ae49888aa82b324c40ac4895926222da43cc93110f116ee49a85ba88af225422b48d9912a241a46bc89511f9229e44a88a6918f237c463483191be20c2412c8df10492236481888c8c5f24b43174407925a101a402c92d1009224649688908c5f23bc31748d591e618ba459c8f10c5d16ee46d85ba915723742dd456391b2158a454c8d50ac520fe46b856288af22cc22b44079152101a40bc8ab080d056641f8158800f205c003480d901a001a983c78324db1e940f3926ca60b19dc12cc23d04b1181e2fa860683ff17ec0ff53038b2218262fa8608a3df166c2f791ee8fb717e43ed528f8be24a3a8dac6012369482e2fe920aa5bb168c96e514389fe450a94ac7a7252948d61169234a3cb09248f2522f8c0248ba919c5fd2465246e018891aa2e719ac8b95181863a46028cbc31d232d44f6300913ca29317fc8a44251848609421f8c3cb07e10fde1e583f68ec314bc3b041678a62059a311c5fd0c4518862fe86208c3f17f430f461d8bfa18722a7c52b0a9d152629585488a9b14ac2a64465879e11921f9c3cb07e50fd61e583f4897f17fc25f46258bfa1892209c3cd08250a2e123828a898317fc26044bd8bfe12f2261c5ff098513162ff84c48fdf18043f747e78c021f9a3f5c6010fd538e60018e3885e7092417942f584920bd2178c24905e10bb612482ec85df0924177511b8492446a10bc603042d08463018210a253180c89442138c06084a10ac60304291fa630087e88fdb18043f6490d8b3e24328fcc78723f139b61238e6ca307091c8c1513b8b3e44ea898c60322614c060d281d28433180c10c52ff83fa16dc25652fd8812140422451218b2217d40df920522414bee2868442a51f14ac3ba928ea36b1e248da52f98eea1dc437a52f78daa49428ebc60323ad4bd629b8ddc921b17f42f585090c3d22be48688ae917723ac45d521b8bfa486a8e0c3fd2296109c8e088b6a5e7470c21251cb8bea472a07bc0f701fa0092978c1a72461182e2fa860aa5df146404e81d30afa1122976c1bf109a1e6a975c4590bd613dc24e52e98bf606740ff52e78f561ea432652e589f61272971c927115d4b8690281b6a5bf1b6c96f489d8fe21e9c8e64859913a216294ec5ed25394b7e36a864ca5bb069c10d809d03a5450e3819142a54f1e9c95348cb8fe21e9c46552db8f4e0e9494a52d98bfa17b43fd8620926724d42fc89330fad48b62fe922c9197180446552d78bc21e940f2838d236f46dc2ab855503b54b560a2849ca5a7180437f87e70af6041c90f52d18b1e1e941c691b6a3eb180c204850123e948ae2ce922aa287180c8a152cf81ae00928a1c115228514ee293853aa59b180c2f685a1043e1882965c4e51e554b2622784788a8f151c8f783e70dc54b1e2f28173237546be2fd91aea58b15843cd52c38d764942960c3fd085149de2f39276921b249c48652bf845245aa95ec24306554aee0218190910b2214409c00711be204a957c7ad255d4ae62f081df241b17ec906522b8ef248aa95bc65b0c994ad60ce81ba8a9714ac2f8854aa56707c4958c45d0bb14abe1d09294a55b1e4c955c7630f9d4aa629381690a794a9e1c29294a54b15f40e952a39f3a072485b52a19162212a41ec89d107922f649a88bca53f19fc38941c1806a03620dbc1c10aae06da94ec7fb24994a563009294a537142c25252998a4e16240bc87690bca14f28f7c52b23dd4a5e06684cf0261467e295919ea52b1fc438087ea921f244448752938be61b7c3e352918be61f1a947c3e70a8d213e29585f10ef2213a91fc58b247d48ae29585f124554a3601c8330a5171bac39752898be61f32943c4ff22cd4a1636f92838be61f3a940c52b245549b61c681db8bf2076a8a8c59724d921260dc85e7019a21248a881f6a4ff49843cb527d831a0614012527b8d3610a293cc5f10f9d49de06681f6a4eb1ff41de52738ec61f22938c4590bb149be36787cea367163c8938769236549b60dd884d0f2d49ae2f28173033a46ea90ed21d0f25076e0ed81fea48f18043fa9246a4d3170c2e28368a4cf03fc0a851af83fe46bc1d8526581ca47aa931c09d22b948d62fe8801246949868ac8922a4bf023c0418024a4bb1ff41e1525b8ed21e5a92cc52707a614e292bc03501b949563839250a38f149c2ee91270ed2471a929c3fd11a724d44698562a4a31e1c3c4864c8a9716742a5524f8ec61e5a926c5fd0a2a167c30e524b9276230648888c0a4931b7c28984a0a48f1e9c3f4524580ea06fa921c779248317c43e5523f82e606ea91ec345078548ee1cb83bea473163c2f0860aa46f1bac39552358a36188a89ad13523ed48ce3ff922ca463180c1d19128a45f1fcc916c5ed0c4148ae0c5854aa453164c913c69b0f35181e2c684e90c0d489629785d8a44701d48c65221a23e009290fc507098548762ae8428a43717ac287861ca4331b543d587c6a427180c909521783d2009290ac58d09d61822909c3952251472e2f091caa423040c11c520f8b8a175c3e74e638a56398a906d1cb033a23b40ff8865913a2192905c5eb0a22187a904c3112075481e2f08591239606ec902c8e52407249c42448e98bda226e3d687ca90b7225c44d893511d6216c47481ff0b5a)) (q (ReplayFast.packedGroup 6 0x474c2f2852703ca1e940fb85bb0faa00bc054846908ad1b9e05b802488af1bac3738456a8d7196c3e45469822a1312a33c1bf11ea01ac003514da29a472aa32c5030e061d32a31c5c10c39518619c91b2a8bf480c0dc545d80764692a2dc3cf0bb1516620b8798a8af235c003545587260ef2a29c5dd0c1151462bf8218a89f0e6c92351b783ce0e343d291b6a89b00fc128544b8f061e5aa24c0990049511e35386ad0c99511612d8274a8871f34331924725861faaa20c6630ef950fe35d864ca87b1ab41f18440a8771ecc1b454398d8e1932a1bc5b708f150d6143836aa86703b4097543181da07f29ddc1e727751c2e86585371f391c1638587050c9950be33283f4a85b1a6c2c987830bf2113c1fe86eb095622fc460940d127616c43ea542b83be07faa14c4130b014cfe29c933f08f522ee45d893ca84f14e4930d2610f254e1e45f8939270d503645b92e311521e6c214819906665032a12c83f1251508e4548938a7b34f640fe54218822044c8b4541f8cd20fc297cc7a70be216748f892f90fce15fc97b81d303aa50761398746a83711742515419a29a182aa0bc6df0db60fd2a0ac0ad01b1504e45b8796a8231ecc3f7540f8af61122a06c06903b1502e341912ea8131e9c3e75407881212f2a02c5b508f14bde36d92f6a80715ac2bf81d2a80301041f953ff8baa12829fec0410cd20fda9fdc3fd243d4fe62ee858509ba0f4c99d53f7820200929a1d3430a794fd61fb866509414fce10c93f18212043c01253ef89f211649a4445188a61144409513789f244da479c70311e54d6e20e869308424d6a9f6c25b00cd4fae8ec8608a7d3026c0e853e7813607629f2c5690afa075a22bc457000d477e072812123be13129f1c19903f94f8633691a4a7bf15fc0ec53dd9182239a9edc1a703b14f662af84aca7af132c90f53d587a2111a9e9c2b7050a09d41268024a7a31bac25884af0abe16dc0fe53cf881214829e6c6bb0dc54f2e02d8276a7930f443b191e8a78f481490a53c58af613129e1c0cd272543ce1f090f2a7830e140ff527fa4fe14f29dfc783277b1b943ea53bb871a4ba29dcc7630a794ede02083f4a76b1c0c25e53b38956492c3ea53b18ac24482493c3fd01da4ec449351b9a37214f29d8d2e308514ebe9718426a6db16543b1854f07a210ac9b68426a75b174c25153ab833a165c22780ed03fa217c43088b7240623040dd84ad02d2157492791f0a753015c05153978f064e5a9d3c015031d4e961d293a38f661fa29d0c8c110c1478e02f91e2a73f4b9c2ec539d89260372954c76325514e6e19c81bb273315843cb53978dd61f529cac5d30942127402083f6a51b00dc94653938bce214c44a81f70b6e11d29c8c03d01b14e3e22d864ca71b4a643b4927ea71744b422d849ca71344b43e7538789564e162da87d4a70707fc9c0c5b90fad4dfe142836aa6fb02641f48442925b1664496537b8f061f529bcc3630bb14dde0f68218a6eb00dc05153738036063a9b8c7110981470e8e18538924f217c45f8926a6df0fec8b4536d8abe1e440df536b8abe109a9b4c03501ba4d9e00980a2a6cb1e949b1c7830fad4d8620484bea6bf117424f535d87fa12b29adc00304fd4d6649880a2a6af15b410c535588b617629a9c09f0d5e054c0a8844500824d4605680e0a69f041c260534d820e05429a5c19d03be07f29a4c70309814d1e8ad8538a68b178430581df11c245ec0fe51ada35a07f29a1d15911c6182a9a0c3d30a7611cc99fc8b9119d4cf62ee876926454cee29d91592673238c30452f38bc60f4c979853a903712ac395881b122549ee1fe927aa66f06ac01253358baa1312999c8a9083214ea998c06903714cbe33483f4a65b0304072814aa657116425e532987fa113c25653278b6e12b2992c0e503f94c8e304915b0a794c860d58166a63f153c8c8833091ab1b3c3e448139026235298ec78d0ac54c6e32f83f4a6331c5c25553178b3647c298ad203116e165c962923ea37346e40dc53138162038297fd2ff0f254c4634d842aa5a322dc96892ef07a21d8c2a7530f8d8e0a2a986c0470cda0942985c7a70fd14c268d882e2a5ff157421252ef8d361e72968d2e3116e1a6c212855d0f3548ee3d387e6a4734be43f3521f889e12aa90ac5e12605481e8f491f1031a0fd28dec459097d465623f85d8a2c71bac25551558cbe0fc28a7c24f049a46928a3c005104143ce2048440926b48148e54931806e00ec2a4405d80ba1602497c40b0c9924b62f4861c924f17dc97f45478a56151a492c5f5240d216e2fa885a9233195c48c491f8c06458a48bc52722a924462fa914e920f168c977490383ce4b4247fc5dd237923f600d90f286cf0e341b348f38bfe487a478c5f5242923be3fa923a91d717d491c48df84824652307c59d228d08062fd820084a708f412942e38bea183a170c24105c10b7e12082de85bb0904171428384820b7211fc23f05050f6e1e383da87bb0f1c1ee43d9878e0f621efc3c707bd14fe293853e895b17dc256453d8a4e14f229cc5270a7118362fa860c8faf17e43eb41fd8bf607f2101c5fb04051f662fc87d88fab17e43ea47dd8bf21f72259c5f7096512c62fb84b0895717dc25544af8bee12ba125c23b049520fe475883e901b247c40648b3925e22ca002c92f0009237649789169143) (q (ReplayFast.packedGroup 6 0x544e07c80ff0049544604880850049543e01f9490a78f4f1c91f550d8fd2495692a87eaaa174c3413c55098b22182aa4fc09f02a102a6a4f8349068602a456055078442538aa82c2312a071ff4a7854d18442534299cc3d30bba452c44a9338aa031abc3a654dd9fa60d4c7e154c58ba61272a58c39503da0da229fc1510292123428c9400815314fca4f834301522fbaa3bc1ed042951b62b6857d088d02a6a4f834301522fca9a1c8e5242902a61a1949f17da16442fa949f298a0d0c19985dd26861d8c4d78b2302e654045cf947717ea1e0ca3c91cb0332066c0cf88e111c62394429915924064c5429d81b70d2610841e8806917ce1114a3683b90ffa484c5f880a917c551b67be82211f3a1f24528812728da3a842498be8a8ef0ccca808b9f02e626c44da85dd0b221fd43d3839d29ba1fac2b5857b0efe51dc45b9203119a06dc29d806907a2540c97b86bb17e24944a58865b088d540e3fa87c8aa030674a3c54ff8822040425f46ed8f461bb43ea54fd813e110a9a1d34302e6527ca7ac34316454d0e2ee85912685531e26b8b40a93f53d4a4f83490a7e5164a7e94c70ed217740ba853d22b2248c46888152735531e1a48383153952fe321877c9f5f027ca5f4f759eea0c04a634f759eea0c3c7d754fd87062d0aa7dc7fd239953e615e8218a9eb0e0c5a454f383d206ac10954ef8bba4d0aa70c51902a54c860f49320a9b70e5410a549f870614fc5a24ca586f23292a36c5850bca139406686091222238c2db889522b211e446a853ca8830324a36538d904a23ea99bc8e3239546ee0f485d8983b132c559c44f095d14fe1a48343066630741d983b9044a4cdca20853f2376536c5598bb31776165c0b887690bca527a8ddd4db266e46ec2cb819d02e206ec422884722f6456494c8c6d294217b49dd8c2b11361d8c8a851bba9322b5c2c4938c8a7f51041998343069230741dc9337044a538458785fb16862a745a585890ed205d4a738783237614fc2f18b3d22762cfaa20c34328822c8aa75c7ad06d151061a1834928822b02a74c5d30fd551061a18c1d044a533ca208beca9c30d0c60e83b30772536e2f69340a9ab07bc17854cf833a2e7aa20c1730bca0ccc1a18349183a0ee499b8597044a06ec422884722f6214c5cf8343298a30741dc822d03be07f40fb8a51023a3e7299bcbf3044a4cdc2f68b4915ba51043d6837918615106a4987cb0ec631ac2f291baa683491c3d387870f9651043e65337a66e2e440ba8aaea66f05c40bc8b0a983b1ffc60e527f835a4cda60ed27f183a2d228b1c4df089e0ff48b1531989be113c98c9340983b0d0c1a494c524fe2b74a6794db1839534e0818214a99f0d24a62927f29aa2b72a65c5eb2995513e1bc8bc8a4ff0d2419994d329c253bca6794e924fe48cc2b5944ea4ff05e42f2876924fd53a61bc8ae6a4ff162493f54cf8ffe53cca708349068653a458494eb15fa1a6c2f694cf113553a6a7794d302f217942c4834929c253d419994e924ff526493f54f78a0a188aa7ac76311d153ce40094f187260efaa77d4e106922a72a76d2130ada48caa75c59f246553a63d983970fd215ac91954e1a9c22d0ca6294d30ffe05d47be54e7833a2c3aa72c7831695538e1cc8103042d5096a12879aa9c3534ca6287ff29b52eb634d8baca9bf167c28b8448a9bb0e743f454db82e23df2a6cc399042d494e2fb9252a91717aca4554d78a2e027c2cf8448a9a70d0c59187ff29a653141a48343158253560b98f7ca9a70d0c5f654d1872a0efaa67d4b9201553360ef92e8a997144431154c98c861b8a99fc5e307a64cfaa63c2ff1edd53161a483430325530e16a8fe4a9830af43f754bf8d5e146422254bd8ada1882a5dd4bb053a0a541548ed8a97752ec75d8299202952ee14782a31d71056e0ad81aea973482435894b78c7a1df2a5aceff053241e2a59c043295f19ac12854ad813e1112a2cc58f295914fe293853f119223448ac88d3102a248c0de841b0f31218e0ce886325d1154602291a48a7f149c2a8853f295e06f4422881511a624aca2c54af88321084a5754b18f2e1e6c3b4869b17cd52be46989210f3152b62c48597160d10c621e84310b0152ae34186810b01529ea5384bea953177429e4cf79616164467b54a7858a12f2a52c66b0ef9523e38784c0a8d7225423c52098cba51aa876c295053a41ea82dd05b0606482282dd0ed20b53fa6a478fe8a8f751ec304548f8606523aa48c66704a13fa6a488fe8a9470f4c29d54a18f0631b2a4fc78324fd52763cb949ba3621822a4cc78315bd525e3c18c70a92b165c45b92030f3615840dd5493833a2ee2a48c2ff1f71523e1888faea91b140c31150ed85fe43b2a45c50f0c4552262b68212a90f10848004e119cfe38440938f3ea90b13bc30654838b1e2442a40c5e103be0a8c0fb545da8ba1102a3fc17112491bd63f487eb0f0e4bdc37a947d8eee1f229cad29d0bda143c36f9395239944de36f9136a8f724cc470515ba2b64a620cbc5f30dbe12720c9c197001a064aa3cc173124951de4729126a8eb0e1419983bca8e7144c0a654438f4e0e5ca21889aa8e3002c05151d1833a077c2c581730bca46e429e88c911a245ec42c91d103f923563b188d4a8df05c419c8924a8db0334061846987b6001e453800688af00fc06c40a9878e) (ReplayFast.packedGroup 6 0x55b63fa87a70fd61f3435d82470516007caaf556b869e55ac14e82a91de555ae76082a3204d26e6ab482db11de26e44e4955ea75713dc30e49b9aad20b6c47789b9070625ea4dcd3ab1372557aab1c22b246529beab180d1019629baab4c7f52acf17c4ab055659d4a0a5475155639476033c5a84a5f81a2032c52f556181520ef2aafd2470ad61fd43d387eb26821f348ba92c291df491c2b587f50f4e1fac1b29269048e1b1c9a09443299e0f2c2a488ef03920ef2aaed2470ae215ac3d387f50c02037c2f994f52681556e058930eaab34fac0fe55578d76199ca338250a99f15ac3d385f122ea533aa99d11f272145d62f8877522ea47a21aad0a3215a0d5483554cfa99e007ca995553a06a3b3c1539056a937526c3cd555181120092a67c5f10f4e49443ba94cf0f8d54ce2b594672912494400c9272a9eb447ca8e80d8a99f15aca9d91e90cca5226010802324a1519e007801124a14ec62f485990c411a06340878aa6d71f4ca4c8adca4e7063c01283cb0a9143ce2c7860a80db0d0c1a48ac100da53d24d8c5df0c111ade1ce80f68ce7177c271860880db0d0c4d8806d14a1193e2f8854e897717c42a444539c820da2215c041015a036a036c42b2a66472c4729203116e238c44a85e10976164403680a90a660d0c1998bf3135e26cc5cf90f324e62fa4066936b02d205ac0b793b107a2449423d86b708a61b3c32787630ce60ed42f887cf23e2175ca4453b18a6617848e588e311ca26bc4d9927317d24dac0b488b70be24ec29b5c0cd10a6519c9e15273a396239490192e3116e17842c8936aa1e7131c27784e509d613645f88be917ce43cc5f544bb80da10aca9980a906860ccc1d983b917e62e7c1108a51164649cc26384ef09ca13ac26c8bf117d22f9c5f586af0e9a166c1f0844109764512939d1cb11ca480c97188b70bc216449398be926d717bc9b593b102d206ec0db856100ea1e5c5f3876323dd4dae2c883d107c22f9c03a936b22414ec62c885490a9e166c3b18be70f2e01d49d85273a39623b441e88e5116e238c42985e1136626bc2c88533019a19cc1e8946702d249cc3b187970efe1e0c9858bf4a8cf480c0dd81f7292a06dc0cd819f03c6194c0378075299d49ce2a7854d0b8a15b42cd821917ce039403a95308ce703348e588e5240622dc47188950bc226cc4d785912786449423d816b02de1adc22986cf24e6193e3ce87970c9e1584339878128cd552e3d685d8aa9317c405454e3856a09e2a67c00707b94956122824304f1493e021854ea4731a4ca36519f8086011c2a449b1a33e01b40548343136a26c45cf839d29c5467e21595330b2201b4054834306662fcc5cf8b2317ea472c3c188e5116e1e5c3b195070ada066449281690be247c243ec7cd24721f2a039c50b0dbe1d3a036d54b2a9207e4215953301520d241a183331582533c0368be700e6467c5f4407397ce177c2cd83330be24a3c0398bf507361e9c4d889b524aa491a039c58f0f0646dc3058be311ca226c45b924e80db0d0c59180a9068601b45f485ef085654cc1a48ac12a9655242c783332396239445b89b1136a0dec5f1889b28861d8ca258bf480db10aca99834906862b040fc94cf136626bcaa595490b1e02a419983a90bbe1374305912111c6239403a807300da22549018a5103765544aa98b2302d60efc0fa955505b20a9443e847908a62032aaad0d5028a3c02aa9c38525722c8aaa8c1f9299e163c2ef860b11ca480c0dd816909ba4c24968877f0f06170c5fa8b230fd2553e1c292b8aa9710aca99954906860cccaa5954f17ce4c243c187f517e9553e1a181f906922b04a6783b5085654ccaa480a90666467caa78be8a33f166c8cf8169124a2c8aaa7c59b03f2533c2c785df0c16239445b9203037605a42f891f10ec61e5c3bf8783248e2fd2984c58f09d24c24913554d921e1cb2a35d46b11c5552e1a187fd17e155261a18bf2aa8b1a9437e874ca1e71abc2cd90f288570d0c5f99545044a0d0c5cf83430856077c591442b815217a42cc954b02d215241e89545077208b4112834906860ccc21553ab8492091c1b289b6a49b2184460885f0bf65522215c92d098e16642f48ac1164629442cb94cf08562fc4926921b0a062f9c5f48beb00ea03342f391c0885724b426385990bd210ac5f3913b09fa2fa49d58bea8857165c34d8075037e4a84215554b815255141dc892d045a08941a4834306662b045918b9f14a2533c0dd81df108a211c8bd885303fa49dc0768be909ee2faaaa4c0ed07fa22a42d784ac8377165c0dd55478b6a12aaaa2c0a92a87166491948bb889e1bac23c88bb0fa955062cc85e92a7747a4a9d91f0aa7f07b4118553da3e247a40af953b808a063aa9cc5c30b8a0daaa71c22129c554de28c86af089154d612e8690a9c7538c07b553386862fbaa98c0cd09c204baa97c5232a4e1482a96d1312a5a086448f85d5082212faa96c57d035a12fca95c461004954a626184c10afa175410c55278b36467aa92c4e7019a3bdaa91c6bf08c954862cd8448aa3f18ec35855178ad647c2a71c3990206538c10a95170ada1714a8ec03d00821522a8dc08501fe052207bd4f301ed48e63d392f72471546612d82c681ef03dc8b0d4f3042e08540d69160aa2f53cca718103035a08540a481eb01220092a8ad2510fd9)))) (q (q (ReplayFast.packedGroup 6 0x2b4165825d25bd351e6b685c90b960db417282491b0a35246a39609028204e413f96191bdd351e2ff86030032351c09c81169a8f17fc6a355f7898e37946c28ded1ada35242ff85cb0b92171c2de873f0d561a943e787732bfa0db4afb82490c9a007c00883cb093a037409c8d46abfb36146f685c90b7a379439f87cf0ee61a9435596071ada17fc1238287057219346a3cd47094e27626f2cd852bfa37b26c2c3a90bfa0d1c30182331ada35242e585c90c0216f46c288031bca1f3c36f961f007e0c5407080b106d9587e2fe83a9068e5876301961b8466356e6b2829d1ab537962fe83a9068e180c1198d8506461efc6f2444b847a112ab0cc5750af24fb2b0bc5cb0af20b940b355f3853a373a6f2d5f31bc9583e6f1829d1b3557ce152829d1b2d579e123828b0c8a0092af1c00f01c135b61d486030c020e9c6b64def807e00926f3cdcf075e379a6f2c5c90b7a375c3e782ab2bcd35b66f283a92ba235b26f2c3a90bfa180caea96069b870a941478dc290d721ac1254dc39bde39b46d44d49ac1e35ac6e1960f2bc60ea46a395f32b6e37942e585c91a920c6cb0b4d49abe60afc13a4d479a920ebc6a34dc3ac1e370a16ec81d05b9585e3008603074e585615c836c9a335854691829d1a31585615482a31b1d584e2ba85770af2159cae88d279a4e58461518dc6abc7578cb07cd150752575aaf1d5e31bd958261d495b2ac0b079c97453398b264ce2af1cd152c0e03941d495e32b6617f430196052b6618042fe9608ab6f17f42bc86030ace56dab04c14d0e86200aaf1c3a92c125724ad995e30e8a09c40a655e3ab9256cc30085fd0af2180c2b39601063a0c9c1d382332c16578ab04c3a92b9256ccb04960dab6617f43019604ac1717242e582bb06d958260a6874504fd581e6e18de59b8e0ebc6f25605813608ca435c82510d5580e31d86e2ac0317242de87ceabff0c8c3e555fd8752572268acd152bf70a8c6b255f9858e1a2c38955f78b92171c37b86ccabeb072411955f3827a56caaf8c7392b91098631f82610049016e02d8057059557be5e983d317995746ae886010c0657b65d595eb988657a61c68c22a5db067497655e78646363aaf2c31506d1578e3a4814703ad5786026807aabbb02dcaee55df8b7a159c18d831d23e157762ff8603056a09d409e95aeabb7046411855d98f7e0caaae0c2772b820b3a6e1c3ad0756370aaebc5fd0c0657561a38232a7cf0d1c9f355d18c065744ae9c38b07122ea2ae8c6010c0630cc1c38bba9bdb37b41d78de29ad735941d78d6a9bd7376c1d78deaa36f17748db55cf8c02180c1d355cd809e56faae5c04f04b1572630085fd1005571e2ff8603015a04dcad755c58e3e19c434f55c380a656faae0c67f0bfe180435d87330e2556fe33e8258ab7b02b408b55bb80a64c12adcc1df0bc207daadbc1d7046556d647094538b0a514aad9c5fd0c0608d2ad8c8d710e956be02b8116ab5b168431055aba2620edc108482b805e0f6c41580d280cb019403084beab531ff4ab355a7a3220fd401d827eab4b10dc8c8491b8056107c48d95a380f6568645388269f3f56847cf830f206d568618082ff1f05534e1cc94d2ab3f1684114920aab3b0ff426884aca9a70884a69559b844e0eeaaccc75905e1338e6718cdd09a233ba66cc4e319b1565e26684d319b5336626b84e919b1338e26584dd19c51bee37d840f0979455e0859156a73f17cc9cf5433899e50caacac53d22a649da99fc587267d564e2c684d10c1156460ae80b50049563e2c682e2ab1b135c375958d0faa15542ae860927bb4f74255558d927624f446091e70956154c304558b8b3a023c0c481d2a1e31d5412a50efa1e242c439290eeaacf1b04aafc6670dc54d068068fe10e4a4022939c03f01c1491e4c9869b130123be0a08147093d0b6e3fa956705b6557c92383cb0c8a15ac3fa927311de4d02939d2730fea0d141de527385b6557c0088023003e0064923856b0f4e1fd4ac5924324e5562e3fa94cf268121662cb85e502e614f4468885903ee032c4a4554d8b1e5534171555d921e239aaa6d54d11cd3af62f885f323490b6eac5824704920d941218021001e0b6c92385710fea1e9c3008ebd2b1a55743e6558d801e00742f980e0ab17091c124824305b63af4ac4c00f003a0362aafc7f5077a557c05455858af615acac255878cca19a43e45585888e11040a38520a673137499c4ecf9d9e40d41548f00ab0740cc1548efe9d9f0a741518eceab0319ac191877caaff55fc147829d203955fe816829520e555f6abe8ef9053a3b1aabec2a9054640b2aafc7a70fea17c4921955ea02f17cc37087cc9d7b3af414a82a91db53af680b82991d7955eeabd902305523bb2abdc299052a3b3aabcc299052a3b12abbcee30552406aabac33102be0bd2ab9c219046155c60c8832eaadf002c00d8190aadb002400a8190aad7007c00880e0aad307cc2ec5027a0da0a5481342db85b60bdc3fa955780da0ef2820d557053a0a948205557a04e0aac85e54cf86860ef2991c585264545d641e88ec9373087410948ef8a92491c3fa83bf077a0724a6742db85b6491c2b8856b0fea1e9c3f5860111de55a49a087cd22ea1aecaab9467291255b44dc955d877e52ec110911f03e6342a4dcd2470fea1e9c3f589b92ad21f34aab955d2ad5) (q (ReplayFast.packedGroup 6 0x59a62ef9508accf2b6c19c8bf0a5571b3c95556659262074ab31c33706762b1ab30c19d24d9574e34d940ca80b0e1c61950efaba643bc5e551c98b3e13f48e44933833a1e0c499890ba2f6474cb3047d79212242c8e988950fae46be2d5940492670cec2cb8921108a1e5c18981ba912f1e0c1c583b1235e225c2dc8932acc30e2cb2fd3630b724ba2b2ed0b10c3642dab2dd17b23a608042dc9362acb3165c19d879aa5db165c9765657acae1a6c61f56578b26178c1e98769284d4c2e3f9930aacab40bc14a90749eab1e0c6214f4f9e9e0a547aa5653a1021e4484e5651851618cc128564f879a14b42c0564d8da21cb2b25d64b09962dba980c59d03064c028a7d14f04fd592e26484dd17095926208851cac8b0b94b2256479dfe14dc7495645834a059ab21d02905564322b20c1a900cd58fe07f963d881a4fb2952c569254958ee2068066a1df0e1c877525b8b4602840e951c38b12496a547c4e709c61334547498b9312262c012497592ee25d40124081a386109203fc07f000202023cac7950aaa1e72b1cc703280d48e61e89238ac6f0d1c9f4563586620ca43ac82f4ac6704348a4499d933a268401256318352022c0e9562f81420d1c0e8562d873e51daa5ec215042e1714a5e562b820e4d862809360ac531c0c8b356278f061e9437593b2ac4b1e1c17855ab87fa206a1c4c3891695565e2b4861ea947041c38884c2a93f1464a4f54438bc6528a877c389177542ce85990eea72b1fec9ca53ab8fea510a913c58d244d4cf62c7933ca5e7161c97952ef8b1a4bba130c24504c1338e66c8ce2a6fb135cacb50f185fa43c2991c5dd264533de0d595aa8a53516467b44078b364df20acc52902b10f261e48406902f0f2440b51578bd64eaa4dcc1a7137111862309156a4e702c493956238b0a177499d5613834e584a6e3c5991b8d558e2d09562a9670c9ca59528f8b364a3ab10c7a507124d8ab0fc7ad2485587617391f8aa57130c26084112a55586e30384e92c33239c4878730ac270874909561189a20ff4255560d8afa15b4357873d08914c66272847b2632514ab05c1ed0c061eb42f985d8ac1307b41085607889e56727f6cfed07560eb47ea560187360b6aafec1070a3953f61e583cd0b3653f2afbd093051e433aaf9c393077522ee26688baabe316642f491e8abbb0f3c1e68505020e12faaebc0d112a148364a1898b130a2604067933ea21314349065107a20e433438d9108abab03940348148aba3175c3e65579a8da4572abbd5792aed573e1c687d72b8f15840ff55c18022007c06c80e12b6f144c0cb55b386ba1762a35c7ad0f9951861e5816902e215242ce8964832f0f2c1e78196a7cf177c265844f28d6514a98cc8b911cd48361e583cd013a47662d18442a3570f2c1e785f30dbe128a6f7c9ff07a628020ddc33b037522be26992c1115e1cc26f6c78328c1379e07d8461097d375e1fe85e70b2a0f4c0b9853b25e6232445e93189b8f17a42a446c38cfe1b0c3264d978b4248ba6c9c3430775363e30691d904013626446833c9ae316ac2dc920c9ad30fdc24e4d4d9ae234fc68c8d471af235cc1de87bf1a9a0f2c0088d471a3235e473685c90b9634fc6b9836905ca35c405885bd0ace0cc48f481912b3603626a6cd791a3202c46a38d711a7e35cc1dd95dd2b820adc12d8e6d0b92172c1b482e705ca1b041238d4d1ad135e66bc828f053a36226bccd8f052a36826b9c3931cd935c61a18d3e9a9b172c2e480352b8e0b34058802505160b941b44d479a8e0a741558dd69a8f363c1528d969a7f34fc6a38d1887f3010433283f89a8f34fc6ad8d731a7e35346a38d712c1a35e26c8ca79197213846564d798af2159cad981d89ae317f430182371ab535a613f82750d0a096c32680250cba00f41984d4d8c02180c1d395d11ae1351e6a38d3f1ae636446bc8d4d04920b946b489d1004935a669f8d930136351c69f8d9301aa35cc2bc856703b205146b48d489b2717f4b0e4d918bfa15e43018567007a02440eb961a9b03097413a4d799ae634fc04294449a9b35cc69f8d4d1bda0acc13a8d790282356a6bccd3f2b66356a6b9cd3f2bae356a6b8cd91053a371a6b4c5ff0bfa30e461e84cb186d3526af98d929a7f17f43018d3f2baa35226aec6fd0dee19326a4cd3f1a925834adb4d49863635246a6c5cb0b920db46f795cf2ba2379c6d44d49864e35246a6828b0d8258026a6c6010c0602c41d396129a5358446944d49864e580418d85c90b960da4b058577064e1d8412782431a8e15d430085fd0b7a1b0415989d10c9a1a443528d489a7f0bdc6b28d15051e0a946b08d791cda0d346a6831b064e35a46f68d8105660aec15c87551aba35f469f82552312570a6a6cd651a8e0a946bc8d15051e358405891ab1ae217fc2de85670a9249cc2498d731a9a0c746f682bb057235f469f84a7187135366a38d4d1b0214dc61d4ded8b9617241b48dec9bdf172c2e486010c060db41d38dedaba2370e6e18dc69bd70a946bc4dbd852a36f26f3c2991a51361618d83689ad715e42b393e69a93200c3e54d479b0a35ac6c296071bda35241d49609028205146f38d471bd657c46f2c2c104f935b6124824706d9351e6c29607075257dc6a382b32c1a09f26a3cde50dca131cafb87491ada35242e585c906da09241738d47003e) (ReplayFast.packedGroup 6 0x2d3e57e9663033a4a9c59e4afd95fa5dfc56a819d06762d3ca3c8b3c969f5df4b9f833b033a2cf40ef88eb2572249447088e5070a05a48bd920303fa06fc0728069169e200cb0f8ce6969f31243d687790be2153c89c91f10cca15ac3f78b4f091612640a54b4f87965874ba083f495fb5dfc57e8b4f15fe2dcc19d819d03be48fc0b9884510c6242c1c2929519d52d3e56a912711ca480c470917b033a0cecb9f923f238a2d3c9578b7495fb2bf46258b3d2cc65dec1bf8ac6aef70674953d47f17cd2bf657e838116e52bf6bbd8afd2e7e339c5b892a725715deebbd97812efb5df41ba8c24af0317c43bc91390e86587abbdd77f2ef623ac47088e522f6480cbc0833b15a95e060ef8ad52d3f0674b4f577b8be21de4bbd86df22725df2bbfc58f0b2e2bfabbec373169d5dee5b68aa32e7e2dd43f887a725a6592c80248f3820e23cabb6d76d27f15de60b480c12b715dde034816903a15dd60fa8eb6aee753fc408577181f20542bb7c3fd0992109abb6c1692c6d4f8e9808024a54303949f141bd837a4a849605333acbe4ba442288c910be4ccc0dc576b807a0642bb4c5e703be2114423917b10a607f40fb80e50182053a93dc57b0ad61abcb7451bdaa4e0c948f74c9589f646f2646c14f0292131c27d850d00d230e493d8c34990f321c27484d11929321e64384d719195d9e04d8152aecb544c0a45133833a44cc0fe5763812205228a7c09f0d5e453c7d7576189ba11cabafc19d18f64c1c65e575d829e054c07c975b80ae0092bacc3471fd959160f79644a7eb4fd424f5757812a061c0e85755891a5002ba9c51122f94dfe9bf8024aea3144c252574f850e0d92ba6c4eb02695a7e0fe81bf01ca5a7a3bdc77b07d70fac2a7574b89fa3182958c9e313ce4ac4b3e528ba5162c0aba4d11f08c95d1ea8e80daae8b0fa4498951d233e01229fdc4c927f55d0e40e88deae83003c8ee573f8b1e0e2c3c1819d121635c4b98c8e12e62076ab9ec56f0bb150962c9869b07fa149ca12573b8676218aacbc5eb09ee565c99552b190224ac2b9cc5a10c3d5cde1f595f0a75f4ebc47257358c9a1b5cb99c45b050e1b32b98c5ad0c154f761fe84d127b952762c7949ca733155c9cc53d587f64f5297fc4df25fd5cbe19b833b15815cb6a168cbeae570e1c5f1572987a65c9297fc5e307a61a6c97f5727889e5c3ab92c5890bc614e29e9c7b3074250449e9836aaceb59d42ec57239e02397408d8f62a8270ccca0943f18cca0fc297fc59325fd5c863bb87730c995c7e3b186cf227146d68da86b0ae07102427e859f2392110433497030f9d509e2c49426ae3b0c2c3c9571b85a65932b8cc6930ec61e4ab88d71115e54bfe29c88cf22b222c449192fe913322643cb56758f6659d4b8bc36b2e2b1b2c2325713899e452ab88c3d311555c3e26784ac86cf1e0c1b34e638b32398ab86c59f081213f4221487f879a21fab85c41b11515c2619c8be4ae0f1eb41b582870dc5476e27091daae0b1664a8e96c2a8bb0d2c7fb51c989fa10242cf945d23915c0e332865b08814f2640588208f3b22dc971879d279210929c0c33b0b2e1e0c1c59380a2ab139c0678ffb8da211e2455cffb22aa400a2acc55911555c067048e0f0c3637fab7fc59700ea1a6c0df884d0f295bf63578748adf7330c34d8ca8adf3196c35856f7871631c2b7ac38718595a1e3d387f12d0e232ab79c7770ee64772b78c09f0299597e8bd91d32cbd5bbe3ba86db0f9d5bb62809166add74c1c66956e9813e1122b73d6e719020e2c65156e7870e0e3466956e5861e40fa345c68b04f9593e31f86490f16593a31cc6390c821ac2b71c6370c7e1ac2b70d4ab0d615b7e2da8474a9c30274a7056dd81520f0ab6dd1d30fb55b6621b843504fe4f8602393e0adaf0fcc1f891910076197c13f56d5ab0e0fc2b69c6d10e614e063cb892122f6474c9c092e8ada3093419856cf8a024d32b66c09f04f938be0da8e2ead97010ca485575aaea0caab64c6390c8e1b8ab63d3cb011a09fab62c75d0f155b0e2cc8e63265e371ab60c6d105aa033c77d56bf8f7e3bfaa64c63529915af614e9056ad771b04145447b84fe511cb58447788ee16a423d56b9a3a64d8ab5bcc2d071a31c2b5ac0ff04b60b2ab59c779263d428e18090a2ad6309fc13a8685225d4c6e21a931aad5f057c1b456ad81520eea90ec5930d36137c90e56ab881a023422356a9833a45427bcc0ed095938b67f98f79036a38b2b53c2d514c95a962b385d8ad47198c332854e99cb16242c98ce4ad431034224569f80d205424d8c4cb13614fde05880dc81f703ec9fb569d820e053ab4dc06d28a95a6683d829d20455a5e3d387ccacc31e0cb3056958a0e1c0c9a75693816e0b3ab48c11300494f2e9e5827ead1f163c2ef8769268d5a36612807514b158a619c8bec89ff13fcb14568b86661e5ab44c7fd24854f2e9e580a2aca7594c84b5687a5ee1f32b1cc4ff2c715a162658cc2ad071e0c63a568197e259fe2c7860b11ca22dc901939aacfb278c4f38024a79f111c9e78444acf707f407284c4acdb177c26e966cacf310246f3534789ba0f4c9a38608acef130426284090a4959d630087b322de0daa98fd1f10b364c7aa5fc633297d59ce12183289507137454156718d2609f2b37c7cf0a8f166c2a3566d884211eab35c24f0661))) (q (ReplayFast.packedGroup 6 0x2a6a465c8cb155a51746734aad919651745ab48cb8b26232c5568a9f0d364b12465c593033a232c34d930909d21574ac788e111ca45ec45b92e3292a4714977842502d214dc5aa8b598be24b42465cb5906e22cca1d8c53f00e61a641d88415168a1fcc9d894cb2daa400442dcb4307a62cfa1d8c8cb153a0bdc2c9819d188e216c1d882d3168d311e2c98385168e1a6c98484e90efe1574ac7941111ca1b9438888b725c652545a092ef084a52b429b84a89197311c59c8a9d0b2658148bd88e105c613a45a3484d89d20b8a3f2c84d245114fe29f8337164624cc5a2853f11961f94915807306664fa40b48b4327f223fc59f8e258ec61e062f9878091971f94915853f119624cc5a58b43168a46dc59c48cb8fe2261a3f2c53f0d330cec54e4045a3d247c402294170f9d14fe34c80732e82026c91583472eb23fdc7ea8e250fca09f47f882bf084214fc7f74699926601cc2c985fb0d32232c5cc96f71556525c0ce890b03b6248442285b30b72596420dd19926c6106ca1148cb91965cfc54e48cb8d322d2a3f2c73f054a3fca3c3c8d910e91a6603984150f4e1fc47fb8fe50696473434c961f2daa4004bbf900b083a1084a4490048d331fc47fb87a7069647347f2893300e6105496988cb2f061a4c34c87872dea3fe43f2874d0e8e1b5436d946707ea400421094899c6209b40a18fbb053e3ada3c3c7870efe0bdc3f887a70b265a7c62388e51ff222dc3f287970e8e1d8c36a86db0f96490ca4494671d7a0bd40c890011fd63df43aa81570a6e00c40bf57838fe23fdc805977f84de5c2e14e8fbaad3f1fc43d391cd0b261054171964b09a22dda997c549265e47c2962c4e903ce0e1c962958ea95b0ff4ac788e1117a4f5a962c8e111ca45ec45b92c503fd311e1c38b3883b70cec0ce85930bf61e0c485838b03b6248442292e90b621e6c8cc970b10bd1e0636f91388953164c254958f11ca22dc971879b0aba1e042128429170f00b448c44a989d213445c34073895217b48b594ad2d3e01cc25485a11b2e24cc2f6916b0c3e141404d94ad03be0d1c0ec819918a21e0c1c581ff10ca24fc3ed8c4d0dd6311aa56c4a90bda45ac59e44a980e65cac25494ad2f0e5e0cbbf5537804a03e488f8148a9c3027435792550b460274a4f94e12a6e02b443f57878b4602741a392630afa54dc4019785930e3fdab22c1812c8952b62548073295a5dfcbbe978386fe2fbabbfcb4509535cac039977f09525e0c1c2838b2eb20dfc5fa578391d623848bd81df0b1e168c04e820103fe03940cc81510292074c26380c102d22442254c4a92e815e061c58b4a895348acbc0833324c62d2c5a181990716449c470917b23a612a2bc0c09d0b460d1c9318ff70afa54dc401577f870252b403997412efb0d1c1d08fecaef7168c0c49744ae830df4591572b87022cf2b4fc37f17cd59a60a4815301ca131c25654ad86e6304aa02c199068e498a609c38116712dd61c59404926717b43fd851b0c4501ce03989330bda45ac56a493380e617b48b5819d0b2e0ceca56945d16ea4e0448589330ec6211459492b5247e05a47318c0e96eb304c1bf8b74a8bb1fcca2e54ad8676165c03985ed22d652b459e81df10c605a40b98c492cc71de473154c78742528aa56c5ed22d60e141c58c51294748bc2b5930aa62f1abc40152fd97de0dfc5a2407380e649ee1c08b4499cf0dc41ba8b309547146493d88ca80e701cc3834987875e3f92383c381153912a69b185b903fd0fa620494a280e72a8c67384a900e6163c19d973f07d259a447582e325fa2e0426391ef2a4e0f843b18169256a205449587950d2652b21f4c58f06765cfc0ce88e524064ad41f4870728fe51e460f4707966e05d45c943e98b1e0cec1f4880328b90fa64729203256a05a42f8859b0a920fa4a93819d037e01a428c815126a2054a039c58f00e61eb41d093172cd223ac89382e31686131ca7e8b4709ae1c1c3f78b3f168215ec9954707a51e1c44383870d16ee261c326877123dd4c5e19d858f033a239445b9203256a05a4953931728fe51e45f653178b1e0cec47288b724064ad40b492a7168605d459152a787421eb494785f10b3647c42a487630ee20f2c3cb877f0fde4774675c249048e0d92254caa319ce12a467588032e7e2d2c95c83ad1fc933ae2c7833b2e7e33ac97e8519254d4bf6475912717254a9e2c7833b2e7e2384472917b24065a7c0ef8b4a99d706743bc884f23de05a495a892524062e044729668895312a4b3488eb224e2d0c3bc91ef167d12a619d92a719d6163c0ce88e311ca239c44a9203121e4ad40df816900d2213c98b947909522cfc28682d32d9e531c7ed44a9833a0ceca3c85dd0a4e163c90181bf00d20e843d685fb09c6163c36882d32a9a1cc437286930fde15ac2bd877f25fa111c4548b4107a212a4239531787022d0a675d3172cd223ac8938b7d19d62e3a98bc58f067606744729203256a05a44278b4728f231a2953c7ad0a321fc4b0f91cd1f5e027c0a992798082561c8d24ce786e6339c19d819d24f251fc59c5279964a5cac95c40738a321fc4357807326a5339e1b98ce72cd223ac8938b5116aa33ae3bc91ee99cf0cec2c788e524064ad40b4884f0676067459c94791855312e2f89316969f1de493c4afd8be25aca551cc4b15fa2d3c563837f1545) (q (ReplayFast.packedGroup 6 0x587cb0e91390fe230f437086d90d9e1e9c8e592b911ce0e144878c470d3613a439589d1139e1b9492887ee988f0e1437086d90f4e281c504912d24a21c343f7498780e62ab4455c37b18451f9e1bd8c80837f06f45568073037e30d4286809f00e6206c3f391cb1879206e0398c3a8fcf05cc2f2819d03be2384471917b10a607f499681f6837f06f40398c350a1a549c8f794fd0ef231e40078021031d06f603981bf0bda24cc8b581bd15de2bdc57684df0d361f9c57d881b15e214148be971090371e0c2c9869b09be113c1fe86eb22c6206c9d988bf0d9e1e7c45b92ac8fcf17b48b58aed12662bdc34d84df0f4e1fcc91793b10c4615ac57985050fce4bfc57886e50ec6113c1fe87c70d9e206a0dec073186e01cc55681bf126617b48b58d83037a30d42cb819d0bf630fc26f869b130e1e0c6238c390a0a22ac1e98c3a930f137c66683d31bae22ac2828cc6837b2ab40df8d83033a17b48b5893300e616648b681bd197a32ec3c1930718f61f9466b8bfe8fcb165c19c81710fca4ad20ded16d037e16645568d830bda45ac4c381bd19af1de4af891390cca481a0dec073126606742cb917d0a0a2ab42f6916b037a3004b7d8cc7067205c43c192b51ff24bb20dec5fb00e624cc0ce859722fa166455685ed098e0ff466b869b037a46dc60541bd8b2e06740de4cd78b2e06742fd8cd7180e1e0c19c8171256a4544422876311a654f41818d66930f45f42828d830b2e067449980730bf6261c8e28f55188e310a8e2ccc7260e31f20dec33902e24ad40de8ff980d23fe28dbc783188d45b60df85ed22d63fc60398c349b07165c0ce85ed22d6077c03985fb0f4e1fcc91794a32762188c6c1856b070a14143f392e90dca217442f886110ca456490188c11fe2329c65b8cb50bca05cc91f83fd263a14f27f8c597186a4fec65f81732885232e0398ad2837f01cc0df8ad28fd305a40fb41bf955a01cc3f481bf119630f42cb8aad00e6472c4719159187605cca218c3691972ab43f481bf00e647120dfc597033a077c03988cb082a06fc65c8cd30bce4c1c6408ff1180a0ce40b892b5108e214c06881f69fe31eb42f8819d0ef2587c89c88032dde1d0c7f880690122505c2a781692ed206e27f8d20702a2054c8b693b701c206342a741bf833a01cca3781bf17c9320e36788030f9906fe0ef819d239623848bd81fd01ca17c42958779236e1de40ef819d239623848bd81fd01ca239490188e310a6232c2f8859700e65d7c7f8921d02d2153c1e88c83243e01a40df83332d65320e66b92d71905487e26e91cb11c622542f080730292054406085072296308c96b8cc69197165c0ce8073119632e46698cad260e027c640921f0be21de4b0f913910061d0c9a948cb833a01cca378be503be06748e588e122f607f407285f10a561de446591b78f5a587c89c88031a7e1d0c8ccc151029e024463fd11f01c1232e0ef819d239623848bd81fd01ca239490188e310a6165c03988cb1fe205a442747e98b2e067455681df00e631fc3f49199197233240b983d32886245c46488d1018245ec40a81fd2baa06e28ccc0730b2e077c0ce91cb11c245ec0fe80e511ca480c4718853236e4664998526580e630f23f4c0730fd230f290ec4dd24064b8c45b85f102d22d640da936d243947ae03491ea8fd3077c0ce91cb11c245ec0fe80e511ca480c471885328de165c0398ff117ca49943f44ff1833a06e40348ff0a4cb0ccc2f881692d651fa63bc92b9070a472c47285f10f4e0674492816916b247c42b587e90fe230fa63fcaad00e631fc8e2cc3d033a2ab40ef8073238931fe0398c7f1879487e602833902e24ad47fcc5e703be2114423917b10a607f493281f698ff31fc0398c351ff25c240ce91cb11ca22dc2cb892502d24a9a7fcc1df033a472c470917b03fa238c4298ff898ff01cc63f8c3d033a077c8e2d1cb11c2238c8bd885303fa039461a809f236f3fc48ccc173187531fe0398c3d00e631fc0ce81df23962384471917b10a607f461a8be51ff3027c072884f1fe705a47f8d1eb2b71339eb758c80996706740ef89252dce218a63fc19d067251fc1bc8c8098f317cc286809f23de0f843b884450d4e4e2ca234c4789be458c375844f07fa22fc9d985b111512b668f8854f0b364642556c0731675261e66b93071905242e666930718fd232e659930718f1230e27484e3194d21362688cc28f3b18e446147078cca469234cc7632d5116ce7e8829b201d14fe0af84a98086065220dc3d314350ec619d870680e70e0403941db86762b62039c0730a7e076c1d88b47083612a42f6959f0b42187c263850516962cfca168b4089530ec45a2441b9b2e2d121d8c6050a7e076c1d883370836200c4c3441b89520dcc59c43b183b614fc039859307622d1c34d930909d221342ae88e5116e106c977876916850ec60ed80730b260ec4984884d0ac21e0c470917b238a2d2c59c84a9aefa2c8a20dc5930be216743ce43b18a7e2d1a0edc699153a01cc1d88b4b033a164c2fd87830716242c0ed8921108a16cc2dc841b0f350ec629f807307622ab4465945d153a2d145a3869b09d2563c472949509d2563c47288b725de4c242ae869b0b264b8c21285370efe0e84a0886e50e220c4c2544b5989d2164c5ac44a9ab1e238445e84a9243e2cb2556c3370676) (ReplayFast.packedGroup 6 0x458e298852f05e9456e22c973d0989454627784d918c1442612d96409ff302848af4ff3916e5a2c1de4ff18bfe49c26ebc3ed0a91360e07693d09ad7124c24384bc9acf0434b484ce78d3e0f6c45088f899af0b54b694cd385aa5932666c2d50e6113d622c84f5280d32f61d0950c996f1da4b944cb3a8aa0ccc95a4c8d89b2177c30488e122f622f45564c818c9a45949124aad889e03b49ec49bd828a1d3a485c40911e5213635184448f3b17cc924414b89a24ebcac9407389d22132022c90b037a026c0de80452b3e01cc61e81bd0296164c20a8073137a2ab42f0860b11c6214cb1b81690302061cadc80c1068e1e74a4082af18f62824bb249bd808a144c0a98073037a011444e8f550dbe052c2c985f301822ab42f089bd1546182c89c816911ca1d8ca0981d098f71a6cb0d4aa38bc25064adc453da4c214f20a5c14b121701cc59d838317c9052e0228ff10a1a06f488485a3013a567c039890b18f6280c5518073037a0114acf809d0b46280c485850d221258c4952844307ca009406a80f9029531ee63d81df037a3fc404e80450a1a163c2f0860b11c2238c8bd88532c6e05a4adc80c102960394a0281fc98f706f47f8809d0b46242c022850d221201cc4be96371547061c1a38d6b24c615cc2be81a9089250f401286a708ba03549cf80b50295232e26b8ca88aa30d1cbab4045837a01cc2fd8045119615442c98aa3197232dc2f685a11b2e24cc30f8527197a32ec26385050f0632d41fe86eb2ba64e1a551c551119606f40398aa30bda16846cb89330c3e3d54263850518f6595c666972d199531ee0de8aa30b4215446cb85ed0c3e131c28280731196323434d8c7b181633346638c812c6d32365518073126630fa640c3fd02d24bca3cac76925fd154603985510bda1e52483c57303524882465c073186e232c03981bd120e2a8c8be850522fa131c6cb859d188630fc63dd42d18712a8e0229264920f011403989331879232e03985f10aa21e568b58c34808b01cc61b8795008a18142a880732d1e30ea40dd15b224d01160398c370c0a154420a858f00e613742ef860911ca22dc3ca881b1eaa2cec0df86930d3630fc03989bd0f5a3d540de809b260216742f8852b0b1e495402287630f2e274419993e903b206242bc81a92a6d01162f880449037163c2ef86050aa21374304879500e6239445b88e1117a45ec3d38b3b03be206c61f869b119606fa40dc073037a18142a8858f0bbe13743048b3b0136238c42988e1117a1fc48028507187227444e783fd089e4be4bbc96688f2b01cc302881b17c915460398c3d0f2a01cc7f88c371546163c40d80730bbe15445f2860b11c6456494c8c3a8aa3177c0de881b154615440398f55013a163c5b384e30c12239445b8b27191a0ccc0e8816919a5154604e85191f5e527c3579767120e0fe42a887490cda0b0c13c4aa380e630dc0398f55037a0274980858f1036177c5518803167626f430587ad11ca22dc5f292410ec656643cb82f91fd52a8e0de85f12ef6027498094e08f2b01cc61e81bd013601cc61b858f103601cc2ef8aa3190230d463d860b11c6214c3ca81692b7203040a984c719a51e562ef858f0f2a182a63dc81b00e62d9c2718cb302d231ec5b14cd397ca4cf461d4cb38b1e177c27186090f2b06f403993e924b60ccc3ca4c8da3862d8a3cac8e5116e238c8ac8be518761da4b9292390f29320603985df0b1e30d46408169155a077c30588e111c645ec45e88532b7203040a981490a0203940fe855f1872113cb344c81837a17c42ce85df0b1e1e9c03993e923e20ccc3b18b3b03be182c47088e522f622f445b88cb0f2d31ee99e8b26988f138cb424aa380e62a8c61a4b598ad64f7a40dc073187a206c0de922b00e630ecbb68c36937b310c96b8c2290372ab440d8ff0930f20449bf481b80e6206c61e490b834a06040e9481b837a163c2f0860b11c2238c8bd885303be0d1c40d92a124c5232e3bf85610aba07fc61b83850fde1b9438893d71871206e04d8ff32c6d1a663758b60837f5c743cd41bd919606fc0de851122fa532c3f985f322d624cc556859703be01cc61a86990f5a30ec2f281731eaa30fc34d881b22721d8c93087e49037273c4e8920b0aca17f42cb819d103601a4042809103722044422884b1a1245ec45893251919206e90585650a2217f40a8815301fe035c4088d088d3301cc55681bf037a17cc8b594cb0fe614448be8c35033a077c48585e502e6310caf48698837f01cc0df8c3c8d331e0c2938597033a17ec99941bf8d3206fc0de85f3155a01cc5ac87ad130e1d8c89c881b0f95261e8e588e322b217842cb8c3b0fcb05cc29e4699837e2ab42cb81bd0be601cc4c38699137a3014669833902e21e0cb548cb30fca1d8c3d68ccf0dbe1f3a4dec19d28de2f9234cc19d137a32b46028cd323de0ce40b887830d3126f6a378bfd137a270463c4987837e06740de8073130e339c5acc1bf155a01ccaf592b8930f1de42f9961f2272206e36f8802837f01cc61e8073155a06fc4c385e12396238c429881b187e1a6c61d81732b725204157961a90372ab48e588e322b217844c387a70b2e06f43f8881b252605cc9dc4987837e2ab40ce8073130e5c241a58ff70fe230f48e5946f124a2394603816916b1261e0398aad037a06fc2f98779130e))))) (q (q (q (ReplayFast.packedGroup 6 0xdd461757298af6110ab92c5d50b8a14341f280d7093d5c760f68c2f168e0dd4a838c3ea8eb077c97494752569484e110921306f630baa4ad5b903ee2edc0f28221242630ba899c31b23c944163299494a11307b43d983a306d53da612c95b10d393d9e0ef80ed2265385e70b8f689cf739ec88b84212209385e70b84211ecd392684484211c915c462f783e109395c261d281150fde174c2eb84c50afa0862a1bc0cd286e2442b7dd31d0bb15bde1a380a122b95bd69f882b929e54b86970860aaddf460c36080e305155bae13f827d049a096c4c356e7823606e2b72c52123de148ab6dc249048e0dbab69c7e305955b0e1688954ad630184164569f9d4e046c7114387870e30ba85fd0bb217e1c5c85e4079914e209c03c5693ae921762483c1a5120d5a460f58210ad1f037c2f9911ea06f003417a4f839f060c4cb724311862240daa3ec303207d4bc636d947c8c4b086c97841cf843e18920e2c1cf038a1602a6dc22529b55a2e3c18606872f0e5c16d56858726533ab3dc08904b65904167868922e106fe2c785e10c16239445b81bea91740e41b6530b9002522a961d49f0bda1fcc3d687cd0cc64c2c961913ca6ab4d54326567989ee482ab3ad4e111c1022e0d4808b22b959ce928923aa8a351443f753958ae614c42e68219093a128402093f08cd3143c36f87fb0bda1f343e493950ba619a22d3c5730aca169a0a5c58d07fa052ab35c931265d59a62f489312d8548461099211043140e61c9828a9f435a8c2a791f10932166c9db48a58cae229232fc65f07ed11ae235841f07b518962d08624914b14dc42188a50edd0c3e81c830f06220bfc7d05039acd20c041899038acd33e041818f86accb047c75356599fca3d2408e8eb6acaf1d5c3ae832eac9b145c2cf861cab5b08a4ad652458b2a4912b1fc5a310fe00940458442a07707a41084aad845656b23e8c8bd22f6077c556476d8352086c07e821082fb055c29b875502fa1f443b6417b82ae05ea7d1d3cf0a493e267d18f89060240ea7d1c30f05fe3e8ab1ec40b088d117e22f84c4ac671c7c3929118ac6305740f9561b8dd65382b0ac5dd0bbe17845bc56059546155c8d655eb848609141a48274a937163ca4d51ad83be46b4adc55e98bc256e442988e30c1955660ef858f0bc25562ae5c58f2689363e0ef8d8ea9f3088c8b553a3a2ea04c2315c3a303da4e8c89e857f29f10b868d0881d2b9618ac17055a18ca6108403f95a107b546c63c18bf4873b0e7416d46078b1e1a6c30391b10f250f061cc83c0abab43743c890e6a217442c86e871d21a9442e390871f2215574e0679338a9b3069c10e94d8ab9f16740c49664ab8f069ca8355b5809a00a408d807aab2b194c22594a987b622844374fb9a9523ee2a9bc3a303da1ecc30096748853155c2af8428a9fb5a4c145513583da1ecc89a41b38b2a157c0d98428a503167494054fb8b365d12874c6c9051540fe81f9039060e43a281fc2f905fe40faa7ac58f05c5538645e91d3095d1e5e2cb833b0f2d52b636086bd06d552a614e82ab05523bea7dccfb9054a0abc75d4fb9a05e0a8c7644f6f9f723dbc29b8fb0a8531a34a14549f8f4e17b43f987caa4970ea4b978334a43f177c272860c8aa7242448988bd23ce183417185a90aa612aa3eec15d031d1576036834a895f12c4257855d270912ce381921e8407080c100855f0ac216dc2dc84b324961f72062c3c710de21cc4508005104a0f6c062807aa92b10841ed54898232492465684ed199d3e0e7d283111f0551760ce946ea8b7178430552f9833215f4b3d45ada5f223842d6544381520d2aa1ec08d2c7943be04f963e96eb2dd4877542d8b0a52a28b6c58522d933962c78ce4a847161ca214cf783d233daa06c59328195066266942ca3bf048c8ef54178bca5652a02c52b29e94e6e2cb939aa49b135492651b98b1646e28e0c4c923811fb69e287eca7bf116c36653bd87f615749de84c4a743079c8e9917b0f4a573a7bcc4d9280a56d22d6c0ed09b24f7c17185ad0b52154c10093a11ef1504eb0a8368a8231c449d7540589b24be29fdc4eb2b1d4f7e26c860d25f223829ecc7450e7e12929e8c40b08814ee638784c4a6b346342089358a75f0e84a0847d9a2f6474c3ec87db0b72571a9c5c6e5243d4e1e2079632a6ff19849a9c04304a14cce12e827ca40b48140dc5331a9665b2c3e743eba95e0fac128532d8f5a0daa7adc3cf0796128a743ce87024e3d6a992c7ad29f54c76298852f05e1232e210961a817f0a1405f4073919601cc65748cb89d2232a988c3432cd54c26a89814ca60337242ec46698cd2127297cc8bd22f603b410182010abe4c9a979d70915a54bbe14e90509ae335c40ce858f0f06597cb9843e98a020fa27fcc3471ff14bb6343878aa54f1404b3c46a98d524a9a969c3d326214b4601f93f6a58b168ca3681d6a55b1eb489c87430f9549863729260a54f1a8c32652a581ca5672950c45d017d4a6e296945aa52713bc1715271adb62382932ca7309b232a2924d24914e613bc65752618d361caa92dc4eb09a229da924c4eb09d229ea920c6df253548e636f850b093948be297877ca44b0924b3952218116457a90fc107243b13ec905c4590981481e2868c48a38f5ac419851c5833a06ea8e1c33b15a146de2c78bf1238e31a28b6c5dd0a71) (q (ReplayFast.packedGroup 6 0x5cc2f289e513c2214442a88bd24062334a1b853b0abe066c22a5457882e0394a2b445587a2195cb868c61095a113c22a8468a8af299c5a380cb14ce0b44098543783422b6c5a381732e994b060d08adb07f631a42c58b4702e6105c0728a6713ca2784a29962311da195c41e92c101964db6097891100de01d403581e103c611a2960cb4703422b6c53383fb18d2514c476883d11c622540b9858b0bca105c07280cd286e0a9409843fb882e0394ae5811507f51a7627584e52be50fee0d08adb18de16443b18b4714ce27944f08c6122a25b9490a88e111ca23b445e92e3240620f4b9e816907f6315c8f785ef189a01d4ace83fd258204bc0dc936d08aa12c432886710d3a03240cd819f28ad0fee0d08adb168e4854476883d11c6225447088bd019a113c6c7970f2c0e04bc1e883fb189a01a42cd8442ae7b068456d8b4722a24854472920325c6238c44a88e1117a31842c887632dbe315c6c7960707a231342cd854cadbf1d8c0d08adb23de17bcb9e55cb8b325d14a6dd559187d46de26a935c882f46dc20b95cb185e07b4a6d9748ab972d1cae5960986ea30faae5c5992ab3089491951db83422b6c1fd8409189a16548ed51a790ae22e442a92e303422b6c5a38d8f18ae47bc626859500ea13548d34d8f8bce0334b89441798e646dcae58c3f168e1d8cb048c692ab22d1c3f9861b0c3231d4b4185f906ea30bc6c781a115b60cec2c58b4702e6179429381990afa06ec4228847102a234c8ac892b0a761e6c1e884170d261104626560991d25cb2ae5c763044a17b491987ff0ada1f2c2eb8210a36f2d1c0d08adb14ce31bc2fa85e10b2206fc30488e111c623948e988532406572c634852702e6588c1e896df185e58241ca91b726ee17042b681990afa48fc0dc806900ea31342218c730f1a234c1cb85f318ea315c29092770b724ef2b04ca6718de06fcb6f8c2f168e068456d81730bc2164430488e5240630fc11c960903325d360dd8c72a36f06fc63496df185e07b45a381a115b605ccb1183d10bc2164430488e524061d8c4f189e7072a4ddc0cc81b900d201d4626946d18e61a9c35691b722ca1f3c1b494ad05ce511ab6fcb4703422b6c0b9859103ca032c48855cb98de299c0df8b4703422b6c2f085910c12239490192e30ec6572c61f96df185e17c4b598c5723de5cf6626807518e64db69b68169036e06e43c881b2ad6717c45a381a115b617842c8860911c6214c1bc8bf103ca119c93b816900da5acab6fca670ec6068456d8c6f0b2206fc5a385e10c12238c47292032b9630fc1ca93770be258160cc856d168e068456d91e923e20f440b481b9278601d4af9cc5723de3132ae7c5f10bb1572e0d083a904725566b9f962d185d4cb68bd942aa38f07b40d3821b0425456e0d38d8f873e4dda445c5f322b519ee0658aa2837f06fc2758c4c8ceb0b44bac41a3ae5e30ba0d0cb47070230fcba68071968e178461f8071034231cc87988e1044e0d248e9973d187e31d41dd838526c61e94af98c2e834331cc0d08c2f168e1784b9e8c75120619d20d0cb4714ce222c0d081a3189a13ac33d891102d2278c4f3839307062fc43d683452c8a59ec4c38095049a471a40bc09503ad19eebab8a668ceb53645db41a39116068c44a8853168e17840d0973d18ea168c0df860911c223948bd88b718e653645db92d7185e0e4c1a48d8f0142075c0cc81a9034a5564a1880eb01ce31848a28c57019a49dcb9e9683082a31d45a389e313ca279c4f087ad130e009c33a8c690be25dea33ad1d30bf2149c0b688d3000a205c33a867b0f261f5429b96de9b1f2d1c0d081690196520a445c58f18e510a61e881692785068e5a385e111c6068c53388f1189a18340dfc4e522a2451462b41a3844e238c5a385e10c1618342c684c7189a02740a841a1968e077c0f28bb72c2630ba038cb47187e5cf463a8071185e068496b8bb683432d1c6c78a6713c6279c0d3821d073204540878109137253cc8a880250b8a573c6398c6929ea238c8ac929917e20d240c39635031700e40e84071968e30fcb098bb70726363c53380e50bc231cc2c7860b2b9623b40cc883d069201c4349818b189a13ac0d18d8f14ce10a4b098bb7072603940df81a0885303945a382b504fa01a4212c0cb025d06fe3d68b4713c6279c1b2836b02ca5d5c09780692dd6075c5f8859d02f231a20d0c1a1168d068e5a381690343032cb02418b968e0394ae5819913c6279c2d180a103ae09fc13e8043056a0184408932c80e330fc6398b470bc2363c533858f2e7a182c47288b72c262edc07295cb03325a0c0d889e513c206fc3c9879b17e20cf4445922b18d201c4626818b1ff101c62f0860b11ca4b8c0d181a10abe13ac214842500e214dc00280c32c09062e3b18b472b96068c0d0858f02d2062cbaf876718d15d7e6268b470bc2182c471915910a6077c4f289e124ee581462b944123de14ec634526382d249da6c7c0e5168e17849318103176e363c1c283492b35498e9318c4d09a2041c630526398e6089c072973d18ea2d1cbaf8c2f2c262edcae5819924c60d141c18bf0aebf2d1c96b8103176d5d669d1860caeaf032c5a3574daac631baba4cc3f2e8b0e045a3437f86fe2fc2b9fc375168d5cf65a39601070230fab98c0752e99225e0ce833b112d5cbe081962cae5b) (ReplayFast.packedGroup 6 0x31a40618417019a077c93b88510fa2318427e886d2e1a102420380db0a8a3a62212c1a115b6299c0998bb7168e01ac8e88c6901860fee0b4817107ab598c5f8414b94ce2d1c62b80cd0bce068456d806b23a231a40ef819d018603940fe885d10c2214c44a883b24ee04bc0b48171036a371c5f883d108560d0c8a5974b1e1904ce0618111844a53b2061c06b168e068456d8a6713ca278463785e10b22485447191590fca31a40888c5702665d240a58bf102e20de461781ed072a030c62691ef2a4e1dc43d6911b06d1030e90a88ed107a239490192e30b2201d40dc81b70332157c0cd819f03664ddc213865301ca030c9b6414b80d6068456d8b4718de17842c8921511c645643f28c690222315c2f788ed107a299c1fd91ef07aa31340b481f500ea47c42a78135025e15a41e880e50296318422c84bf091612341528f3487f701ac0d08adb168e31bc2f08591242a238c8ac87e50ef231a21ead749026601ac0d08adb168e31bc2f08591242a238c8ac87e518d2044462b85ef11ca480c971885314ce27944f091ef2c0a313403a81b9036e157c0cd819f0366109c32983d501ca030c0fb81dd03ca08641ca8c2e818703240618805113e0f7a1eaca6703422b6c6268075168e31bc90a88ed107a1092099c11118ae068456d8b4718de4854472920311c245ec5338bb7046206740ef92e9286207f463080e5228a313492283330d39044603581a115b62d1c63785e10b22485447191590fca31a44298a67019a044409995b902e21de45f8413380d6068456d8b4718de17842c8921511c645643f28c69022204cc3bc968118e504ce099806b03422b6c5a38c6f0bc2164490a88e322b21f94634816902e2213c5f8438f8be253ea099cbb708ce068456d8a67189a149403a8133071e00d48c6438f976e04cc01381a115b62d1c637921514ce313403a84670a4a033403585e10b22238c8ac87e518d23abc7048239006e00ec01c83a92d663a6478d8ec5185e05c41ea824b072a219c78a8891071d04ce5338b47019a119c29281a115b631bc90a88ed107a313403a95310266039403585e10b22238c8ac87e518d2278c4f380db24fe3abc11c96b3185e0e549bb413394ce068456d8c4d00ea004c00580a3231904465338b47019a119c637806b03422b6c0888c4d0a4a01d479493691cf1044603581a115b62d1c2f08591242a238c8ac87e518d2299c2cd85f123e210a48f4406b968e068456d8a670ec601ac5db819d03be04441fd8075189a04cc63785e1242a2384471917b10a607f408d810b03ee31a40b48c4a8267299c0d08adb07f601d46268069022201ac5db8763106e315c4868133227520de5a381df03422b6c066841718d205cc2c5891702160f44428970d0fa2318220bcb47019a179c0ef81a115b60674af88e6307a205a49e1927710ba215c8d381fd117231840728475089a45021fdc111168e01ac5db81df03422b6c0ce876314ce0fec634841718ae179c06688372be2398c1e88169278649dc42e88ad108e215c8d381fd037222e463080e50b2a11d48ed8c4d089a44fa41bcb47082e315c2f3811100d62edc0ef81a115b606746378231242a4484470833322f64ba434ec38507560eec61f441794ce01ac5db811107f631a40d08adb033a1d8c5a391ef189a165420b81b902d2398cb6f8c6f25c64d0a20bca6700d62edc08883fb18d21d8c8f78b4703be068456d819d108a480c8bd88e5286207f490a8c6101ca31bc8b484f71cc610449ba918c87f72d1c0ef81a115b606742f281730b1606e44228847240645ec429915911ca50c408592770a76485463080c118ae0f4463784590bd613dc24f4111968e01ac5db81df03422b6c0ce876314ce04441fd8c6902e6162c0dc8845108e45ec42981fd023e042a1fdca670ec601ac26381a10d3a31bc2cc85e90c3e1874099c7ff045d04465a381df03422b6c0ce80750252048c62681fd10ba214c0858c690d3a47bc6378c5724c6398a085c5e502e607da035ca6703422b6c20b83fb18d204cc085806900de01d40358129189a131c41b8c6f0bda044241bc1a115b6162c5a3817313ca2784272933708d31794429915903ee14ec0f081e30cae11a2088c763168e278c4f3859f18e6556430f8769187e08341038bf106ea30bc3d6913906d252b41739447088a1124332892e821704cc263841714ce042c61f811118de17b411284558ffe188a088c11522a1042e5a3972d075204cc5a381a115b60fec6348173082e299c22a8c6f047213948a88c570216044422c960b0a62352c68080372cf911563d681ed098e068456d858b168e05cc2f286030ec6278c4f385ed18e61da419d8bf1036e23a489c8847102a1fcc8ac892b2d0614ec3cd83d10d261074626859f0c3e1104106856f0812102c1b583690bb202f4173912d2e2904ce20b83fb18d24b046378455106e30fc07281329073057c1b2413383422b6c5a3817314ce31cc19d81b7109620ec1688132906f1d8c11285ed2ab21ffc2b687cb0bae0e641094455a58231bc53381a115b601d4626859f29b6299c0d08adb00ea31340358069258231bc1fd8c690b162d1c0b985e5082e03944f289e108aa515c41a8837107222f48ac92030a7650dc1e886570abe066cb86944118c24c9c0fb445583422b6c03a8c4d00d601bc034858b168e))) (q (ReplayFast.packedGroup 6 0x315c2f28c6128460f4c22783fd1192233c45e88b1117212b4bb7914b01ca47aa077c0ab18de01ac5a380ef18ea066c5db82230296528a0cdc0ab18de03bc63a89e313ce066c1c292c3070d066e5a381df03422b6c0558c6f0bda01ac0778c750fe6593462685952e7631ca077cb4703422b6c0778bb7033a077c1c581ff10be480cba640ef968e02ac637806b04460dd40d140ab968e03bc61f837f015631a40cf80ef0c0a066c61783d79006587a0cfc19b185e03bc61f81a115b6181420388e5240631cc0dd91c503322edc0f683a32421066e077973f187d03be0d08adb168e45340cd8b4701de30bc1cc839b176e4b5c63a419b80d603bc61780ab18d217c44f189e705b631d40cd838d176e0884a83856d084d066e0778c2f05b631d43d281a115b62d1c8e58c732d722382077c06b01de2edc110972e81df068456d8b47015631a48e588e5240617c44f389e30f5a1644035819d2b72030495c9345124a0e140728333037201a40a68c732cce1de489c80ef09164c7c0c6818526365baa077d1e90a9e15a42b6818d030a4fb44c340ab83422b6c5a3893503422b6c5a380ab11ca472a055c1a115b616445a385e100d6233429d83d10156318407781b900d2066c62684090a02110c2b68c730376472c61f88e310a652540609213029a2edc072934483372d1c2f081a115b6164429d83d100d6278c4f39423083e315c90a85f309f6116447194ff093e214c06080d701aa07dcadc802503ca2edc298960b185d03be2ff8b470bc2068456d85910a760f4403589e313ce06745db810501de3134a118c570be613ec22c84c1097e53fc24f849d0d1215bc06b80d50dc24b9c90b85d881df01ac0d08adb033a2edc082856103322d1c28091672e3a1b9410c8211070a088461f80ef18ea052e1d1972c81df49c48e540ab83422b6c03580ab187e16ec0778c750bd22334a168b470bc2068456d85910a76195c29385f500d604644f289e1247e06e40168c730eca1e3487988a911c2100c20291d300f6207c376862e818f03449f340ab81de31d42f481a115b65d340d08adb168e472c471885311c2474c2f08591119a14ec055802d005e4b8408585b90756156a055c1a115b6067c0cd88e3119a50b45a385e10b2214ec1e88c4d0d3a195c4f289e1015611a41ed889f018e2012077c5e9189a2d1c2f081a115b61644466853b07a201ac07787f5187e31cc8e2837503760cec98a8bb7185e06640db869303da0e8c9188069084a1112077c5e9189a2334a168763168e17840d08adb0b2214ec1e884070d3a195c35c8c5709960f5c05593c72c02052c61f40ab8996238c42988e1117a068456d8b470abe066c0cf93d7095a02ac07746b98f4e202234ec1a115b62d1c03585b7089a113c62b85f30a1a127c060914d021517a65a381a115b6164446685270bea01ac4f189e728460ff462b85f307020dec61f8c2f275631d46398783115216ee0cc819d0857541c5db40ab814e02ac08540ef8a4e2d1c2f085f500d604640d08adb13ca2784406882f085616ec409875301dd16ee2f085f50d7203be2dd81df01dd10ae2c885f50cf203bc0ce88a8885301340cf81b8884f040c07b951d12620522212c13f0431101e0d08adb23962d1a1eac1ed0bb104ce1b0937880d7068456d8b4700d624a48f391cb18de04ccba441bf8bca1f92099c5ed0266131c1ea406b8266131c0358b4703422b6c6398597037e31bc2128c690bca05cc3f288d1102a101c61f85ed07a910960df8c6f18e604cc263806b125a068456d87ff0fe6109461f41bf83422b6c63985970266131c0358b4714ce278c4f385e1037e13ac27291512396313462b84590812238c8ac87e518d2166c2f783e12a4e110c24f8169011a02b4b3f927d17e11096b418796880f0cec9cc81ba826704ccba4414b867631ca099c0c3168e068456d8a67026630bc0f2814b0856101c63087ff2276313403a8417044a2edc0ce9431249a249c7b3878f18e5105e3ff93b12db9101e2f584f707ab1ffc0358a6703422b6c5a3892d0c4631a411291d1176d052e5a38133185e0794061806b03422b6c5338c57019a105c634814b0b320f54428885722f620ec097955901ca2edc21292e9277631841c28c750ff21c441fdd4e90fd90f565a381e524ee0de40b483d482972d1c0d08adb14ce01ac0998c2f03ca315c20b8c6901860fec0618a6703422b6c03a8c4d0b3e55645db814b080d105e0b9858b282d04ce20b80c302662edc2158427168e299c0d08adb00d6474463485e90b3214ac2fe89e313ce01a403a8c4d2276549c28491ef07c21fe40b48445088631ccb4196a90cba1a9c206966722ca06340c292b0884f2d1c53381a115b601ac8e88c69018610a442f886125c6480c41d84268857068456d859718e5109e0d08adb033a2d1c0dc816903ea371ca93812f07a2313407280ed084e4dbc630442981862d1c53381a115b601ac8e88c690bd216640ef819d286207f463080e509ee45149ac9168882f2d1c53381a115b601ac0998bb723a231a40ef819d0186315c0668417189a165403a88490bd216640b496692e0a5c0220bc133176e299c62b8b4703422b6c03591d118d2030c2f48599082e109463084fd0ffe1872212c0cd0fa220d4a19441782662edc0a58425080f068456d8a6700d2315c5a3806b23a2) (q (ReplayFast.packedGroup 6 0x6444a491cb11c622542f087630c0a0f3c296960b13ae004400f80db13b2113c06684790d9e1f243fe85211d3205cc4ee4967a3562acc30289d900220f3c2968023003e250426c81bb12d2514c471960b112a259c06d819112b2363c066853720123a828d5cab3037625744ee89ed0b1e25dc809c17329dd066e4ce819b156739dc4e6419b833606ee2f889e4833706ec2b681ed13da18144ec83cf0a5a582c0cd89ff14020e7c90888670b462534ae989fa83370f3c296960b0376066c1c08984833715b44ec84cb03da18140088023003e00644ba839f24020864908821b01ca066c4a441bba0262acc4f689d912ee0e042c7860313fe25fc50089b111ca480cb278199034e06ec4b251a791c218228cfc57f2421307615e908895670f3c296960b13ae30743f887b30ab617c41d181ed13da163c4ec84cb136223944739203121e2acc9bb94510332069c372919f234e06ec4bf971b1325469e500971b144d467e4b2971b12d906ee0b981bb13a12ace4ec89ed0b1e26c447088bd099630743f883cf0a5a582c30280e52c0e2acc37291f70ad615fc91889d507960f348cf813f027a110a8cfc5211ece08e260ec7b30ab6176c1d181ed13da163c4ec93a50fd615fc372821901ca182c47088bd183a0f3c296960b13ad45361a29454a283133c264894ea27f17f41e7852d0bda552a100c1df040144de2f48fdea24302748af51058b2205c4a3a45ad871616b2880c7370e6a3cac08e90d4a07f23b441e812e86eb0dd4b16419f8dd6067a81bc3852855404e1e7852d2c15402674c87fd0a413da611693b09ecf168c1e583cd0142110a7a1c7a5272d3ac6ab18c609cef0dec5454e618b3631be2f883cb0022008c63785489cbf39841808e1c933b0044011801f0032267256dc7fd15b538a683b829d204137fe838829d20353406401890298eb136426b895498e728b45db8c5a98df315c8f4441b88362892634c52327e931861e580110046371caf88c578ef2063a626d0091e861bac625c0ed12ad30fe11194ca84d709ac16744bb8b3a12ea617c2232ea52fc66e394b32be12ede1e58011079e007c2f5850901b2127a5bfc3cb125a37bc78d4b798b0a4d1a5a3c39907790c4681f8311061640fa56dc21d07812ab69f5942a909303b442449b9873226e2546d5c123552a2e0088023003e00644ba4a67a90e402a4f2c7ad0ab5143e28781968ab7180c0f6929a896312c42ad40938126054a4f1d3a30c111bce2e295d08de31eb44f146298de218a437949e3a4d21f324f0c5f123d124fe2f5861c908b06744224935828a037a497c0d101962a32495c5ed0c39249e22686e52ced24969b291d5224510962128eb08b2b04746ff41e583ca16541e980cd02e6245a48cc7a526c6475487949038dd6404a468c5f31fe1068e26b86eb03452336111972e916b1fccb4b48b186860f0a1f2c449088a0f9443f48adaa260b2a44fc3fd09a61bacaa3937a912304549f7487d8ff6486a436c5d50939219e0d3821b2401080e26d8202858b0b147f042038716080a431c8b508f121860d38559820608421c3d6270ab224da101c6eb070e03b4101485783da48c41d1857f226a0852428c03d23f60642425c5eb155921260668e7e908f467ca5748458b2a01d44934843a34650a2040c58707a613241fe8080907714c48dd465f81ae197a41bc5f3226d20263d48809299120be113925c902b00b488248138a1a1282406c3d323811fe60f388628fdb141c9a447e58ef217c4427854f15b250bc81b832e8f2f08b4a7b462b8c5642223c7c1df10c51d4e2f887a710f919560208e5e88d706d47144079809a00b432a841f08d6048c03c46ed8caa05f235cc59d23d117a614d85e88d3b00c44214675a3422452317c5ef06fd17a61528fc28b7719dc0298f688ab73eac14d8fb689630aac14a8fcc895b0a641548faa88d32de40678a62885710ac06580cf16fd109614c8fca82ff037c212817e88572a2c0688a48884b0a8c1478ea482ff037c7e182991d4d055e29b803102ae1d54182817e880f14dc0188755060a2462202d3f1123d0f5e73b842122010e1e432893f10c2230407686eb095d0dfe023924e86eb08e411a81a726ed07fe93f8580837b0ff426a84b0834759d4a2941a18b1e1e0c2da85a928f5067e9c2961083371784065867481df05cc29d40ab968e068456d80ab02d205cc0b88c6917e214ac2f887792cc6213c2a78c7323e231bc62683d10ace178447588e3112a01ac0778c2f0f5a07b489c85d9092a1b3c226976118ad03be5a380ef2c11052e03580ab02d22d1c0d08adb02e631a40b88bf12cc603bc61f85f10ef247c42b6972d24620f5a035c0ab02d22d1c0d08adb02e631a4639817117e2598c077806b176e08cc0de40ef83422b6c5a380ab02d205cc634817117e2598c63785e118e61de42f8854f00d6278c4f380ef0fea472c63a88e122f601b498f832d07da052c5db819d03be240ca1581fd185e0e1407287ad22720b947d0848b130e02140a6414b83422b6c5a380ab02d205cc634817117e217c43bc91f10ada541c03540ef83422b6c5a380ab02e22fc40b4817318d2598c63785e10be21de48f8856d18e601acb0f9243185e1e9c63a8903085502ae0358b47015631bc2f680ef187e1ffc116964d24664ec431194cb189a160c63484c70a0a) (ReplayFast.packedGroup 6 0xa4414982a5051e3b9a149c2a305230a44157829b1db10a4677d829920e90a36146829f054e0a4480f428d85263b241468ee685270a4c1508eb896f312e425e4ab389d613bc66e4aad8b0e4962552caa509ce138c5404aa594fe13bc66d44b98bfe15bc25c85d89523052c11a4311a8fa0c42545cf8306120c1c1858f8686bf0d7cad94a2f82be0642516d6471de928a60f6943a933b0b544ce43dd88420f72452c0311149289e3d98cbc94430e8c89a46b784421ada50cc02d2b29285601695a0939b137c4e64a138b0a404a0abc65702ad02062f18080941f022488440ef8b1603ba4ffc5df16f106fe2c581be8d3b195c34e49f3abba01aa4f3c0bd2e2927662f8966e93ab17b4b8149cd8b124b4a4e2c4db1b0514f62c4853c93870024b6349c18bbe4c621f5c5ef07d526ce2738cd29363139c66b496fadb25b5a4b5c6052c95255e2f9923892ab0214933494f84ee073413c49418bc22ab248bc0352829240e02083f909325484a1748f58bde375a385c70b21cd22fe38c80aa910f180c2ec8573042521662658a9085fb3a5c74f82fd1d292126552837915c91fae9a087eb0e361c7c80347eb9fbe1c5c7ee40978b46025c0e947df9dee3b141508f248f4326cc40246f5a46215fc8fb45ad872a0414a3b450f8fe21bd225dc7112e110fee1d28711022a0fecb8487df28a1106e38881a7074a0454b848219080715ec99a43c58f4e1fc43f540c98bca03240bb81f684070d1c13a41978726566a035c3c5117e01ac559819703f227b44ec801f0032106c08b84bb03be5704546850f0ffa080c20189488a1f28144ff894d0b1e323225dc4bb12fe4c944c244bb8836004400f846701ba25fc3fe894301da033c745441b951656dc4eb83cb1f5e106a238c1731d260a74747441b8836132c2648a14883703440ef81f90796106c3fe8045140a27ec119858f2672244450081690975106e06895c103be56dc1e584710a1e17c467287a10b5a289420d89171d5a05cc113896a8b5b03442f3844f1362238c44a85ad08f11e860688a1514264f9c2d6c2a51e01143e06885e7089e1eb444d87cd0ec61b3c23c889511c60e0c2878a150b1e26c2287c593267e26c45129689138511c60ef8a0513f6163c99c8911140217c4b0f946113810f1645f806b13b217b43fd850f253a57041e292350a3625fc4ff89fb01a213245bf43c5832e07e4559806b253a143c3d687fb0bda22fc4f689d9003e006408b83c512fe2614ab1889b22821f3463087630d9e48321e2d5c10a1e1fec10183c5080703b474543c5a27e07743fd85ed129a558c44d8c6112821d8c42c8a628407032caeb414b8bda031e311892b0b4208ba035cab300d60e5c49c406b840601ac0cb81f913da2764322801f0c7e006438980c70752200c022811702963d244818c4a829728ac517895518ea16b2063c0c700d6052a063c6450c7e1c4c101806b13b2031c6808a0e818f080c4ec8a8b078a17c42f98403145a28a451086d1018d100e2f985f1032e27644f6806b0406191431f87131516077c1e586eb12063ffc3e187c1201a40444ef858f09ae27744eb853708e224421e2c9d913da065c559806b0406191431f871315161eb473b83cf0a5a27cc3758d7d0bb2277c3c186eb1af617dc2c784d728b6238447291d30fb253849cb838501ca07ec3d087a31152100c1e285e107760b341998361293a526c7f3865104820c0c47a888705bd080e03589d90c8a18fc4b787130406279c424897f13321ffc4814849832e07e44f689d9003e00644249563141e1bac0228117129a03b47a348498022008c63081911092283c4b28a010dd605cc7bd48498ffe240c4f94203832e27b44ec88490752264c4cc80450406250a424c14b032e0ea4322863f0e2618140fc89ed13b2004400f8019008a045c4a78bb701b627144ab884918e527161018948929f0ea402296e3189a1a6c50c8203129d25be03594c7156525b62b5923a80d701ac49cc9d1117f0e044bb406b832e07e44f689d9075201ac4b686050b1e24e44b78c7504620b8c470917b117a22fa4b7c0110046007c00c8975044e163ca2d88e5240623848bd895d1ae244141c29556927327b40cb896d00d62acc1cb89991272089c4b7819d072651bc1de8343138924e64f6896d0b1e065c55983971332516c47088bd22f6276430283a903f224e4118499d819604c24b6c06b0c8a18fc55983970e261eb40cb896d133a28b42f69563045a26643e58c6112de255c3b191d1145125b651585ed2ac608b43e58c6112da264c4aa876323a2289a4cec19703f227640088023003e006437589df2ac608b4630811703223db47d480ed1282250c0b98a6280d71ffc4ef86450c7e2acc1cb87130752065c4f689d90b1e01ac4ae822718ea0b8c470917b117a24e64f988bf98ea01c46c1894880d7163c1cb81b1033a01ac73088bf28b6238445e91d313e6275444f89e6917f5b8c2fb9247132626644c086eb0f060ff40cd8df5115101ae0d88011004606444bb858f28b6238c42989f303f201ac4ee86eb02e652047cd41979cee27340cb89df133a07b489f419b917e24e444f4197933a066c0cb821d0732363e1a483ba92d347a4193854892cf0c6c18e854e832f2acc0f694d3156606ec4ec8967098e13642658c75032e25424b3c9771566259c8d580110046)))) (q (q (ReplayFast.packedGroup 6 0x3b6418986788df7174c37d92e69abf357c14c906b20d239147c583010cf1357e7788eef1dee38147498ef505f606d420f8ac69a47347c69182991b41347e14782a31a3d353e00d800d01c1350e29595ce9a3b141c25f4d0ba7e245820c5c24329b20454035818b27e1341608197629a0716746694d0189be0f4c23b4cdda342573266dc03501c117a62f48fcc99af1ffca654cd38be232f6986884723d132360678b2a991305940f94c758dbe037a639c00d02ca342a630c01b001a0362626c037031d312e1538dc0976f17cc06f4b7f813e08c2586c2212c6128a6335944c94330bbc176864300360a2a4e6c06d04fd25b609681211d0d1e263868789275d25064b6922c920b06742c88940920307b41b5418b8086062a047c227011e0742478c1a9244123763d6898691b70b9c3b0482d88b24b9207ac0f5000a20b246cc8e5116e238c8ac858d22da10843c948c7a07e514a462c1d703a2069c11a48b3aeee2732456c7b306dd22960c98a2f0655223e88f9184902f0d1c40b4865874628a241fcfdb1c56049c757468f80ee1a3cae648338c62580a418c5f309411ec617487608b1717cc24f45298a5251642c2858b16191ebe3d787b123ba5452414c245048e0b2240cc009274d202e0bc817115e51dbe005937282eb05d45b146d3867205d43b48fa48d6b178447846b3834e087c109467d8cce20a233ac09b04fd18a61cf93f28bf7083409f82348ac7158c38d87271be5158e6fb87211be113c63df832e89531a941a044a78bba52721f9c2b304f90d06123852f0a5a0d021d7c2470a5e14b436086670c990d0636092b6807714ac2b785650e0e0fc401d844885e7083411942ad941e009212ac4a71b0e0bcc1f983271b720c6c6d187550642369425482f7048614ac1a083f91b56195c12a829304e209946a18db11b3a56ec3c8886f11ba1daa12ac255094e361c17983f30636368c1a78da71b3e0c846d283af064e36e425485cf0b7e340c3e584f11b621bbc3c882ad0bf632c2278c5cf0b7e129c6c382f307e60c9c3e58db9095214ac1a083f91b56195c1e3831b1b461d541208d9f0486099c237873f1b3a36d433e95cd015621bc39088b31b5a1acc249955e8683129c6c382f307e60c9c3c34255894e361c17983f3064e36e418d8da30eaa173c17b82430b7e0d0413882671a06367412a91930f9e21c423795cd1b690d066cf84a71b0e0bcc1f983211b4a0ebc1938db90636368c3aa84a9007e0bdc29585311b6219443c8876b1032223c1a043f39b3e1ad46a784a905e6129c6c385d10b9e14ac1fc8dab07e60c54191826d04de368c1b68db91a0636c437781570a6e10841bd8c8887e713c46cf8da5075e12a429583f91b560fcc6a785730aca36e431485370cae2bcc33a81d687e7353c2538d87095200fc1798d9f0486173c296852b0a6215cc2df85650ac636941f9831d1b7218a43698dab0a6e195c405867503ae1f2c58587fd0f222c246d882d504ce11bc4568a628ceb12a417982f7094e361c121829304e209946a18db11b3a1e44add86750edd202e2538d8705e60fcc18e87878b9e16fc3e746d38952367c29583f90d6918a66d284a90b9e14ac2df86291b560fe43e746299b72173c2df87cf1b3e129c6c38243095206d468182931a86357c0a0852b0a6e298c0928dad03620bcc17b849304e24da46d884150f2222922fdc3b71abd0fce2b182f3065a0fcc6cf83bd0f7e1ad22b1c52b015112a66cf82a31a390bce298852f0b9e17442b182f2832b14ac29885730aca06540eb42f38da614c42538d870a5612a468e852f0a620bcc6d185fb1b4e0d3c6a781f506022c922fdc52f0a620bcc6d184a71b0e14ac31482f9060617ec6d246298a5e18a468e84a71b0e543c2e7852b0b7e1e1c6d295810f9d1e1e6cf83af17ca0fce1f98d5e8ddf14ac2b78565088e112424693e08da7367c2538d872a1e1ad61528db28cf307d40da8a9a8c5b14ac29884a88c530a8c6cf45fbab0236e22b1c2f106d911be33f846e855b14ac15644f388422862278c7bf1b75129e14e8d9e88df14bc296865b287d0fce1db8dba855b105421084231b565d546d642a1809a048403d428d8a5614c401b828c852f173429585bf27ea0fca149c0350a5a14c4056975a851b071c0c840f381e6365414d8d8681e70aac14a8db281e314ac298976a814b35440da8d0680ab1594b5240518e8a1cfc39c8293014a014477d90df219e3d7c053811f094e3ee41388e5b04ce013414f906080a302943a28051055e3bda028c0a50e7e0a4c02882af1d05014605287390e2a01441578efc80a30a340288ed305663b6414b82671d7501462538385055a11bc150811f014e11bc25380f101e60004026805500a218b42b18901120a202c46380d309e613c4a2d932d11c1158e23786b50dde18a431386790ac613c446288db0da513c6279858d09e1158e2fd8563107e219449e93828c5b362c1388d0485431ad4416883311b6236437786270da50a3625386b50541029639c873f0e8a0a4c38a828d05660a8c15280a4854319f4ae187870ddd02967928f331daa3a2409284a700a619f47dc82711c1a5734437887310ea46848c3883111b221ec07886ef05b20294359862d05160d341ab8f0506fa0b7a14fd5c310e620c4078428d8e721cfc14982cb04ce0a32149c2b90523) (q (ReplayFast.packedGroup 6 0x336c0db84731be21d2c26385190bc21824471915906f62b945738aad15c516f619285f10b8216fc2de8cdb036e181423987fd0db60f043e282211b4639b4b5d80130016006c05b81af03222864a6780a9229e0cb42d282f511fa160431e87ed0825286650c8251061e2b0e1bd8ac29b470c942f8875b8ffa0fce0549454864b0fcc23987fd0f9a1d6c0588e6d064a03823adc3f30eb636b4192c7fd28aa0e4c3e683c10f96091c0088905002200343fe945507260a1436a86db08e6091c3b9961f064a0c8c6d58da31d1e1d3415a8da49b5b1ff43ad945507e61f2c3e68dad1ae31ff476749058db61ff4a218db125be36ac35289048eb71ff41f987cd078208843e5824723065aec009800b0036007c05d81af00aa35c428c85070e82051c3ad825d04f209f46d6c323292135c68c187fd0f9a5aec05d805507820884009801b035e02dc00f800b0f96091c9849349013e55143adc6d50db64b7cb9084130a5e094468c875a87e7091c3d687a921d2007c6b892df0d4a35c41e082470f5a43a43d486db1be2007c96f87ab0ffa1d340a38dad07660fca6d6c25d29f935c63d690e90162007c3d587a90ffa1f246b88747057637c43ba8e769ae336b47dc4cdb836e2a72659d5030515242e0588cda88e71ff499285130dbe460c3a5955b0f390fc6058828a836f06dc21982211b7635c436f8b3f161e177c1f890f316910fc6b008b4b0dbe2cfc3b186cf0ffa238447188e522f6225490193bb1672226c2f88b4308e62d04283890b167a0fc426e83d308ee0a8c86244738bbe1644265844f08e614dc6594d719b76580436f8433044206dc3fe8b3f161e177c5a48b4b0b2253946b890f3070a3fcc4724dbb886606dc3fe87c90ec612a428985190a0e05140358fb90d021d1c3498ba31b5a1eac3e685f1167e2cf45a08081168536b63fe87c90cd6091c6dd4ba38c8636c43b980a9295e0ef400590388d031ff43e4866b0d022e8c3b98da7a88639825d1c7fd0f9219ac6f846818ffa36c46f844a98ffa1f243a5874f1b6a0af4238814d04e23ee2238c7fd24121b1c12395c101621934b90828b28aa36c4a21443387821ff41df83c3086602c481c87ab2a921f32219c7fd07863ee4137826d0e8e0af40a443c18ffa0efc1e186df0daa35cc81c80b7017a053c28c80a9068617c46d687bd1c5506de1e086d50db6091c3fe84711cda5aec00f80b7086606dc0a783b31d1e36c405441b788660ccc2f08591098e18244729203095201a40db817100d912a61e087370a3210cc23896bb016e39b436a86db0dbe1ff40a483b329fa0eccb5d801f2306091c05494cf04ba17c49738e2a88670f043fe83bd07860acc2198741087f051c13e4433878211c43fe83bd05765aec00d80130176534c0d780b7003e002c73691830daa5804302814d26921d3413884330d0236c43ab81910662369a219c2710daa091c21984a90d4a4b7c2098db10b4a2e8a219c2710d5210fc219852f174734642c0447187821b7c36d86d508e2146439b87410a0e01ac4f38ba30b221784263860911c6456447087fd29a2369c054917b077a0e1481c8357299a002c00d8191065a1d8c0df8bb29b4f510c1de90391ae6002ca488ece97471eb412387fd0be236c4b0f864d1c5640e4a78890584ba369a238c4710ffa587c1c983bd07061572238c7fd29a20f0436a86df1d123a7c48290390016006c0c88df329220e0c5d28471174537ce81c80b7029e0ecc05e835729a20cb43e28baf01a237cc0b98bb29be73444687835e920b1eb43fe83bd1be6510a238c0d108e10c963d68325062e241274fc7fd07821b5436d86df048e57046b980b124e653c4a2a918502723a3ca218e978f5a0b9c3b996570ec13a3e3268dab059e1a143a64e898ffa553cab04df39d9e0c8c18a8905a4d21f2a3cccef3053a3b021e0c2470ffa0f043cc8e8928d61f242e089050e961b1c15e8d1d1be65152482c7c9098e24141c286f1077e465c0a28fb89d13460c3cc83c1048e1ff43e487631bea3a2474784c70e961b1c15e8d1d057637cc1de4e8f8bc2164430488e111ca45ec901910517d93a263fe87c90f320f0497887731be21d2c2638905070a558273bc3bd2b023ee21e0c3c10f331ff43cc4e2b801602ec3b78055265d1e662f8946b0f921f343bc877521d2002c05882511f710f063fe87c90bc216443fe87630f321b1c3a584c70c12238c8ac81bf01522ecc11083c08f331e643fe86f329a62eca3ccc7fd0ec605cc99184c70e9e1a4c123874b057a06fc8ac89230bc2164471585611cee0ccc6f9879913d939de3fe8e6185760ef2715c173258e46e41998069077a05346fbc0b1207137d60ce926b037e0ccc46483bd22f640da6f9cdb52e42510a6f8c2471b55375e6d587469b771a943264db99b7241ac14e90189b730a5414790249b6b1d2c33f874e9b6705144de867f0e9536c62f887a90ee21f2a68ec3cd1a3a01aa6d6c76f0036002c2f8953b0c9e166ca174da3828a051c28c8da29b571c0c0358d5c9b4f1d3409f82ce9b4b1b543fe8733059e04f409c810701fe01ac01286a91b475b540244da1801e00840c892249b3f0074af14d9d972e32861bd8ca09b1752d4151828f1dd5361e35292e69b07361c6c18f929b0f428c6c1c30905f23e426bec14d057a1d2a6bdc2991e0119e68358e451f16) (ReplayFast.packedGroup 6 0x312622c8711278a4eba5e2c3930152566a584d61316122eca585c50b2df92c260ef83a9264a01c463588eb11c223b4473917b117a20f4487839307062fb41a2959b14c613bc4e280cb05aa520c4ce8c5d026a05a4072845900d24f948a291df0d363122581c10328e6277606a92ce93b709f4af282788b5b15f49bb455f8442364a294c2210b5901d603a8b4309570e0461d40759856315425583970abe31b462a852913b62d0c1108a63072a315499291cb11da20f405584ef01521eb40f6836905ce0b941b596db18aa17cc4f2828701960b5409a806900ea5baca238c4893b70e54b564529872a1eb40f6836905ca5b6c2f989e50c0a14a49928aa916122c2c2f089db044223ac53188ed11ce13bc41e890f0152032c16a899d026a039403493772dd615cc3498ff12515276e10a888701ca116458186eb09ae53848d3455f89560e5c63686050be614a499287ad15ae2d0c2f091cb0abe238c47289dd01562ecc4ed8c6b0462214c45b9203033a4ae49a28783070a03940548bc50f9e1b3c66d816903722a8ca408069018231ec903814c99b717cc3d687cf065a0cc417282e7049a261c896808504b65bac33f82ce978b276c4ee87630c0e1e4c6248693013e143413f96eb029a1bbc22294b32c2e07bc32a455f97664ae41c296ac895730ac2f987ad264a0e5c6368bc503da0e541b4931d2c163fc4226944319b608845318ad71686472c47088bd01562fb4635915118ba51bc375855f0955336e1ca83ba978b2b5c5a18bb3033a2fb4a378c6a976b0b540658ef0960b4ea4b2c45b18b622c125d1c0a104fd2c1eb9393d5229511562f684549087279c1af468d90861a343c54b058b5e4eca580c22d2a850e1e7a1844f070d2bfe2f58ff0901f091c124880e95d3371c573c48d12590f5630182f105da4c743af83d49017090c123832482eb202c0ba8aa095cb0b84a888150955b0e7c5564ae3a9fe116447e4aad8e0654a24dec59125c120be417829d2b0520be81982a31d9916f66ff82950b791cee0628349105d056e113834927d103163fe80c502b61cec01f8a1906860f0c0a2814113792866a4894af0f9126f63a7874d2a1e0d0c6f294ce92370d0ca8748fd8012004c070487b852a39123f6d19b2b751b362b4856b0d2119e67498e05036a3bc22d2d5d5216d11b63d6836c82b71ff40ad81b682c7058c0d742e1879e347216cc7a905e908f677a829920dd06de4de8d7b20f5031639d826f0ffa06dc39d8271048648240ad83a90e2a04642d282f708da52cc18d80430f921b7c39986a50d5e099c8c8843325ce23f43e581910b8a006c0aa836d230a362c16c80c505323bdc7778ef51c0a0d4c20f8c24818b41c4722905d20de3b6483b804f083e00a411e8657018a573216cc2d910f60a3c1518edb1c060b84768446d8b4a1ff439d87ed048648240ad846d007e04e4ae086a504ce4b9c8e680e1016619e43e48733059519e612192e72e421dcc36a8dab0d9911b62d287fd036e1cec0ad811904ce26f414886df15fa4f8439984330daa09c4121846d1b161a94b90446d9e020a648388e4520ba41bc7c5804f08da246a2d2c7fd036e1cec3f6822d044209c4121920902b60944a26930d0d4a1abc004800d0022010c14881af25be36c42d28a191b1626f46bd8678943314bc0a695990eae357c68f8581020e104a4dec28f05463bb247ec2432412361c92147ed84de0f0a39dc15b0d031ff423845bd9bfe0a3c815447388e612f614a829d1f8511ce7d6828f1f5511c6b4c90ed051e40d2219c3cd079e12f40354325864a10cc14782a5203d10ce817829b20290c9614e82ab2ca906de0db87fd028a0f0c09d873b02b609a416541b78e820a440adc7fd064a1f240ad8433036e3ee48cb83930de110ce21987fd064a11c20adc433064a1ff40ad8471937a1d1c3408fb882b7056c0dbc7fd064a10cc3e48473126a36cc238874a82b71ff4219869302b60c943e48763044208b40db84731f7209c46be85190a0e28645838b01160a020457f43c187823bc41528f0e87830abc15190b4864b0f0447e86d50fda06dc12387fd045a0ef46b990390016006c556815b03220aec15983252c6a16f43a0827126112ab63fe88fd28a928665a28c671bea2ed2482c2e7288523f61a188fc900f0b9440348fd8fda091c3fe944302b60e4c48294f08fdb0f341e7806b0a0e4ed20adc5f10ffa1fb43f2815b07660ae415d83c1283a05220adc15b0fda1ff412383bf11fa5aec00f890491fb36c42f882470f921f343ba87ab21d237c400f94fd0e8e1a1432647e5816239b43c7d0e90f99056e3f683330ffa17c4b008db11ed214ac0db8473048e4bc43bc92431be21f2490c85c90bae43a41e087e529a6004c00f83b302d2056c97394fd0d1a160c3c787f9ad6e2ed23c7c7f915d22d5c3c78bc48ff30dec55587f916391fb63fe824723063da40db83bd07860ae415d82b31a3a0c94978924325ce1a942dec43f0e990c9619284a986ee0e0c5ab432596620dec5fd41b78ffa0c942f885bd0f9206dc25487ed0e8e482405483c3028a3ee45d1877c8fdb0c942f881b70ffa369a0dbc7fd0b7a1f2419285c1048e06dc3a58db50d8e0af468e9720836f06dc3fe83250be216f43e487730fda05141c98e768fdb540c0dbc605064a17c42de85290ffa1f243b992f10ec6))) (q (ReplayFast.packedGroup 6 0x1656708969f0242165275dc87f08913ae688f97469abb45946ae97349c3307bc408951304b60b3a209c11d1c31071620981c49d3f4c345f847af874a1eba747c4952be13a2693f8d7a884f040c122842691eb063447a4e7793ba0532730c9e706d538ae36f850b2e221174a9383e10a16060cb1f4df5889e37d264ec18d23e1192631b8649193937fe8ff87ee8ea71fc43a947af8f5e54326fac4c926b937ce0c488f49be30d94a6a836a9b772ecc9d74db589da488a2d6c4f708b20e7c08a85ad097d35ee0f6839f1af536b68fc8bb29af75b6c9f94d5fa2ca4d5267dc18303124fc267cc4d721a9218610d8860982b011c2224b0389ae3052498c4bf00d50f9e1f3854c85c317bc08180bf073e0b849bb9131035a09140128931160509161228247058d33d6035951299bf0d1c04d93da99330f4c64c4c5d98ba0caa66dca5706f229c264ecdab079e51a40354c9b81a22a1a64cc0cd2249325e2e88218992b120406f45b98d121b1207ac5b70b72078c0f0958d01e931b633f82ca98d717cc8f64c67837204a40854c5f894a12841f1938e98bb4aa41944c3b89ee4caa615c11522b5307e3758c5e983b4fc48ad4c1b848a090c13a4bf983da0e7c90846ff8be61e9c80b87cd0f961b64b7996728a1f1dccb0e43c58a1e1bfc1e24817830e205a287c7b30a1d2f261bd8bc897db1d8c5094be1874a2f84a79806b1a152f861d284bb022a15fc10b4bdf8f4e1fba1b7c3a303da0dba5eec573223d2f6e0d6963a90c7133c4314bc5890212442ec46ff8dfe01aa5d9c71100d647725d2cc87193e321c6458c8709a6324a56dcc1d28ed2896082921c935b041464a47478e92186c3a348e987421fcc89e96f311d126ae07e8066924f5c6413f48bb87460dd23adc2792bfe09f22f3c381070d155e04c808d11b90e1e0388c3a83171e942fc8386818b5c94408407180e22d0a061c9b322aa0394493407180e21d6c062407181860314b098bb30aae030c06288bb00e231540c58a63072e1394066921f2bd2239445b8c6d17da31ac2c78cda80e3584c62a83452c8a01c45ee84e301f2298c066921f11da239c41e890f0726298c4d689ab0f5a315436882d5199a04d434980692dd501c662a8345075203e453180cd09ca487caf488e102d21f440388c5514c6487c473890f11da20f4471889509ca033430285e70da20b544ce9155199a26cc23b813501ca113434986e507a201a4b3692c52cee337a511c7fd229922ee62e80c2831703145e280c281f30d140cb40c59176030c06280f9031522ee06188bb068a0314511818b073a08746af8bf89447030cab18db51177062c0618adb0189023e0c3808e831730ac0619563018a1cec53187fd0aae31542f38c6717b6139430688e123a60de45d28345077a2f7c1c293652c022f82062c18b018a0e7467c80c32ac633d46bd8c98831703142ab80c30316558c1ce8cfb1936325c64e8a631b46239c48788ed107a238c44a8c5509c6179c3c188ba8317030c0628c1f2ac635ec5118a2506f2306c10e818a983f0e7410e8379183e0d146d94cfbab8e030a062c0c50186558c67d8c9917ba4b5c67a4cfb9856030cab180c50aae31542f38c6717b6138cab18bdb0fa633ecab18bdb0f4a163c3c18dbb28f5319e06280c325ae3176ab18c6695af0274b6749b99e023a2c0928f2a90c703342f3844f0fa2218a061c9b901861ffc1f949b99372030c3ff82252db926e66158ad71b5a0316b008c6c81872d0c56b80c5018602a442240c398ce26e406281ed0aae3154a6980df14c613940618c5514c613948e588e7121e23b441e88e3112a179c16a89b322aa2674a9286e5089a03942d7d6770a4103164dc85af018a54122d7cc671372155c62a83970156138c8e588e3112a23848e988e50b2217d46368bb318d606749a294a101ca179c06886d108f246bc22685af089e22a49de8c5c9bcb174c2ea83689b4b1704648c5d30f9522ee62a8a63019a32643689155136626748d788bb089a1b9407296771921335e0688ffa981f1ff41cc94ce8df7037c75b44f989f220dcac386fa908b0e6493a4557908a303c4dc85570bd604443d687ff19ae115458d87cd14c6124c6d248458aae303c985890d137217ac0fc95630f5a1ffc66b84550f9a298c26384f709263adc0658b8f108a2e42607c9b9264a31ac4dc8557044a2ecc5a180ab04562b5c3ff822d14c617ac3d687cb0ec644ec0ce8de51be20e0c6074df1ac525bfa6f2c7ff2d0926e64dc8c2a9b4b032c75b484596e21a6c42249b986f62d0a0c5c345034e26e41cc8da503d2061c0c596349b770e345d94db5868a0de460d455788ce155c6334db387320eea6d6cbb3033a4c1c635484595522c6c5b888451705155e03a8b428aab4e8447092930aae15549364da78302262a6d2d4f327e2085a6d1c5e12909361e2e185d3093d35f615e814c99f733ec96b8bde80eb0dec03a4d7b843a069c3d285e118d6246447580ab070a238410b91d3022a4e5c62e4d5f8bc21ff46358919070a0efa5fcc379183d01d65a18075185503e610e87fd247a0e0c5fc40bf81aa11740f880f9017d347e4c38d1d86d60ad41a3824d09552c2616a97588f3b23b441e899c8957025413a407580ea12aa32fc6df0be6144c3ce865f093901d603a8b0918a9336e184831328952c26584839718d9) (q (ReplayFast.packedGroup 6 0x2384933926b0f060d0c0f683990f5a0da417382e506d60a143db94d319d6474c45e89490aae297444f81b314c201c408a852b0be22d3c89a8ff1031a0fbc371455799d61eb4a2385571d9906ce8e588e524064b8c45b88e322b223842c885f509d21a6c91481b3083149ae0f694d314d1499e1cc855f24c70dec52c524d822a01ac9f847b78f6e50d2122c0ab249a368c476883d09de0e647769131048a498c9bb81ad248b07b41cc87ad06d20b9c1b58287050a0d0ca67811905aa032c09a80690ab62374922824d1b01156e3d680110796156c0dd80d91dea1f040388a2f2c8d498e1bd8ad0a4b352ecb5d8fb8a4af5dac198524f81be3254b05524d8732157c5195245849a0bdc3269721262200dc9c889cd0cb63ee28ccc39928ee3bb6072899c940b284c03849e38bc2032c27789e287df0fbc32748f3834e3fe40c0818727e23bb2406c0732606203430444198a4e05cc07788d3083206e2259c5ff096623cc2839695020e15bc2e085d32331263e4c783811409024e28c80932eb92f5e590838117ad48f624b8654947f28fc90f8b6ca477136465a5233a6ca48ca91cc88d1045024e28c8092a46b2f541c08b1ca4672ee496b8b48a4630dec5a54c538e2259da4facf99219214dc870436f8492091c1b789f4884f17142b68426988b08e4685480d8b1a2bb2268cc4509a2314a3bdc4eb09ca329a10bc105135a15f410b43e78b360f9a0bdc5ef0ef500ae015817a8b0f161c40644138826383a8c9c533070205cc8c94bd3838e59aa5bacb752bd91a6634c8b66979b57e41664b1b8e1e54d24fec5110949260e4fe8381130529b65e98381163528ee536838114752c565e68381162948b616a80cb1d4d48967f187911fb90cd69798334956f2adc0228af8a01b06d47114f2985aa032c7b9900d1d4d39e67948e79024e434a7ebcdcd1a0e04a46904eab8c66547a713cfd71d56049c7134a7d94fa298c3b48a528bef17dca124d0ba9e6342a911c38107162c3a456c3a11159488626d961a901b178c406521d9c463f642108fdc9ca73bcc0948e529bf704940958dfaa43704a4741521989c629d290bc19d0b224d1290ac8591525484e0c2884ea41b09940a651dda3ba13742658ca8a40f082411943dd805a0f7266ac19302cd280e26784e519812636501898c973733541c08b9a99c7338c6748cf1099233ca900cc6103e5338690096ee99b333646705201aa7e176281dc03501b247fc3b7952694070e0450141ab835640ea498c3cd079e24c28ffc01328e112d625a89e6a3f70d7c16751ed8162495a8f5c0ad273932462f98c910b15477665684c91981476eac4912d01bd475697b923aa3a3002400980d8a38b17c4a3551c18162050492b519ba33657328ddc03f18c2063c1f551b98162115a02eca47070229ea02cc05900b921b62e2886ca357013c85151a78b864eb28c9c175158945862e293fea2a3174c418514f834e08628a6cccf07022e528a5c239042912c611a84b0954b13b455242efaaea0bba032c45900c945062b59728a27f00444f980daa27b14dc038503f848640fa0ffc60303fd44d693f8218a21302a41a183eaa20b0d8c16c4fe79fce09fa879c03f008e128a031c11720ee018a876d6c31411428e014807a81032d7c5ae8b6101022d8a83fd3e1086a24b283bc05f022d0a8621082a0a0eb091c8b290e882f706d40bd40338cb200cc027841f295256fa82ec00107b540fe3358daa81a700a405395b52792034a81bc14301bd40ce0e6823895671ca43f64a898e6e4f32150c02d0ca60a849c695c494ff29fc541c4e51565216642c8a8894ff29fc2718a8294ff2a242748a7ea05f19949db501f8d8211c280cc09f1f5e1abca855017997233241e98caca02b088c08183a529791a6634c8b6a87132cec1c48b3899c34df467084df19d9404e26f8a869d6b01145574ead8cce11c2746c0cf170132167468ead0a6e3ad25decc85008a2ef2808d5ef179d4036630976aa01344e43e790e906493ffe0c787dd2d5d3fee22d9183207237927f9c03526ce03627f3c03527953f361a481969f53167403848478b3a4c3442386b89d7313ec22c97731fe122ce5ff83d317f917e61c080cb01a229d22d8c8b3284512de2958eb8831713340c543fd896e16020cdc7830dd6066c1fe85b083371e0c2fc869b03360ff4a064fa58082127273bc1ab03d24842442c45909f653fc73b4283910a0a0a7c8d6310bb13b9e09c81450596099c3a44d1d8a1e1e242f9912d22725bcc773972099bf0c64ba797208c53347431442ad90c207a4081821b034e475c66f85510ad20ab27c3c1872da11bb601886ec9f07562c9f14f7b826e02b422b82749937032c64d4f6d81be17bca024f69a3e646427a4c5130dbe1d227a3c79120fd052e3fd850302951cbe269869b0e5d3c169f284429213186c221472f8dd61cbc48488bd23a6227a776d43d0809314634d8c5082fb00c40be4eeb886654aa66fc21b19bd3b9e3db9732955b18c4a5b4941822a2ab248bc13928290f7632983dc8fa3133c3e84649879a19221b7c7b306dd023e1a2808e91b71fcc4a047b58f6a236a09bc137122d03be2f280ee96c701c45b14df38b3a37ca766cc1b2dd53b062df939488f7306c23d498799d6261a483c579120d05f632b817c901320243e44e11848e5bd2445c5ff1115) (ReplayFast.packedGroup 6 0x258c2f0860d019601bc8ad80e511c222f44ed88c70b4e32a466287831c4a23622d3c76d08a204641c089630c0a148c2d38a3180de167423b87ad02321f4c22886030c0a3db406588031e55169e3b6845102320e044b185e10c1a23b441e88e310a6238445e847700de456c07280cb133a276c4638cc3195e01a4ace8df50b6e113465d838303ee582c60381690b4d1db623b806f18561db24a5c5f914611db623b806f034e01ac3d68a6308ee1eb403581ed08a201bc30185e107020ab46a1876d089a29cc53b959311c222f4952915a90cf219c4a54a63801e00846bd4a318b3a152c4f0816907a24e4a314c411141d0ab615684770c5211441c08a6314a629f48df447786f6114423b462990ce01ba156c06f055a30ac156806b0f5a01bcb2281ed034e456c1cf8628855b0dec228806f070228ec4fb82ac93b70e0465f8075265232aa3b6c1ed034e086c8eb876d01363e0a4ded22b00dd258e92d926492bf0e0461c48f589de4862469c38114b5085e8c782168ecf136466146b584924af229cc3991a1511461cc806f043a363a200c71721a10ce6bba8f7c80df1144200806f06720cd429c44018672100229cc605070214e2228c33908a10e767188fe5024e3ada19cc39d06710de61dc827e86730e0c19c83790ffa5a6a1bcc3790ece472c476883d00de0ce41ca81ed0f5a0da498e876707fe02ac27780cb05aa267409a86b501ca01a45f3913105e25664036864313b201c40c9867902e6493c7ca437987fe01bc52843398ece0ffc2f091cb11c6239445b920311a605c41bc8c3314b230c46f68339273601c44de87632d1a47bc2cd8c2713c20f4427293c291a701bc455c37b17c5224623887e51d9d1d9e0378767070615744228acc8ecf1d9c1ca81ed115601bc3d68369263a0ffc30186050e2a368c27788e311da456441e919911224ddc898856d05e2566431a880911a623d494c80710be254f247ac7150f5a0dac06582d511ea1f0cb838d0919c211fc77b48f58f9e17cc56480df2d81234e1c18ace91570ffc0378383146122462778eec8ecf2b441bc806f158114e61bc947f03322fe461144dd828e11021ffc3ff07061146037838117c9109e2f989ad0ade3fc2200c38100de0e0c56243ff844201bc1cc95070ada0ffc637842687ff510c1dd43c587062b0a170d14700f909161c08c4080df0b84122806f070222ac1a683a306de0f12170c8ab03da091403786050c920e7c5fc87b71cee33ac2b68199035a0ffc3d688dd06d20b9c17084510802179a228d1cb11ca480c1c08173247e2b6c9fc83330aae30d2170c06f0c0a0b843c08bed0bcd0ffe30288ab00de2fe40d6856d073e33ac73b81ed0f6e0914324838115f22bec9b5858f11d623843d688dd06d60da4173853907fe2bcc200c7790be232721ffc38100de2bbc068802711d6238c44a88e10b1e258c4af8199048a17d429388d307fe2bb48a18af127ce1b3c44843ff8bc24fe41e984dd13fe0ffc200816d08ea1d943b3845091230e040378aef01a2091432485e122861aa4578844f099611d41e8946d1216203601c8fb88a730e7c0f687ad06d20b9c1c08bf9033239dc3db864911220b843c08af10bce0c6429392530aae2bb2170cbf90ada0e7c675864911ea0b8462244778702308a122c38100de178430288ab03da0e7c5fc87b71cee33ac0cc857f035a14e49d787b310ca422412283fb056e0b9c142823900d636eca8893d3049e19f44ed8333063240245a794471a3a17042f3880d28f2238c57b889508ed14e6302806f1156178440185392396238c42988950f5a1fa4b0f87cb0f92179c2f986cf01562b6c2718c0e8a73181403783811156200c5fc81ad0ada0e7c6758e7703da1edc2f08af712ca2be457d858f293223ac47188e522b222dc46e961f0bce36943b197212d161e4c29c8aed0d260f4404c963c9b4b22ac1cf81ed00de0e0457b860515f223ac47187ad06d20b9c401961f0bce22544b287cb0f9236942f98aef106611dc068823923b63ada455c38100de22aa607c0d108f216dc0854adb870230da23bc38115de138c36880d108ee4f9c1e98af123ea2bb23f4c7630ef2284c2f3406f981e01ba161c0df228a13d41618f7a8deb3cc478987911e751ad635a91752e61109e11083992a0e109ca69406f873a01ba2adc25d056e37fa1f7c2b504e9091656d86f480df02ac1f784ef048a472c476883d00de156c9188c3280df0fbc2778245239623b441e806f0ab70e640f687ad06d60a141b482e519d6533c08c80cb05aa49142ad8009035a35ea037c4ef0232472c476883d11c6214c0fc837b01960b544ce8135009a01bc8f585e7009a17844e589c72d1a03d43f4884ea3d7238c429810b1396271c07ac5e101e90fbe1f7824497a716745e941db83b630f28eac0af240144fe00f913e9ff71fc48ea4a8d88ba3fea069c11b01a5157e546855e89f313e48e646ed860a1bb2671c9312a590cd6925833499b333646714aa582322a9283fc13b23d540be24990369eb741fc8c84ae395c647420bec30502f93b061c0978094db01c45364d03a456340a325c499205d192632586489c33577c6a64b07899e2c1a414c8291c31317e7ad8c5e98e7006c6394e2b8a5a3b022afcdf31c5513e654684f887df0e641f7855f14d50fbe1f78a058ec61de450243efa396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b020bcc071005e01bc07c817911fe1da45dc40f980de2e7a07ac02d01e900de1a28230805f067c0178037144618140379504806f1cec017c02f033e00dc1cb8a6a81df06a4a1e967a806f02ac017819f00e216142f0844f224e238447188e5117a474c8ac88b701f20d14b2281bd14d225243c1839301de23740d4803714c2068c44f80e5287a297207cc34d14d21e0c4a28947083228ca077c24d012a249c7c34037822618a2017c19f01f202ac0cf802f006e03bc03882f7069a0e5c0acd12711ca2b7c4f789f106dd03be0cf802f072e31da01bc06f072e2eea017c19f08ea03e41a18071069a0bdc2c2802f0f06449c47288b711c645642f080ef013e00dc1e7962b00d500de1c987ad100e368403880371d9a5c6422840ef8f0601c41a682f70156449c471915902b203bc0d983c713a60f920acc7ad0726368405580710b0a17844ae8ad5006e5a2c3b18450805f449c472920311c6456442988e122f616140ef806f0bea27ac56e949313d205cc509934b021603bc0dc80e50852029c060802f0cae01a40a682ad0f0a1dac0ac8914855b0ab4627850d01a2316223ac19f01f20d0c0cf80710b0a178430588e322b211d45028071072636843d6858500de17844d0803708a111d61c980710b0a17846d0860b11ca22dc47191590f5a0bdc0378abb157a256c9b5803708a21d8c8b6968b0f260f4455c8693013e2734a368ecd232e07bc0b340379b421eb4ab6803718ba0da41268810806f0b9c1728a2f06365dac01b827504fe09747dc94bb0d82155cb7c445187260cb4988833105ce0b9412689872a26021412d8ecd059e0b1c33f9438837b09241218c5c833f06f40cf873b14b106f6b00819f08a21cec0de4451833e1cec227c06f14990dbe1b783e4833f5804038837b033e30c440d8be28833206c0d983e4833f0dec0cf8c3287cb449c472920311c6456442988e122f6077c2c283e486df1a6c50981b30f1a4c520cfc19f01550ab60ce8418833f01c41bd82ad1862449c470917b03be0dbc1a2819f14b20274113915d03324f04acd419f80e2449c47088e525c6238c8ac8a59068a1e0c8e988bd044e30940cf85b12b360e146148c2727161f621b7c07106f60ab461882f706de10542c2912711ca480c471915910a623848bd81df1396271c56883e582e6284c0ce934b021603bc3b281b90852029cada802f103e056640e880505be05621b7c07106f630c43c18ad103663092156c37b00de2ea20ded2d714d504c60378bb8825f167430788172aa101be03792db00e901be098806f025e114403a860508ee189445d80e50702178406581bb0706301a0ddc4ef161104c64de807500de106c1c0860500de114403a837b06de11dc31288bb0bce04c42f085850c16238c8ac88e1117a282409780e50746330c0dd84b7195d06eeace81bd1bea11343728cbb2c1615c48fb413188a201d4302806f08ee189445d80e5025e13bc2f385850bc21e74304412f80ea01bc23b84510702189452d41098c0e235463d407588a20e046218477026201d4084806f03da04bc30187ad1a86450c1cf8e60825f1eb46b6855e821301d423b81ed0fa6180c08487ad1a86113409785f108a21784302921f09ca03344718895190611e2097c06f026201d42f8977b08ee06ec3d681090232069c2288605070230ac6bd81832a4e54bc65d88f51461042603a806f026211dc22883810be25dec0dd810903064b7452d410990ce307203ac06f08ee30ac156806f0262168c23b84510bc20e040848cbf00ea1364227921f019a456c47088e311da039445e8895107a45540978ccb00d2169a084c2ad224e238c44a88e1117a11dc3d6810900de04c42d181ed08a217841c083e522b60e7c07296db01960e0c23a84e5118e01a42578c010b4f1abc58344af83da0e7cb6d806b11e511d603588f317fd0f96156912711c2042408c84770fa61144037860507021484401915b01be039406592cb196a488465d410988ee01bc615846700ea0ab489388e123a6238c8ac84770be627943d688ed107a22f409881ed00de069c2288603070211d48ad839f01ca0424b6d80cb133a231c03484b70a161b7c715960b08b60f941c18c01095e1b9458543e58a16168cb22878107ca52acb9044b787022e6c94c88f3180d11d622884d912bd0ab623b806f08a20e0443382ac826311dc0378c2b0eda046423b81ed08a201bc30185e1070201ac4b1860d11c2238c45e88950f5a169c098859d245617c46a1844d22b60e7c6698f6d01ca5b6c0658cfb0a920f4489284b708ea46dc65344b78dbe11f43ef44758c0604c43b6811908ee11441c089630f5a17c4037859d096e181428f81ed1a86113491585e10c1a239445b88e3112a32a465a8c010b1a03344a58475198a3abc3b1878317a6512c3c984211ccd04c63b6845102320e044b185e10c1a23b441e88e1117a01ac23b806f22b6039406589db026223644e08a631bea30da531c4510bc21834037915b021e0e7c471915903da298a4e0c0cb070232a465a83d3054a270246cc76d0702114423b811912c6178430688ed107a032c037915b01ca04c447088bd13b6043c1cf85a70f5a238c8ac806b03da1b7c46c8a632b3a1134b0582a5053a14c46998987007e3652531c7ad2db60e04658929917fa591468f48d98eda0e0422884770232) (q (ReplayFast.packedGroup 6 0x486b9184130242049c74541fb811a5a820f1c33102be0caa0f0c1e10afa104448f41e1a29213142ea913483b329c454b8a35149e598454a41bd8ad215f40ec41bb8b9e4b9c34481fe8367177c48c417990024ec20bbd4e5161e539c936416d871a2c3a0acc301215504d60d18b9c82630c8456c4109a18639ac0938f1881f339f473885371c3903d626b84ef148503a62c8819d240a5422064c31b1ed2153201bc44d18a500be00387fd07e601c42c285e10c1600dcb00802f11c6456447080c925322fd49d08be2819301c42c285e12c0200bc0378bf30186329201bc0070ffa0fcc01780710b0a178430588e322b201bc0749299173d00be03885850bc200bc30588e122f6001c3fe811900de181407a9601019200dc1c280f91ef20804a1580e50ac204241bd8c32821316142f0860b11c6225447091d300de48cc9b187db139230a42da86e509f24a1c6138c99184903e60378bbb0bc2182c471889511c2474c07c40378ffa49d401b83be81f30464037923326c61e7c06591cd01be2f0478084e5054a46ba07ac0710b0a17840178007023201bc30296010192030c63b40c98ffa515401b95028187182c4708bb9274230c2003c0ab00e216142f0860b11c6456407a92992c02001c5fa80f5000e01c42c285e1005e182c47191592532032407c81bd01862fa2064c02f09de01c42c285e10c16238c42980f903be03240bc915901ea4a64473890f11da20f447288b72c02001c2f981090f5a46c406582d513c60b0c551813501d6039c34d816d00fa207c4d787a0821303e403885850bc2182c471915901ea4a64b00800717ea4b5c5f140f981ea001c03885850bc2182c4719159253203e207ac383000e2fca061c5e10c16239c48788e3112a046430282d50186278a074c06f289e2e9a003c0ab005e01c42c285e10c16238c429800703be03240bc806f02121eb40658aa302d205b440780f502b206ec07380eb0b0a182c476883d09de0b5409a88e3112a0e5c293813113e227bc0748c5a8263046406f83930c1623b441e84ef05aa04d403481bb01ca239c487860502621704a9c8177068a4f9477b85210b5e477c15b967082ef046430282ac82b301c42c2802f01962a8c0b485e10376182c476883d09de0b5409a81df11c6214c0648179072e0d3429385f3026201a401780ed01ca01c42c285e10c16239c48782f702b231941a28459228a4f9462891de826306ec07380eb01da182c476883d09de0b5409a88e7121e239445b88e310f223848e987ad069a0bdc2fa878303660b0c34a869700fa207c4108877079221a4454824b03f64d8c3ec87a30e2e08fc15840f58c1623b441e84ef05aa04d403481bb01da0394473890f11c62254470917b0232181456e834527ca03d406f8ef70a4a14848af8c5913664554372844d25f103d630588e7121e17cc4f68c6308b21314372870f0e121cb4b90926e81d31b4468082e0800f02ac017807101d223fc2f085850c16238c8ac853b0ec604241cb88e7121e23b441e889510f2214c1c984ef0f5a01bc2f080cb05aa06ec0fb813503ba16dc0f181e1009a0dac8aa8281000e1b3c89c85f317b226a407a4007805a0b541e38ccd0562205411d800681eb13bc1e385e101e903a6055860500de01c42c2802f02321784305810907260ab41a284ef01d2239c48788ed107a1eb406582d5026a01a41c98807175e26844d886931d9903a608480ab072600bc08c806f0c0a0ab41a2802f019601c42c285e10c1623b441e84ef05aa04d403481bb0c0a01bc08c817307260ab40b6817702d2239c48788e1072e4f94074813085871e4c9558ccc836731ecb8f968a81d303944cf899b177603a45d88459228a2eb48ef4109805e01c42c281090cf602acb00837b18660dec0848071005e06cc0d882f718621e0c4e389cb09de05b42c285e10c16238c42981df019223b441e88e5116e0e0406582d5037604d407580e7100a207c444807d067a489a084d601005e01c42c285e10c16238c429841909de23b441e915900de10a401780710b0a178430588e107ca1064277836f11da20f40d9834503620464037817702da0dec4d289a317961e0c06582d5037604d40848bbf01d22f0c1618f0087cb00bc03885850bc2182c4718853083213bc476883d22b201bc3fa83e5085314ec1e3837b13462f2c07ac0cb05aa06ec09a81f7009a03d220cc06f06f62f1a1f2c07102da05dc0b4802f0b0a178430588e111ce243c3fa836f11da20f40d983450362046403784ef06f626944d18bcb01960b540dd813500d24f940748bc307ca037c5e08bb513625b043c896be81d301348e988bd113e03a417043e581ca11648a291df0d362efa1b7c06f179106ce01781b30c0a01bc08c8231116106ce01780710b0a178430581b302f205cc302806f023208c41bd8f29178d06ce1a180710b0a00bc3fa85e10c1623848e9860500de046411883bb070a0dbc0d98ade86df2ad49198abe855b08c46c941bd8c16238445e917b138a2faa0dcc17310ba217c429920318cd06ce96b8ad082f3239490188e310a623848bd81df02e606749a596e7021500be0388179005e206c534402f805e05e4528419f8be64e220bcc73b0706067c7e6807102f2449c4719159005e067c1a685850bc20e5c0d9853b078e2fcc8d880ab135e106456041b382e6) (ReplayFast.packedGroup 6 0x4c3468182672af20b842548007169112a61c18b9685c30b8425448b7851e594a00cd0d7003242d2458c8b1053a0aac86b48b1a0a60a9481648ad851e38ca454c29b20e5227e86b82af1df1225e14d906e91130a6c152907090fb2d1443cc37b185921de15c815090d315f42b692fa90bf0c1c185904e90b3190c31a86e30ffa36c240dcbcf07022c5a039c073195a33042698cce901f44c4acc4805a492522453c42e180e200bc17047df9b924bd46a847d9a0f6425439090a08eaf3cec79085371d41083ea3b8887041e44a2373d02105523ba2322d55305561912324cfbb052a3f42322c2a91e6d18fe2928eae8c6f0ad40a445b3a4720cf2267c6370b6618fc26784d919e118fe90a8637951e18dc26b84db150d18de5478a8509de33b22d9ccf310b21394677459da0e60a8c77243cfa642493200ec01d079e273a296c247049213f2294c247049222b2282c381132913f60f6846c803b0e04010800f003a005c4ba4433848e090ca5d43cf89fa0f3c1238243064a11c41218249076a10ca27ec24704920d941e784fd070625e227ec377079d10ce3df8310879f203c4db837b12e50f3600886bb0d0e4b9c32687570f950f2e2e194c4832f004412386e682031044080964081bb065c1a480dc832f0f2c0cac011044e0d240ad809b032e0f0cb6591e516b2306c03587c30f761efc6bc94bb04ba1d8401e8195033e223a1e5c1110692056c04d959b00d60acc1928d0305af00bc59141b9844e30141c08b3083370aa480e411182222cc40888381180a0dec7e68bfa822317b4ab185a10452365cacf89330c3e4afc263850503360e0459b8b3516522cb45959419166503760ad809b00d60accacd406b84fa4dfc13a401f86f61ffc5fd401192ee00442f883cb003e16742a4816900d5007e00f806f134200441e5806b02d2193c3bc801f13da2574a2e89b480d701ac00f806f134101ae00f89ed0b1e01ac1e58aa30182032c068894918d6275a00fc939003e277a066c7431d9d008e24983c6803f3ac400840198f224382008c977070227444bb8011005e277a008c06b07960044011801f0c7e18dc00c8529022213dc27e86b1019a265c4c589851302491c1e981b8819b0b5c035811109ee14a41c080cd141a037450f42d780d6044427b852913e6206c06e8950819b14a42f3838100d6044427b913f09fa0f2c16b8a1d1412285c06683d30ffe3c8216bc38100d6044427e84f70a520b5c4fd8a1101bb1ffc06e42d7870218dc31f852900d6044427e86b109ee44fc1e5869b037237bc3ff80cb1e6106e67fe861b220504464f98111126210cc15e85b30372269c1c08970837321a429489f300d60f3c1e694a703720e0416b8998837327cc219811112620af42d9801100462834500852d0b1206440dc45b38022007c3ff80d9036d06e649880e512fe206c117885f2696077c0b9819d03723dda296c52913e618fc31b95631ece206c50486b113f61a6c27687df21990b5e1d483810716206c16b89971326225c85c895909da3d9c4c0452980d6140c3ec411180220f3c296801f10ee044429480d912ee01bc4a985b32c1620122d9c06f1436191431b864914561b8cb60452980d600443228023079a007c31b8019135a1cec294956b0dc6579c148411190ee01ac00886450046007c31b80190bda1ffc1128111291a188caf384f70dc616ca43bc877131e17b44f2887912fe0dcc4bd487990ee263c2f689e507020dec4fb487780de25da434c9772c020e044e84797872a240206ec06b0bda119c0088645003e18dc3cb86e301ba1f34a3590e90521219e72d84212191217e4b2838112b1217620e8e6888d7217429b846b1fdd21767178ff49037250c1c0894c902f0aac81a480586f627e23efd0ed05aa0b4c4a6472d8e5a41ec14d90e28fb70bd419647d98e0610ca16bc97f12860b5c4c947a3827202b49c88457065d1e86249893e8f3b17542e28509093d1e3600d801313ba0c04b7847858e1e30ea3c0d22b005d1db68e993be8ecb0a1474445f58bea181a396c28f054a427a384d14d0da21a5a35cc6b920ae0a6c81146b9852a0aac84f469799720e045bd469587022dda33dca0707022642334c4db09aa32ba0cdcbfd180e302c600819b181118a61c1837706fa2d32307c0d508ba20c2305d10b21ca445c39491108803100486690d70e324362200c4010e461c7486f44018802433a303d1070e421c9c88945f58e3e1ca488645e98bd204740928f0c8bd33d940958e848bbf2a443fd82348b63177c3c1949c8b4f0a6c7a545619f720c945db87e48abf1cec63a4557851e3a4429b8ee08a770a8c14c84f99f1614dc83744dd8be214aca5d83251af203543df87bb090e3e447d044b7a26e0a3c2f444afa18e3e5c29b90da895b0ee423bc477053a0aac7ef44779f5a0a947db4475855e438a227c29920d910a6753829d1d45106618082cc882746ec06f43f39f7239d419243e589ba111a064c31d01910f263309176878f12b4ab2438d845a1ffc1e142e185c24cf20b6c16d16950dbe2f786b88603041c67a42e1815613a459e4201840229fc540901315250b0e7cf830706120be47c042b18cd2166443e423f847e00bc51b42ada88e09fc4e19448850328e40378a64849729240378a94847f336c522423b949600bc54b420195062a9467484e119e1))) (q (ReplayFast.packedGroup 6 0x25dc151870b13224372108c9c70f561eb41f885d30022162c28884c704861ea42ac85f30206203c4e487c901ba1e3c12e86cf0bae006c88288610c1e03dc05582f708ce14cc4c085690ad615b42c1921104220aec47786910d2617d415189a585c621f22facf3b1e423c2470783ff8eaa2e1a008c243138e1ea42ac85f30206203c3d587ad07e227243e480dd0f1e002c12e85d710c2183c055848b00220534138826d0206053c111811907fe0b4c4d243ffa216439485b95d521aa1c3c6ce83ff0be927262e985f30f7a1de425188132315271e2ac85f30206203c30187cd0f961b6418e89c307e25bbc4e2cd3b054637824e1c1ed073e53aa407ca1900161e3c3d681ed073e1f2c407836881ef090c07b49c192fe0f0a2acc2430ab203de11083990a7203dc68249bd97062e2455386d3165926c603a8b6516c22d7434c93dd28a526be1be8b2e8fcf17d45c284d316e517d627484d716dd0b8e398955d05c5156630785f30ab253e440145598bea183c2ac88028c0f1f9c5b2407596c601d466445598be6088c288861f0ada475c30387bb0ab2255441d45598ada17542ac4607844614442f9861f0ada090c252849d0796261c2ea8a2929660c74108932101fa25122fac60f231630bc4014401880217d439286068d1718ec22d864c8c1f040c28986df0c1e0534ba89151261a2d3c4d7460f84861a2c336860f0f52079c3528dab1e91183e345930d0a261b7c08189b5090a090c307891f0be620ec5a7943d23151a2e28986df136205042f9849d0796116c3e7824314520c8c49386a50d163d224d8c103048626c24dbc0d503d64a824d8c513029e03544d849b5807e00e40a649b38cc21d224d8c1ab15c926be04f918a93531a44047468b8d4a1a2a4d3d30d093920ee301883b1347090c0128945134526961518e8b1dae3cac5598f309347011c24f49a1848606840649320933f194c20e867119cd218e08a81e0906b0c0416547d18fa2218c0768835054a4a5a3cccef30f320a94ab38f1693370c7418d853a933317442e585d7015e54cc0e081d0932f53f4164454d8a9a21aa4cad1d101b20e34058836a93275a4401249918bce2e3c5c8869b16e1263e12a828f052a36324c5d00901620c924c3c5ed0f9d2616630850d1a9d26064b48cbc92ff01b41bbc37707062ce2497c2a3054a3cb2032c0650e265ac45e6406580ca257c1634841ac1e342211dc92f1d1a08ea015c2a3055e3f7c8548e5b1f320edc0fa90bd108200aa4bdcea7054a3aca4bcc9791dde0a3c76d497985460a64834497592ea25c64b882a3051e380a4bac97905460a644ba49798cf20a3c76e81b51d2121061a79743108125de7078f211dae13cc798478fad761e3a4bad06b036a3e2a4b8c9711c0925ce9318a3892e30a64722496f853641b2454c96f1152435a4b7c28f054a425a435c0710aaf155c15182a51e3e3cd429b8e9a8f2f1eb4a4594ea8a7714ec6c5455793ea0abc516453b8a76155c516478d80320a6c32cd07920d61e44839455d8f5a1e5a176c7f90f0205b60b68b3881ef035c07b407982ca0d84b1a82ec804f0c947dc80b1000e242c8c280e1004e010423b8139028a19643c682a52c863d347bf8e35205601e40da855d20491e367dc832501620384020890b01821e348238e3d209a107c036903d036a2b2c5648ac709c6273435780aa8cb311dc155829d2c863e647af90cf1cb61964026841f10d642d41dc90e290d706d4435807c92cb1b1c047478d9d9247f47c2401180221e323b2c0110ec90ab600882ac92c70044744495f8022359a0f0c01103c106ee00881ba833f00440cf4539802214e2228c01108a104be008812e8127004404948f3802223ca2adc0110ab5257600891da92b700447fd4959802241d24a9c0111d7107fe00881fe92a3004489a494d8022337a4a5c0111a3922160088884929300446af47af80221eba414c0111051251e0088d5c880b004420246ff80221bfa062c011018923a600888e8928b00444ee494380224fca49cc01125bd24de00895108ea700443a940fb802203ea498c0111d99249e0089720923f004493f490780223842480c011120d23fe0088a2691cb00444c346b780221ada46ec0112c7d1aa600886a891b30044b7948d580223202463c01118f1204600897648faf00449e9470580225a1a23dc01108f51b0e00886c28c9b00449cf4479802256421c6c011102103de00880f685c30044a23422780221c120f3c01125cd06f6008925e8343004493e4195802249420c5c01122c9056e008891e81bb0044896408f80221932012c011004901ae58080a90719001e39d80110692089c0358fcd07760e141e1809b037a056caf5956301ba1fd4047922b030201c4ae383012eca054450780c113ba131c003818b0156514c5a488e3112a17740ca8b5116b61b440d08478832b514c47091d324662d2a0c5cb95172e2e645ab8b1d16f64d940f385e303161b4449b8b85112a2b5c6808b72800f004404d822700d60374047815b030257acbb28349037a0c045078025016648ac0a889dd12de03047e683c30fea558c1dd8385000e32840ca837b193d06560a884c7037a525c1bd8ca3191e1b443eb81950a3a322c93084c4832b55e4b678693246e324a035c3490136056c17b806b02d2089cab1873b07760e4c1598195064a) (q (ReplayFast.packedGroup 6 0xf9a1e2ca1b023201441588a1d01be21ac1d9822b1d3e064c5119491001600e4513839312ea0f1454d4a278d8240e2511c22b1d3e064c038930d02320ac406f8801003a0a442ab866b295e0ae40058039037640e43098a088d0312dc34082a3053a0a3c7d5950f1d491a067e18299052a3a9ca878fac81a7034c2384051944601443408a1c9447014451180d290d72874036927480a3287403680508ac3124c06f418f806a00f40e84051943604640c791b9143a063c98680510ffa49d468194551432002c02196bb207252fc2ab8fa90a99063e50e8a1b023215840c78fb88ac3287436085611bee35c22b0d27514390f3605881c080a3289c50d811900a20f3451543e7856640e413a82770d5e47fa1e6c051143a01b451784771ae60eea0c7c7fd28aa1582028ca1b023246e450e806d144e286c08c8231261a04641e183bb00a20ae41c98595079a00e4b2894af04a2006c8ff818f07ce21aa517ca272bb6286a2b0c0b12d761582515c231085111d623a8f00944f28740368b4714471ff450e4a1f8f5a5beca754a1d94022f9250dca0117ca1cec5284a1780da0f0a509d46b0fca3ee2504c63b14112846238944d036d27e63e589f90f91283680782ab1f75282632189f6940f279ca918324940b1b043714a0187022c8a4fdc3e123de255c947877108b6023a4d5d1d7035624da4cfc71d133d1a2e319868a8ecb091c3b24337866e235a339c0ff2a3106e611481b8835b06b44d54101848e19ca041c083020127be1a38f86926300fc83f46b58d6a00723ebc2490eb2023a294c5290fad233e4038930919340ec06f48bd8a6231ca45cc503022a27ba2f1c8cf1172232445e83d30bc65c4c08d8df493f31ea449c49f7927227ce0f387cc93e352ac48e49ef8e06130a097c1a9025d27b602080d890f721ec71a49eb84aa0a3c14d8dd493d30aec10c49e5848e18ec32186c118bd278e14884570649271e4e38e5493bf0a1401249dd85225b2ca5d49db80ce00924ebc31b2d95274e88f845693a32a2c188819302be550249dc3f1230618cc6b4470b85761d222f4c5e91b1a0a946ca45e9853a0aac6ea41258bd23bc47ab811f2161047608e81251cfe04ac79f4125824a59920ddc1bb000624ec3858e12939f3ad454c49b38a061c0c4d987fb0985203e0dd918d0e16203c70949cb869609fa307c9cb219d06ee0dd860e939b273415282ab1c69273672d829d1c79272e155902a93930a7482249c7853a38da4dbc29d208510a64db82a3085126ce0838115057226ca4dbc42905523eb24d9c7fb0a0624b4ab0814a9363059419649a19e4a0a9477b499184a252444d944c3898613042b4946292df00b44cf496d871a0db24b2c6a5266524ee407896d0005235e1c08b4890eb2da40378cd08897112c43a88d710e6209433b804f0ca61084279869f2d8201ea47accfd19fe1762460cdcb260121866e88dd30bb120ee6928c4b1bd120b616982d50ecd203e4b68dfa8ce719fc4b246298b1e1e44b0c8672842318a4108837b06e62c9a3e3cc3d00de2cea3b3ca7900de28f214fc053053d1c9e3b387210e4e44623b3d10f0e364442391c25b00491c360e382388e17049408f8e048377048c0dd460f9d0e04b490d4607891614922fac48f232916d6afe8524823b3f6c757811d1e8115662d48559100916a62d48a790b57139c05545a989ca138c53d45598ab216a427a88f5197516a627d876714f515660558cb909ea13ea27ec195275d109e38a84e309ae1a5421344fb89f6330426d8a7889f713bc26b8a7688c301cc1c087e6884f311c26b8cb48307060c01243cdad760acc005949104ed0846592838117ed06ee4b68e8702363bda082c105217a0a3c8424105854a25ba07cc91f1356009207bc0110f4e17cc386824301ee1f3c33588d917660944514875921e60a44432918281ef00442f983a5020644c4121866701ba1ebc29787bf23f203dca4889b508fe0f5207bc0110f4e17cc1d281032262090c301824d12965bbc4db9519004901d687090d30e46436a008c559187e156403a801101a7286401f81b680eb183c055807505a603dc1c080110be61564069872d0cce06dc06b821109260dcc67c8b5281ef01d400885f30ab203dc069912a81ef4bf403ac0f700ea2d9407c8383180903e603a80f70ab217cc008860701a71eb40f6846d063a1f2a03ac60f0156004407b855908ce01bc5b58105037616ac2da879f0f4a2d340f68427261a2d8426b83cd08c25b2ca48800d007213ec32780751362068c07c84150a1a034c79544fb83da56642364461815601bc5b585f3094a1f1c286876316ba5a2c5b443cd9452543c94841bb820a03dc2ac860f04864c340dd80d7143106ee0378c6b079a2da2082c0f700de2dac00885f30ab204143cf87a50f962d3418e84fc820b03dc0378b69002217cc2ac860f0486093412783cd09f604149058459135a53fc2b4857b042211840dd4211935a15a422c91f509f653fc12180d5042225144d0918a879b163c5b580ab0d322d849bd84d7127624f446091e728a618245b185a9118e58445ae42118be6090c27d8105241611644d694ff105a0f342b481bb837620ea008c1030be61564307824308ce203c4e385d30bae1ea43d687ab10c20fc43c7801b220a27243e480dd04ba00442c5850d042255bc196826d04de) (ReplayFast.packedGroup 6 0x2acc9b28a39127a033c09091e716f602849fd8a3e956700bc64d4aa79b32366c2ec494f88aa35c44a74aa59a420a7468b494f80c229fc11886c108aa559c371865b0cc62a6c4a7842b1549253e15b894e954b55f405582311d9e2a141dc8ba30a4929fe3608a7f152d2a6e417957d0f223b3c1dc8a9995320aa4151902495333bc414e8ebe952f1cec3714a7f80c21154333865b0e7602ac53f83b92afa09dc13f82b7028e2a14549c2a3151e1c741549030951f0aa48154a858a2a1c7c38e8ef694ff199c53b406180c229fcab3845508512a0614e8ec294ff01843608cb324ba002c36d87d90ffa29de22a8ece80c3018439d817e94e71d0c0db49b1862a0bc23ecc34304a1157e1b29539062a03eca48406180c201ac0bf40618abe20cca6496c908aa52ec0db86670f861eec3df808f279a1afc3ec817f13c203ec128834300c226c207dd4bb06fe011c021853b00e101860bf94bb04a2018407d8a5182ca057419640fba97603ec03881910a7503ee07d898080c3569498d814904fa018423c40fb8ad2166c28e80fb0989278622a8d2329925b2441994bb0cce023c35f919d1a8614c403893e1257614ea4d8d4c92d9220cca5d8667011e1afc9e6814f02a6015c01c809f04a211e453f8b7919b111e61c680b508f226c40f947d9800e05fa373c6e705320a54765455f8aba25fc6d9445581be157c0a081430fb220cca64803501c202bc4858d9f13c2027c22a49e18b7a199c48d808f07861f0c53f44558abe00d407080df000e192c0a081430fb2115405981371b3e353c66c8a730bfe13042b4856f279a29dc33183c313c202a23ecc55f026e242c3ec87351502037c2af81411b3e00d448587d90a72063a3ecc55f01be050448583c3123611c22afc55f0fb1223e528828f217643043c890ac8fb3037c542888f00d600fc07093510cce49cc9e687d901562a3c0a88a930a3a0b2c13386ef14ee2a5c6b2871f1ae92a5e6db828f1bb52a4e05785ff22922a462b78a7c951f2a144478667279a1f6401f935124e60edc16647d9807e4d4493983c3126a02ac16582670fb2442c14790e4911f157c542888f0d821b8c32d827e911f037c0038d4f1af2263c23887c30f761efc0c78a77111e3e84110804109792a1e2668c16950b157c48d80df000e0d0c05491fd0be25a8c7d086e30f7e407a456c87b053a22b2541cd99053a3782187c32f061e0142456c8ad1c6911ae2358f71051e3dca540c265059529fe4d3919d1b9e0a3c6d749a784aa0a3c6e649a3a922269a43cc03f0486131c05586672a1e1aec9e687c30f761efc24388790fce17fc38784bf15c6023c2bd856f0f62285c88f89a290f30e9c017887894e7131c7f989371bce035466c4a718c7618c453883b7096e1b8c5398fc31fb60a642498ea694e70a8c1478ea5205e3f22538c3bb0462051c0a08a31a1720a8c78a44dd85460a3c76f418f864a1efc0c744ab8e521c74538418f931e52ec6bc832509ba1ff45188a73031e285ca5d80df0926126401a803d27ca0de48ec96f90d0a12aa0c7ca7314620c94a5d84dd131e35e40c78a1694e728c419294bb0f8613744c78d7914fe29cc3dd953294ff13743ff823094fb1f0c8ce86e314f71eec6844a7386621a02538ce29052a40c2518c34314e112f6a5d80712ed612f241cc3311516014225ec4bd1edd137641c84dd066229cc03644dd907228c41da832b297600f44c78d79064a29dc26e8a7986b60d6468444dd800e52ec01e8a31076a22941928d79131e1372518c8391b26001ca5d803d077222944c78d79064a28c426ec4dd14ef1f0c3dd8c7e94630c94a5d87c3000e00f41dc88a51072078c19586b5027205044c78d7905ce1eec4478499128a067c8f4825f146120e600394bb0d020edc53c8881107229da53cc325297629cc3e1806b1f420b5e16b8bee94ef52ec8fe84dd032529ce00394bb05ee29ac538c3b90d0129ae17b831111062a2a4cac7ad132909eeb70827a94c702841fb4a618846107c78e4a5d86122a6a4b7c71d12dd29667e282991d5129160b282f481eb291407a84db170929468438f472105293e79687911e69292e8c490f0882335bc6a585371afd044e2088113097d292652484d309d23062524cc1109ae3032522c0f51489290e7e482951f6528d687485d893b715cc2b7853113b528c62b4856d00cd28be48680de8b4f3d3c15585a6945728ac14d82ab203528ae84982952099288e719829b1c79169e2d38f4e94373f3c38e8fc8942f037c06c849b045b1eec88f419b83360a641164a098cc64f324c8c99100d6037a4c8c7ff1d9d08b614a8ec682f3200411683c3045a05e405445159d960a7477e422d845a0ac406f851510023b3c05483431d3d145611682b101be200428a81b68c273b741478ef08a2b20041de8613144e08ac11682b11366279c15d89910a2a47fc159874104f9264605d801b001624b4ab78a090f7a4414196805113222742504c5ed00aa24aa435c28f1df1184e40083bd045a0ac406f82910c260aec3a34613856208b406f82911f7220041de843304560ea47ad866117e20e1c15d874b0c2621ac81c800b2ade09442ab86a5124d21ae2198a0887cf280459343c580e2300a0cdc19b1dc9014650e83c500a2200450b43c590d601441588a1d1436046411583b301be0f147dc94bb0d82)))) (q (q (ReplayFast.packedGroup 6 0x112428f8509047119be0188a4106d90a9e018852b054e14bc9f082430b9e1a9c0cf436d8a5609544f583f913c10a9e1b682a68b7715bc2b2850d2dd1158e11794d704650db612180310a564f8402385310a5e0bd42e785bf0aca1f3c1fc848b13c207ec4ef8254854f0a9c1b68293854a0a4a1b6c031261a0cb4023852b27c214c42b7856507f2122c4f08255075e1a9c22480a103210a4e01880470a564f8433682430a5e14c42b289eb052634cc24680b1004a07ec35781010ac602aa153c031054e4c3417b84150a5637746e08dbf1baa1d541fc89e104aa0ebc33786a71ba21e4432886a123521daa153c5cf0b7e49ba146c0310d9e011c29593e10cda090c29785310aca27ac1498d21091a02c46e6802503f61abc08088bf1bb102961498d33054a3482018c5710aca0a9c0188321064e0a342b78441088e02944f0825500862774298824f2d56027c13281970b760a4c41383ae85270a8c1578dd4851b0a9c05289e104aa00c419389dd0b9e15bc2df856504e2110c31687ce814b00c402189dd048615bc2b280a513d64b44058899b0276050c4ed8267088d029601889dd0ade1594052844708820a340a192d102fd02964ee82430ade1594138846f0d5e099c221956712620b2a018c2a713ba17442e7857300620c74191869d0526457c41d878704aa0db44f58dc11b7e014c052835315d6470c570483b8aca15bc1498443088e1a744ee8d2113c20abc12a862d1ba90a4e018883b0cd62774121856f0ae21594138826508822a2434883af04aa278414982ca90771a746ea89eb055e1e1c690469d90761a7415180310cd627742b785710aca1e1c1528d33075e09c42208265104f2a24348469d854627742b78565088e110c41d87870c5a0a94699462d8e82559a018c0310c5a1e1c12a828f1bb900c631689dd082a26bc6a88dc90d3a00c4453882701be04644cd809f0276341caf08d44935f18b43c3883b851e09523c3c9dd24e518b631687870a9b1f7c2a682a31a6d1e1e2958b428c5b29542a6852b0bcd15363ef82a31a1e14dc69542a78a5615943c3862d135e00e4a57949104da0a9c2ab854d0bce0f9a153c83b147e0a9c687830d1a6d29566ab81f51a6d26be2b2856f088e1984316878713ba14bc29589e10d5e09543be95670aae179c4d78386947f20ec6aa830d1bf10a9e36782a7107635441868ddc8f0f543c2b78565147e111c330852b0a5e1e1a51fc9dd0ade1594138903708811e1e3be878693bb266c284850d0b9a14c42b785710b7e159451f84a314aa111c01c89e101420234136826504aa065c1d7869113ba29762e88573057655cc1dd4a5593c20954520c6a7075d28fe4cd84930a1a46e44f54a3793c209522ddcd371a5634946908d1b1a62343432b87910b760b5453449e185320a3c69049dd8472137428f499b8ade159422182710881223e0388af307022aa2424c52b245d16765008ac48a3f344c1518d6289bb13748dc8255051e358a26ecd59053a358a22fc2951a2d115615185a48857079cb7743b388be147a0bcc2990b39018627184ef1481014e26e842b02f2014c03084552976277433383b31092223c1518299129e0c247c5488f991a28da424c42b09ba05e406580d10706295226ec42b02f2014c0308455000e137406894bb13ba199c1288a97076600e432186bd01a60edc4ba8ac91be2212226ec42b08aa01840298179000e52ec4ee866704a20ecc01c82a30532253c4ba8a5d1f15114e151823c88571154029817900c20d0c4cd84dd036e0edc3df83650856223c2298a6f127b0d3c4bc445388aa0184029893d08a610cca5d86671066079c1a181b70f7e0edc4cd832d0f8609344f0442b88aa014c0bc83431336018449e8453086652ec333883303ce06dc3df832d076e1f0c126842b13c3001c4f0815d0831137622a8053297624f40308267036e0edc164444f89ba113a4cdd4bb06362bf403893e11323266ca5d494f85460a64835445388aa014c229493d88aa014ca5d8667279a1cd40db44538ffa06da0bcc45500a60184229817890b324f4768424b847a0a3c770423b90b23ba20bcc05308aa018411d8179076649d4125486b90d63b921d9c3b30fb225fc2af800d1c820d9249ec28f1da521661478efc8497014c03084550496114e1db81b6849702ac11d93cd00a611541258453108b0a3c774871f1dc9114e22a80531a4605e411d93cd0dc6090c0308d21036e0ee43e187bf233a03eca4882c9059a096c1038478855b1374779424b84764f340bc826700a60b2211dc66702f3014c22a94ba80a705e40298399077a02a40bc805307320ef411d85f1113625fa11dc6630f7a05e4029839900c208741108225077a08ec3ec897f001a54fc229423b94ee05e63df845500c20ee4ad4817900a6087411082250c061b0412387fd0f861eeca6486e30156196cabe8a9b04960b5413b8d21056e0ad4b778a8519ee0a14156852482f3018402982210d82115421581792ace1b8c32d8663153505e603080530732180c36082470ffa1b6c4229561068621642f8808f0d4a1bf412e874d059e53f410384b5143d014e029899102f2559a029c94f2b52018453f82311a065584513800b29220bdc05b8385069258040d8845507520aec1c982b304763c4c7458f391dae014cadf8d8910e108ee2158a6f0476) (q (ReplayFast.packedGroup 6 0x14c3df80fb29220ab4174c079132201c2156c02700a61efc3e183b701f652443fa8a371a460e143dd87ff091612540b28359055a0e640f980b503b10ab6940962f231507660a7811d146628e40ec92b91499061e1ab8186842b3a941478ea6842719cc118418d889e0ab20c3c2f500365aea03cc5ef12cd009e0138453004e1efc23b8027077201e402980df1a9e05040c683250eb2092413f86a50d56061c047418d80f2014c19280df0282353c1dc80270eb211ec0c3c28705e901e61dc83b7004e1d641248187064a351c2f4807906c21a2c0c6865d02021f5c34282cf026e09d20c6c325016206340e9c1c106f106360a0837880f3061c19285e91a8e0ee4013824907e20c7c03c868a830f1efc013410f9cda0d8c6844027804e014c174852b0bde074c1db818d0c06088408794bb09323e8401e953323d250542eb9356821f074c0c6822107720edc013805305d247bc2f78187159e084c2a791e90ada086415a810f26ea09d20c6c2e9004e063c0c68213959e014c2f7852b0932120c68c87bb0bb1063601387bb05d2009c02985ef23d2159c2a7815f031e2b3c0c387ff03a608c429582490bea3424b7784ad0426063449b814c831b057c1248301031a446a109c15f030e1ffc0e98231031e0ee41738c4d07de05320e9c02700a60ba42f7852b030e084c0c782ef23d208542b383bb03a60d5c3af96ee85df126421442158bde153c0af8317110210a2109c0530bde0bbc5678399042a084c483856d07da47a2177c0530bde0924a5d8fa1007a14e2174c1870ffe009c1a283d5097a0eec5358d73031e0bbc16b82e924ad12f6013805307aa1264243849b068a01c40c384bd031e39b41b18acf1ab622f42ec976b082112f61da802700a60f5424c848709360d140c394f3097a2b3c7368363110d0f562148345830e1ffc013805304920ee41a283d5066255bc45296bb251a0d8c173827f033e1a1413a43d583262a2c16b439594922aa21a2c3b9030e009c029818f2976088424d848718c25dac19883d485df0e5417741d387760d5c1774187804e1f0c01387bb004e014c1a281d3297634641b687ff0bea1254b778ff106de0d5c21483b910be591419881c7030e5114472485f87722a640038071105e266401787fd164628e405584ef10bd26664cc8a5715522cc460c82d50196136c77b4a578ed212a24ccca570ed22a520e9c027068a014c24389991cda02c41b1805514f634242bc81d294f715cc0e9c00703824e440e983b903ad266602983451af2263c53d4345800e17142ea8165159e063ca5d821d13320d141ea4acf8bae172c2e885c506c25bba256c0b126bd009e25683251f7202c43ff898b0be6461406f8a8b0662009a4fdd0bf13f61c9438d90fc93f727ec87d4acd80725242564c63328991a76329869c824f049c70d812b1bf9049e09681271d3126a62b7852f135113ee27d80aa955f16442c78aae958f11746a14ac380de2d8a560c7171df92afe76a8f1f1c1a112e016844a93f71c7c87f43e18a160f82431c6e510c51a8e36f805283c31b940f043e18b3627ec1f086a327a10626288892c830706240c14abd807e19841284abb9b5a229a3b2d1c71cee1d9255cd23509c6206a3cac52311a214921fec7130bfe0ff42ec433796d22d745b1879516bd0bf619b8b3a85f70bec17e4ab5800e064a559c5e716852aa602880aa954b0a8c1528f36953707b41cf88070eca0daa54bc0f5070213ea48fcc0109b6294a186c91f12850c16003888085f70c1478382fb1e210c1618683051e051a8622385228d3b108433b869d0d412a3e5148290950b100405544f389e6418a53fc0bb22dd29de165918f058d29be15c82bd17bd29a648381aa94bb4674371400f8492003c010957094ab2204574410b837e454c08548e985aa0b4c52d4701ae2e1762287c57f0ad607049c881d684ef0e8467582770a1e36ea356cb6716be13345b0467581562bc42668aee854f3ee41f98fa501bd09de13b83a119d623a213bc24f074233ac4a593af0e0250443d98807054e39cc13b9089046a08cc1a3867484ef0adc142867d04ee24dc81942a79f720c9406f8145056e0a9c3568cd90c1f183c152829d209929065478ef6947f0e0405584db168128f652d8c3909b602aa511c381147119a63348cc309da32a2501c7cf0f9624e440149e58706294a229c7bf1f71092e229824a926300e460a45f98bf224c24f1c95f1dd52786161832900a1277e3e689dd8f5a43a2155ca2305560a5472649af94061a5a4cdc5d72ddd24c651e80cf16bd23ee11a83c68d730fc435c48a7848e0a1c27e4649846a192244cc2a91d6d20ee49387b490734e4441c4827a9ca226240ac32b00a11dee3bd8d90894f1e0c253469d884223e447d88a1104a205406791aa8cdf00fc3ec45bfa23e278a2ddce83051e3a021b6caa505460aa46c642a79f720c948e0827885271b1c35d8324851b02240124031806219bc149828d1ba900c6153883b0ade1594224869d0062011c29593e10cda090c2e6852f0a6215c42df85bb011a0994050836d032e46e44f284a1011e1efc348893f14ba209a41dc0310a564f84246848b0149209e11c851e8f0f07d41f3469d8a5614bcac042a7854e09bc34e46ef8602053234ec031008e19b415387d90a564f842b78565261a0d1c13685bb0dde) (ReplayFast.packedGroup 6 0x4058824708ee0b1401f927308ae001c09a8deb02ca0ba41dd903905ba1b2436582f72ed605745e2887685ef17bc0c2835f2ad10ba60588457000e00fc19087dd223a5944441879682cb084c000847724e600fc8848deb04260004058847708ae49cc01f82c504a60eec81c86330c861b2412882e9065a0d5c15c815105ea05945e242e9842611dc00080b1077640e431d8deb048e49cc01f8457026a0b14129868b06ba0acc15c81f304fa05444c28745225d0b765139039223a11da162c2a51aed094e12984770f7e084c000825308ee35cc1dd80271fd201b212bcf7500d9094e000821304da01ec13880b107520eec81c86c70fd6099415290071f820ae47a287ed023246e203dcd7312360eea000c4b700a6119c1098493093211cc48d83bb00020a3c7e48fc704a63884096841f00f63ef41338fcb12de0b047e7407b805a013c03d881f1042468445082590c4e0f6a129c27104ca3f2c7de8653083a1ca433b869f11ee23e48d088a120ba0962000c4b70426014c233849309323f647ed82530e2a1cfc39a8fdd1fc2194c20e8671133e25bc34f80011c4623dc13291a104b23efa129c4b70426246c7ea825304e209947df8257026e3cfa12bc4b71fba19dc7e1868105ee0ea412b8871111a1efc912833e84a7359410984b70cce358c53e81dd00a6124c7ed891b1faa0194a6e84991fb23f4c1dd84670d020bdc711841f058a099c7df804f005a119c1d483930732094c6128ba910de21c4439890d230e22844468825185a237c87883d9067a1be403d42c59c463f7413e896f05823f82109c213042b085415182991f85084e28f8d15055a10a4109805300ca2a3433387c30f7e0d7cb5683bb06fe1f62109c2ad00a601945468d15042610a4b5d800b016e02eca488d9305761ffc3fe87bb11161f0c15fc0bb0016176418f80310a4612b2109c2ad08520afc162843308520ab40298681049a04d41a182f7146e348c03287c30fea1ff43dd87bf05d203740558d8b02a6053c3a88271010a109410984790ca23fc4362876b0602286c48a815512f20d4c16e42c5886610a415680530d02093409a8d93070a0d0c51b8d23000e01ac3fe82e90156054c0a7827114e21094394871d05890ba602983430916123c23f80650cce1eec36c87bf0bb20cb40ae8343065a10cc12681351b260e14263800700d606444b4856b0ec2023c5388810857f01940298a8d0f861eec3df82bf09160ba4b6594910c9e0bbcb5642e9800e0d0c6c9832d144e55bc05d805512d10afe029858b029e4c3405b8a271b250ab61568fdf05463aca156c2af12f5084e52c8791084907669868557007e115c06f80b31345075618d853e80f34f84486918a80cb01e40b2802700ca00fc12480af004a175c02987bf13ae543c48d91d1026a11440f941358d6e004203cc065004e014c3df89d709363e8424c866700e204d40d181d514fa1fdc400807883ab17f430080788347095414787de80f301e402980650926121c01386670bfe068c90584bf0e6a2a420d1c03f026e505409c934c80f3009c02987bf00ca04d44eb849b1f4201c401f891b0cce01e409b941502720eec15f827d0e7e068a03cc0270f7e019403c8135aa1e246c4eb82491cda0d8c22891b880f3019401380530f7e275c24d8fa100e2124c24c950f049201e400880d50ffa1eec36c8bcd076e0544132809f126e0b9445e821305960a3c43c8dae80f301e4032802700a61efc4eb849b1f4201c433387fd026a0edc0d1c0530932104453e8d61051e359209ac7fd004e019401f891b0cce09241dd89950462458c3018a7c81f73d847ac85371e7901e60328027000e46e401f941500a6275c24d8487123609243dd8055120207540eb83b7062d019601389d700a61efc3ff87c30fea1ff40ec8065159e02ac07d8079261a5244327800b001a00e405480712d5a0ab4174858b0b9a1164178863d0d8a0c344988267059e039409a8007043a41dc8af413580e204d41a281a3005e0e0c56541a3955626f40d18ab0826b01c41bc802f026a26f21bcc4a918410d1603886d305ad0c36054803922e20ad44da880f06890ba623f8a1e80f303ec3fe87c3004e275c0328acf0156076402986d90f761ffc3df866704920c5412682e705ca0eec04782e9063e01e4038830d0a9a17d2186c0710b1612b422c8025061a11441188089068a0b5451680cb01ea431473c85371f290d1651c802f14c90c7e241848b092a350c01893f485d3275c02985670c0615e42ba8e1900e20ab4245918b0d4e3fe45bf8448855b084c1518d111a7214dc69642139aa6377c29b8dca81f71f0c01389d700ca2b3c0ec80530f761fd43ff87bf23065aec02a801b23e60bd48b1875d2dde180c2bc85751a4e1fe4017816c80cb076401380530f7e0ab451b8d230db21eec3fe87f50f861ffc07d949105d2122c24a821302ca092417a863d063e07ac0328024863f06340f980b505da08c40a6831784ca0b1a109ca370f76348c02980270f7e1f0c07d949105d21254245848313ae076415683b90ffe09242ae838d042623c494093f4855b0eec2af897e83b3009c4eb82ad004e014c3df87c313ae0edc17794910fea0ed41c287bb0ffe2b3c1cc8a2706ae0ae422e91632dde01542bc8e1903aa01c40ec848b2bf63212177c00b144e03ea156c7c3004e))) (q (ReplayFast.packedGroup 6 0x32c1c18aa9180a2e8427782d50bc25d6407280ed189230020b5c38113c903ae1c088050bf218fa073c243048e0f1a01bc7b30bda1fcc8f088b50cc60e8467588fe800b001401b81f9045e531a01bc00507021fcc3158baa800b08e442b80eb0d3e032c1c0800515ea05acaf483810d3e001457a816b02d2039c44791930b0a00da0b5c4ef09ca02ac44e8aee806f0e040028af50bc2258434f860911c623b444a883d255e252c0558aef133a1f448aa80e5006e2bc2073c38115ea17844b080cb0be21d4c05582d509de5d641c180ed158a2bc43bc95172821001634f80cb04720e043d98005131a05bc073816902e605c46648c050be21d4c5a7877902d505be2cb8cd081cf00141c080e710aa480c95a81db19a1039e002898d03be1a7c1c0838324ee30144a58cb8800b06740ef869f019617842c8800503ee46b448888550246517a002c69f01960e041a687d302e2039c4dd89bf0009039e34f80cb0f6605cc0b482390702039c1c387e90be22d3c0b5c84f0a9e3e8440286071d5d03ae1c08baa81cf22743f886fa800b16441c08aa3242e4ae40b5816f01ce03ac002889307211a7e4698a388d0338d41548e04837b52cc0de87bf1d9d19de520829d05463b12313c235085106f6a598663007a189c3de87c5037a20cc37185a70d8235e463f41bd8f7a52cc0de8641272119566bc898f2a65190605880af1af2263c68441bd8db21f143de87bf0c4e00f4a59847107e206f40038df70c82201c7ff41bd88e2091c06a8493093206f4298815d108106f6055803d0182190401283012b5a23740de8ae302a2118497795548c832204921976a8c4f189ca5987bf08e1189e01e86df2625169e297898f048e1b0404744b1831e088400042618c8200f49c88261106912462f88d4300aa34fc65e8d7886b715c44d4430f8dbe00fc07080af0d46543c69f80df04861b6c01886af1f5e027c28c8ebd1206195420581e685b33dcc8068fd4852b414414a909485571c3c6b542198cba25643eb836881e73ee406f82b10c4e12442588239034e180c0798c610cee010424b80d9282a02bc88f821905560c3c1ad82d885573ee433b804101b202bc06f82b10c4e12442588239034e505410c85a7092e180c079911f14560724386864505560d6c0918a3b06e61d9a33bcfb90cee037a248cfb901be02c406c8041092219de1e592848ce308d423b44919f72037c248898a85b30b641874653a0ae0a7487146278c4e3ee2322c3111029189e19280b10f9220e41dcc3b900010bd617a8643051518563009183148a17622e6cabf1e5907260e482388b77125438345798d0e5b122b3c1a713d1157e05584a98952445c88a871b21b9153655a93908a73460c98690f3094602c4b2844f99c0a3bd477c844b1da513c61198011047112f65af8b69196e2d8a254d63321c61c5c39290e4893f1aec6d68712891f15aca07447b891a01049fb4417ac1608ba0ecc00100a6124c2f5862283a7105c0e98e9f0ffe3b3c0e9822b00d6318452a80de83a7074c3ff81d91422074c054825100160bbc51383bc85df17b44ef42258bda27ca0ecc7ff1d9e07643ff84711ae655820ecc7ff00d63ee419280df0bd6284a0e9c06b03a63a7c333866b044a000430d8615045601c40c981d8844b074c33586670f91074e23d866300a6196c33281d3109644ec2f5806b044a0ef49e58fe705dd089623d80530cc6196c332973703a6212ca2141d38bd601ac000861b004e0edc112818f095a0de40e9849e88f701ac23d80010c36009c30a83b7064a0de4153447b8c8a18cc03580df0bd651ac35c447584fa097413f824f0316233a22ed1dd070225aa22dcaa508e911461518f30889f432c1518f2088931fc43e44425a0161c947f2441188b643ca1f7c38907021f1a1f6c3ed000643d421090f887db0fb4732842321ed0fb620f885c87b7460c51a43d986be28d21eac2af15810eee7dc880b050e49a44c583b58ee21dd404743799bca460a1b1c2a31c190d4e15282af1c090d163a28522867f0a6c83842ff854a0a6c7c542f785fe0bda193c28f1c9902b6056941501fa009218bcf8f051e3e620bdc66f064205ea186c78d054a22da09ac07105220c9401f880b000e04d442893e1061a27d417b829b09f10c3617f8325052221449f082a5051e423429b8f8e85ef0bdc87042ff854a0a3c84e42f7853641e2174c5bb05323d4a16ed07105323bda0d0c7bb0f7e0cb423c8ac703410b16151884482f305e44354253865e0072109c603093612642958fa123d254cc2b489ac82cb014c121803f123604d406c956f065901ee01f8a168003084c0008165058a0eec129806500f63f4c7d682ff00d9094e16283bb04a6000410982e908ed0b1600082130162289c23b825305ba0c9c81c86c90c8618ec1238257833e49ca129c213000202c41298257144e40e4564847684af094c0b28f730002084c1dd825708ee1b04129821302ca3dcc1dd8257004e000423b83f124d21efc02984991fb23dcc7f18fa12279095e01f94af1fc60c4c036425382ca084c000825300f63f7c058927308ae1ff40558d9320721b1c7f087eb0e323aac2868fda84a7009c278847682cb084c000816500ca35cc03d83bb04ae000410981651ae601940298493048e00f4058939104a60544180815d29d639b20b2c2530426) (q (ReplayFast.packedGroup 6 0x22444bf83bd036e0ae48c18399049a2704118922b042602846344213824225ca0cdd06b054a4202091c5f30f9e067c0328760821b17cc0f3809d0ee61f2a04ec1e701ba4a22043c3b7000101ce12a8023049e25fc2f98105077a0b6c0c68da900ca1efc3dd8a7d065a447ca9980112c61008e0078123064a11c4010c3b900ca5762007c3250dc2117c091802308e21efc3dd80212976124c24c80d701aa043403991ef088a0274043800f004901ce091845f064a1b8423887bf0f7652ec086819b0046124c2f98213042e290c12f894515c611840398b9b0702011458f410d9a9a14c40868a7c84bf19ec282898d008a13a458a42179006124c8448a4304be085c51242498a6207a453e42139006035406b84931a9a04e44c785bd14fa0434124821b21120824109825f974a0dcc03942138926084c0078ce2849307cc0e389532416463c67541c788c202aa0cdc0232976035406b83250932121c24984710f761efc370845f024635342f9959f2be2003c0e38223131e29f408681f3004a5dac0cd41c7801e187c02a810d12aa00920c7c38100de3302010c32508e21eec3df802308be048c6a694bb131e190406b8d09004204344a2818f2df224dc12f867f0d0603e40f98261033718fc197418f8f7e035c01087bb021a251424c808710d243ba086cd4d02ba22f41974021804218e412486b5237a0d1c0c840fb814e0a7a011c3250dc2117c091802301f61efc401810d0556353447d9089074a0f1c11c81a713de0d1c0f196350d6a10140e381cb11e6096c13d410d804603ec19287bf024635344c78a1708e627bc11c40fb81f6008c32440fb864a55ec249802308be048c14a810d0f5203ea086c5f30f961dcc07dc49312ba02ac54b8115031d008e2388325004652ec3f9845f0be60c943dd810d015623a43df81231a9a121c24c8c610752066c4c78d09223e582c0e085bd10f611cc10383890702179c07d8a5a871308241c49026833754cc2cb821f01e1043619286e108be048c6a694bb021a263c53e410d864a52ec0cd810d0f761efc0918d4d0be61744a99832f23aa0d648e895bd0599066e0cd94ba860b488c7608b20833704344c781231a9a0c943dd849909261fcc22f86d90e2619fc3df85f3223e54cc19881c1088a0d1c1178a43060a28fc511410d83360c943dd87bf0dc21b6422f81230be61c3ca5d8c6107fa45a4086898f0caa2344124808f1d2e07ca1fecd4d0f7631843f987bf0db217cc2b4857d0af615bc1fe911f2a660cbc0f982e712b9066e27b83250f761b8422f81231a9a17ccb3c84f52b2e30ec30c857d0ade103c25c96e1021a14b4abb86e703361c74055452d9a9a3184a9981f31d2e257222fc6df0649063e22c948e8247048c296818e875357c440143058cd2296a011c61b00450aae12a829908bd08fe2078b1a831f2874091c47105560c9436f80ab03a60ea42f987bf09620004032818f0f7635e4a5d8641131e4e44a588d09092612640e08fa1047e0e1c10385bd115a0b5407dc12301f50aae1bb83830be61eb419286df0aba063cabd84870cfa124c14a889b01561b8436c81d3003a21242ec911f03de15341da82ab060a4e42155c4992a4e15243f38569055515363be854d0eb23e2233ec5cb1b7a2a9a31fc3590ce5094e2d180a108160b8422340eb8f4e1fcc07588da84930924129462b986a310461c872f188514f62f385e50a79181e9ef808e8b2f45f4b9c976a8aa30f9c500806f1809153e62b81908a0b1414505435b86b61762019cecf08e239b43608247016200cc2a7855104ba1b6c2ac4561853a412471f905520b20a847a84559811e461474b45519cda1b0412385512a8a242c13a867d068e023cb0f88511d2d15463a08279028647b22a7c03300a2014c296c38306fa2cea019c6d70dba3b3c238960f1506121c249849b048e39b4087954511aa07bc296803309ba0142296c24701620adc12d874d004a09a401e89e080673b3c2388e6d090e583c24d82b115060d7ca6786dd0dae091c249954511aa07b4296849908ce09d413c83470e6608ccb8580328a5b3b3c238960f1cda091c058849b0926121c36e86d70a59043e567810e8a5b551446a81ef126e0702019d0cb1cba40d486a906300664392294c24707b20ae44ed44fba5de435226ed05b037a3e2220dcd3d0546378a208c1f7072307e420f8e4f051e3972146c1f703f2107486e828f213507e6865828f211d07de86a828f2129076eb22828c833b17b445a41738cc21b0a0b8c04f0d1d05be1c08b6c82d7144c12180d701aa05ac915918a82d72c2c357960d11463fe40c0887e81db474440586c50e2647541c68411052503aea6585ed23c224cc50488b4811749cc23b40378f6617b43f991e1116a198c47f4005806e00141c087b30c024abc04580df2b1217cc073823509ba5a3ca9984570382500ca08894b09f605ac05582d5046a19c42b08fda81cf037cac48c6111762194510894b2c49022e9578037000a0e040458a5b00de22ec844852d0156032c15e882d0ab2106c77b85210706252c602408ba55e00dc002823501ce03b4075816f2c8a15441a396f70142022c2bf838d0a5105be01b8235070203b42fc8383255e03ac0028bff180a2e8452984e50fa2077c600941101423024a018169290503b601b823501ce252c01b838102d6) (ReplayFast.packedGroup 6 0x1ff43d680ab100e0d0c09a94b110520b3c118895f245600bc0618c1f18e1030e01780c31dfa032c53240c3805e5a9a032c21d003e0934127831b0f5a0c74061806504c10886110821c84c30c54a2a425f8726007a0cdc5210335094e15782a321bd0886b42801e842f0f0410b830b05f252cc875421da61a08740298acd2d965244233800b0442193c3df919704a609bc036826312ee0a8c0acc1591f390886054821d2922002c1108253877a289c069422181520874b6580650f7e0b5c17d82a31b05087600f87ad0522088409a83c1043a17141b086f326621ff4129821705ad094e90794af007219ac2e2930d0baa128c3d6933105220d741218d030ee20e3ca9f8291050e023c12e827d22f20b3c08385b519b205b2110c3b9238a02a210ec01f0f5a4c3410e8369232e44e42f880710a7e155a10ec08708b5085e18482f91b060a8c74a41258f220492109c213064e396a109c29b054a39120f0c2ff062d06ce1a98e5a8337133c0b64187830e0a8c15285cc830f227c27c82af1cb65534830869d219105b60b68177855e26820b6d0cf05463c9209ac001078501ce0cd829b051e42d2015c2af054642f200fc213030e021c00080730ffa02ac00f918122fe44cc127824d0056085c061910500362772061cb4f0f9e01c475e8556805700ac0c380010426007c8bf824d00e60a4448b8087020a093c8c087f510160b1c166825d0af2079c0918b4f01be00bc09a816c8057061c0008213003e45fc12680730522245c0438105049e458c8c0920f0fea202c3fc82c70c0608844a8825d03ce5a3a00fc01f06f6007c1bb88ab10fa084c127801f030e1fd4039880b010e00bc5a78c310f3e1eac0f388eb04ba2384619876d132d007e00f8b45030e00ac59c87f50ffa02ac0008b4b0186088410e8b49153a249414040c38186001c51c8555161d030e5a48177153900ae59c82130086061c3fa87fd01560004039880b010e05b4110821d16961e945a48a9d0502539489188e123a63d0c3ea88631681007e0c387f50ffa02ac10980731016021c1dc8377003e00ac0d98b3902da2c8c12680c3079e01c489388e123a62d245a587a51e864dec0f08b408057007c0c3821307720ddc039802b036700bc45580c38ef20cb2015c7f516962ce4043810523061ff405580010772030c0d9802b042f245c10b41b3849a43cc59a81b31655030e2ed87c112320cb459a402b810e34a459c810523061ff405580010772030c3dc80a50bb202ec01540c3865a2c8a015cd29020a4c3c87483db2ca2097c5a7820700e217742c289190185007e5a28213030e1fd404383b906ee01cc00f832d049a1f043dc8253052202948c1802b051602ec2ec86030ff234a2015c18700e60ee41bb87f5003e0cb4109824d04a60a448c180a507821ee43e087730ffa02ac40580870c761b1c13080b70f160f3c3fc89fb1a5209c475585d903e60584218883100561e62130c2910d8e202c12f87f926420a2439182ce84bf27ec13382ce84a7061c3fe80ab0426021c0008073122e094c10bc21707e1094e0c387b90f821fd4043800100e627ac08287f90442180c2df4217a3721b1c0a282cf04ce1002109c187004e01cc1dc80872082084c1928fb9016200041bb960102da08849c883291645084e0c38073064a3ee41f886c90162460c0138d470bd200041dc837711560cac19487c127222c342ec418780e6202c22d872d07e218cc31d8643013a061693981658ca603c6152881680e70ddc03940e3858606f4188407380a617cc0c387bb00e6008c73696bb23060db468c80e280e70ee43df80010d4602ac032808700a61b841098073044208740b280f103190596000821d0442180c032944d02ca14ac03d40f18d9e362c078806f16722abc037828116920b5427783550f220b8a078c93d185901ce10987bb0f7e019404383b9030a014c2f986e10d460634a268073065a085c6e180f12a65085e1478dc481e3014c00380f0830b1efc3fa80530ff205b401781850c5e52420c2c7f50ff205b4017821307721efc00086a300ca021c02986d9042e094c3df832d030a093435a86d90ce606841638bcd04ca2212078c48701e203547c842538bfe348c3d18bcc842f0bb4118421380ca1efc1dc96bb00165244196918300a617cc3dd80bb00aa021c73680010d461fd4055821309162604ab78007043a0bb44b98d2905aa37142fa4213ad76002ca4880bb010e01941dc8e6d0f7e1ad435187f501561eec00080530be61b64256831f0c0615dc2ff8d2902461d8417687f904ba08c410b82131b9e0a8c69742138426321a0c3c0530be622440c38a1901a6002cb5d421386f61f9a0c3c0530dc217cc4488243021a09344e0897f0db21a8c12e80ab030e39b424c8493042619fc48b82ca842707dc12e83bd073218f4305827d051a1c3c0a080f504620dec3c082531915061e35180ab00a61b842f988910486043412e897f077a0e6431e824d13821b640db96bb2306061c15d801300364e1c1098007035e085c12f877924860cb42e48261087e182a130c52b0a66014c2f9889112fe0ef40db82b90dc21a8c23386cf0d2609c4b70814d0b06150c22784c7134a0a8c7848e0f07fe3cea12fc007036e02ec02985f30dc21a8cab7832d0f7a01541fb88ef04fa271420d96e0842f0b84b6642138be6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc34b40f58352468a078c1a50302075a076c0011186138c274816e81c700040e3405986e62d6a010c021004f114c767402180b2009c01040878002021a054c001046a0852043c233042901c603682a51e661c7c796406d913e0f5477d402780b21f040008059004e1de412683231a7e19ac21987bf0f72200c052894b2306176425184a101760fdc21a8813086e09f412d802503d208d415640598002009c12683231a7e52cc21981b708b61b042f987bd124e01b44e296ef000210cc54d828503b608cc02c406d800206dc22d8d3f08662714b778a9b050a097413e868300b208cc11a96450602283c012405980020ce4bc28b3a804f00043358433295e002c01380590bde32f4423856b0ada01b43df88030ee236ec29c406d8002116cb5d8bf904663f941518eb680b352cc9868027295e00e42338059015652943ac807100d60adc131806d1e023cc438f8f3880e30004a59930d004e17cca57800b00b21e3c01c94a50eb2270c31e912f04de01b475b8233046a21a4890406d80020a8c6c187871f3901ae22789770546397427990dc80b34c3401385f30cd61efc25185390efa015e000875910060e846f2402781a600863df8290803f253c309400f8002090c123800e8003000401380570041001e79a82a51dfd00060108027003e0e4c054944d0c6a00049398d4f05e20d92000c02101524c34036807100d6021c02c8027003e0e4c0008145007e001c1e58fff07d502a6010806b00b2009c00f839300020504121847500da01c4013801f072600840bd831524e60d92036c02100d6021c02c8027003e0e4c000814500da02a433783150cda49a41b28de5093a49ca054c06d004201ac02c8027003e0e4c0008141048611d2036c05900da1cec055406d80d601640108027003e0e4c0008533015201b4043814521660c2c16b408780b2009c00f839300020504121891b08ea543a036c53300d60164013801f072600040a0802104861eb405488cf04fa5134514950f04ba18d412b82f680d70164013801f0726000409c802104ce05dc16382cf0d8e49cc39c83c90cfe4514b00871280a70adc200402f80e606d410940218042009e03580588043097c01780270042533a013c01f005e1eb44038059000e3ee45a7976b004e0ef437883190f91009e1dc8027065100be00f8393003e00bc029800100b2001c1dc802724d23794071831105863ee40c9854525aa47f2029c47102ca2a0cb078ecf09ba043c029400180020efa032c03302c900be5f7801f00b201b41de84b1050e0a140138051003a2c8c01787ad29d607bc49b827504fe09741da83bb13b25be202cc05901da0ee40008087004e01943ff801f19d60d946f287ad29d602eca9f80f100a61b0407187bf004203d416b854b06de27640c1848b02260e5433b40f581da03c43df808700b2009c3ff801f06ca53ac05d8053000254fc3d68ceb077207042878d81024503c607680010ffe007c02c8027010e53aca9f836501760ee47dc83f301be4e446f9832905860b5a076c0591d9e01640b28053090e126c07886c10162064400f80ed01ea07b4370960b11361e5c18c884881eb064407680f5069208c20c8c0ed0686074a07ac05901ea28347dd81d9113103d6a78801e81db03b402c816481db03b402c8ece81db03b4078c05908e103b66b983bc818703c4b5e406593c219140de8fb9007a0fca02cc0c3010e0e4c00f89c101da01640298291057601943a3855e80cb030c076805900a60a441c9801f03a609341278087138225fc032801b05dd03be5528f0080cb0e4c00f805305220ae413880871eb62fc415d822b0732064407786170e96203c0558a3300ca1c9c33c40ef814a17f412180ef002606bca55822481df0bbc148405981da030c1c9801f03a609341278087138208ac2fe897f07360e642f5913b056203bc07a8617043a016411082b304fa0984009801503e614a2130c393003e0ac4043913b0bfa0e6413080a504f6006c755828a84f706bcb70426183a617f40438243144e006c08681af138a52aa110c0c3010e03b40db405b8f7a176202cd1ff014600540f98221146e0a4402d8059233a1a1c3894221ad7602941ec421d88fe460c14840f5803e44ec2f581d3049a24b49fa9183036d03b60618393003e074c126824f010e2704115897f07360e648ea941508ae474463080df016606bc2f5913b05623fcc05580f52ed60fdc076893f093a01543de87a90fb503b606f82b10bd646e42fe8617092613dc4f5821d04ce52ac07682ca843b09f416084a881eb2b9c5f840c3818603d4b4281d3043a0ef40548349082505de13783bc826b15f42bf869081eb030c00f94cf03a503be2f5915709ee11642cc93f48187030c3ff801e8187030c01f82431329030e3ff805680cb297c51c96c1167d015e00f821d072e0d0c09a8221010e1ff403283651bca53ac3d6880701de030c1268243071a02ac93494b1050e096c41482cf046228e402b895f24560b5423a80f500e21a4c13087310d9e05dc3e783450d4e249a130c91323ce449c5a240ef849a090c1c681f10d8e03ba061c21d049a090c00f80650442021ca75838d03e21eb44038de506ca1ff41a18135072e0a1c06180ef857a03bca9f893708ea19fc1e4962b0e25030e10e824d0486007c0328221010e53ac1c6825b072e) (q (ReplayFast.packedGroup 6 0x52c192421f843e5ce225dc749057a0a42000c0010c5512e600084bc896300043bd43a980020ea20e4c001039112a600086708937000427844978002189a248c00109211176000845c8913000455c433780020cda23ac001262d118600088c4882f000420b445f80021d9222bc001240d0bf600082fc88ab000448f4453800229da040c001010110fe0008562887b00043564437800219d221ac001140510c600085f8884f000454b4425800228f21f3c00107cd031e00080c6883700044e5441380021c32207c001139d08460008210880b0004afa44038002206a1ffc00124690ff600085a887f7000421343f780021a5a1f7c0010bbd0fae000870887ab00045eb43cf80021a621e3c00123250f0e0008ab6877f00045ba433580020cd2179c00105e50176000805c877b00045de43bb8002405a1dcc00120210ede00088b2876b000445d4175800205d21d3c001231d0e9600085fa86eb00041ba43a380023d521cec0011a7d0e6e00095c8873300043f04235800208d2119c001046508be000822e846f000411b434b80020d2a1cbc00119690e560008c368727000465d4389800232e21b8c00114b50dbe0008a7486c300045b0435d800230021aac001198d0d3e0008af0869b00045e84349800230e21a2c00119810d0e0008cc886730004569432b80022d92193c00116bd0c6e0008aa0863300045b5431780023012188c00117c90c1e000880285ff000458942fb80022f5217bc001074d0bc60008c0a85db1fec3e640db85da26cc38180db0563099c16540db8562052c4d982910e06140c121803f13c6006c08380da8297140c176873f0e66130c083814a85db1feca3242db85ce25b2160c9710842092a140c24314321ea42f689270f9505ae140822082bb0574bb541558dbe05542eb816b22c23ee428582c12619097e00082da82d700040aa85d502d604bc192889d0b9617442e282b105e20bdc10d825f05da0d7c1d3425f8002086c0a080af05624c3c15b836104ea09e41a395f50e72097a176c12f02d60bc41588155113a175409c82f705da17142eb8041120212342e585d10e921304585898b0cbe1dc42a0868d059d0bde0008233240e07b41f7904085e304bc23b416b82aa02bc4f6412f82aa02bc02080d900024c340aa80af091a0104176889d0bae17542e282b105e21bdc0b583f1057a07bc1c68ae509e2240409790ef231505ae000930d113a0ac425b814109e205ac39642f18e922c2c5a7865e85db202c24c843285b708cc23b41558dbe055216bc001261a064c69f84948557115437a42838d9a24720aac00105064c34155850b02aa144c24481931a7e11f42ec845b231619b498687450e7a0a4412181e70f7248ac4ee825d23fe09f4366832123e10aae0aa915105064c3415586af05832d3c8c542ab82aa45443a48283261a4a143b9903e850705547dc425f9f120142120c73f006505560aa8241048619b40f386fd0d4a123424c87488483055424c815f864a02c44ee415582aa057c0c9c52b0062462a0afc4990bd1055624c8485092e17640008d3f261a351a074c0010226097c11040298b0a4cea00ec0011fee00747dd830714020f9c2ce80291efa064c9d88551180a2e842c885e11546485c07480c101ca046c034814914a500a6000801d1f760c1c500859d07ce2aa40b49193036a0ce46018e31276230144648143013e40142748220803b000400e816906122aa41f3859d067206d4a878e31201e09c4212401d800200747be819310321dbc02193b1004a05540af8feb04820be42a88a0107ce167460289bf174216442f08aa32572485c0748029069e01340538282834b069414fc445044105de1d58176820b00045ba83a702090a560008b53070231f2144c5c10ba61f32140d00b200a1074800427b814208820a5c0010ff622e40a54277aaaa3f92130c92713f1091600082450002235c5b4425799d624dc467404580020112073c001229e452a002c001000a039c3e3400586e600120f2c00101ce1e9c00281e5248615441b8823083cb000407381e5000a0dcc00092db04ae039c002834d044202ac34d8261001e1bfc108426180020884b6a81132206097e80b83d31585095e3d392092369079646b887481cf1fcc80a800101ce1fcc9668257070e527c0ce8663000a088452d87af000225844be800f03ca260a12bd49f033a198c3f987a7248600743d740e7a93e067433187630fe64b6c3d3822111ae1ebc0008381003a19ec007898324864bfc4c4400584be0e8c6758037000a0e045a2825f01ce5cbc000825f01ce1894002860517f215fc13b822586fa2802073c0050c0a097c110838104ae089452384e901cd089612f8605044213ac073c00107460dd4675908903da4b6c11287b7057a148c073867709fa199c0b6425f98260016000800514b6308c466823180021f1a002c0050461063e000818f16c1095e1d19294800b000408c80050473000459d42318002308a115c93508ed089608a84bb07f61c442014221ae56000461a421d800208e20f4c035101907662e281ed2ddd074e00083a5233e1fba0e3c001046610a20d7c00116c2136c5b341a58b7a55fc21188ac83233ee41f883248307000408c8239073905ee833842120c905de00089af09ca48ea0b7c40f0f09048e21e80f111e20092089c00116be) (ReplayFast.packedGroup 6 0xd0c2c280c302d217cc1a580ab00da2cfa1a5d62307a217c42f98faf10b608821a1c5ed0be2030c0b4835907020d0c03795e914d901b62ed860d11ce243c36882d32e3601b417140c381860d2c1ac406d84ee1b9434987c300d90d662f88b4286970e042f883868187030c198c5f10be60cc43e18fb927c2155a198cecf27c21d5a061c5f30f8a1f04aaa80c309e62a92177c13905210b6e0228244859b2f7c183860a802f103400b801500120c04507834a85530a8c154902885932aa42718b028317023c0c582da85270b2c164810305ed09a65338e30807b00f419883250d7a1afc14986430c8e18ec31994bb07b60f8c1f980ab0b4e35e42de934f095611ec2f6957f2df20bbcb2692bf22d653e488f87bf027207cc16582cd06b209a419783351b7111ee19285bd01ba0fea1f9c6d506490f8e19894bb028a11ca1edc3250c86191c31d94bb01ba353a01ed4bb007a0c9432186470c760374116c22d08e10ed627384db16ed0cc619294bb0653190c31d895c85df0c9435e86bf0c7618cc2d38d790bb1097e0558045091105767dc832502ba27340588563038108ae34d824480a70c940298278832307b4254415d864a3ee405889dd169e05740c8822b04420ca42778421083e22c4307825f0eee1dcc08088a707b60bbc30d847684bf0c947dc80b113ba17a4907898725061e548c2893502760cbc198835728ee097a194c1a127fa4a0a115c19102ba0c947dc80b113ba01a42f4880b073a08ac02080e10be60f8c242923d06be04cc0f7894b10160c947dc80b110fe277407092830ee60fcc2f983db22d64afca6f81390a9e040419482cf0d0a2532115c15d064a3ee4058806910160ed48c28e970456111414382e084bf0d1c12f422b84563ee21dac3251f7202c44ee85e9073a4a0c3bb877305ea1204284850d2c1612a217ac5f309de17a4405886d0b8e25220c8c15d064a3ee405889dd00d2202c0c88155239e4a1427787770ee60a9c110850b109a251a153c421083e22c43a2860e83233ee411580691f720c9405880e1008213bc0ae91851d2e202c307841f0442111414386a882bb01a41928fb901624c3c0ae819101c2010427782a70c1e1d2420f86af04410a9e0348fb9064a02c40c880e1008213bc06f815d0a32088421088b10e8a05920c8c069064a05740c8863b0c66460c2f4880b073a0554086868b10da13bc4ab87450442108445842038bda0bb20aec15d076a0f6c0c8824501560a9c19291831f720bd410180de87b70c1c0b24203864a3ee405885ed05de080c8b542f58322091405582a70c7618cc1929183101617cc086830704062432153c2211d561a6c45842038c36088c153415d9f720c9405889dd02ba4a0c8c28d4f05ea0cba0aec19d02ca06443218fb9064a02c44ee8b4f0bd20e743b187c107b611ec30a847703223aac0b2887d0c663ee4192880b01624c3c101815d040e04e4254420397be156c101845682bb1a4c122858f0afe1dfc1cc943d0f260b3c494826923ce0ca489388eb007a369c0ae447b9f720c948c180b1261e09e415a82b30fde15ac2bd84c508ee2a140a2847b0d41171e30789cd083e088435384448ac7050423b44efac860a94b21829d208d132621084ef051e0a94846445d882a117426485628537108c20e8e6f0536391a1f6c4450442385c211841d1c290a7e1f6829e83b7163c2c48b8c812b02540ed423d8b1a0b8c210823c8b7f341c15188f48b6b013c0268d408ab70acc2ad45a990ce435a0bdc17b1c851676862842121991666a5d8fb90f765bba2cbc20d2981164630d83068b0728bc00785798af21a9c0f345798c3224740f340f990fe03e22bbc83303ce1242173c15d05cd02b63e18249015a054424988fd01c21eec5ee81aa8ad3121c06b86c11cda091c32d810f1a120d7c4a98abb253e20a21fdc3fb07ee13342b1c34507022e122afc9db23f50b9e3df80dd065a0b9c644455d86e2155616a80aa8aa31b0c165454d8b8e0e744d1454b920a09d2279d2730e590686020919109e5032615e80f704660522043d4bb2316340c98680471a4610cc2a580c9010e0684496454b8b3208ca179d4bb0cce10cc36c814d02a621a4353808f0f7e361c1378475032a47e44eb915f04660bcc07b87ee8a8b10cc24a8279008e0e322a1c6670d820a2cb77800b073a0942261c61b0a221844ab384c28a83559c767453f829a0af43a645338d82196c2198195114e29bc1e4814d0a5b196c3a0850d0dc514ae2f989dd0f9d14a611a82ac8a47502418343c5843a0ab2141c14d0976199439a87bf078a053425d80b72d761b04219848f0506023c3da90188a1f34642ec43c5a32209e2098c32302610ede1db83c4844f089c26241498292143a289c637056a143e2ca83708a0b186448445038e7e196c50244f9808a29b2279d313064908b698980e10f8635e44c7822c89e30a9471644ef912e432226ec6a5011d06ae0d5899282df0884122869b06e213b41ea872f025605bc27b96f92005130e12280ab22d6088434d88332df255f225ec6030492258a220c42104410ff62958e8e876b0efc17b904086e3288c1b8439394420ed21b7c3fd07120dbc277839282570d341c08b1880bb01742708b7d07020e4a08fc9b90882047c0958f62888344047b5435597160e041aa414b8b3e110206dc9b301b6))) (q (ReplayFast.packedGroup 6 0x17b42e08061014e08840db95672d2a117426883f6814f17cc01587c300c206dcab385f127c23eba030c02b0cce1f0c2f885f327c200642f685c1007e49cc9a8804f061e0884263839104e20a32027c4c701564f3426083fa805700642f685f30b8200ac02787c300c23b3c09c803301560fec9b0802880c3037c767404f82ca00ac00c84c70bda17cc3e0804f06e203cc1b785ab01560e0403083f6809f00ac00c85ed0be617047dc880b064a353c47e8139028202c401289cd008213bc20f822126c20fec7d780aa805711dc00c84c70bda17cc3e180331d9e11c406f890b01564d341fd4029844203b426f83f6803300a406080c31f7217c42f993e10052030c02780c10bda116c00c87c10276051c06082ac803300a406080c308b61f042f885f327c200ac00c82ac80570a8c15790e12192030414885571f3207d4189815707ce2d8c8548373062a2d541e08357075600aa00cc0190b8617142f985f10bda00a402780c30182116c3e080cf015604649f082af054643240d980a70702034408983f718aa08cc2c281b1142a0b8a053c029018217b4061845b0f820a8c15790e10be207548548303009e170c2e285f3019e04fc7af80a70366013400c80ab02324f8486485db07ce0c841e0811b171a2d8c4658182823702ac08c865700520abc15185ed0be614d408d83d303060cac314824483071d5418183732146207c40e82de82370fdc415842105c5033e06082a303660abc9f0837114be10c423480cf02360df41b9855716562d447ef8f5f074a361200cc029018217b4061845b0f8217c42f993e1009e1d14122818305460abc00c85a90442146452f84690aae07247ef41838182116c3a282af054609b400c413b8182297c234855708260ab2061c02901821f0c3e2813b01863b3c0b4c27104da0aac122413b8f8600a406085f10be64f8476740c380521f0c0608ecf00520a8c3e1804f018217cc86580c30c5a06da061c02905461f143e1804f018217b42f885f3036e439c72e90dd2ace108411082450a3257541b88a5f08d2060c29b92a31fc9013e014804f0f860a8c86a404f805203040b640298052013c2f68230809f17cc02780df0052030c09d8169028a050c0fb8185830a1cb20fbc5f30be2500411081f724e61b0403286e3241209a20fbc5f30be2500406f81f905b60ee20b4c1f724e613ea09dc5f3009e037c3e1813b028603ba09dc7c30be6013c061802901de1f0c2f980df0be2051425b9401044249cc4e6815d09de0a9c1db80ab07060cda061c5f3009e037c06187c301de051404584b681df183c93983da8187013c2f980df01de030c0a1890b03ed03be2f885f324f1030e02785f301be00a42f685f100fa00fc93980e10e5a07dc95386cf028a091402282fb14da100c9f3834c80fb037c27d816508e204ec360852d04f20adc2b08276809f00a42f685f10be601f40778fb90f824f8400380e9018602ac0278efb07d61b440898403064e315429b95e8809f013c03e85f10be605b401485ed0bb60a940b48b63064e0cac1f994530442238c280889525920d820b4c07d009e05a41a182ac82d301f42f985f10bda00a47dc93e101d2030c055838301de1f0400382910866176c19885350a6e07540b4831710fa093c55d830682d301bca298aa31222238c20185b7112a335a074cef5054a3c7a061c5ed048a17c4027807d02da14646728221005217cc2ed80e907760ee4304804511c6030c1a1885302d20fccadc832680fb013c2f885f30f861f1479581b71d9e18b49f095671e623c8428c824504421bd4210826d1c1d013e2f885f300fa3c04795845b036e3b3c3e2862d27c2559c79d8f311e421cdc32882451e721bd413682631c1e3b5c210804f260a56c4ae2407d86e200a42f685f10be61f0c3e08fb902da0f1400393e103620d2c2928359054a01f2185c791048901f677a85a3082a06c40508e05279e00b413782671de23b4c185804f0b6601f21acc7c30aaa3bea1a5c5f10be61f0c7dc93e10f82001c38a8745048a0d2c78f8f2d149e3c3c13682631c1a112c76a434b9f720a9477a8ef90f223bc41ac8aa90ed20e0c5b140298bda17c42f9838100520dc406f82d11dee3c041be87c30f820f9c7dc8efb078a3bfc9f081b11dea0d2c3a282451df21e447788359862a0c8477786ed1d250d2e2f9802901be17b41b882d11e021f0c1e28efb0522176c2e285c103360facbac8ea701ca08d42b3967683b73c6c7048f23088a1102014c02903b602ac169834b070211240ed80ab05a617cc9398359067f0cfcafb41db8be60f8c03281db24e61f1439643e3870217cc3e183e324e611260ae974087c70d641edc8892bed0d660a284b683b717c42f980650f924f84939830f044207dc0a2902f00db1d04134402980da10cc01487f106b21f1422d40298bda176c2f8838100da09140ed83db0c1223848e980291d5e091402283810be217cc28c850704420f8c22483f317265884b978b5488930e045c096212e5e2d421f9d3f913fe05a43b1833087c729b42019339163100a62ed838100da0f6c2f980c3068605a401483d11f5e08849fc8b3e87b717b493d43598fe21124795873712b501b62f685f301560b4c03683eb06b255543e18efa86b33acc1a5c7c304ed01b6055838100da0b4c2f982770f863acc3688b3e80db) (q (ReplayFast.packedGroup 6 0x154006808b00aa003406a806d02ba02cc022850d054e04d429583232966074407584f105b10116059815100aa202c00680d706020154036815d001a02cc0a880d701aa04d44ee852b064629a415c8245100e3fb402283bd06f60bfa09ac055096d02ce02a806d02ba003406b80d51016050c1388937013e099425b853102ba093c1ce880b003227742958b4f04621dcca5981d5127621b4403894902ce0aec09a406d801a035c02a80d5016601b429540b380aa00641928a8f010b44e4108406da95e11da02ac00d003201f402a806d01aa02ccb5d89dd010a053c29881ef1ab634220a7c0d500fa24da09bc39d0a6207bc1ec8806810b0354b5d8487006a050ca87854d010a24dc403838d0a620f62059c06d0dbe003424c86e101aa015401a814300fa0064011950f0a9a09c41368937013e088414680938a621efc5288a7c80db003402a8143006a0384989806d0cce027c138826d2b4e543c1ce809b015e02cc47e8d4f026e01f400c816b0f761efc88f84910ae65dac0d581a309f20912036c0191af2263c88f87bb08e10156006807d0182006402a822100da02c4b5d972f029e46149398093126612cc1228065008a1efc1ff812b08063e8499c8a6c8127003403e806d029e49cc36080550c960884371865b0125053e006807d00da02c44ee96bb09261b7c05580d702a20c0415c853103de201c6849491015b07246a4407d801e367a036c00d00aa192c036807d0dbe038401f80650e7e1d0c0d2407d801a0154325822100fa124c2088055044202ac03e8023048a1a6c00680d70032124c2a681512a1e1b8432587bb0f7e02b40a789d70642054c0c0830082a7091405580eb02a60b4c19d90b1215e107c7284153848a011417f837b077a25544b6414f848a0114a8796371f4229b4075846b04de12bc1478fca81d7103c1c083c280fb01b400680e1007e11ca036c00d00160354116800d01aa01b441980af0166015411080192a1e199c1ce955f03ce467412a828f03f23aac430406daee2003402a864b04421d0c0364055801a015424c83f9008219946cf80e1262602cc05797710a3215da02ac01922d6003402a865b00fa091c05886c12d762774296815122820af407f88a7012e02c4b5d86c1048e196c7d786a708ea1b8c1a0960f018a342204bd50f0d4e20ec170407d80aa01f43d587a90f7611c412182e080fb015432d800d003211cc121803f2a1e0c3c018807d04de1a9c1ce80d51a12231c434915d021a02b41734055801a111424985191066140492a8055012e1eec75681e6812f0034249801908e601f601882a480ab111424984c728da030400c927301621b044ee931313ce461404b807d0f7e356c02a8acf065e106a02ac0552d2615bc2234093a43a024c14e8e1f08423ec2049cfb5053a3f7203cd04b053a4332006c2ad0d9e10a400c8303001a24cc8b580eb01560884122869b008a0f5400e97530a2201e4b4e858b0256113426986eb2b55007633395670dc63aac0bc400d9a2a147c10a81690852199c00c87ad029e052415e88a70572144c0a9843302320b940068047049a010c112801d04de0c4425a956702661c54049874300a208840bd8e7b02b2466c72f4311885210cc3d682e5008e119c36f830700d500760a9827d27d21d04183801c85cb52444038810829f0a142198039159a546c49b838d05ca201ca09814f0bea559c259884282d310a421980192dde5aec3dd87bd0016006c0b48810860710a433384330032180c081972f029e0524132827100722f844d580110ae615f42bf8a890d2210ac16542ef9d9e0914183878905dd0bee289827885df3ee411096f90d3655f216fc48b0e0d0b6e222825f04410b2624691a4854f0014008415b840e08240ad42a5807e543c1ce8c7e8537180c1ba80e7133615cc64b4277844a0f3c1c1831084bf097c0ed82991c9109a60838501019d097e7918299212108c618e94ae845708840fcc22b015507de00c87cf2272079c127821080bb0dc426a84e109da017406d8695072d07568c58779261907262fe85ff073a06ce11281b307060d7426b831683670d8426b832a835f21f426b829506f60dcc1b04183835e0e0c22a411f85c21a9c297864c81a3034408f837d15520b24543411f8156135c266838881a303441be80ab072e138c1a240d185923062067d6c910665324204801922ce12fc9e68e730e22174c3328663029610d2061c32709ca0caa030c4db09ce0ed41c083968057090c9f0930d0cda15e45a7401980c217c42f9802b27c2006406880c3019e088408d841d01d1046e497889e818701842f98019005617c49f080d10226030c9398141096d044e2638445044203cc939829b1151034606180610be217cc01593e1003217b413880cf044200a405580d101e703a420f80ed83660d4c1b140e981d20a8c15790c881a309c4263803f24e6061407087391dce5dc2067c02b018601842f885f327c2006426385ed0b823ebc055824507f6501c9b091f5057a0bbc12f40c380c217c42f9802b27c2006426385ed0b860dc406f80a70442116c14880c304e206ec8a082ad046a165c23a40c386e2029c11080df098e4f841e280a1088901862f9802b003217b43e1806106e2037c053822106e2131c0db95672a0206dc15e811e814f13ac27083f680c300ac3e185f30032) (ReplayFast.packedGroup 6 0x14c03986df054e08cc04582b5056e053423f8263013a08444538306813b05e400b87bf0f7600641ce89ef013a0a8c69896ef0566233a059c8a7079d027600b80191ba22184b7782b31051022e00680170dbe0a9c1198d03231631ac00c84330f76014c360866704fa0d1ca48821107360c1c00494670f120ebc0e240738032003400b84330f7605e402995670e86053415a8071820608cc13e8347044a01441c1823880db107c86340538d822b3401c809b04ca0e7411980050022014c54d828a80a707ac014402f88a24372015ce5d0546383a014c6670d82559c05e873506b5006e00c824b017a113c3dd88c10bb20a8c6954017802e00bc015801b0a3212ecb78401b80a6005c015802f003600a400680190156116c20a8fb929660a4404f80ed00da04fc280807300e20a8c12982af1f323d7cada881f1046468444695c320c20acc13189fb07820eac0da8309067901ce055806d098e0a447dc80a50dca0adc13e83230422089498683072a6e08cc0c381b907060caa036c2911afa1002029c02b0036005c017845b0f720a4410185170156100415e96f08057006c00c8017005e116c3dc8fb929661d8c014800d0d2609c4076824500a608a40ce82030a2e18640b6814d00561524083826f07820ec421b843d074606d429e40538036005c017845b1f721a4c33594b30052202c0068053295e0844112930d04de0e3c7d78475297e45cc055886509fa0fa411986e5072a034436882170e560d742a9811080a7005c7dc827100360064017845b0f7252cc0148291014a00341ce83230ef24f84029814d020e279c2ec82070466168c7824053802e0a447dc801b0cd61dcc0808323073a0064017845b0f7252cc01480a51016003409f850113ce176405d826704e20b3c22b824d024500be00b8fb9003619ac0148291001a08848c880e900a6046c13880f302da04fc036802f042101b600c87ad0f9a186c3a2830722f2229a017c2211f72464413880f302da19ac148880b00321dcc080802f0f9a186c3a283070a3a502c1138057914e460a017c7b908b5006e014801705223ee4405800d00321f3c3e487a713ba002c05b802f01d2006c11080530236198413881e7029a1a942c84053883a10840b6814701d9006e00c87cf0f521eac89c880b05c2084400680170522483c3e480190f9e1eac3d387a913ba002c00d805310163ee4014802f07ca102c12781e680a7202c2b6859f0b4608cc18389430a321aa438540458b362602017c7a90f56006433693e107ea4c340f3813105c2027c9994029802e0a447dc800d003200a43e791390ba61e9c8d391510a72204c0088511231648ac119402985223ee440580290d960a24017975113fa0082017c00d08fa07540aa930d00421dcc493809f0c320b8448e40299f720064251881303a9005e00681410052005c192802f00a62a3c191827d0e5a1ee419294b301ae08c4547880b04ba096c4938945008a4f7c99088d90209014e0148017064a00643e791390f4e0044082402f802e0c940068139101600643308267005e1f3c3d48550805f00bc00b8325157a099c0068139101631b4493402f802e00340a0832504de01cc1338661005204e4405863b0c861eac9ef809d03ee1ce4a5981e1005e0914006845304520ec419c401780520354006814510160064295801714521dcc029805702aa0154365849c80af00a4006814502720354295801714521dcc33580530202482c0a0880b01ae099c4ed8693048a27745a78231003215343e687630156015c24e886d0d96460c6f28949114e0b841c28307044208a430c859329560664036838105a60ec4413406d848a164c1d183870f26149c490892324a645641a781bf06c1015e014800d028a04e406a852b002e28a43b9866b00a604040a0880b01ae099c4ed8693048a27745a78323003215343b183d103aa48f421c82e1050e0b3c1c2820903e603c40b08233085a06743bf8057070e1624a1387930bca248418c82ff2cbe0c6a02bc38106e62c445ad9381153d014e01480d50a56005c5148323001a05140a0827d056e3d245424017805200340a08145002e09e402982b71e9202aa00bc00d028205741088d470bd2006401480d513ba14ac06b880b00ae12140aa923d06be0e3400b91791051005e0ae80172889015e00c802901aa27743e6852b0cba00340a0815d042227340a2860f1a8e202c24e84ef10da107c110886900da0bd402b87710eb243bc95f8cd5128901b61228225003200a440582ed0e0a0f84028838305fa0e8c19591b316c500a600681410272051400c80ef005202c44ee927301c246143e687cf0bd205746a389cd00820894277841f04420e3c03682ed00a213fc1c1832b06c2132c193406d801a05140a08445297e19743be822504221d8c09c801900da11d402b937101a101b606092bf2e1a0e1cb49843d086e07740854029801a051407788fd028204e44058019064a27ac01f804504220e7463f87ab0f5200a403680ab0e5a022c0598173022502ce01581a081170c94158840080db202c3fd80550e9d00a600c8325007e27ac006814111fa0114108839d18fe1ea43d580e1028a03bc405818500521ee4055824500aa044c186813127c1015633084dc801b015400684b6808b0c9440580190f5a44e4118896c805300a495383fa801b)))) (q (q (ReplayFast.packedGroup 6 0x50400b849910d21b7c055801f0cb6003c0f3803d028a008c73680ad1a1243bc062403b802e007c32d803d009a00ec1ce950f1af2140cb07403d8062169a01dc00d0272005c00f8e732dda051432d8019223e00eca91803f009e140c39f803d0dc5013eb268065009e13ea026c017003e196c3d587bb03ce1b8c12180648077006463f401f802e003400f814502820134325849900821994481803b0aea102c6cf801903ce31fa026c00d003e05040a28017088a0884033828f009a0274060824700f10306724841d0846391a04ec067051e1114110925500f24244845841f1c9501e600c80b10d82277402487cb2a1e249c036c25d0eb50136006801f02820514033829d051e11141108017009a1b7c39a806d013a030420f807924e64242060d04524e6422a04ec141053a0a3c71d92731c9501b60a0829d051e0514222822102720fb4036841d084638dc9398e4680db05040a283d71c9238e415092732085019e222822100ce01b42ce8e5680db10742118e5480cf11140368220809b007c00b800d028a050402681a52a1e1efc3dd8445044204e400c8067051e0954152846701820274165827d0fc60c8418a8307011641f48459099080e3e3204ec0172a1e0e74333824304c6096c04e4067803e005c0068145028201340d2950f073a00fc3dd8445044204e400c80670d761b641658c7f04c637449ad8dc880cf007c00b800d028a050402681a5048604e4aaf8067018203744a2825b2d6a03dc06840ddaa1e0e7433382490126098c068d6d305ed030600b950f073a199c121800d02720b1c3398263013b024c4a24067803e005c0068145028201340d2950f2abe0e7401f82430f7611141108139013a19cca87825b04fa0c843df82432d6a557c4a583a900ce0e9c2f3808b095d02764a288bd12d9019ea87955f01aa0e7401f82430f7e096cb5a89db04fa0e9c53c83210116429c86d90c702ae3e5a026c0170f7e1eec006801f0282051422282210272006412380b11cda012401f950f0cce559c25e839d1296121c1d480ab026e2514442825b13b609f42af810f06be0ccc190849f060e0a7c344808b00ce066402683ad1d8212bc536404d848a0e1c1d185f7069101262228221009201e4026841f1cb20a7471d404d9392431a024c445044201244e38423136e1672024c41d0842463200fc017001a007ca5d957d0d8201241108ecf009a051c3a1806900e2108404e868080d3199424586e2809b005c00f94bb1a3200641b6804d1d9e1eecb778049044255f433b841d00e201a40a682b5020e03fc2a2828319b1027614e82a31c0101c61548a811de901a600f8017009a3b3c3df882f2afa01a41858a9880d3005ca5d8d1900320db476787bb2dde00340e68091005501360248221003e55f40458ece809301c428b801f013e0db400b94bb1a32006476787bb2dde01c428682850a02281c13f82790bb207bc36080690cca210c28c800d009a561410d85a301ea2394202804880e3027c00f94bb29c60532034c50d0a321b8a026c09f003e52ec00c80171a320db476787bb2dde003436d86e10cca09a4222946d108604fc9bb81c6805752ec0e3839f08bd007e015809f0056005c00f81b7009a143428c9566809b01a400f81b7005614fc247814d057a02ac15c82cc803f01a40158031002e10cc00680190f761efc00f86df0a3224c4222848f029a52449f0839d00e2484c2cd85d901723aea00fc0170f7e01a401580310cce003400c809d027e14342808a892ace1b8c6918971233a0304ac2824b005a05e420a811901560b14174804d003e010c29d95a307b9007e6c59491048a0c1c3c88bdf08ae0d1c00f40c1802e1434ab38d230062006433386e3233a2a24219800d008e0b7c98692132456115c20c409d802e1efc3dd8069005600c43338433001a00644988445091e0534a48839d00e20b5c52e4071873a081c11985a3068e478c23c4069805600c400b8433001a00642fe82230a2e4a742cf964d12621eec3df9491013e07ec222848f029a2474029831f01ba02d43d880c503e5014ea48866727c21b8c0988479233900ae00b822100a600ac034809d0a361b7c29f919100e205e204ec0690056014c00b80ab013a1444ab3807302f10276110892d048a462c34d809c80d300ac0298221002e10cc0068147007209140db86c100d202ac017c69b005d01a6333874d2a8a0a046d5402b80d2014c11080170866003411981b7005e079400886c12322559c122802b028e2b341369545124e0aaa034c0530442340c04d918b005e00ae22784210055014e110801700d2014c3a181f880e708848c895670581014e03480170f7e014c6c5807304da09143c8801e817b08140ad408b8ff607e2039c06900a608844b8842305b646440aa81f880e3097c20e824a80a7022c00b87bb0866003400c80730ff6014c038814c80e708ac034c0170f7e1eec110800d003205e403985fd0c361fec05582452ace022c034848305ae011c14b930d231602ecb77835f026e398c190825680d3164c00b81790ff6559c006861b0f7610cc36781190032162c2569183013a01a409e8acd126e201c15d80bd05463cbc3908f22817b3be4457905f1eba03ec86c409d813a0a8c036d0cd00da396204ec1db14c2382a045c2b5241901ce00b81790f76199c219800d0032) (q (ReplayFast.packedGroup 6 0x91419583190ec616c2016c05106fa0e0c36f800d253a036c74f822106e20d8419384b908622d8c2f18586805701441be930d001a0dc400c802d00ce1fec74f861d024e16840ba401580221b7c0068371002a1eec3fd8743005606ec016804723224f842cd8d0303f6087401e8214805b0dc4222806705a20a8c25881da80571b7c00bc00d01bd005636f800d01be00441218019002a005c49c401f816e048200dc01913ba01b200bc00d06e200640db812104ba02dc4ee875a8023090c00c804d0021005631e877313f100463a0873f04861b5436d800d06e20064a878051261a09bc9a986af0d4a088404789f90eb2360c09382a306120042006c019002e007c32d80330866003436f86d50e7e1d0435786a5009a088404789f900a236c43ac81bd283e005400d826f1b060a8c00882f906123a5200dc01f002e0904006401584e209cc16140119e1a3c2c20f8e06801b00cc2198017003e196c0158271002200543609567001a094400d80130516252c07f830709860532006c01700560054ab386c100221efc00f826f015600cc32d800d0032002c023804306fe09341458c6b044a00b409f82bd114e00ec122838700be0f9c369831a80bf0e0c1e382f106ba1bac74e82a31f3500ee11280ab045206cc13b82391e4e07d47d3402d8d820a2cab38271029a144429983068037005c01580152ace1b0400887bb003e09c413380ab0066196c0068251007a0534288850d00d211fc01d82210362007c1388033002e196c128803d029a131c1ce84330d261b3c08c8019009e5aec2a1887d0176006c2df846f0b6a1634171802d00ee0a8c40f8d3519ba346a027c285026e009201ec6c1016e065c15c8807051500ee21982330192126c05e81d2802b005c00887bf003e00ac13782710066003400c803b00be0054119804f0079005600b8033086600ac00887bb002a017c03c8a371a461efc681807d0a762aca03ec047071a16ea03cc04313ae25b202fc015007600cc51b8d230022007c015826704de09c400b800d00f208cc0d4805f0b461034478858113ae0e641b2405f803e00ac133803b001a00cc1388079046606a468181b1002e196c02580110f7e362c4b88a371a4604648c5824b0cae00b403b88211142017c23383df0a76072cb70405f8d26007200ac03b0022007c015827104ce00cc0068211049a017c00a823300f303f45ed81ad029a0a9cb244015802a004c00f8271006628dc69180170f7610cc00680190436020c0f985d92a4617d4377405f8056007c1388211049a00ec43e803312e2099c13780ab0d26005c367800d023200f411981b11a06017c110918b09d2563c11e824b11ce0a8c016890f10b205c4395405f836221f4108897108661a4c08c84150b4601fc12280f1103e163c01291a1254e06bc17194f50546239c42c890f2b9a1caa01ec03b006628dc691801700221eec00f802b04e210cc32d800d003202f48ce86e30bea0a9c16b82f2807700cc51b8d23002e00443df801f0056099c13782710866196c0068019044608a43f9861b029a00ec353804f04a200f408380ff08f21b14149403d802e007c32d802b003200cc138826f00221efc0068229009e094401d86a7146e348c219803d21de014e1c6919d0315013e023804306fe14ec4ba888e807b00ec00f802b04e200cc008800d0c36053430c8223146e348c00b87bf0f7610cc00c857d00be110c0238053071a0c7a01dc01f005609c40198011001a186c0a686190fe608a41118a371a46099c13780170cb61a4c00e83c92dc2017c043858b0baa0a4c0b1846c802300cc0db801f0056099c0198433002e196c00c86c12ace00ec01087cb10121e9c3d686c300220bdca7e403b803e09c401980192c9a0624288918b029a32442c582b922e60de2015c0331d9e005c00f865b006652ec36086e3003234641b680ab086600343dd87bf2dde00ac01d8275066600f433b814d01ca0af408182b9020e03fc45383070452186402782e10a8e03144828368809f091434982212dc2164c269819902560d543c1879b124245ecb2d81fd0716077c1b0403d8156144428682ee8077005c01994bb1a3200641b687bb2dde007c32d86c10dc60ad415b814d114e1444183402b817e0db42198147013e09cc49b809b012219dc11081e30056254c26989d114020d72019c017003e196c019950f073a0064121804d007a1efc3dd8267007e00ec006814102720f24358883301aa276c2b482ca807b006400b801f0066090ca87804d073a00fc01d864b0442003409c8141028a5be441980d5090e104401e8e6c809b1b5439f86a504c100ce01d800d0272051400f8017009a020402785fd1af23524281803301c5013e00b801f009a013c1208832809f01f400b801f001a051409c804d0102196c00c85a703ce013c88f80ab00f21b5439f89f9124e0842040ce730cb6130435f82410dc501e603e804d0076005c00f865b0d26006402780ab0daa1cfc4fc89391b6215643b1822515520e0c040404f802e007c01d87152df1013601d800d028204e40a28017003e006400780d50dbe121c06b8023015639b405696f9007b1a1433f855e8077007c353800d0282051400b801f0cb6006401d800f01aa126436f84870db2035c8a0803d2a1e09bc13380970a9a047c086809301f207ca01ec03b001a) (ReplayFast.packedGroup 6 0x8841d4850500ae102c359854b011d00160018fb90dc252ec0068371101e02dc92c82bd114e0ae433b836d0022582c05582d500ad000e00d8015002200341b880ab05aa000c14889710f76002400e80050376015416e803b041a136c094836b031a0a541a88ed8800b005400d8003000a00442c88214803b002400a801b00060a443dd801d146e00341b88005002202ac16a88d1007613dc183403b8376081c02a40098006006c00a82910f7e362c3dd801d0db228dc0068371000a004405582d504860064054800909ee116457f81bb00aa162c1178047261a0d1ca108478801302a40178245015225c451b8d2305220dc405582d5048606ec02a80e5045e186400496cb13ae0c840e1897905ba13b426d812904420d54095861313e20d9c3c88713052a05e403c82670096136c09483550476216430986e914960962004c2910cce28dc691803b05ee4acc83b811703ae00241a38250807728dc691818d077e4acc1b5836520ee018c0f7875d1362075a001c01d003600540068371003200ec00180430f9e00fc0dd84a1094a0ae48c18de5063a4c32001c04d002a00ec2fe800d06e2001400880ab05aa007400d80190cce1eec02881bb1fae02dc15e85430572015411786191a06015c77b80031462434406580590442462c2ce858b2dc2116483b405989ea0c14059405781560dc427684db044213d41aa812b1ca60e2c21240518cce0dc405582d50a1213dc30d8149016e0af4b5d8fe1057205bc713922d1d8202ca026c03b003a006c00a8019009a1eec028847f0c36052405b96bb0572083a028c015009a1efc3dd801d0db200ec2fe800d06e2004405582d5003600647eb821f0a8607644e182d707fa275c02880559c4620fc0948ea680a30dc416a8067037604547eb86670bfa090c10586192dc21a9c8a0808f04de1ed419a82252cba3e4c0ba8454809b005401d801d003600341b8801900861f3c01f82ad037612848b084a5041a460c023823106d1010e00e801b002a45444ee861b016e052201dc03b000b007400d80150486004400680190f4e1fcc01087cf0cce1b640ca8005015208d45378148800b090c3338195000a00c402183930a85010e00280310486199c0ca86012112084401681a70b461604205808f0ec2275c18a8460805b087410a401d803a00b400886670dc61afc9e6800d0086013429081150b5d0136016801b0022559c00e802f0029010e016801b0022559c00a800d015200be30d8214803b00b400d80112ace348c51b80190cce1b8c8ce86bf279a00540068371037602d40bf8207015208bc30c8d03003a4f848a0940700c500b600d8011001a0dc414880ed005a0af4017816d025204b477d88bf1df900be00d8015005e00fe30d82ac805f00bc01dc01500220c1a017c01b005a0044006819d03360454156800d046900b600d8015002200341b880190376165430d802d0cd6148a016c01b001a004400a83710376165430d819b005e17542d78711005900be00d800d06e206ec00880150b2a186c0cd85ff014a0a4400c802d0f4e1c4402b85d8805b006c00683710376004400a85910b29006e00680df002a00440068371003600b41ce802f092601ec01889a700660882017c02d073a006c00a800d003227ac01787b913a500be008800d06e2155400c87cf0f4e0054008802f044247bc01d83cb0a120c1a01dc7a7007e0054008800d0cda0b242c18306805f006c008800d06e200bc246833f006713b4055402f80321f3c3d3801b002a00441e583070c3644da016c2432a1e5134514863103ed007e51487ce803700348dc4015801a00548dc8015002200341b880190036559c3e6801f13b9006e00a802b2276005401580110032088400d8a191d3e002c4ee87cb048a02aca5c802e8057004400683710032008409087cb016e277200dc243049e043400a8011001a0dc409080b7003609bc15c855d02123c0485b83ab019608e200ac015036d0076039801c802b00fc50c8243001a093c39680df0926126436c810d082218f411082e10889004600c8011002a00ac3e687ab0f5a0fc4396402b802a003401680df237200b400a801110160064109802b0f9e28a43358773064640fc4b28606805b1fec00a801102ba01441be83830bd200341b880df06ee12a41958155106e582c0c78c9509b2183a015c80b0f521eac02a88a90ba604bc4ab84c9044100560088fb91016006400a87cd0f921ea433589f70d4a375a00ac01101da00540aa80e924824f641108421023500563fd80190022202c38282911f7200341b88245078a340c015802d10fa163cb0a80150f9e483c3cf89dd016e06ec2ca84c7046a453c037838529ca51ec02c8318802b00441488fb90ff600341e2801910161c14681802b005a460c1ce93e1014a0dc4a5987b90ee60c8c2ec903f07824f940e884610176005411a85a30516081c1d9402d801a006489c94b3063a0c8c4e1823503a100ae12287fb001a0dc400c8051042208941c1913901860c645b1832b0ec64cf418484a6802b03b41488fb902da06ec079812d02520ae41108ef32c7205da008c00d06e21b7c00880650e7e1d0c00b94bb29c6203a008c6db0dbe00341b880190486004400a950f00a25244986935307060df4005802b098e1d0c544895b005a034c09082b513ba09f403587cb0666))) (q (ReplayFast.packedGroup 6 0x2400280191d9e271415587bd0a8500562cf85a123fd004600281b7000a004400d8003001a005436f87fb06e2029c13d802c802b1efc00294bb000609b40048179001a362c2ae82450cb21e4414c861280230014a5d800304da00e45668a371a4610cc00680190022005400b87bf0e8600745288025011200bc016401da33a17d4aaf4017800a06da00ac005002900460028011002b1eec0db4011800a00240bc8a371a4600340088015091617d40f580a90f3a08aa00ac011000a52ec333800304ca28dc69180191512557c8ce80b5059500460028a72801f0014219800300321eb40078acd0072199c1ce8011002a004c1428a3712da4acc2318231255a1b8a00ac003001e2b3401c87ad000a10cc04a8015153600440068371045e0074ab38743002e2c1200ec01d001a000c0078acd00721eb40028433012a005454d822f0a3e00441ce826d00321b7c245847f0042252c02781330f960cb41d4956c803b000c0028433001e2b3401c8095001a1eb400a8a9b045e00440048245003a1b7c284855d0156088434d8fdc803b1b04008800f0cce000c1328acd0012001421980192ace2a2495692d90d9a249a00ac0110006003c566839d0cce00e400480050866003400c8a3702f200b40db87fb01160884284808d1066014a008c00f00062b340028433001a005436f801d0036004401180950059008e00e8005001a06dc3df8d8b000600240bc8a37001e2b341ce826d0f5a0dc400c81f10bb202e40928244803b0a1400a8017001e000c01c8acd0f5a0014219800d012a4ea454d800d06e20fbc08e40178daa1b7c001800f159a00e43d6800508660064046804f007a0a1427f8464802b000c0078acd00721eb4002800d06e2005400b82210142023410e802d007a047200bc015002e02aa00dc2dd05460a3c7714017882a000c0078acd00721eb40028433001a0dc416a84ed05ba0a1454d8095046e4ea408e4015802a000c0078acd00721eb40068017121a028454d822e802f00342ae800906e20884115803321990056001800f159a0e7433380390012001421980192ace20cc51b817900a60234115400f8f5a0024002800d06e252ecabe86c1001e19dc00b801500361b8c332866300e257c420e822113aa0184055401b803200142198015006e003c00b867700121eb4001800d06e2006c1b880ab09da088448680a1045d006e33b957d297634641b681d90b5a02ac24a84ed0e3a08840a585b91526145200ac017000a003c33b94bb0d8210cc00680151d9e006c3708307032a0e4a00dc00d0402133c08a80ce802f00140078677297600641428d1906da1eb400686df002200540ec839f12821c02008d29d00ba0882007c005019a0014a5d8019001a003c0088521002a0e7c08a829a802b0014006849680231eb400c800529761b0400786e30cc600543e5400f80120014abe836d001a11fcb0584970a1208aa004c0050866000c00680190cb609c41b68d1929761b0400787410dc611fc004828506be582c24b8003001a13dc01b95af253e09aa007c00304e20904002800304e2009c00487ad000a000c13894bb0d82196c37186771a320db4006800f092e076446884270155003e0048005000609c4a5d86c10cb61b8c33b800d06e202ac2768221121a02643d68005000609c4a5d828508660034353819f01420234117802505d6270a004c005000609c468c836d003216647674005800600341e68003006a00341b88019002e1b7c01184930932121c138826d0a9a001406c807b015e016c12280ab05aa1692002c27100620954110828f0ba2173c6e48dcd083a2182001c005001a037c00d801d0f7e1eec00480050006004400680230c82003c1108499092617f41b893910aba02ac2768db521a637348628f95021e05f4852400f803a001424c84930006008c007801b0f7e1eec00485fd001a28bc28291410ade102c0878761033d0076004800500060044006837102ba0c94058801d01b202ac112804125d600ac28481830c1d00ae00c8003000a262c004801b02ba003419280b101b201043dc85fd0bd254cc6e38aad0022088489781f91161007600b80048037001400180190036057c3e6401b800600644488009000a003400c80df0926121c3d08623018e073c2b28416801300140018011001a0dc400c800908e21f940b28a8301be121cb058235298602aa004c0050006004400680190012006c3df801d01be003c01186e1090e0c1c300878915762b3c46a401d800a0034194401b80121eb4001800d003217a41928d4700361b2c0c885d88037001400183250162002400c91390022003400d8325095209e40f6839f056a039a00dc325060e1e241d08191043100260028003001a0024736802301bd00260ae8210800b000c008800d00323ee41b68d1929761b0400286e30cb6199402480091f461484767856b060e1eeca0896ee8013000c7dc94bb0d82004400286e30cb6199402480090c360bea002c0031f7252ec68c836d00320014b7787bb112100160018fb9000a11fc1b6800d2c16125c00480158c3610a2004c0031d9d00160018fb90dc252ec008800d06e2203c05b82bd24b2229c0028307005500160018fb9000a120ca5d800d06e2203c15c83790baa1b8405b9259057a229c15a86770d8210cc00880ab0aba13b402a8ecf004e) (q (ReplayFast.packedGroup 4 0x2ac12282210f221424486843b085e01d48a88401087e1dcc53f92ed03fd001e000800905223ee400181e91016003400c8007234e128ca0d87cf230652bc54d8095045e0ab2003c003000200247dc8271000a00341b88019001e001c02280a1078a1fec8e480ab00c200fc0b64007800200247dc8003001e09b41e081e904a20e74138811b014a0a44002880b001a0064110808b078a340c04482450f22001c3dc94b3046229fc04a95e7264214a2003c13b000d003e00080091f7219ac127800100320212005c007055e4382004c0090162000c00681c080130014001800103d2003400c832513d609c400480d9048a447c3dc826d0619002600080190b920e7400f4005800200643e687ad000a1f94396400588b60006001800500023b3c136801680030004008800f0d820a2c05d9183001200142198003001a00643dd8013159a150c1ce800b0ae20ebc36f823f057d004e1b6850e801702ec5668265073a00a2000c011001e1b0414580b7230600240028003001a00642fe800b0f761fec3f996ef0ae215bc1b683af03264ee413680312ace54d425682bb0156186c7f6855d0001002e0068003001e0044360828b002a002c00980051256006c051929d0a12150200dc019001a000c00780110d820a2c00a8621039a005e1228011001e) (ReplayFast.packedGroup 2 0x340018001000a00247dc82710236001c986826d078200441e2800f0ff615749f082450ef21e440054011800200247dc80070cda000c0f48d0314c5003e0038155000200247dc800304da0f04986839d04e2046c0528291000a07a4405800d00320f140ce808b0aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41424 : (runProg 6 (evenMask 217) (s41424,get4 s41424 0) p41424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,(R (R Z7382 u16 16) u64 64),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4568,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1793 43),Z5610,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6716,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3555,Z7593,(R Z167 u20 20)⟩,⟨Z1042,Z4871,Z1042,Z1042⟩,⟨Z1973,Z5712,Z1973,Z1973⟩,⟨(R u113 Z2603 113),Z6888,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3820,Z7820,Z333⟩,⟨(R u30 Z1313 30),Z5031,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2082,(R Z5966 u16 16),Z2082,Z2082⟩,⟨(R u87 Z2822 87),(R (R Z6981 u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z488,(R Z4156 u78 78),Z488,Z488⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5171 u78 78),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2241 107),(R Z6288 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3002 43),Z7191,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7420,(R u65 Z31 65)⟩,⟨Z811,Z4648,Z811,Z811⟩,⟨Z1853,(R Z5644 u124 124),Z1853,Z1853⟩,⟨Z2484,(R Z6766 u16 16),Z2484,Z2484⟩⟩,⟨⟨(R u84 Z187 84),Z3633,(R Z7631 u64 64),(R u84 Z187 84)⟩,⟨(R u22 Z1108 22),(R Z4911 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1993,(R Z5744 u124 124),Z1993,Z1993⟩,⟨(R Z2652 u20 20),(R Z6916 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z359,Z3858,Z359,Z359⟩,⟨Z1347,(R Z5072 u78 78),Z1347,Z1347⟩,⟨Z2099,(R Z6054 u88 88),Z2099,Z2099⟩,⟨Z2850,(R Z7021 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4208 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1613 87),Z5237,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u107 Z2275 107),(R Z6404 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3117 45),Z7246,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,Z7464,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,(R (R (R Z5669 u27 27) u91 91) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3684,(R Z7665 u88 88),Z247⟩,⟨(R u87 Z1192 87),(R (R Z4979 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,Z5769,Z2046,Z2046⟩,⟨(R u113 Z2714 113),Z6938,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z390,Z3976,Z390,Z390⟩,⟨(R Z1439 u20 20),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2195,Z6114,Z2195,Z2195⟩,⟨Z2878,(R Z7062 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z591 u16 16),Z4432,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1676 u88 88),Z5260,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 Z2315 109),(R Z6454 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 Z3196 126),(R Z7316 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R Z7508 u88 88),(R u65 Z126 65)⟩,⟨(R u87 Z981 87),(R (R Z4842 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1931 109),(R (R Z5689 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2552 113),(R Z6838 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3758,(R Z7683 u88 88),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1278 u27 27),Z5002,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2062,Z5797,Z2062,Z2062⟩,⟨(R u126 Z2777 126),Z6964,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1509,(R Z5150 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2224 43),(R Z6244 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z7116 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4497 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1768,Z5302,Z1768,Z1768⟩,⟨(R u45 Z2333 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3244,(R (R Z7340 u16 16) u88 88),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R Z7389 u16 16),(R u65 Z19 65)⟩,⟨Z753,Z4576,Z753,Z753⟩,⟨(R u107 Z1815 107),(R Z5614 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2457 u16 16),Z6725,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u84 Z175 84),Z3581,Z7612,(R u84 Z175 84)⟩,⟨(R u87 Z1084 87),Z4879,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1980,Z5719,Z1980,Z1980⟩,⟨(R u113 Z2613 113),Z6897,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3826,Z7834,(R u87 Z340 87)⟩,⟨(R u30 Z1319 30),Z5043,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2086,Z6006,Z2086,Z2086⟩,⟨(R u87 Z2829 87),(R Z6991 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z500,(R Z4166 u78 78),Z500,Z500⟩,⟨Z1576,(R (R Z5175 u78 78) u124 124),Z1576,Z1576⟩,⟨(R u43 Z2245 43),Z6300,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z7201 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R Z7427 u88 88),(R u1 Z36 1)⟩,⟨Z821,Z4692,Z821,Z821⟩,⟨Z1862,(R (R Z5656 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u49 Z2495 49),(R Z6772 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7639 u88 88),(R u1 Z201 1)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z4915 u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2008,Z5754,Z2008,Z2008⟩,⟨Z2666,(R Z6922 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨(R Z1354 u94 94),(R Z5118 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6072,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2859,Z7025,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),Z4221,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R (R Z5247 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u45 Z2299 45),Z6420,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7291 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3434,(R Z7473 u64 64),Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4765 u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,(R (R Z5674 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z258,Z3707,(R Z7669 u88 88),Z258⟩,⟨(R (R u87 Z1196 87) u88 88),Z4983,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2050,Z5774,Z2050,Z2050⟩,⟨(R u113 Z2725 113),Z6942,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4004 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u84 Z1456 84),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨(R Z2889 u88 88),(R (R Z7067 u16 16) u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z603,(R (R Z4470 u27 27) u91 91),Z603,Z603⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5265 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2320 109),(R Z6466 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R Z3206 u94 94) 126),(R Z7326 u16 16),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3489,(R Z7567 u88 88),Z141⟩,⟨(R u84 Z1024 84),(R (R (R Z4846 u27 27) u91 91) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1950,(R (R Z5694 u27 27) u91 91),Z1950,Z1950⟩,⟨(R u113 Z2556 113),Z6858,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z304,Z3762,Z7695,Z304⟩,⟨Z1290,Z5007,Z1290,Z1290⟩,⟨Z2066,Z5807,Z2066,Z2066⟩,⟨Z2792,Z6968,Z2792,Z2792⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨(R Z1515 u94 94),(R (R Z5154 u78 78) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2228 107),(R Z6252 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2962,Z7158,Z2962,Z2962⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4501 u27 27) u91 91) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R (R Z5590 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,(R Z7351 u16 16),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R Z7395 u16 16),(R u65 Z23 65)⟩,⟨Z772,Z4592,Z772,Z772⟩,⟨(R u107 Z1828 107),Z5620,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2475,(R Z6732 u16 16),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z179 84),Z3606,Z7618,(R u84 Z179 84)⟩,⟨(R u22 Z1098 22),Z4885,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1984,Z5732,Z1984,Z1984⟩,⟨Z2626,Z6904,Z2626,Z2626⟩⟩,⟨⟨Z344,Z3830,(R Z7841 u64 64),Z344⟩,⟨(R u30 Z1325 30),(R Z5062 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2090,Z6036,Z2090,Z2090⟩,⟨(R u87 Z2833 87),Z6999,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4174 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5180 u78 78) u124 124),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u43 Z2249 43),Z6320,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3067,(R Z7227 u88 88),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R Z7431 u88 88),(R u1 Z44 1)⟩,⟨(R Z825 u78 78),Z4738,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1869,(R (R (R Z5660 u27 27) u91 91) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2506 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,(R Z7646 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1118 22),(R Z4920 u78 78),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2021,(R Z5758 u124 124),Z2021,Z2021⟩,⟨(R Z2675 u124 124),(R Z6927 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3875,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1359 u94 94),(R Z5122 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6082,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7030 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4422 u27 27) u91 91),Z565,Z565⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5251 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2307 45),Z6430,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3145 109),(R Z7300 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3451,(R Z7478 u64 64),(R u1 Z99 1)⟩,⟨(R Z934 u86 86),(R (R Z4826 u27 27) u91 91),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u45 Z1898 45),(R (R Z5679 u27 27) u91 91),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2524 49),(R Z6819 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3715,(R Z7675 u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1215 22),(R (R Z4991 u27 27) u91 91),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2054,(R Z5780 u124 124),Z2054,Z2054⟩,⟨(R u22 Z2750 22),Z6946,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z404 u88 88),Z4020,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u30 Z1468 30),(R Z5140 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2211 43),(R Z6186 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2893,(R Z7081 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z612,(R (R Z4476 u27 27) u91 91),Z612,Z612⟩,⟨Z1731,Z5270,Z1731,Z1731⟩,⟨(R u109 Z2324 109),(R Z6474 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z7331 u16 16) u64 64),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z154,Z3503,(R Z7572 u88 88),Z154⟩,⟨(R u84 Z1031 84),Z4854,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1962,(R (R Z5701 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u49 Z2576 49),(R Z6868 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3767,Z7755,(R Z323 u23 23)⟩,⟨(R Z1304 u91 91),Z5014,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2072,Z5828,Z2072,Z2072⟩,⟨(R Z2811 u23 23),(R Z6972 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z471,(R Z4124 u78 78),Z471,Z471⟩,⟨(R u30 Z1520 30),(R Z5159 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2233 107),(R Z6268 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2978 126),(R Z7175 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4511 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1778,(R (R Z5594 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6658,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u126 Z3292 126),(R Z7357 u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,Z7413,(R u65 Z27 65)⟩,⟨Z776,Z4620,Z776,Z776⟩,⟨Z1841,Z5633,Z1841,Z1841⟩,⟨Z2480,(R Z6747 u64 64),Z2480,Z2480⟩⟩,⟨⟨(R u84 Z183 84),Z3616,Z7625,(R u84 Z183 84)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z4904 u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1988,Z5739,Z1988,Z1988⟩,⟨Z2642,Z6911,Z2642,Z2642⟩⟩,⟨⟨Z353,Z3847,(R Z7850 u64 64),Z353⟩,⟨Z1337,(R Z5066 u78 78),Z1337,Z1337⟩,⟨Z2094,Z6044,Z2094,Z2094⟩,⟨Z2843,(R Z7015 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z512,(R Z4188 u78 78),Z512,Z512⟩,⟨(R u87 Z1606 87),(R Z5186 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2269 107),(R Z6346 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3076,(R Z7234 u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3394,Z7442,(R u65 Z64 65)⟩,⟨(R Z829 u78 78),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1877,(R (R Z5665 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u113 Z2510 113),Z6787,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R Z7661 u88 88),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),Z4928,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2035,Z5763,Z2035,Z2035⟩,⟨(R u49 Z2692 49),Z6933,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z381,Z3883,Z381,Z381⟩,⟨Z1429,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1429,Z1429⟩,⟨Z2176,Z6096,Z2176,Z2176⟩,⟨Z2871,(R Z7035 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z587 u16 16),Z4428,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1670,(R (R (R Z5255 u27 27) u91 91) u124 124),Z1670,Z1670⟩,⟨(R u45 Z2311 45),Z6442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3185 126),(R Z7305 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R Z7487 u64 64),(R u65 Z116 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z4838 u27 27) u91 91),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u109 Z1918 109),(R (R (R Z5684 u27 27) u91 91) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2532 49),(R Z6824 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3724,(R Z7679 u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1226 u20 20) u23 23),(R (R Z4997 u27 27) u91 91),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2058,Z5789,Z2058,Z2058⟩,⟨(R u126 Z2768 126),(R Z6959 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z429,(R Z4052 u78 78),Z429,Z429⟩,⟨Z1504,(R Z5144 u78 78),Z1504,Z1504⟩,⟨(R u43 Z2216 43),(R Z6234 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R Z7111 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z616,(R (R Z4488 u27 27) u91 91),Z616,Z616⟩,⟨Z1753,Z5291,Z1753,Z1753⟩,⟨(R u109 Z2328 109),(R Z6482 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),(R (R Z7336 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3528,(R Z7576 u88 88),Z163⟩,⟨(R (R u84 Z1038 84) u88 88),Z4863,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1967,Z5708,Z1967,Z1967⟩,⟨(R u49 Z2586 49),Z6872,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3794,Z7803,(R u87 Z329 87)⟩,⟨(R u30 Z1308 30),(R Z5018 u124 124),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2078,Z5859,Z2078,Z2078⟩,⟨Z2818,(R Z6977 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z478,(R Z4146 u78 78),Z478,Z478⟩,⟨(R u30 Z1525 30),(R Z5166 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2237 107),(R Z6280 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2991 126),(R Z7184 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨Z1782,Z5602,Z1782,Z1782⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6694,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3300,(R (R Z7376 u16 16) u64 64),Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u124 124),(R Z7383 u16 16),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),Z4570,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),Z5611,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6718,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z172,Z3559,Z7607,Z172⟩,⟨(R Z1068 u23 23),Z4872,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1975,Z5713,Z1975,Z1975⟩,⟨(R u113 Z2604 113),(R Z6889 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3823,(R Z7826 u64 64),(R u87 Z334 87)⟩,⟨(R u30 Z1314 30),Z5036,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u87 Z2823 87),Z6982,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z489,(R Z4158 u78 78),Z489,Z489⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z5172 u78 78),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨Z2242,(R (R Z6289 u16 16) u64 64),Z2242,Z2242⟩,⟨(R u43 Z3005 43),Z7192,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R Z7422 u64 64),(R u65 Z32 65)⟩,⟨Z812,Z4674,Z812,Z812⟩,⟨Z1856,(R (R Z5653 u27 27) u91 91),Z1856,Z1856⟩,⟨Z2485,(R (R Z6767 u16 16) u88 88),Z2485,Z2485⟩⟩,⟨⟨Z189,Z3635,(R Z7633 u88 88),Z189⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z4912 u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1994,Z5746,Z1994,Z1994⟩,⟨Z2660,(R Z6917 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z360,Z3859,Z360,Z360⟩,⟨Z1348,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1348,Z1348⟩,⟨Z2100,(R Z6056 u88 88),Z2100,Z2100⟩,⟨Z2852,Z7022,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z530 43),Z4209,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1614,Z5239,Z1614,Z1614⟩,⟨(R u107 Z2277 107),Z6406,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3119 45),(R Z7247 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,Z7468,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,(R (R Z5671 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2515 113),(R Z6805 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3686,(R (R Z7666 u64 64) u88 88),Z249⟩,⟨(R u87 Z1193 87),Z4980,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,Z5770,Z2047,Z2047⟩,⟨(R u113 Z2718 113),Z6939,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z392,(R Z3980 u78 78),Z392,Z392⟩,⟨(R u84 Z1450 84),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨Z2880,(R Z7063 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z592,Z4452,Z592,Z592⟩,⟨(R (R Z1677 u88 88) u94 94),Z5261,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2316 109),(R Z6456 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u126 Z3198 126),(R (R Z7320 u16 16) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R (R Z7511 u64 64) u88 88),(R u65 Z127 65)⟩,⟨(R u84 Z1017 84),(R (R Z4843 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1936 109),(R (R (R Z5690 u27 27) u91 91) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3759,(R (R Z7684 u64 64) u88 88),(R (R Z299 u78 78) u86 86)⟩,⟨Z1279,Z5003,Z1279,Z1279⟩,⟨Z2063,Z5798,Z2063,Z2063⟩,⟨(R Z2783 u86 86),Z6965,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R Z5151 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2225 43),(R (R Z6246 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R Z7117 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4498 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1769,(R (R Z5587 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u45 Z2334 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3246,(R (R Z7341 u16 16) u88 88),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z7391 u16 16) u64 64),(R u65 Z20 65)⟩,⟨Z755,(R Z4578 u124 124),Z755,Z755⟩,⟨(R u107 Z1818 107),Z5616,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6726,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3582,Z7613,Z176⟩,⟨(R Z1093 u86 86),(R Z4880 u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨(R u113 Z2614 113),(R Z6900 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3827,(R Z7836 u64 64),Z341⟩,⟨(R u30 Z1320 30),(R Z5044 u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2087,Z6008,Z2087,Z2087⟩,⟨Z2830,Z6994,Z2830,Z2830⟩⟩,⟨⟨Z501,(R Z4168 u78 78),Z501,Z501⟩,⟨Z1582,(R Z5177 u78 78),Z1582,Z1582⟩,⟨(R u43 Z2246 43),(R Z6301 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7215 u88 88),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R Z7428 u88 88),(R u1 Z37 1)⟩,⟨Z822,Z4696,Z822,Z822⟩,⟨Z1863,(R (R Z5657 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u49 Z2496 49),(R Z6773 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3644,(R (R Z7642 u64 64) u88 88),(R u1 Z205 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z4916 u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2017,Z5755,Z2017,Z2017⟩,⟨(R u84 Z2667 84),(R Z6924 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z369,Z3864,Z369,Z369⟩,⟨(R Z1355 u94 94),(R Z5119 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6074,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7026 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4230,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1626 30),(R (R Z5248 u27 27) u91 91),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2300 45),Z6422,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7294 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3436,Z7474,Z88⟩,⟨(R Z907 u20 20),(R Z4767 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1889,(R (R Z5675 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2520 113),Z6813,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3708,(R (R Z7672 u64 64) u88 88),(R u22 Z261 22)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4986,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2051,Z5775,Z2051,Z2051⟩,⟨(R u113 Z2726 113),Z6943,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2204,(R Z6170 u16 16),Z2204,Z2204⟩,⟨(R Z2890 u88 88),Z7069,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z604,(R (R Z4471 u27 27) u91 91),Z604,Z604⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5267,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2321 109),(R Z6468 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7327 u16 16),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z146,Z3495,(R Z7568 u88 88),Z146⟩,⟨(R u84 Z1025 84),(R (R Z4848 u27 27) u91 91),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1955,(R (R (R Z5695 u27 27) u91 91) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2557 113),(R Z6862 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z3763,Z7728,Z305⟩,⟨Z1299,(R Z5009 u124 124),Z1299,Z1299⟩,⟨Z2067,Z5810,Z2067,Z2067⟩,⟨Z2795,Z6969,Z2795,Z2795⟩⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,⟨(R Z1516 u94 94),(R Z5156 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2229 107),(R Z6256 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2968 u62 62),(R Z7162 u64 64),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4503 u27 27) u91 91) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R (R Z5591 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R (R Z7352 u16 16) u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R (R Z7396 u16 16) u64 64),(R u65 Z24 65)⟩,⟨Z773,Z4600,Z773,Z773⟩,⟨Z1833,Z5624,Z1833,Z1833⟩,⟨Z2476,(R Z6736 u88 88),Z2476,Z2476⟩⟩,⟨⟨Z180,Z3608,Z7619,Z180⟩,⟨(R u22 Z1099 22),Z4894,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1985,Z5733,Z1985,Z1985⟩,⟨Z2628,(R Z6905 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z3831,Z7843,(R u87 Z345 87)⟩,⟨(R u30 Z1326 30),(R Z5063 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2091,(R Z6038 u16 16),Z2091,Z2091⟩,⟨Z2834,(R Z7000 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z508 u78 78),(R Z4176 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u87 Z1600 87),(R Z5182 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 Z2250 43),Z6328,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3073 u64 64),(R Z7228 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,(R Z7432 u88 88),(R u1 Z45 1)⟩,⟨(R Z826 u78 78),(R (R Z4739 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1873,(R (R Z5662 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u113 Z2507 113),Z6780,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R Z7647 u88 88),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),(R (R Z4925 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,Z5760,Z2022,Z2022⟩,⟨Z2681,(R Z6928 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z378 u16 16),Z3880,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1413,(R Z5123 u78 78),Z1413,Z1413⟩,⟨Z2155,Z6086,Z2155,Z2155⟩,⟨Z2867,Z7031,Z2867,Z2867⟩⟩,⟨⟨Z573,(R (R Z4423 u27 27) u91 91),Z573,Z573⟩,⟨Z1657,(R (R Z5252 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u45 Z2308 45),Z6434,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3147 109),(R Z7301 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,Z7479,(R u1 Z100 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z4828,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u45 Z1899 45),(R (R Z5680 u27 27) u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2525 49),(R Z6821 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z269,Z3716,(R Z7676 u88 88),Z269⟩,⟨(R u22 Z1216 22),(R (R Z4992 u27 27) u91 91),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2055,Z5782,Z2055,Z2055⟩,⟨(R Z2755 u62 62),(R Z6947 u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z405 u88 88),Z4032,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u30 Z1471 30),(R Z5141 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2212 43),(R Z6188 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2898 49),(R Z7095 u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z613,(R (R Z4477 u27 27) u91 91),Z613,Z613⟩,⟨Z1742,Z5271,Z1742,Z1742⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R (R Z7332 u16 16) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z156,Z3505,(R Z7573 u88 88),Z156⟩,⟨(R u84 Z1035 84),Z4859,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1964,(R (R (R Z5702 u27 27) u91 91) u124 124),Z1964,Z1964⟩,⟨(R u49 Z2577 49),Z6869,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3773,Z7759,(R Z324 u23 23)⟩,⟨Z1305,Z5015,Z1305,Z1305⟩,⟨Z2073,Z5843,Z2073,Z2073⟩,⟨(R Z2812 u23 23),(R Z6974 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z472,(R Z4138 u78 78),Z472,Z472⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5160 u78 78),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u107 Z2234 107),(R Z6272 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2979 126),(R (R Z7176 u16 16) u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4512 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R (R (R Z5595 u27 27) u91 91) u124 124),Z1779,Z1779⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6662,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R u126 Z3293 126),(R Z7358 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,Z7417,(R u65 Z28 65)⟩,⟨Z808,Z4632,Z808,Z808⟩,⟨Z1847,Z5638,Z1847,Z1847⟩,⟨Z2481,Z6758,Z2481,Z2481⟩⟩,⟨⟨(R u84 Z184 84),Z3618,(R Z7626 u64 64),(R u84 Z184 84)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z4908 u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1989,(R Z5740 u124 124),Z1989,Z1989⟩,⟨Z2645,Z6913,Z2645,Z2645⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨Z1341,(R Z5067 u78 78),Z1341,Z1341⟩,⟨Z2095,Z6046,Z2095,Z2095⟩,⟨Z2844,Z7016,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4205 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u87 Z1607 87),(R (R Z5187 u78 78) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2270 107),(R Z6348 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u64 64),(R Z7235 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R Z7443 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,(R (R Z5666 u27 27) u91 91),Z1878,Z1878⟩,⟨(R u113 Z2511 113),Z6788,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,(R Z7662 u88 88),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),Z4933,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2041,Z5764,Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R Z6934 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z3884,Z383,Z383⟩,⟨Z1432,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1432,Z1432⟩,⟨Z2177,(R Z6098 u64 64),Z2177,Z2177⟩,⟨Z2872,(R Z7036 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z588 u16 16),Z4429,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5257 u27 27) u91 91),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2312 45),(R Z6446 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3186 126),(R (R Z7306 u16 16) u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R Z7488 u64 64),(R u65 Z117 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4839 u27 27) u91 91),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u109 Z1924 109),(R (R Z5686 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2549 113),(R Z6825 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R Z7680 u88 88),(R Z295 u78 78)⟩,⟨Z1254,(R (R Z4998 u27 27) u91 91),Z1254,Z1254⟩,⟨Z2059,Z5791,Z2059,Z2059⟩,⟨(R u126 Z2771 126),Z6960,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1505,(R Z5147 u78 78),Z1505,Z1505⟩,⟨(R u43 Z2221 43),(R Z6236 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2930 113),(R Z7112 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z617,(R (R Z4490 u27 27) u91 91),Z617,Z617⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨Z2329,(R Z6484 u88 88),Z2329,Z2329⟩,⟨(R Z3236 u64 64),(R (R Z7337 u16 16) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3545,(R (R Z7577 u64 64) u88 88),(R Z164 u20 20)⟩,⟨(R u84 Z1039 84),Z4864,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1969,Z5709,Z1969,Z1969⟩,⟨(R u49 Z2587 49),(R Z6882 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z330,Z3799,Z7808,Z330⟩,⟨Z1310,Z5020,Z1310,Z1310⟩,⟨Z2079,(R Z5861 u124 124),Z2079,Z2079⟩,⟨Z2819,(R Z6978 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z480,(R Z4148 u78 78),Z480,Z480⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5167 u78 78),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u107 Z2238 107),(R Z6281 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2992,(R Z7185 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z741,Z4556,Z741,Z741⟩,⟨Z1784,Z5603,Z1784,Z1784⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6713,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3304 126),(R Z7377 u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R (R Z7387 u16 16) u64 64),(R u1 Z6 1)⟩,⟨Z751,Z4572,Z751,Z751⟩,⟨(R u43 Z1802 43),Z5612,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2435,(R Z6719 u88 88),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z173 84),Z3560,Z7608,(R u84 Z173 84)⟩,⟨(R u87 Z1082 87),Z4876,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1976,(R Z5714 u124 124),Z1976,Z1976⟩,⟨(R u113 Z2605 113),Z6891,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3824,(R Z7831 u64 64),Z335⟩,⟨Z1317,Z5037,Z1317,Z1317⟩,⟨Z2084,(R Z5981 u88 88),Z2084,Z2084⟩,⟨Z2827,Z6988,Z2827,Z2827⟩⟩,⟨⟨Z495,(R Z4160 u78 78),Z495,Z495⟩,⟨Z1572,(R Z5173 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2243 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3011 43),Z7198,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z7424 u88 88),(R u65 Z34 65)⟩,⟨Z813,Z4676,Z813,Z813⟩,⟨Z1858,(R (R Z5654 u27 27) u91 91),Z1858,Z1858⟩,⟨Z2486,(R Z6769 u16 16),Z2486,Z2486⟩⟩,⟨⟨Z194,Z3637,(R Z7637 u88 88),Z194⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z4913 u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1995,(R Z5751 u124 124),Z1995,Z1995⟩,⟨(R u84 Z2661 84),(R Z6919 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z363,Z3860,Z363,Z363⟩,⟨Z1349,(R Z5116 u78 78),Z1349,Z1349⟩,⟨Z2101,Z6062,Z2101,Z2101⟩,⟨Z2853,Z7023,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),Z4211,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1618 87),Z5241,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2294 u124 124),Z6410,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u45 Z3121 45),Z7255,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,Z7469,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,(R (R Z5672 u27 27) u91 91),Z1886,Z1886⟩,⟨(R u113 Z2516 113),(R Z6806 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z3690,(R Z7667 u88 88),Z251⟩,⟨(R u87 Z1194 87),Z4981,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R Z5771 u124 124),Z2048,Z2048⟩,⟨(R u113 Z2719 113),Z6940,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z394,(R (R Z4001 u27 27) u91 91),Z394,Z394⟩,⟨Z1451,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1451,Z1451⟩,⟨Z2201,(R Z6122 u88 88),Z2201,Z2201⟩,⟨Z2883,(R Z7064 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z597,Z4468,Z597,Z597⟩,⟨Z1678,Z5263,Z1678,Z1678⟩,⟨(R u109 Z2317 109),(R Z6462 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3201 126),(R Z7322 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R Z7551 u64 64),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),(R (R Z4844 u27 27) u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1939,(R (R Z5692 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u113 Z2554 113),Z6856,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3760,(R (R Z7686 u64 64) u88 88),Z300⟩,⟨Z1286,Z5004,Z1286,Z1286⟩,⟨Z2064,Z5802,Z2064,Z2064⟩,⟨Z2787,Z6966,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z4084,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1513 u94 94),(R Z5152 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2949,Z7131,Z2949,Z2949⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4499 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1770,(R (R Z5588 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u45 Z2336 45),Z6540,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3255,(R (R (R Z7342 u16 16) u64 64) u88 88),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R Z7392 u16 16),(R u65 Z21 65)⟩,⟨Z758,(R Z4580 u124 124),Z758,Z758⟩,⟨(R u107 Z1819 107),Z5618,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6727,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3585,Z7614,(R u84 Z177 84)⟩,⟨(R u22 Z1096 22),Z4882,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1982,Z5721,Z1982,Z1982⟩,⟨(R u113 Z2616 113),(R Z6901 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3828,Z7837,(R u87 Z342 87)⟩,⟨Z1323,(R Z5048 u124 124),Z1323,Z1323⟩,⟨Z2088,Z6030,Z2088,Z2088⟩,⟨(R u87 Z2831 87),Z6995,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z505,(R Z4170 u78 78),Z505,Z505⟩,⟨Z1588,(R Z5178 u78 78),Z1588,Z1588⟩,⟨(R u43 Z2247 43),(R Z6302 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3056,Z7222,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R Z7429 u88 88),(R u1 Z39 1)⟩,⟨Z823,Z4708,Z823,Z823⟩,⟨Z1866,(R (R Z5658 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2499 49),(R Z6775 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3653,(R Z7644 u88 88),(R u65 Z221 65)⟩,⟨(R u22 Z1114 22),(R Z4917 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2018,Z5756,Z2018,Z2018⟩,⟨(R u84 Z2670 84),(R Z6925 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨(R Z1356 u94 94),(R Z5120 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6076,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),Z7027,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4232,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1627 30),(R (R Z5249 u27 27) u91 91),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2301 45),Z6426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7295 u16 16) u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,Z7475,(R u1 Z89 1)⟩,⟨(R u84 Z923 84),(R (R Z4772 u27 27) u91 91),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1890,(R (R Z5676 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u113 Z2521 113),Z6814,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3710,(R Z7673 u88 88),Z262⟩,⟨(R (R u87 Z1198 87) u88 88),Z4987,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2052,Z5778,Z2052,Z2052⟩,⟨Z2731,Z6944,Z2731,Z2731⟩⟩,⟨⟨(R Z402 u88 88),Z4012,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1466,(R Z5138 u78 78),Z1466,Z1466⟩,⟨Z2205,(R Z6172 u16 16),Z2205,Z2205⟩,⟨(R Z2891 u88 88),(R Z7070 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z608,(R (R Z4472 u27 27) u91 91),Z608,Z608⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5268,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2322 109),(R Z6470 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7328 u16 16),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z150,Z3498,(R Z7570 u88 88),Z150⟩,⟨(R u84 Z1029 84),Z4849,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1956,(R (R Z5697 u27 27) u91 91),Z1956,Z1956⟩,⟨(R u113 Z2558 113),Z6863,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3764,(R Z7732 u64 64),Z309⟩,⟨(R Z1301 u91 91),Z5012,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2068,Z5818,Z2068,Z2068⟩,⟨Z2801,(R Z6970 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z466,Z4108,Z466,Z466⟩,⟨(R Z1517 u94 94),(R Z5157 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2230 107),(R Z6264 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2971 u62 62),(R Z7171 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4504 u27 27) u91 91) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R (R Z5592 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6568 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3262,(R Z7354 u16 16),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R Z7411 u88 88),(R u65 Z25 65)⟩,⟨Z774,Z4604,Z774,Z774⟩,⟨Z1837,Z5625,Z1837,Z1837⟩,⟨Z2477,Z6741,Z2477,Z2477⟩⟩,⟨⟨(R u84 Z181 84),Z3613,(R Z7622 u64 64),(R u84 Z181 84)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z4895 u124 124),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1986,Z5734,Z1986,Z1986⟩,⟨Z2633,Z6906,Z2633,Z2633⟩⟩,⟨⟨(R u87 Z346 87),Z3842,(R Z7845 u64 64),(R u87 Z346 87)⟩,⟨Z1335,(R Z5064 u78 78),Z1335,Z1335⟩,⟨Z2092,(R Z6040 u16 16),Z2092,Z2092⟩,⟨Z2840,Z7010,Z2840,Z2840⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4178 u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1601,(R Z5183 u78 78),Z1601,Z1601⟩,⟨(R u43 Z2251 43),Z6334,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3074 u64 64),(R Z7232 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R (R Z7433 u64 64) u88 88),(R u65 Z62 65)⟩,⟨(R Z827 u78 78),Z4746,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1875,(R (R Z5663 u27 27) u91 91),Z1875,Z1875⟩,⟨(R u113 Z2508 113),(R Z6781 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,(R Z7648 u88 88),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),Z4926,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2026,Z5761,Z2026,Z2026⟩,⟨(R u49 Z2682 49),(R Z6930 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3881,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1425,(R (R Z5124 u78 78) u124 124),Z1425,Z1425⟩,⟨Z2169,Z6090,Z2169,Z2169⟩,⟨Z2868,Z7032,Z2868,Z2868⟩⟩,⟨⟨Z579,(R (R Z4424 u27 27) u91 91),Z579,Z579⟩,⟨Z1658,(R (R Z5253 u27 27) u91 91),Z1658,Z1658⟩,⟨(R u45 Z2309 45),Z6438,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3150 109),(R Z7302 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,(R Z7482 u64 64),(R u1 Z101 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4830,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R u45 Z1905 45),(R (R Z5681 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2528 49),(R Z6822 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3719,(R (R Z7677 u64 64) u88 88),Z277⟩,⟨(R u22 Z1217 22),(R (R Z4993 u27 27) u91 91),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2056,(R Z5783 u124 124),Z2056,Z2056⟩,⟨(R u126 Z2762 126),Z6955,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,⟨Z1477,(R Z5142 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z6218,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z7103,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z614,(R (R Z4480 u27 27) u91 91),Z614,Z614⟩,⟨Z1743,Z5272,Z1743,Z1743⟩,⟨(R u109 Z2326 109),(R Z6478 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R (R Z7333 u16 16) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3506,(R Z7574 u88 88),Z159⟩,⟨(R (R u84 Z1036 84) u88 88),Z4860,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1965,(R (R Z5704 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u49 Z2578 49),Z6870,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3774,Z7797,(R Z326 u23 23)⟩,⟨(R Z1306 u91 91),Z5016,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2076,Z5853,Z2076,Z2076⟩,⟨Z2815,(R Z6975 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z475,(R (R (R Z4142 u27 27) u78 78) u91 91),Z475,Z475⟩,⟨(R u30 Z1522 30),(R Z5164 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2235 107),(R Z6276 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2989 126),(R Z7177 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u30 Z688 30),Z4514,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1780,(R (R Z5597 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6677,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3294 126),(R Z7360 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3339,Z7418,(R u65 Z29 65)⟩,⟨Z809,Z4636,Z809,Z809⟩,⟨Z1849,(R Z5640 u124 124),Z1849,Z1849⟩,⟨Z2482,(R Z6763 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z185,Z3620,Z7628,Z185⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1990,Z5742,Z1990,Z1990⟩,⟨(R Z2650 u20 20),Z6914,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z356,Z3849,Z356,Z356⟩,⟨Z1342,(R Z5068 u78 78),Z1342,Z1342⟩,⟨Z2096,Z6050,Z2096,Z2096⟩,⟨Z2846,Z7017,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4206 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1608,(R (R Z5191 u78 78) u124 124),Z1608,Z1608⟩,⟨(R u107 Z2272 107),Z6350,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3078 u64 64),(R (R Z7237 u64 64) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,Z7449,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1880,(R (R Z5667 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u113 Z2512 113),Z6789,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z7663 u88 88),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),(R Z4934 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,Z5767,Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z6935,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z384,Z3885,Z384,Z384⟩,⟨(R (R Z1434 u20 20) u27 27),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨Z2178,(R Z6100 u64 64),Z2178,Z2178⟩,⟨Z2874,(R Z7041 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z589,Z4430,Z589,Z589⟩,⟨(R (R Z1673 u88 88) u94 94),Z5258,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2313 109),(R Z6448 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 Z3189 126),(R Z7307 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,(R Z7489 u88 88),(R u65 Z118 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4840 u27 27) u91 91),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u109 Z1925 109),(R (R Z5687 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2550 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3735,(R (R Z7681 u64 64) u88 88),(R Z296 u86 86)⟩,⟨(R Z1275 u27 27),(R (R (R Z4999 u27 27) u91 91) u124 124),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2060,Z5792,Z2060,Z2060⟩,⟨Z2772,Z6961,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4076 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R Z5148 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2222 43),(R Z6240 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z7113 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4492 u27 27) u91 91),Z618,Z618⟩,⟨Z1755,Z5299,Z1755,Z1755⟩,⟨(R u45 Z2330 45),(R Z6486 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R (R Z7338 u16 16) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3547,Z7583,(R Z165 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4865 u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1970,Z5710,Z1970,Z1970⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3800,Z7809,Z331⟩,⟨Z1311,Z5023,Z1311,Z1311⟩,⟨Z2080,Z5954,Z2080,Z2080⟩,⟨(R u87 Z2820 87),(R Z6979 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z483,(R Z4150 u78 78),Z483,Z483⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z5168 u78 78),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u107 Z2239 107),(R Z6284 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2996 u124 124),(R (R Z7187 u16 16) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4558,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1789 43),Z5608,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6714,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3305 126),(R Z7378 u16 16),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R Z7388 u16 16),(R u1 Z18 1)⟩,⟨Z752,Z4574,Z752,Z752⟩,⟨Z1807,Z5613,Z1807,Z1807⟩,⟨(R Z2456 u64 64),Z6721,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z174,Z3561,Z7610,Z174⟩,⟨(R u87 Z1083 87),Z4878,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1979,Z5718,Z1979,Z1979⟩,⟨(R u113 Z2612 113),Z6895,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3825,Z7833,(R u87 Z336 87)⟩,⟨(R u30 Z1318 30),Z5042,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2085,(R Z5982 u88 88),Z2085,Z2085⟩,⟨(R u87 Z2828 87),Z6990,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z499,(R Z4162 u78 78),Z499,Z499⟩,⟨Z1575,(R Z5174 u78 78),Z1575,Z1575⟩,⟨(R u43 Z2244 43),Z6298,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),Z7200,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R Z7426 u88 88),Z35⟩,⟨Z820,Z4680,Z820,Z820⟩,⟨Z1859,(R (R Z5655 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u49 Z2490 49),(R Z6771 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R Z7638 u88 88),(R u1 Z195 1)⟩,⟨(R u22 Z1111 22),(R Z4914 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2006,Z5753,Z2006,Z2006⟩,⟨(R u84 Z2664 84),(R (R Z6920 u16 16) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨Z1353,(R Z5117 u78 78),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6070,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,Z7024,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1621 u91 91),(R Z5244 u124 124),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2297 45),Z6418,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7280,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,Z7470,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,(R (R Z5673 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u113 Z2517 113),Z6811,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3694,(R Z7668 u88 88),(R u22 Z255 22)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4982,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2049,Z5773,Z2049,Z2049⟩,⟨(R u113 Z2720 113),Z6941,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z397,(R (R Z4003 u27 27) u91 91),Z397,Z397⟩,⟨(R u84 Z1453 84),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2202,(R Z6124 u88 88),Z2202,Z2202⟩,⟨(R Z2888 u88 88),(R Z7065 u16 16),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z602,(R (R Z4469 u27 27) u91 91),Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5264,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2319 109),(R Z6464 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3205 126),(R Z7325 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z139,Z3488,(R Z7560 u64 64),Z139⟩,⟨(R u84 Z1019 84),(R (R Z4845 u27 27) u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1943,(R (R Z5693 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3761,(R (R Z7687 u64 64) u88 88),Z302⟩,⟨Z1287,Z5006,Z1287,Z1287⟩,⟨Z2065,Z5806,Z2065,Z2065⟩,⟨Z2789,Z6967,Z2789,Z2789⟩⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,⟨(R Z1514 u94 94),(R Z5153 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2227 107),(R Z6249 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2960,Z7152,Z2960,Z2960⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4500 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,(R (R Z5589 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,(R Z7350 u16 16),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R Z7394 u16 16) u64 64),(R u65 Z22 65)⟩,⟨Z761,Z4588,Z761,Z761⟩,⟨(R u107 Z1827 107),Z5619,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6730 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3587,(R Z7617 u64 64),Z178⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4884,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1983,Z5727,Z1983,Z1983⟩,⟨(R u113 Z2617 113),Z6902,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3829,(R Z7839 u64 64),(R u87 Z343 87)⟩,⟨(R u30 Z1324 30),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2089,Z6034,Z2089,Z2089⟩,⟨(R u87 Z2832 87),Z6997,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4172 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5179 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u43 Z2248 43),(R Z6304 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3061,Z7223,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R Z7430 u88 88),(R u1 Z42 1)⟩,⟨(R Z824 u78 78),Z4720,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1867,(R (R Z5659 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u49 Z2505 49),(R Z6777 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,(R Z7645 u88 88),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R Z4918 u78 78) u124 124),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2020,Z5757,Z2020,Z2020⟩,⟨(R u84 Z2673 84),(R Z6926 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z375 u16 16),Z3868,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1358 u94 94),(R Z5121 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6080,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),Z7028,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4421 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u30 Z1636 30),(R (R Z5250 u27 27) u91 91),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2306 45),Z6428,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3143 109),(R Z7296 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,Z7477,(R u1 Z91 1)⟩,⟨(R u84 Z924 84),Z4779,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1892 45),(R (R (R Z5677 u27 27) u91 91) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2523 49),(R Z6817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3712,(R Z7674 u88 88),(R u22 Z263 22)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4988 u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2053,Z5779,Z2053,Z2053⟩,⟨Z2734,(R Z6945 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z403 u88 88),Z4016,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u30 Z1467 30),(R Z5139 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2206,Z6182,Z2206,Z2206⟩,⟨(R Z2892 u88 88),Z7078,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z610,(R (R Z4474 u27 27) u91 91),Z610,Z610⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5269,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2323 109),(R Z6472 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7329 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z152,Z3500,(R Z7571 u88 88),Z152⟩,⟨(R u84 Z1030 84),Z4851,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1959,(R (R Z5698 u27 27) u91 91),Z1959,Z1959⟩,⟨Z2575,Z6865,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u23 23),Z3765,Z7754,(R Z321 u23 23)⟩,⟨(R Z1302 u91 91),Z5013,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2069,Z5819,Z2069,Z2069⟩,⟨(R Z2810 u23 23),(R Z6971 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z470,Z4120,Z470,Z470⟩,⟨Z1518,(R Z5158 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2232 107),(R Z6266 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2972 u62 62),(R Z7173 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4509 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1777,(R (R Z5593 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u109 Z2360 109),Z6616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,(R Z7355 u16 16),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z7412,(R u65 Z26 65)⟩,⟨Z775,Z4608,Z775,Z775⟩,⟨Z1840,Z5627,Z1840,Z1840⟩,⟨Z2479,Z6742,Z2479,Z2479⟩⟩,⟨⟨Z182,Z3614,Z7623,Z182⟩,⟨(R u22 Z1102 22),Z4897,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1987,Z5738,Z1987,Z1987⟩,⟨Z2639,Z6907,Z2639,Z2639⟩⟩,⟨⟨Z348,Z3843,(R Z7847 u64 64),Z348⟩,⟨Z1336,(R Z5065 u78 78),Z1336,Z1336⟩,⟨Z2093,Z6042,Z2093,Z2093⟩,⟨Z2841,Z7012,Z2841,Z2841⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4180 u78 78) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1602,(R (R Z5184 u78 78) u124 124),Z1602,Z1602⟩,⟨(R u43 Z2252 43),Z6336,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3075 u64 64),(R Z7233 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,Z7434,(R u65 Z63 65)⟩,⟨Z828,(R Z4755 u78 78),Z828,Z828⟩,⟨Z1876,(R (R Z5664 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u113 Z2509 113),Z6786,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R (R Z7651 u64 64) u88 88),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),Z4927,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2034,Z5762,Z2034,Z2034⟩,⟨(R u49 Z2687 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z380,Z3882,Z380,Z380⟩,⟨Z1426,(R Z5126 u78 78),Z1426,Z1426⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨Z2869,(R Z7033 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z586 u16 16),Z4426,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1661,(R (R Z5254 u27 27) u91 91),Z1661,Z1661⟩,⟨(R u45 Z2310 45),Z6440,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3151 109),(R Z7303 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R Z7485 u64 64),(R u65 Z115 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4833,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1913,(R (R Z5683 u27 27) u91 91),Z1913,Z1913⟩,⟨(R u49 Z2530 49),(R Z6823 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3722,(R Z7678 u88 88),Z286⟩,⟨Z1221,(R (R Z4996 u27 27) u91 91),Z1221,Z1221⟩,⟨Z2057,Z5785,Z2057,Z2057⟩,⟨Z2763,(R Z6958 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R Z5143 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2214 43),Z6226,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R Z7108 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,(R (R Z4484 u27 27) u91 91),Z615,Z615⟩,⟨Z1749,Z5276,Z1749,Z1749⟩,⟨(R u109 Z2327 109),(R Z6480 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R (R Z7335 u16 16) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3517,(R Z7575 u88 88),(R Z162 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4861,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1966,(R (R (R Z5706 u27 27) u91 91) u124 124),Z1966,Z1966⟩,⟨(R u49 Z2579 49),Z6871,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3793,Z7798,Z328⟩,⟨Z1307,Z5017,Z1307,Z1307⟩,⟨Z2077,(R Z5854 u124 124),Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R Z6976 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z477,(R (R (R Z4144 u27 27) u78 78) u91 91),Z477,Z477⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5165 u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u107 Z2236 107),(R Z6278 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z2990 126),(R Z7182 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4516,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,Z5598,Z1781,Z1781⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6690,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3299,(R (R Z7361 u16 16) u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3351,Z7419,(R u65 Z30 65)⟩,⟨Z810,(R Z4640 u124 124),Z810,Z810⟩,⟨Z1850,Z5642,Z1850,Z1850⟩,⟨Z2483,(R Z6764 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u84 Z186 84),Z3632,(R Z7629 u64 64),(R u84 Z186 84)⟩,⟨(R u22 Z1107 22),(R Z4910 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1991,Z5743,Z1991,Z1991⟩,⟨(R Z2651 u20 20),Z6915,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨Z1343,(R Z5069 u78 78),Z1343,Z1343⟩,⟨Z2097,Z6052,Z2097,Z2097⟩,⟨Z2847,Z7018,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4207 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1612 87),(R (R Z5235 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u107 Z2273 107),(R Z6402 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,Z7238,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3403,Z7451,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1883,(R (R Z5668 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u113 Z2513 113),(R Z6792 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3683,(R Z7664 u88 88),Z244⟩,⟨(R u87 Z1191 87),Z4936,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R u113 Z2713 113),Z6936,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,⟨(R (R Z1435 u20 20) u27 27),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R Z1435 u20 20) u27 27),(R (R Z1435 u20 20) u27 27)⟩,⟨Z2179,(R Z6108 u16 16),Z2179,Z2179⟩,⟨Z2877,(R (R Z7056 u16 16) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),Z4431,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5259,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 Z2314 109),(R Z6450 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 Z3195 126),(R (R Z7308 u16 16) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,(R Z7507 u88 88),(R u65 Z125 65)⟩,⟨(R u84 Z972 84),(R (R Z4841 u27 27) u91 91),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z1930 109),(R (R Z5688 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3756,(R Z7682 u88 88),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1276 u27 27),(R (R Z5001 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2061,Z5796,Z2061,Z2061⟩,⟨(R u126 Z2774 126),Z6963,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,(R Z5149 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2223 43),(R Z6242 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7114 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4496 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1756,(R Z5300 u124 124),Z1756,Z1756⟩,⟨(R u45 Z2331 45),(R Z6488 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3238,(R (R Z7339 u16 16) u88 88),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3553,Z7589,(R Z166 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4868,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨(R u113 Z2602 113),(R Z6885 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3811,Z7812,(R u87 Z332 87)⟩,⟨(R u30 Z1312 30),Z5024,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2081,Z5956,Z2081,Z2081⟩,⟨Z2821,(R Z6980 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z484,(R Z4152 u78 78),Z484,Z484⟩,⟨(R u30 Z1531 30),(R (R Z5169 u78 78) u124 124),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2240 107),(R Z6286 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,(R Z7190 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1792 43),Z5609,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3306 126),(R Z7380 u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41424 ok41424)
