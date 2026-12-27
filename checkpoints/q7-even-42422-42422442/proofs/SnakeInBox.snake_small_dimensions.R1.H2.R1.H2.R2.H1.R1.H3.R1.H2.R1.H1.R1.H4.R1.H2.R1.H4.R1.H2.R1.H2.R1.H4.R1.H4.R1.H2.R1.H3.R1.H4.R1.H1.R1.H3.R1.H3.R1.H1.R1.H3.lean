import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 8707800044979138199594) (lf 57349)) (node (lf 1515687) (lf 112159850332176) (lf 1515687) (lf 1515687)) (node (lf 70922862583865) (lf 129757338238988) (lf 70922862583865) (lf 70922862583865)) (node (lf 1925351) (lf 855787287454646284) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3424565) (lf 9445669815625443835960) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 105563719991326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013061) (lf 1098994319904112696) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 8560145012202737745934) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 3309929) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 113258019799086) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191291231262545068174) (lf 6789140484234552836104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 8781713109969049321492) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 1335348) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 9371864829330008408128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 765690004797243404) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 9003074047650059616292) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1204363) (lf 3227913) (lf 7010609522600271380530) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 819738698689396760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 565315) (lf 950352990869733412) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1071971067906097164) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3195197) (lf 9002893916859104002108) (lf 10403045515)) (node (lf 92487031319406406334308386) (lf 864785690750468140) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893214411) (lf 1153037516237963332) (lf 13893214411) (lf 13893214411)) (node (lf 68726792478765) (lf 9445804900524521013262) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801155093) (lf 3178869) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 918839882200645684) (lf 31339772813337) (lf 31339772813337)) (node (lf 132505178595533) (lf 7231889363602151653384) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363561) (lf 8560054952304818077732) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302559) (lf 105564056027200) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696718380) (lf 8855365006862502707272) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1777865) (lf 882786895388639244) (lf 1777865) (lf 1777865)) (node (lf 1153056760108089528) (lf 7010609516003201613862) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 8707800049377184710706) (lf 4630814725)) (node (lf 59926403964965) (lf 7600959361861928157208) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 950352991003951142) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 7010501416418004992014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3375433) (lf 8560172060188781084734) (lf 1171471)) (node (lf 64325524299827) (lf 105564659515436) (lf 64325524299827) (lf 64325524299827)) (node (lf 100344827939109294114947084) (lf 765686706262343688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 6789167512429386874900) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 102266795671606) (lf 1515673) (lf 1515673)) (node (lf 942163) (lf 7010609499510527197192) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 7010591500505180471332) (lf 7852679219) (lf 7852679219))) (node (node (lf 1335331) (lf 1015875) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 131955623329876) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 765703198936973324) (lf 1826971) (lf 1826971)) (node (lf 68727329366077) (lf 9445831935316424818726) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 8560136028093227171896) (lf 10134610055)) (node (lf 12684992677) (lf 819741997224280094) (lf 12684992677) (lf 12684992677)) (node (lf 8486430125394151096454) (lf 950360688390766642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621357445551800420) (lf 8781415869095107444750) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 711647915559436422) (lf 3490133) (lf 9445831951809099235396) (lf 711647915559436422)) (node (lf 93091568025198314593222676) (lf 864791188308672558) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806735) (lf 7010402333927667777544) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361574202983892762670) (lf 9002839851673342902292) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715094462613) (lf 13087522846) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399648939) (lf 900822188377571386) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002018649834406084) (lf 8781532959386884407304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101521842143284) (lf 9002866882067200196644) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11611185285) (lf 819734300642885648) (lf 11611185285) (lf 11611185285)) (node (lf 140200686117023) (lf 936823495659749384) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 1153014971685486604) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 7010609518202224869418) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 8781713122063677227050) (lf 155655)) (node (lf 15637733513) (lf 116557896908816) (lf 15637733513) (lf 15637733513)) (node (lf 8657575993) (lf 950349690858405902) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 1062952873400696844) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3408183) (lf 9445795916415010439224) (lf 84122371432581)) (node (lf 12953428113) (lf 109961766567966) (lf 12953428113) (lf 12953428113)) (node (lf 119310502109321) (lf 1062965523153518652) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 7674728318260832927758) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940559) (lf 3309933) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 17046683694) (lf 100617327796375) (lf 100617327796375)) (node (lf 1712209) (lf 7674584199774221926408) (lf 1712209) (lf 1712209)) (node (lf 70926084186217) (lf 6272640672762163413028) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671579275) (lf 12215148598) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826967) (lf 936826793187459084) (lf 1826967) (lf 1826967)) (node (lf 17248985321) (lf 9445831934216913190948) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597587) (lf 3178765) (lf 8707709977384637136946) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 10200973336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613893) (lf 1004403882979688484) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1153049056546455564) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3350935) (lf 8781587031169715273788) (lf 13624500363)) (node (lf 133603213598867) (lf 94566321864748) (lf 133603213598867) (lf 133603213598867)) (node (lf 13893197963) (lf 1071979320820219984) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 6567779561946705330196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405158271937331252) (lf 105561438289972) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 132505178595473) (lf 9445498652451324379144) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194321) (lf 9445498667844487168036) (lf 16175194321) (lf 16175194321))) (node (node (lf 105014032031887) (lf 13691805772) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565801365676) (lf 139651399532616) (lf 105565801365676) (lf 105565801365676)) (node (lf 761883) (lf 765702099425329164) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 8707709970787567370278) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 8707908135768241799218) (lf 11074183301)) (node (lf 33538124849165) (lf 8855355973274968883224) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 950362886877184042) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 8781388847497343172622) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3391821) (lf 9445777905315035807806) (lf 43433863667727)) (node (lf 33538930286629) (lf 112161729380396) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886871749) (lf 855758700151930888) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 9445498659048394145812) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9371810780636921724982) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728659) (lf 8707709954294892953608) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 9002839860469435924516) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 131949717749827) (lf 417827) (lf 417827)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 936839987327189004) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672121417788) (lf 8560090984400371990570) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 9445579743632896262200) (lf 13356032135)) (node (lf 1062952877763674276) (lf 1080950779504082974) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 950373882530496562) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551784008) (lf 9445534684546878291982) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 927828394321764486) (lf 3359067) (lf 9445795929609149972560) (lf 927828394321764486)) (node (lf 34638441930791) (lf 12482723886) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364644900102929432590) (lf 8781289765007005958152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 8707709960891962720276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119309428007061) (lf 11544059948) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001394393259) (lf 113262180548666) (lf 138001394393259) (lf 138001394393259)) (node (lf 729159) (lf 8781587002582412951560) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 8707745998485074772004) (lf 2023543) (lf 2023543))) (node (node (lf 30239724199943) (lf 819734300642934800) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200551833759) (lf 1153037512211431432) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 936846584397053964) (lf 1826975) (lf 1826975)) (node (lf 140204310388927) (lf 8707709972986590625834) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 9445831937515448074282) (lf 1138821)) (node (lf 15637717129) (lf 711652307095502872) (lf 15637717129) (lf 15637717129)) (node (lf 141300197744829) (lf 1153037512614084622) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990819) (lf 936853181466918924) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3211577) (lf 8560145037491505184828) (lf 110511187435657)) (node (lf 1974417) (lf 113260301500446) (lf 1974417) (lf 1974417)) (node (lf 7969930299079227113608) (lf 1153044112770859068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 8781587005880947834894) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 837769590141796404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62127843434569) (lf 9445471630853560107016) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323242088) (lf 9002758795676143108132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12684845205) (lf 12483584058) (lf 12684845205) (lf 12684845205)) (node (lf 35738221977645) (lf 139650862661696) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076798002143725928598) (lf 1152999578522468364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443449529) (lf 8707628905994274553894) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 7674701316454277955634) (lf 1409359877)) (node (lf 837764100167843978) (lf 7527109335172172431384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 1004417077119418404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1153052355081388044) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3522881) (lf 8781695117560772362300) (lf 42334217707533)) (node (lf 1089973376418857106) (lf 954857684640104492) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 59928551710789) (lf 1153044114113036368) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 7231862348601457147924) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108257235077) (lf 3375485) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719513) (lf 13825065012) (lf 106115288719513) (lf 106115288719513)) (node (lf 132505178546321) (lf 8707664918298619166728) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952557) (lf 7231925407792333471780) (lf 17248952557) (lf 17248952557))) (node (node (lf 999903581552459918) (lf 13826023502) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 131955086458956) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 855774093314916364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 9445615762534310641702) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3227941) (lf 9003074055346641010738) (lf 1105927)) (node (lf 11068532865973856059428) (lf 131951596797976) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5302198343) (lf 950373881993625642) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 7674593210272011567118) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044522893318) (lf 3440975) (lf 9445831948510564352062) (lf 81605370723245044522893318)) (node (lf 64325255864357) (lf 11543740460) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 1062924286097981448) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 7674647256766074994708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6715326495144419672198) (lf 878288798419763216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94902964506261946789871642) (lf 116560447045686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 102762089264516544363790356) (lf 7231979435594699227144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 7674692301558441803812) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 6862873421732043227152) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 950349690455752712) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 828755793682972684) (lf 1810525) (lf 1810525)) (node (lf 70927023726655) (lf 6936804527508742930474) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 9739988966106397196292) (lf 3359023) (lf 8781505964177399201848) (lf 9739988966106397196292)) (node (lf 34637770743823) (lf 6863008537417445982238) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259970569) (lf 1153044112099770418) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 9002839848374808018958) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973581) (lf 3162467) (lf 9445795942803289505896) (lf 1140973581)) (node (lf 93694038668630720082395158) (lf 12885426222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131405666967751) (lf 6789068426640514777096) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788374758) (lf 9002866873271107174420) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7969822186296669536392) (lf 107214597963822) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 12483264570) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 9445777875628221857800) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 8707800041680603316260) (lf 2089207) (lf 2089207))) (node (node (lf 10847144912192639614982) (lf 102264245534736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1144019871287689374) (lf 116010422517772) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 876647) (lf 846777889042399244) (lf 876647) (lf 876647)) (node (lf 9445881518900173848766) (lf 7674701312056231444522) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 8707691962986127622194) (lf 1138823)) (node (lf 1044936279761125512) (lf 711652312329994264) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12953559225) (lf 950362885400789012) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 936856480001851404) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3440955) (lf 7674728343549600366652) (lf 1138699)) (node (lf 32439284441139) (lf 139648580960286) (lf 32439284441139) (lf 32439284441139)) (node (lf 8560262142083443753096) (lf 1153044112905076798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 9445777878926756741134) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 864793387331960884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 44535388905489) (lf 7674593206973476683784) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132188991568) (lf 6936741473815424745508) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 120958896783508) (lf 12885426211) (lf 120958896783508) (lf 120958896783508)) (node (lf 11658630518499585720364) (lf 112163608428616) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 5973286937) (lf 801722100888010764) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913527000) (lf 9002812839971183280166) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 8707746006181656166450) (lf 2483134469)) (node (lf 1053944578863022218) (lf 7527136356769936703512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713432342661) (lf 1098994318561935396) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 6125057700878335901710) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 9445795918614033694780) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 819749698503360556) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928820162573) (lf 639585914816921608) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 9445471637450629873684) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691192343) (lf 3473789) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 1015860) (lf 12416639129) (lf 12416639129)) (node (lf 1080978823360118928) (lf 7674674271766769500168) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248952529) (lf 8781451909986754379812) (lf 17248952529) (lf 17248952529))) (node (node (lf 4362330137) (lf 1080980471888609364) (lf 4362330137) (lf 4362330137)) (node (lf 69823350956087) (lf 131955220676686) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 1062939679260966924) (lf 2056413) (lf 2056413)) (node (lf 70926889558125) (lf 9445777892120896274470) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9445831941913494585394) (lf 9597689991)) (node (lf 15906218155) (lf 774706000413687838) (lf 15906218155) (lf 15906218155)) (node (lf 15503794375) (lf 1071972721200316458) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 6936741461720796839950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 3375445) (lf 9445777908613570691140) (lf 113809185431687)) (node (lf 64325524299797) (lf 112155286732846) (lf 64325524299797) (lf 64325524299797)) (node (lf 1062970472298815690) (lf 6051171642093026263048) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438094895) (lf 6936804515414115024916) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 13087408144) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559987) (lf 105565599039546) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311307415701) (lf 9002866866674037407752) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300533) (lf 9002857874867945439268) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10773348927599370608674) (lf 83572547584016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115691405471) (lf 950363984107126792) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 1044928579017981964) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 8560118005998136262698) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9740205143287027277830) (lf 3195187) (lf 8707746009480191049784) (lf 9740205143287027277830)) (node (lf 61027123585063) (lf 7084387480700872769566) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485877768) (lf 950373882933149752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145161) (lf 8707709957593427836942) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435957263) (lf 3178857) (lf 9445831973799331790956) (lf 5435957263)) (node (lf 101717107957927) (lf 13690830894) (lf 101717107957927) (lf 101717107957927)) (node (lf 113813078204559) (lf 8707529810309797806088) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 8707800032884510294036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080595987) (lf 139651063988270) (lf 2080595987) (lf 2080595987)) (node (lf 9224227824150620029098) (lf 900825486912454720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 9445831918823750402056) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875298439) (lf 7600959357463881646096) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260921) (lf 122608297689100) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 1044936275599491084) (lf 1925349) (lf 1925349)) (node (lf 70927023841345) (lf 8560172049193664806954) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 90117) (lf 141304358904001) (lf 9445669807928862441514) (lf 90117)) (node (lf 1368201) (lf 8855355968876922372112) (lf 1368201) (lf 1368201)) (node (lf 4362575929) (lf 134154579509260) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 882808885621522444) (lf 1990887) (lf 1990887))) (node (node (lf 10268778631) (lf 3506485) (lf 8707908139066776682552) (lf 10268778631)) (node (lf 1581229) (lf 8855301933377975222302) (lf 1581229) (lf 1581229)) (node (lf 128107132035269) (lf 1099000916973879352) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 8707718964792682594318) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3342697) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642841255) (lf 14227767342) (lf 105015642841255) (lf 105015642841255)) (node (lf 8781650092566125297806) (lf 6936714436824497684488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084202601) (lf 9003074038853966594068) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1269899) (lf 548916) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 113262583201856) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 828740400519954444) (lf 1728663) (lf 1728663)) (node (lf 16577896633) (lf 9445795905419894161444) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1335435) (lf 3260681) (lf 7231970451485188653106) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 864774695634190360) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1614019) (lf 950357388916310052) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1098992666072973324) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3244349) (lf 9445615774628938547260) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 918828887084220460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15772262603) (lf 1044951125986181200) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 9445831922122285285390) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10182836929063844724740) (lf 3195253) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 927847081589604404) (lf 35737953558553) (lf 35737953558553)) (node (lf 114912858316945) (lf 7674611221371986198536) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194345) (lf 8707628904894762926116) (lf 16175194345) (lf 16175194345))) (node (node (lf 4228112399) (lf 13423108168) (lf 4228112399) (lf 4228112399)) (node (lf 12953559227) (lf 116561655005256) (lf 12953559227) (lf 12953559227)) (node (lf 14564270233) (lf 1062930883167813644) (lf 14564270233) (lf 14564270233)) (node (lf 1153055660596461752) (lf 7231970444888118886438) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 8781587025672157134898) (lf 10000343173)) (node (lf 33538124898317) (lf 109961363914776) (lf 33538124898317) (lf 33538124898317)) (node (lf 117111747289221) (lf 950373881725190182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7674584203072756809742) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3408201) (lf 8707746012778725933118) (lf 25840603766799)) (node (lf 29140480991253) (lf 9371810775139363586092) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114897932) (lf 801715503818178568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 6936741465019331723284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 9371783759039157452854) (lf 1531963) (lf 1531963)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (node (lf 111830139851395719213236274) (lf 7674674287159932289060) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 303139) (lf 1597564) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 14228095060) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 828753594659684364) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419804) (lf 6789203553321033809962) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 8707709980683172020280) (lf 11208351879)) (node (lf 15906218149) (lf 837756396002197534) (lf 15906218149) (lf 15906218149)) (node (lf 1646665) (lf 1004403883919212594) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 7674647253467540111374) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 9003056057440805912656) (lf 7600770206283894702214)) (node (lf 1499191) (lf 12214255662) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929465414) (lf 7674485120582419595272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 9445561709443177447444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094462601) (lf 1144021518340046878) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648923) (lf 112162668904506) (lf 103916399648923) (lf 103916399648923)) (node (lf 8117540287063797563540) (lf 9445615746041636225032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 9445588739837034741796) (lf 16443662549) (lf 16443662549))) (node (node (lf 15369347237) (lf 837748699420803088) (lf 15369347237) (lf 15369347237)) (node (lf 105015911309471) (lf 1004417075240370184) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 828760191729549324) (lf 778271) (lf 778271)) (node (lf 141304358953151) (lf 7231970447087142141994) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 9003074050948594499626) (lf 155659)) (node (lf 1515685) (lf 131951059927056) (lf 1515685) (lf 1515685)) (node (lf 11806492703664705601592) (lf 950352989393338382) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 1071960072789655564) (lf 1925315) (lf 1925315))) (node (node (lf 10268778629) (lf 3424567) (lf 9445831945212029468728) (lf 10268778629)) (node (lf 16174653585) (lf 112160789856286) (lf 16174653585) (lf 16174653585)) (node (lf 128106595131529) (lf 1062972120223285308) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 8707745986390446866446) (lf 16846266603) (lf 16846266603))) (node (node (lf 14026940553) (lf 3342701) (lf 14026940553) (lf 14026940553)) (node (lf 135801968418983) (lf 131949717749806) (lf 135801968418983) (lf 135801968418983)) (node (lf 44535523156041) (lf 8560027915313891016712) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 6567788577942053109796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550660251) (lf 13087719478) (lf 12550660251) (lf 12550660251)) (node (lf 33539064504365) (lf 954868682440998976) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023623) (lf 1044913185854963724) (lf 2023623) (lf 2023623)) (node (lf 17248985305) (lf 6789167522324991524902) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 8781496953679609561138) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 7527091320773662916632) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 950362886474530852) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1071986461069115404) (lf 6778560549) (lf 6778560549))) (node (node (lf 909820593553129611) (lf 3375425) (lf 9002947960054632546364) (lf 909820593553129611)) (node (lf 837769598262853778) (lf 837764092583641132) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8634004080183119200394) (lf 1153035862406750288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 6789140490831622602772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408787) (lf 3449251) (lf 14295408787) (lf 14295408787)) (node (lf 1405154423445291032) (lf 13422362676) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 132505178579145) (lf 6936777487219280986120) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 6789203550022498926628) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 105014031999119) (lf 1080976073842098252) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 113263388508236) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 801730896981164044) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 8781496947082539794470) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3277089) (lf 9003056040948131495986) (lf 13221666949)) (node (lf 59927477723173) (lf 918817895189413912) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670170696942895236) (lf 1004406082405629994) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 9445471634152094990350) (lf 16040927463) (lf 16040927463))) (node (node (lf 81604190059559036492267526) (lf 3457357) (lf 9003074061943710777406) (lf 81604190059559036492267526)) (node (lf 33538930286613) (lf 113261241024556) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510062301381) (lf 882780298318807048) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994217999302828) (lf 6789203541226405904404) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 33539064422427) (lf 109963377180726) (lf 33539064422427) (lf 33539064422427)) (node (lf 1744981) (lf 8781496930589865377800) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9445561718239270469668) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 131954482577520) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 17046683772) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 1062940778772611084) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 8707664936990316838954) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7674701319752812838968) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 1144001175226794014) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535120437257) (lf 1098994319501459506) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 7674674275065304383502) (lf 16175145191) (lf 16175145191))) (node (node (lf 927828394254614662) (lf 3490139) (lf 9445804936808404729936) (lf 927828394254614662)) (node (lf 31339772698647) (lf 1144016568389681198) (lf 31339772698647) (lf 31339772698647)) (node (lf 100949364644899552838074382) (lf 6051198663690790535176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 9002857866071852417044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 828746454143238280) (lf 13087637548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 116560715481146) (lf 105015911276715) (lf 105015911276715)) (node (lf 974937) (lf 9002947931467330224136) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 9002893903664964468772) (lf 8523800631) (lf 8523800631))) (node (node (lf 10846928735012479320070) (lf 9664102416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864796144299327646) (lf 116009482878988) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 843877) (lf 1062947375842476044) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 8781496949281563050026) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 6936804531906789441586) (lf 1204357)) (node (lf 1515657) (lf 6715326495137909162008) (lf 1515657) (lf 1515657)) (node (lf 12953575609) (lf 950349691261059092) (lf 12953575609) (lf 12953575609)) (node (lf 1597603) (lf 1044939574134423564) (lf 1597603) (lf 1597603))) (node (node (lf 13490069641) (lf 3277113) (lf 8707718990081450033212) (lf 13490069641)) (node (lf 16174817425) (lf 116558836432926) (lf 16174817425) (lf 16174817425)) (node (lf 8560226109437932765320) (lf 950367286265937982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 9445669792535699652622) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 864791188308672564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 44535523123217) (lf 6272640657369000624136) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488510992464) (lf 9445480653445977653284) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832607381) (lf 13087752250) (lf 14832607381) (lf 14832607381)) (node (lf 68723839311925) (lf 1080969472007602240) (lf 68723839311925) (lf 68723839311925)) (node (lf 1777753) (lf 738671705165299724) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 9445498668943998795814) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 8707718984583891894322) (lf 2483101701)) (node (lf 1053944578930204834) (lf 102264782405656) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115943859833552900) (lf 1062965521542905892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1153055653616320524) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674757) (lf 3547567) (lf 9445777904215524180028) (lf 42334217674757)) (node (lf 8929061901273685835922) (lf 11543150636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 42336231399437) (lf 1153051261945249900) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 7674584206371291693076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 113258019799092) (lf 12953526455) (lf 12953526455)) (node (lf 1080978823360118984) (lf 9002812823478508863496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175177937) (lf 7674647265562168016932) (lf 16175177937) (lf 16175177937))) (node (node (lf 999903581552427150) (lf 14228414548) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956091) (lf 13691224140) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 882795691481792524) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 8707800042780114944038) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 9445795913116475555890) (lf 1006706695)) (node (lf 11068532865973856010252) (lf 10201563160) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6912860231) (lf 1004417077522071594) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 8560036925811680657422) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3457359) (lf 8707800059272789360708) (lf 87420906365067)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 1071931485486940168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 8707664924895688933396) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 107212047810576) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 131953610063926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726248130400632852) (lf 7674701293364533772296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 8560136017098110894116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351717) (lf 7084234350616960499728) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 950352988990685192) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 846770192460890124) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 7010591503803715354666) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 79791760533807327459983364) (lf 3457327) (lf 9002866893062316474424) (lf 79791760533807327459983364)) (node (lf 61027123585067) (lf 7084369466302363254814) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729796874249) (lf 950362887816708152) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 7231970431693979353102) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 3195235) (lf 9445804950002544263272) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 1080969471201902638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858267791) (lf 6936642379230459625480) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913796814) (lf 9445588731040941719572) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972878684850667656) (lf 112163272884270) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102816351084699) (lf 139650460008506) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 9003074032256896827400) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 8781587017975575740452) (lf 2023655) (lf 2023655))) (node (node (lf 88859811120685952352403462) (lf 105562780467216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1144019871287656606) (lf 116011093688332) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942183) (lf 855785088431357964) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 8707718980185845383210) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8781478939281100046386) (lf 1204359)) (node (lf 1400875) (lf 774702702281457688) (lf 1400875) (lf 1400875)) (node (lf 17248559293) (lf 1153037513016737812) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 1153029265336860684) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3473723) (lf 8560172059089269456956) (lf 1006739467)) (node (lf 30240126951443) (lf 1080950780309930014) (lf 30240126951443) (lf 30240126951443)) (node (lf 1663051) (lf 950373883738456132) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8781713106670514438158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 927843783054671924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843418129) (lf 9445480638052814864392) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 7010528450110397169700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765490330) (lf 12886237248) (lf 14765490330) (lf 14765490330)) (node (lf 95509714830349899919687724) (lf 8855355999663247949896) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14564368585) (lf 828743699054886924) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913526968) (lf 9445534697741017825318) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 8781532982476628590642) (lf 4630618117)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 1099000915631702052) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 6272631653468280750094) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270329483274) (lf 3260741) (lf 9445804925813288452156) (lf 9887797121270329483274)) (node (lf 64325255864371) (lf 7084387488397454164012) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132458639373) (lf 666607512983797768) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057823949) (lf 6567788569145960087572) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 3506557) (lf 3691241495) (lf 3691241495)) (node (lf 12953526425) (lf 17046683700) (lf 12953526425) (lf 12953526425)) (node (lf 1080978823360086160) (lf 8707691939896383438856) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107210014928) (lf 9002812838871671652388) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 4362330129) (lf 16107462768) (lf 4362330129) (lf 4362330129)) (node (lf 35738356146207) (lf 13825441870) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 1071946878649925644) (lf 1810587) (lf 1810587)) (node (lf 70926889558077) (lf 8781713119864653971494) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 7010609525898806263864) (lf 10134560903)) (node (lf 103915460059301) (lf 7084324430306089467934) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512007) (lf 1098994318964588586) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 7674611224670521081870) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3391829) (lf 9003074065242245660740) (lf 113810124972175)) (node (lf 64324987297813) (lf 426030) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062970472097464516) (lf 6124958618387998687240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361578709332567834702) (lf 7010591491709087449108) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3825410057) (lf 10939990040) (lf 3825410057) (lf 3825410057)) (node (lf 105016045559979) (lf 864793391358541882) (lf 105016045559979) (lf 105016045559979)) (node (lf 134705007206597) (lf 9445588724443871952904) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 9445579732637779984420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348923200854310916) (lf 86871082516496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200686117051) (lf 950367282642059272) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 1062942977795899404) (lf 1810645) (lf 1810645)) (node (lf 115457101795695841518534718) (lf 8707691958588081111082) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9740205143287027277828) (lf 3227955) (lf 9445615772429915291704) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 102265185058846) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 1044951124375568440) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974505) (lf 8781496933888400261134) (lf 1974505) (lf 1974505))) (node (node (lf 1140957193) (lf 3211625) (lf 9445831974898843418734) (lf 1140957193)) (node (lf 101717107957911) (lf 1080976068271767598) (lf 101717107957911) (lf 101717107957911)) (node (lf 131405532717199) (lf 9002677715489687502856) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 9002947938064399990804) (lf 1974385) (lf 1974385))) (node (node (lf 2080595979) (lf 107214866432052) (lf 2080595979) (lf 2080595979)) (node (lf 9224227824150620029082) (lf 112163071557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023641) (lf 666610811518697484) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 9003056033251550101540) (lf 17114783975) (lf 17114783975))) (node (node (lf 1035927981061849222) (lf 109960827043856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592317) (lf 116011630624780) (lf 4362592317) (lf 4362592317)) (node (lf 1990885) (lf 1062950674377408524) (lf 1990885) (lf 1990885)) (node (lf 70927023743041) (lf 8707746001783609655338) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 155653) (lf 17248952513) (lf 8707908131370195288106) (lf 155653)) (node (lf 1908903) (lf 113259361976336) (lf 1908903) (lf 1908903)) (node (lf 70922862567481) (lf 140751649374220) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892547) (lf 936852081955274764) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3522869) (lf 9445777902016500924472) (lf 110511187370119)) (node (lf 1417361) (lf 864777998195752990) (lf 1417361) (lf 1417361)) (node (lf 114912455598217) (lf 950363987596787772) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 8781505941087655018510) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956873) (lf 3178861) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841239) (lf 16107044910) (lf 105015642841239) (lf 105015642841239)) (node (lf 8781650092566125265038) (lf 7010501413119470108680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 9445795896623801139220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1532059) (lf 1597492) (lf 1532059) (lf 1532059)) (node (lf 35738222026805) (lf 8855365002464456196160) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 846754799297871884) (lf 1827015) (lf 1827015)) (node (lf 17249001705) (lf 9003083054849314373668) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597579) (lf 3293449) (lf 7674692309255023198258) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 10200924184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 1004400584444756004) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1153035862406725644) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3277117) (lf 8560226102284798001212) (lf 13624270987)) (node (lf 102816619585683) (lf 11543101484) (lf 102816619585683) (lf 102816619585683)) (node (lf 13758980235) (lf 1062965524495695952) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662989) (lf 6125057704176870785044) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10182981059645083369476) (lf 3228021) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542169) (lf 954868679756480564) (lf 35737953542169) (lf 35737953542169)) (node (lf 132505178595529) (lf 8560054936911655288840) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 8781415881189735350308) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 131954818023496) (lf 12685107373) (lf 12685107373)) (node (lf 1777817) (lf 1098959680723648524) (lf 1777817) (lf 1777817)) (node (lf 2056315) (lf 7674692302657953431590) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 9002947954557074407474) (lf 11074084997)) (node (lf 59927477723179) (lf 900803496679899160) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670172896167502018) (lf 950357389318963242) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 8560027918612425900046) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3424585) (lf 8560226103384309628990) (lf 43432789811215)) (node (lf 64324987412517) (lf 7527172396562072010796) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082885) (lf 828737101985054728) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 8707628896098669903892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282175639) (lf 3441023) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 105565330604086) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728707) (lf 7674692286165279014920) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 8707691955289546227748) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 69823216705591) (lf 139652204838996) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 846767993437601804) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419772) (lf 6936777505910978658346) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 8781496956978144444472) (lf 13355835527)) (node (lf 15906349229) (lf 864777994169073694) (lf 15906349229) (lf 15906349229)) (node (lf 57729259987013) (lf 950362887414054962) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 8781451897892126474254) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 927820697673220230) (lf 3424599) (lf 9445777915210640457808) (lf 927820697673220230)) (node (lf 34638441930803) (lf 1144014369366392878) (lf 34638441930803) (lf 34638441930803)) (node (lf 100948774286038799349235726) (lf 8559928836122088685576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 7231970434992514236436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094446217) (lf 878307491996762156) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393267) (lf 8855355991966666555450) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834406036) (lf 8560226073697495678984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 7674728330355460833316) (lf 16443547861) (lf 16443547861))) (node (node (lf 1026915284114751620) (lf 9664053264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551866551) (lf 1044951121154342920) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 846774590507466764) (lf 1827023) (lf 1827023)) (node (lf 141304358887615) (lf 7674692304856976687146) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 9445795908718429044778) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 9664692240) (lf 1351817) (lf 1351817)) (node (lf 106115691421881) (lf 950363984509779982) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925283) (lf 1098981670956531724) (lf 1925283) (lf 1925283))) (node (node (lf 13490004101) (lf 3522871) (lf 7231979464182001549372) (lf 13490004101)) (node (lf 1581201) (lf 8855355976573503766558) (lf 1581201) (lf 1581201)) (node (lf 119311039013001) (lf 1153024867290472508) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 8560226076996030562318) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941237384) (lf 3162479) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015642742935) (lf 1144046255204073518) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843434573) (lf 8707601867903835865096) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084186193) (lf 6936723459416915230756) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 131954281152576) (lf 68723570860085) (lf 68723570860085)) (node (lf 1630359) (lf 1062927584632881164) (lf 1630359) (lf 1630359)) (node (lf 17248985273) (lf 6936741474914936373286) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1089541) (lf 3244301) (lf 9002857882564526833714) (lf 1089541)) (node (lf 129205167038635) (lf 100065759117336) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412128261) (lf 1004406082002976804) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1099008059235991564) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3408193) (lf 9445669817824467091516) (lf 42332338626571)) (node (lf 1089973376620322978) (lf 864785690750517292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1679437) (lf 1153037517043269712) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 6936714443421567451156) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876933) (lf 3187075) (lf 10268876933) (lf 10268876933)) (node (lf 1405158271937331224) (lf 13690830900) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 114912724066449) (lf 7010564463514253410312) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175177961) (lf 6936777502612443775012) (lf 16175177961) (lf 16175177961))) (node (node (lf 999886538786652302) (lf 112163273277516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244535) (lf 8855365009061525962828) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 828752495148040204) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 9445579733737291612198) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 9445777898717966041138) (lf 13221798021)) (node (lf 59926403915789) (lf 113259898847256) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 950363986388828202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 6936723447322287325198) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370651179753903570950) (lf 3359055) (lf 9445795919713545322558) (lf 81605370651179753903570950)) (node (lf 64325524332597) (lf 116559775957036) (lf 64325524332597) (lf 64325524332597)) (node (lf 130306155323589) (lf 936823494652559368) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 6936777493816350752788) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 1335363) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232299) (lf 112162400469046) (lf 67624059232299) (lf 67624059232299)) (node (lf 64327135043605) (lf 9002857859474782650376) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 7010609514903689986084) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368227) (lf 684626311284719632) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 1144046255204171888) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 1153012772662198284) (lf 2056347) (lf 2056347)) (node (lf 114852675792886373586534460) (lf 9002812842170206535722) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122313) (lf 3391789) (lf 8560145035292481929272) (lf 1122313)) (node (lf 25841409253391) (lf 819741997224329246) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 1099000916571226162) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 8707691943194918322190) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3318163) (lf 9445831958406169002064) (lf 1187857)) (node (lf 65424767508519) (lf 918839882200645678) (lf 65424767508519) (lf 65424767508519)) (node (lf 131405666967755) (lf 6272559592575707807752) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 9445579723841686962196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972861642219094152) (lf 1080971124496269356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276699) (lf 954865383906115642) (lf 105015911276699) (lf 105015911276699)) (node (lf 729111) (lf 9445669789237164769288) (lf 729111) (lf 729111)) (node (lf 7986798647) (lf 9445615761434799013924) (lf 7986798647) (lf 7986798647))) (node (node (lf 10847144912193109418018) (lf 6863008529720864587792) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1144019871287689398) (lf 122606552645644) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 876645) (lf 1098976173398310924) (lf 876645) (lf 876645)) (node (lf 9445881521099733975230) (lf 9002857878166480322602) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7010591508201761865778) (lf 1335429)) (node (lf 1908921) (lf 7084261376612771282968) (lf 1908921) (lf 1908921)) (node (lf 141300197744825) (lf 950352989795991572) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 1062953972912341004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490135177) (lf 3359035) (lf 9002866895261339729980) (lf 13490135177)) (node (lf 131954281644176) (lf 131951999451166) (lf 131954281644176) (lf 131954281644176)) (node (lf 8560262138234951729288) (lf 1062965523287736382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 8707908115977032499214) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62127843434513) (lf 6936723444023752441864) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 6567806592340562624548) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12617728148) (lf 102265521143866) (lf 12617728148) (lf 12617728148)) (node (lf 68723839311917) (lf 1144019866925105216) (lf 68723839311917) (lf 68723839311917)) (node (lf 5973385289) (lf 747678904554258444) (lf 5973385289) (lf 5973385289)) (node (lf 17248886969) (lf 6936777503711955402790) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 9002866889763781591090) (lf 4630585349)) (node (lf 1053936882281627786) (lf 8855274908481676066840) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 1062972118612672548) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 6936642382528994508814) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652990688889487364) (lf 3178821) (lf 8781713131959281877052) (lf 9887652990688889487364)) (node (lf 33538930286643) (lf 94566321913900) (lf 33538930286643) (lf 33538930286643)) (node (lf 59928820162629) (lf 1153055659186454644) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824868412175078228012) (lf 8707601874500905631764) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954846693886673028) (lf 3416479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 14227767348) (lf 12416639129) (lf 12416639129)) (node (lf 941365585509941392) (lf 9445534681248343408648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248952553) (lf 8560090981101837107236) (lf 17248952553) (lf 17248952553))) (node (node (lf 8191210140077751713934) (lf 14227767363) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211759) (lf 139651667968076) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 936838887815544844) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 9445669805729839185958) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 9003083062545895768114) (lf 2617319431)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (node (lf 5302181895) (lf 1044951123436044330) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 8707610878401625505806) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3490127) (lf 9002947964452679057476) (lf 113809185431691)) (node (lf 33538661720085) (lf 100059182432302) (lf 33538661720085) (lf 33538661720085)) (node (lf 990906280989769924) (lf 1098953083653816328) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324303) (lf 9002812830075578630164) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1677893641) (lf 878301992559493136) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 12214829110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762974726246480931749908) (lf 8560145008904202862600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415221) (lf 8707709969688055742500) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 55528894341157) (lf 7379382255796850196496) (lf 55528894341157) (lf 55528894341157)) (node (lf 96111964126363120197550110) (lf 950362884595482632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8389369941) (lf 855777391849848844) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 7231952432688632627242) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205138888510980100) (lf 3522863) (lf 9445588750832151019576) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 100066161770526) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877828) (lf 950363987328352312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908965) (lf 7674692289463813898254) (lf 1908965) (lf 1908965))) (node (node (lf 1140973577) (lf 3309923) (lf 9003083094431732973676) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1144019866924613678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131405666967695) (lf 7010429355525432049672) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374734) (lf 8707745989688981749780) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 972878684850651272) (lf 1335342) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001260109995) (lf 1080966173472718906) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 9445795890026731372552) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 9002947946860493013028) (lf 2023607) (lf 2023607))) (node (node (lf 12282290311) (lf 9371810759746200797200) (lf 12282290311) (lf 12282290311)) (node (lf 1144019321196298398) (lf 122608163454988) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 106994141370981130044981282) (lf 882806686598234124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 9445588743135569625130) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 9002839868166017318962) (lf 1335431)) (node (lf 32438747504683) (lf 7084324427007554584600) (lf 32438747504683) (lf 32438747504683)) (node (lf 17248559289) (lf 1153044110086504468) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 1044949469739221004) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3522875) (lf 8707746011679214305340) (lf 2885787659)) (node (lf 63225610018867) (lf 94561490026540) (lf 63225610018867) (lf 63225610018867)) (node (lf 5302231115) (lf 1044951125180874820) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 9003074035555431710734) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3506545) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 954865381221548084) (lf 1515577) (lf 1515577)) (node (lf 62127843385361) (lf 6789167505832317108232) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 7231889378995314442276) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120958896783508) (lf 12885450816) (lf 120958896783508) (lf 120958896783508)) (node (lf 11658900736126696767532) (lf 918844283468480584) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1777877) (lf 846758097832804364) (lf 1777877) (lf 1777877)) (node (lf 1153056760913395896) (lf 6936804525309719674918) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 9002893911361545863218) (lf 2483200005)) (node (lf 33538124898341) (lf 8855301930079440338968) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111478853765) (lf 1153037514090479652) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 6567779558648170446862) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3293509) (lf 9445831947411052724284) (lf 9887797121270128132100)) (node (lf 33538661834789) (lf 102266124582956) (lf 33538661834789) (lf 33538661834789)) (node (lf 59928551661581) (lf 738665108095467528) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 8707610881700160389140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691175943) (lf 3539325) (lf 3691175943) (lf 3691175943)) (node (lf 1581241) (lf 139646433460276) (lf 1581241) (lf 1581241)) (node (lf 1080978823225868432) (lf 9002839845076273135624) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1990771) (lf 9445534696641506197540) (lf 1990771) (lf 1990771))) (node (node (lf 4362280977) (lf 16107724912) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956079) (lf 139651802185806) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827019) (lf 1098968476816801804) (lf 1827019) (lf 1827019)) (node (lf 70926889492573) (lf 9003074048749571244070) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 7231970454783723536440) (lf 11208302727)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 1153037514493132842) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227529) (lf 8560054940210190172174) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113810124955787) (lf 3424597) (lf 9445795923012080205892) (lf 113810124955787)) (node (lf 93089501971846011145191444) (lf 8321925166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1062970472298815684) (lf 6272532570977943535624) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110621361578709332567834670) (lf 7674674278363839266836) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84628054252196339615170568) (lf 13087473688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105016045559963) (lf 9371810782835944980538) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510330671253) (lf 7674728314962298044424) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798452) (lf 8707718976887310499876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10773348927598900822020) (lf 9371657637358869921808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691372703) (lf 936823494854443016) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 1071950177184858124) (lf 1810637) (lf 1810637)) (node (lf 141304358985967) (lf 9002839863767970807850) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 84122371432583) (lf 3375413) (lf 8781587028970692018232) (lf 84122371432583)) (node (lf 61027123585039) (lf 9371783745845017919518) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147973) (lf 1062965522885083192) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 9445579720543152078862) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361882121) (lf 3228009) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 13825065006) (lf 135802102669491) (lf 135802102669491)) (node (lf 131405532684431) (lf 9445399573259522048008) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 9445669795834234535956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959676955) (lf 112163272884276) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 8855355995265201438784) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777815) (lf 738668406630367244) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 9445777891021384646692) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368229) (lf 8855337954478412857360) (lf 1368229) (lf 1368229)) (node (lf 70922862583869) (lf 116012436029452) (lf 70922862583869) (lf 70922862583869)) (node (lf 1876163) (lf 1098979471933243404) (lf 1876163) (lf 1876163)) (node (lf 70926889525313) (lf 9445615764733333897258) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 90119) (lf 141304291786944) (lf 9445777894319919530026) (lf 90119)) (node (lf 12416508041) (lf 8855364976076177129488) (lf 12416508041) (lf 12416508041)) (node (lf 8657575997) (lf 140752454680588) (lf 8657575997) (lf 8657575997)) (node (lf 1892515) (lf 1044938474622779404) (lf 1892515) (lf 1892515))) (node (node (lf 13490004103) (lf 3359031) (lf 9003074058645175894072) (lf 13490004103)) (node (lf 1974445) (lf 9371810767442782191646) (lf 1974445) (lf 1974445)) (node (lf 128107668906181) (lf 950373883201585212) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 9445588727742406836238) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 3244397) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322675) (lf 1015854) (lf 135802505322675) (lf 135802505322675)) (node (lf 8781650092016033906830) (lf 7231862342004387381256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084202577) (lf 9445831925420820168724) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671579283) (lf 8322048052) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 9371873836529263165504) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023647) (lf 855761998686830604) (lf 2023647) (lf 2023647)) (node (lf 17249001657) (lf 9445804912619148918820) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335443) (lf 3326217) (lf 8560136024794692288562) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 837753097467363352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 950360687451242532) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1062977062656868364) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3162431) (lf 8707800054874742849596) (lf 11476885643)) (node (lf 133603213631667) (lf 1080958476085477420) (lf 133603213631667) (lf 133603213631667)) (node (lf 15772278987) (lf 1071972723750453328) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 6272631656766815633428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876947) (lf 3277173) (lf 10268876947) (lf 10268876947)) (node (lf 11511056563710617616408) (lf 12885426228) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 114912858284177) (lf 8707628889501600137224) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248952559) (lf 9002776810074652622884) (lf 17248952559) (lf 17248952559))) (node (node (lf 87421577519247) (lf 13691543628) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953559213) (lf 13422788680) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 1153002877057400844) (lf 1007709) (lf 1007709)) (node (lf 8523849851) (lf 8560136018197622521894) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 9445669812326908952626) (lf 13221568645)) (node (lf 59926403964941) (lf 112160387203096) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 950360687853895722) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8707601871202370748430) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863553039) (lf 3375437) (lf 9445669818923978719294) (lf 43433863553039)) (node (lf 64324987412501) (lf 109962706092076) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323595) (lf 846751500762972168) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 9002776801278559600660) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671546515) (lf 3473791) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 864791192335286326) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990867) (lf 8560136001704948105224) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 8781478931584518651940) (lf 16846332147) (lf 16846332147))) (node (node (lf 352291) (lf 17047249022) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 16107143280) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 855775192826560524) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658288700) (lf 7010564482205951082538) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 9002857885863061717048) (lf 11208417415)) (node (lf 130304812884133) (lf 10603577374) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 1004407182454145074) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621357445551800392) (lf 9002812826777043746830) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 927828394321764490) (lf 3490135) (lf 9003074071839315427408) (lf 927828394321764490)) (node (lf 31339772796967) (lf 864793387331960878) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465358) (lf 8707502788712033533960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 7674692292762348781588) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307280490633) (lf 918841537910636588) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399583387) (lf 918836586887086138) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003002017000365523092) (lf 8707800026287440527368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 8560172045895129923620) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368103) (lf 1080943082922688528) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 1062965519663857672) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 855781789896425484) (lf 2089183) (lf 2089183)) (node (lf 140204578824383) (lf 8560136020396645777450) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 9445804915917683802154) (lf 1106053)) (node (lf 1908901) (lf 139647641436176) (lf 1908901) (lf 1908901)) (node (lf 12953575613) (lf 1004417075643023374) (lf 12953575613) (lf 12953575613)) (node (lf 1990851) (lf 1153024867290284044) (lf 1990851) (lf 1990851))) (node (node (lf 10268844169) (lf 3178809) (lf 7674701321951836094524) (lf 10268844169)) (node (lf 1974465) (lf 918821193724297246) (lf 1974465) (lf 1974465)) (node (lf 8560262142083443769540) (lf 1153037515701092412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 8707800029585975410702) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 139646433460270) (lf 135802505322663) (lf 135802505322663)) (node (lf 44535523155985) (lf 9002749773083725561864) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084153425) (lf 8707610890496253411364) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 12885917760) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023575) (lf 1071934784021839884) (lf 2023575) (lf 2023575)) (node (lf 16443580601) (lf 7231889380094826070054) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 872488965) (lf 3293453) (lf 9445579740334361378866) (lf 872488965)) (node (lf 129205167022219) (lf 9371765728147973521432) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681079912863791333380) (lf 950373881590972452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1153051255569743884) (lf 16443580645) (lf 16443580645))) (node (node (lf 42332338626565) (lf 3440961) (lf 8707908141265799938108) (lf 42332338626565)) (node (lf 1089971177395601554) (lf 918828887084269612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535388921925) (lf 1153035862406848592) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 7010501419716539875348) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 1405158271937314840) (lf 112158508154932) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 132505178579089) (lf 7674647250169005228040) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347153) (lf 7010564478907416199204) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552459926) (lf 13825761358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244527) (lf 116561923440716) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 846766893925957644) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 9445588740936546369574) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 882795696851320965) (lf 3195173) (lf 8781713126461723738162) (lf 882795696851320965)) (node (lf 59927477723149) (lf 116558433779736) (lf 59927477723149) (lf 59927477723149)) (node (lf 1630279) (lf 950367284923760682) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7010510423617259749390) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723237347941498886) (lf 3408207) (lf 9445804926912800079934) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960662733) (lf 1044909887320064008) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574799) (lf 7010564470111323176980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159239) (lf 878285499884830736) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 113261912113206) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632900) (lf 9445579717244617195528) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 7231970443788607258660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 116007603634184) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 801734195516096524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 9445534699940041080874) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852274697) (lf 3457325) (lf 8707718987882426777656) (lf 40133852274697)) (node (lf 61026049810471) (lf 10603626526) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 1153037515030003762) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908967) (lf 8781478919489890746382) (lf 1908967) (lf 1908967))) (node (node (lf 9346855575561) (lf 3514795) (lf 8781713156148537688168) (lf 9346855575561)) (node (lf 34638307680295) (lf 927847081589604398) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858300559) (lf 6567707497755597504520) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 8707718968091217477652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972878684850667668) (lf 107213927448620) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911211163) (lf 131953878499386) (lf 105015911211163) (lf 105015911211163)) (node (lf 974919) (lf 8707908112678497615880) (lf 974919) (lf 974919)) (node (lf 2023667) (lf 8560226089090658467876) (lf 2023667) (lf 2023667))) (node (node (lf 10847144907794593103878) (lf 100065222246416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9371810785588751548574) (lf 116009885581324) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942181) (lf 1153019369732063244) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 9445579735936314867754) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7674674294856513683506) (lf 1597573)) (node (lf 1908873) (lf 86871619387416) (lf 1908873) (lf 1908873)) (node (lf 17248559295) (lf 950357387842568212) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 1153025966801928204) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3391803) (lf 9445588753031174275132) (lf 7379382255801213173892)) (node (lf 1466419) (lf 10604216350) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443769480) (lf 1062972120357503038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 8781695092272004923406) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 12214255668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62127843418185) (lf 7010510420318724866056) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323209296) (lf 6789167521225479897124) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14765211796) (lf 107214866972730) (lf 14765211796) (lf 14765211796)) (node (lf 68723570810925) (lf 7600977402648716738632) (lf 68723570810925) (lf 68723570810925)) (node (lf 5973385241) (lf 765693303332175884) (lf 5973385241) (lf 5973385241)) (node (lf 17248755897) (lf 8707664934791293583398) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 9445588747533616136242) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 9371783742546483036184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125907840344261) (lf 1071972720797663268) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8707529813608332689422) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797105876965343236) (lf 3195205) (lf 9003074060844199149628) (lf 9887797105876965343236)) (node (lf 31339638579237) (lf 100067101294636) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388872717) (lf 1153055659991761012) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 9002749779680795328532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 16107044916) (lf 1515703) (lf 1515703)) (node (lf 8855378520966094717072) (lf 6936804508817045258248) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175145169) (lf 8707664933691781955620) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080579601) (lf 14228676692) (lf 2080579601) (lf 2080579601)) (node (lf 35738356211743) (lf 116562057658446) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 1044925280483049484) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 8707908129171172032550) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 9445804920315730313266) (lf 2617368583)) (node (lf 12684992683) (lf 1080947481775046680) (lf 12684992683) (lf 12684992683)) (node (lf 13893181639) (lf 1062965521945559082) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 8781397854696597929998) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3539279) (lf 9445669822222513602628) (lf 87420906365063)) (node (lf 64325524299813) (lf 105557411659822) (lf 64325524299813) (lf 64325524299813)) (node (lf 1062963875027697860) (lf 1152996279987568648) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438291535) (lf 9445534687845413175316) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3825410069) (lf 10939924496) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 139650191573046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704738771141) (lf 8707718961494147710984) (lf 134704738771141) (lf 134704738771141)) (node (lf 64329148440629) (lf 8781496945983028166692) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10773132750418740527108) (lf 7600743184681767469072) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691405495) (lf 1004406080123928584) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 936842186350477324) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 7674674290458467172394) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 9740205143286557491204) (lf 3162419) (lf 7674728341350577111096) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 9371765731446508404766) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135164195684672269221896) (lf 1004407182856798264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 8560136005003482988558) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898505) (lf 3342691) (lf 9445804952201567518828) (lf 44531361898505)) (node (lf 105015777091763) (lf 13422362670) (lf 105015777091763) (lf 105015777091763)) (node (lf 131405532717255) (lf 7674512142180183867400) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788341966) (lf 9445615752638705991700) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1269787) (lf 1597486) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 109964048269376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 9445804897225986129928) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 9445669804630327558180) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503646887) (lf 7527172381168909221904) (lf 15503646887) (lf 15503646887)) (node (lf 1581121) (lf 116011227922444) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 936849882931986444) (lf 1892581) (lf 1892581)) (node (lf 70927023841393) (lf 7674728333653995716650) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 9445561725935851864114) (lf 1597575)) (node (lf 25841543503883) (lf 94568200896536) (lf 25841543503883) (lf 25841543503883)) (node (lf 1153027620231151800) (lf 950350791846445092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1062963868517138444) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3178813) (lf 8781532987974186729532) (lf 2885804043)) (node (lf 92484965266054652776169490) (lf 819749693805674540) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7181295691) (lf 1062965523690389572) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930667) (lf 9445795893325266255886) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 12482723892) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912858317001) (lf 6936741458422261956616) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194349) (lf 7674611236765148987428) (lf 16175194349) (lf 16175194349))) (node (node (lf 14765490324) (lf 13087801408) (lf 14765490324) (lf 14765490324)) (node (lf 11658900734477227950124) (lf 113263120072776) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14564368537) (lf 855765297221763084) (lf 14564368537) (lf 14564368537)) (node (lf 1108019664322756792) (lf 8707691956389057855526) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630683653) (lf 3293461) (lf 9445615769131380408370) (lf 4630683653)) (node (lf 24741897609229) (lf 864774699660869656) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907571875973) (lf 1153044111160246308) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 6936714440123032567822) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270329483268) (lf 3342661) (lf 7674728344649111994430) (lf 9887797121270329483268)) (node (lf 33538661834773) (lf 837764097012875308) (lf 33538661834773) (lf 33538661834773)) (node (lf 100344827939109294114947140) (lf 747672307484426248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 9002758786880050085908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 7084387493895012302902) (lf 12953526425) (lf 12953526425)) (node (lf 696403) (lf 9445561702846107680776) (lf 696403) (lf 696403)) (node (lf 8255348851) (lf 6936804524210208047140) (lf 8255348851) (lf 8255348851))) (node (node (lf 1297071879068254224) (lf 1335420) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 69823350956063) (lf 1144027563506499662) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 1153011673150554124) (lf 2056415) (lf 2056415)) (node (lf 70926889492541) (lf 9445795906519405789222) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 7674692312553558081592) (lf 13355786375)) (node (lf 130304812884139) (lf 86864908632094) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893165191) (lf 1153044111562899498) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040712) (lf 8707628892800135020558) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 113810124955783) (lf 3473749) (lf 9445804930211334963268) (lf 113810124955783)) (node (lf 93091568025198314593337364) (lf 837769590141796398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1695823) (lf 6936615357632695353352) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8707691946493453205524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122774184073) (lf 10940039198) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001528627387) (lf 109963645616186) (lf 138001528627387) (lf 138001528627387)) (node (lf 134704470204565) (lf 8707745983091911983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 8781505953182282924068) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414894044026257412) (lf 94567664025616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117047) (lf 950373879711924232) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 1098971775351734284) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 9445561721537805353002) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9731907719) (lf 3391797) (lf 9002947957855609290808) (lf 9731907719)) (node (lf 11142328850567594852366) (lf 7527136360068471586846) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 110514274869385) (lf 1071972722139840568) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908937) (lf 7674701296663068655630) (lf 1908937) (lf 1908937))) (node (node (lf 5435957261) (lf 3260777) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 1080977167783411758) (lf 105015777091735) (lf 105015777091735)) (node (lf 8781650092566125297862) (lf 6567779555349635563528) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202605) (lf 9445777882225291624468) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1302683) (lf 426019) (lf 1302683) (lf 1302683)) (node (lf 9224218816401005428890) (lf 918839885421969472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728711) (lf 747675606019325964) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 8781713118765142343716) (lf 16577781943) (lf 16577781943))) (node (node (lf 15637733541) (lf 7600977371862391160848) (lf 15637733541) (lf 15637733541)) (node (lf 4362592313) (lf 129756532932620) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 1153022668266995724) (lf 1876131) (lf 1876131)) (node (lf 17249067249) (lf 8560226092389193351210) (lf 17249067249) (lf 17249067249)))))))
set_option maxRecDepth 524288 in
private def p39750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3334884816b0486100c50e44658c8e186c5038cf7116a199423189230ec22484405885908c911b60e586ca88cb20541058d390c36281c67b8647116a199423189230ec2249c40888bb0cc20bb417582e90ea22f845ee8bdf226a1cfc6ae8421007e11b423284330ae6239440c88d1128a46143708ab10d56359a39fc423009a18fc22446e1921a23c437d86470c3607145f086390d8a1a04344868f0bea35a46918cfb0e7e1c0c42287d50dc212742725135940e33dc25691351aba108401f8432a26b281c5ef8423009a18fc22585d90b3a1592491c54b0a9a357447fc423009a18fc22548b5902a186c5038cf7039623ec40689230ec2153445a483b9a32281c67b820b041e359430d86471076152c2a68d5d0846013431f844b08c6199447f88111126457241dcd19102a072c41d88b59aba013489a483b841e3594323861b038a281c67b803f116a1bec33088f911f6202c4068859107612640048124916b281c67b803f085210841078d650c8e2054105861b038a22d4405885903da45744488893101a204445b892311fe10c43b091870cc145768ae8d38a30f20543a88a0717be461c6b386a9230a2ac28c3c6390d861a243478cfa916b108430d88b511f2248421986610ec212b435386c71acd46162ed8566a30724b44315175841634e417381c50e82281c67b8111054621dc405888f22bb44241954a07902a072c0248a071ace18e40f24a07940e333258ac59f02e5281e34e8049102a082c0e591751a460794503915f0bf618cc31f863d03fa093c6ae84d71a8a12f48ae8d391a3234bc1738b150eea0c5c2be879ea2fb006411a5175848e281e34e8049102a082c69c81cb03ca17ec319863f0c7a07f46ae8d6b097a281c6a284d7155e0aec697811722020ac43ba83590f3e13762be831889af13742db84d6940f1f041668ab4902b072c11d826304c209546b38d45199a348c342809d22ea281c6ae84230c7e07f4105820f0506346469c8d650c8e205467b917d2306112c5909178a3071864211854b0abe35ac3e082cd0ec2248c492880d101e23ec48386650d6a118c2568448a2f3108c8bc844ca2fb071c08781171a5e0d24173822710ce24a415a887b053d45e601585dd094a1362590c01b08b604d4484c5a3092d20566b286191a72108c3428ccd1a8a08ec08f8037059645e48be8d2f102a12b4224844d0b36156c24b845b105f44c40ce48158e92027434281c7017a20a4417880b102a218c48482270d6a0d0c1c482b10ece2c8408d85d9033945f66b587c119ee00dc04e868504762f7c8be91818d6a02f4484917f91da20ba8bec423095a1124226859b22f7176c2b25179806e108c04e81c7069204441138863101620a441c80bd024a12b42a5844ca2ef20b445cc9291171281e666803b04c6359c25e826104aa348c04e823b039607f41078d191aca191c8bb880b140d45de6b38ccd0c46108404e8685038e351443188f1044e17d41a183490e7a34bc1588117023606528bac09d0d0a071c11d81cb002600b402680491aba33dc2108623097a02f4414882d1016203c43188b9044e10cc1a183490a9a34bc8b9cd6b22e31d24158516f813a091c05e516d920e45ae4948850a2d3189401e81dea2cf1a640548236a2c71d241b082b0a2bf457c67b9163041634e28b2c3611a89458e16582b905a635146978d6b06c2458631e87490562004c0f2515f8092079410585fb0c7a34e46b582cd05763514697915d86c2045c1584b9788320ea2503c8290179280e6718d6901461a5411a46cb86b20aac15680130bf60792363c6c70bf21b2a4ffc2650d8521160e3805704da07ba074c9411089039e073801901d127f66848d4505aa33da4fcc9f9140627fc28b850b140d27e65cb89ff13fa14344fc4b97972e2e6c2878ba0972f146c28a8b96a0d74574835905f07fa42028aed15d215a0fe4863515d88021014847515b9a8a35b42028d38975b07440c081850561280e28e85190a262eb24ffc9ff140614444fb515980aa191c0f7515783a244c40158117032d45562bb857522a7060c8a8c0a90b9d453e05285cea29b028c3478238a297007c007863b0895358606b914699f733ec1378d6908d2358267dcd2308d23482675cceb19f60b0c6874ceb858e0b146755149826a065a8a3c17f035944a62f2912888fb121c23e859097f31a543794bf797ee2fe42c8514586d60acc3048238a2871a5c11a514186fe44fe3da87b30c2944f688c81b52277062401544998c8e07c2249c4990af2124a89cc4230abe18ec2265137839644d631f81e4a2671a4c34885cea26306040c1802aa25f168c0b94669926a236a333c6690bd6199a896c1890155235625485069037206c46a512b8bca115c250851f0a0144a622b8504a24f1ec43f751258942134a891c7b10e9a0ac237bc69504711bd637b86010de944863be83f0a23f0ce42d28172a23b08c411a81850d2e05d634c85ce82d705d42be816a86f30d9c053823686ef0de42e68376a2371a143585119828e061c0da5117831606ba88ac31f075a0a6417a51138b1615ec04a8494a2230a641c282dea21f1c1438090aea21b05fc0d7510b875a0a64818510999ee055c69c51078c1a17e4882c04903c9440e0e38273068e088a880c117055d43fe0e181daa1fb43f401c8033199543f66d9802f1a0d) (ReplayFast.packedGroup 6 0xe7a8efc2a903a20abc8ebc5fb0c121b22154cb9708ca342415491d31a8a0d848ddcd23047e33328c7c4651a122f7c5f1862b0c3e35746b2918b0e5a1b12154c465022e33dc5cb82a90236043c014801303a2475c4fe918f1ace46ec6b5863523b71194684803d0386476a41fc83f03be23b442a51bb88ca342401e81c30c52077c4298911107a04942a5854d237635743458637089618542d0821508b2125a8c7c11708ca475c4fe8d4519ee2e5c1a18d09038645a442889291146463c08b846523ae27f468481c319ee45a442889291146241c6a284651a1218945cb83430f1e1e346b28d6d0e121efc1cd911b07fa348c1b58d52a3af1194684811719ee00f45cb82a902360d0c0e18bdf17c62f841b0835906ca348c6a991d723be0b6c6b591e11ace281c8f2c86723c724a442881daa3c3099431a87670f22176c2b185cf23161a3436451df88ca34240e181df109a24b44318a071ace099454e51bb97be2f8c2a5854d1aba18dc8dd51d784d6080468c515d8d0a02742f7918304492e5e5cb81d108ca34240e191d705c60bdc17c8d531a32470410a8d650c3e191c0ed884d125a21640f881ed00ae09ac13c8ce31a4645746b451dd813a02d28edc7670a96049441e891110a647665f081de8933119468481c317be2f8c226844b095a11f46b28499000e02f466651d7972e07442328d0903860ab415585fb0c1e1d24009810f022e35ac67b8629007a0b6c0ef884f10a624bc48888fb107a04942a5854d1aba112c10a820108c6359468c91d58c8e19925cbc23b23a62e5c6a251d388ca34241248ccca3a309ac1a38223044217c400381f2a39f1f946b446b18dfa1ac28e3c4651a1218a437d87270e62471a8e6c45b0055472e04e80bca3931eec6b651c79ad2359c3e086b0a38b0744300860903f6006c15951038d0e440a8e1c019004207ec30182b297c3119468486291ad61194684861f17c147062328d09007233328dfc1c30c520b5c0ec46b18d061ac28dec86310b2088c11085f1000e07ba8ddd18b089921ee4518398901f1bec36045ef813a11946848d53038617bc11282210d0a0d1c8dd8d668bdf219c407887b0bdd46e631290fea363166c2c845ef909a119468480391aa646c46b285ef1a5e46dc8dc90fea37709946a251b988ca342430b86290c5635ac6ae87490ece1e3c2af8d39059e33da8dbc4651a1246d60e181d68bdf46c46b2884d08ca342401c81c3069e46d40ef85ef0c520a846b582e50f1e34e28dad1b11aca119468482b7058a34e48d9c78f1ad546c642684651a1246be01c91ad8c3e43fa32bc6570b2146ae02591388f471d24880479b8f3615ec3d148fd925223f28d4c6890d8506360c7818d0055469e0e3885910c607bc0038224901b216c4068865234d20ae497882aa34f46941124add8f822b728d2c09d1999468e433885d10894686884832690132024006497d999a359c2118d5d09ae12f44be47218c961c848af519f85d22b528cec1c505ce0a828cdc7491ad5466631c86c2a32f24a445151958ece35aa8c7d18f1ad5464e0d580e0a323359c8c7c7c1073d463634b85cea20b072c882518b89a213242e74877925a21da8c4c3470731461e2e484d8a30b12b42a5854d22eb11346ae516580ca16428b1c423089945860348590a2bf1f94378515d81461bda89ac1cb22c1242e08b9170902f205c4854cfb925a21625f0c78f1ac92f768c1822695631884210803b097a10cc3ad86b4943b12b405e480b9016216242ec80f10b923de2fa881711ed212e488884a89fb109403284fd0ca2118250dd1651a45281e342822294071b044b9c68b0d1a173a491c6890de120ee0c985ce83f3185401581f9107521e66668d670846357426b84bd12e520ee30a802b0efe20e60a78318902b008411582b083cb072c31e874903ca004c157480b901623e43304465839620541058d39140e33dc23282b922be0b2c1698d2f1a4635146b581fd041e1d240e3863d1a3235940f28647002645c41578ccd06860d641718d53116a07b449186e190b624bc432446583fa281c67b8815041634e40e58d19038a11946b5863d0dc2354c17488391a8a07941078011002635946668647107622d40f6885b101a219443c89231a46280c8b18d2e9407044414f4923813a08a434086870d0a35a46b3871f0d8522d613588b51a4520ee1a191711a5e0d3c1188d229073205441d8d2308ca35ac41c881508ca35ac31e8921839600440f24839839618f411a868f107122ee0c2837a916b09e413b8a029077082c69c86e11aa60fe468c81c504d60d1c666809d04860e641109183113d20660e581e48dc311946b586e11032351431e8815039620e60f28d67009a33346ae84d7097a093c56448199ace18f440a81cb03ca00440268ccd1aba135c25e8aaf048e348c1ad82308dc311946b5863d1a3207145038cf7102a082c69c81cb0dc2351420781e5075200b41a183591a5e0444173829f10ee202c41c8811a212048a370c6e108ca35ac31e881503962f7c5f188111a461a3c119823506de0dc405485cf0bba1b22408c24319991d8643b892d111d1b865038815041644240b58a1a88cb346441d8465041e3592365d1831051119640a91751a5e0b8c1058d3905d2354c2368d45140e11943e087bb1ace35b431c84170e621b0c3478d231a72)) (q (ReplayFast.packedGroup 6 0x43c08b844c8ebf19248d3444d88ca342467b803d1a720b2440841258d020a94691823b03e634e42328d09038600e404e81251ace09943448d451ad20b24154884d125a218c113822522060d0c1378d531a320c0c8e242a9847646da092c465054a1a741348d090c4a00e4304823b03e634e40e881c30552152c1d282b1021e045c67b82cf107e0492154c465054a34243128d23013a00e4340860b0c1217e411d81f31a7207440e182a9097a1d7c6ae8013009633dc16781df109a24b4431822706860ac21eac5a10cfe1e7a154c4651a12189401c86090bf2070c05e882d125221440ef82d123290a9611d81d104ae09646a28d67199a0a941548cf7089a0f54156475f895a12f48ba444d88ca34240e18625007207cc69c82c903be214c488892710a224a441681d10bf61824307873d0e9208e46b5801101321f043af918501790f560e8881505c6333412b8d4503e634e42328d09038608ec12c8d670c4a00e416481df109a24b442c8853122220f4427892f1122074437b8d6907aa354c1fc81f3234234e21eac2e319ee1194684803903e6070c1818d190c9207c40048810873b074418182b3228a180c00c81fa85f3070c13c81ec8553045c11d82571a8a09646b38ccd054a119468481c30c4a00e40f98d390592077c4298911124e074415891710e7a35ac3e0875c854b119468481c30c4a00e40f98d390592077c428892911460d0c1b58d5307f20e620f9cbe3172e0aa417d82f705f20a946a98d19140e07cc1989117089a21e4144839d04d609dc6918ce306e608ac070800f13f90e760f98879051211345ee8be305520bdc5cb82fb222e10746b6833107ee281c6a282f91a32354c15282e3068622f4691837304b208ac6b387bf073a227c4fe892d001e229c07083d50346338a4fec13512fb176c0cd48bd9aa6119468481c3093217be49685ef199921e65ee82a905ee0be468c8d5303a222d455246b5814608d2226cbdd03e60fdc5038d4505520be468c82f71aa60b8c5cb834308ca34240e18cf713fa00f41cc88a3113e24a44968851093245a40ef8d231ace185c1b9837504b21a3c8c741f3940e0aa417c8d1905ee354c5cb82a5054e0b8c0e881f314361134691846513fa35141a186b5109a2144496892910b2228c43c8d6b117a22d454e48bd84b2464243cccf708ca34240e1878f1aca191c0f681f1116a01440048259045625f4015804f0c76476a35ac4651a1233dc01e89fd03864762226c4651a1233dc01e89fd1a8a070c11e8499125a21348ec41f3940e351415482f91a320bdc6a982e308ca34240e181f3089a08ec12c8d23199a09ac24c892d0bdd126642c886323a111360e882a905f2346417b8a07172e286c6a988b51a8a2a745508393155107ce5038d4505520be468c82f71aa62e5c15281d108ca34246b3824b199a07cc45a844d1aba135c25e8aa2889b012c2268335026911366a284651a12359c125855f1ad60b5c90141f388ca34240e88b9705520bec17b82a505f234645038d6717c221344968859199a00e40e182e31a8a092c4318d5323a2348c42a88ed117a189417e8bdf17c608ac0f9827719c611342a584331aba108c025855922ca00aa226c4651a12070c15482e3140e35141258be1109a24b443182f91a320bdc6a9885923a2348c5cb822b03a20a946668851125220b424c84ad097a3574211804b089a111c0158631164112662328d090072070c05e800703e2191c8f841f388ca34240e182a905c6281c6a28d6704962f84426892d10c60be468c82f71aa621648e88d23172e08ac0e882fb054a333401c885511da22f44288929105a241c31282fd10f22b7424c8d5d09ae12f45768ad9017a0e4c00386b50be207ca24cc4651a12070c025802b00a212640f986310c8e359256ec4651a1200e46b386251a8a152c2198d5d0abe35ac16b8adc97c3281c6a284651a12092c31281c3199a00e40ef91ed05ae46cc6b24433884212f42194a0785520be468c82f71aa62e5c1a181d117c20d84691826b17ba479c6b38ccd08ca34240e18d531a3209ac50388671252214401c81daa3cf119468481c3199a00e48f991e50441466e8fb829497bb2e5c50dd1fb19990aa65cb84651a122f746b382a90496090450d42a997ba359c2328d09055248046b58629172e0d0c0e18ccd0072466c6a283611a461a1404e91e5044d466e2328d09199a00e45ee8d67055248046b58629172e0d0c0e1919b0f82479a901c7c1156947fe8c1884c97bb2e5c8ff818517b948060e88749055d47fe15491f983a21d341574bdd972e07442328d0917be2f8c5ee84ad23163574666862b008247cc8fd91f8a3fb23b445e51fb88ca342411f8249143547e62328d0923c7070c05e91e3105947ce04c809d1a4609648efc68f04692f761548b970686119468481c323be08ec13282591a8a0df46918ccd007202745ee91f3044e1a043438d6923ea35948f688511252228c8e4839f233707442328d0905ae466c15751c98d8217dc31a86f11ad61f948e451f781da02d28fac62d0d8147ce2328d090072219c494885123da47c610a8d6497bb09646918ccd013a119468480390476070c396871f1aca35a48f6868717ba21328f7ccfb109947768ee8ccca3db11948d68d08a3d716dc0cd51e983a217ec15751e783be478642889291146) (q (ReplayFast.packedGroup 6 0x9cc1118aa1153e219c18f892910a207621fccd5303e634e45f1806300ce338c1388aa1153e0fe41db8d4514b20d8c0da44058652354c06881f31a72119468483611a8a0b241fc8aac8803194c34a917d03f50ca66a980d103e634e40e8846517c6101410c83291a8a0fe48e98401157625941a38d23046608c455091c50032004405183c7061244f452d4401855207448e987a310a224a445181f31a720fe406884011ace12648c48d2288030aa48e987a310a224a445184011a460d1c40a4401851e10146b280d103a208cc1188695014635a467186fd04fa2a9a0dfc3ff034606fa194c3290552354c2028d6503e6034469c84651a121ac45558d6d0802227c1e08a9c8653119468481d101a20ca46b391bb09331a3c1194405855203440f98d3903a2119468482051a320ba445a8405093235144858d6d0802229a485c0d10d6112660e880d1116a07cc69c82e90552119468481c323a61e8c426892d10b212640f68d230c9235a434a8232911f177426a48798c121b0a390c145223d1b6e06883a88d63106c1d445ef8b4a11363b8879e880b070c4478893125a244442c885303da07ac2f5800103b90ca62328d09049a3332154c1f31a7211942028d0881a307cc69c84651a12070c11d80d102a60aa412b82651a46359c66686250d0a00e404e81db109a213c496892f10c62244112822706860ca46a983c1075e0c9c202c2cf05a233dc1558d6a86530aa412b8d23199a027411d84651a12070c1328d670d0a00e431281f3065235940ed884d125a218c113834310a224a448380d1081e11346ae84050d62446c6b487091ada1f941f683030431101620284651a1200e431281c303e634e40ed8851125220b4427892f11f622440a980bd0d4e17bc6b587490c760aac3b3855702e117be2328d090c4a0b443dc832b0cc235b41718645239e0fb2226c4651a1200e431281c303b62144494882d0db50ca622682a904ae348c666809d08ca342401c82651ace1894068823b03e6070c5ef8be30bde0d6420781db10a224a441684050652357436dc4bd01790ca650e83288bdf0aa412b8d2303e634e443c82051a31113615482571a4603440f98d3903a215ec2c7874b02e2045c158910106b20c2c43c8d18880b050418283ea865318c4211847d088a11242cf804b02e10aae0e8890a855308ec6a281f31a72119468482c90f46213c497889101a2054c201832e854b1a2413441258d0e09d404f822481a308ec0e882a51a460aa468c80d100c604946a2828306520aac0fd4125824a0a9469191a5124d0ca609282a91a320a9469181f31a72119468483031aa61c846a282c907f22b5a092c1d1055234640688063054a348c11d81f31a72119468481251a8a0b243d188511252228c15581fb0606354c1fc9188855707cc69c84651a120b243d18853122220f4426892d10c6180c0fb86531ad21a1c22681d108ca34240e182b3068646941134125854a348c666809d08ca342401c82651ace1a1431282a91a320344031823b03e634e40e881c303b62134427892d125e218c4488227068604946a983c104e60ebc6b4865303f60c2414282ab22e235ac168832885572f8c010811b035e0382092c2a51a4609946b386850476119468481c3199a02744318227068624341548d1901a2018c0e88303081e07ec1f68285040a180c32186530f9e35941598d690dfa008436d84df01c903461548d19024a0a9469181d117c6338c068827104ea354c6b483030ca607ec1418287040a006c03486f10de6359428087e5094210146a28359055510160f98d391ada10142f78d670f7e1c245c945ef847607cc69c84651a120b243d188511252228c20291c9074103461528d23013e0aa468c8125047607cc69c81d108ca34240e189271a8a0b242f783030f46213449688631066089411086850d0e0d0c6b38d690e3e194c37981fb09be0a0c02880d103420faa3d1c4651a12070c3d145ef8476119468481c31aa60d1c11085ef10c5249e1528d230476119468481c304ca359c66686250d0a00e48f2822485530a9469181f31a720aa443c486580ae09b40e1886503de17ac2f881d923fe20fa432c1c310b2216c496892f109a21940ec85ed107d21e62328d090476070c6a9826b05d21c846a282c9093224b442687a3a382075a390c23b08ca34240e182651ace457466642a983e634e42328d09054a348c11d81d103860a0c39087a31ad22b646b682a904ca0d646b38ccd0c4a00e40ed884f125e224449384092212229c08b82d122e50aa60f9915b08ca34240f98d391a8a0b24666803910f20aa256cc727101b1f9440347a388ca342411d81c30d0e09bc324880d03d91c8614181e7024a07cc23287a315b235a4390821895b307cc69c84651a120a94691823b03861a1c137875f125a213456c8a2308060c7c6a281d904ca18946b34ad983e634e4190832315ad2aa603085908f4735b414182e303e634e42328d0904760744204892706424424551834306b2351455487a31ad52aa68df87bb10a60e6c452c91111492a8e08b8a0783a20aaa493cd39081228ea1b6c36d03520faa45ec64b0de1229e0f983291a71227e0e1861f03b221e6194884f125e2242092c125199920fe04f826d044920560f98d390806119468482c9073120461f986eb01cd1d7e137875e889b) (ReplayFast.packedGroup 6 0x17a459051478bd2451a8a6c1cf229945c60e89170a443194c5fc5143839e450a893c5e7224d23562f288d4a247074489146f7839e1bda222c4230889112e211844a8e9f151c3a74379839e0de208ec549023907ee0e681fa8463073c11845678a86159a2b1c5430ac512ae21384aa888f108c223444988461122280c5e50a01118621284608473073c11c4233839e08ca11bc1cf046d08d60e782348a07179428144ff8bca13fa282c5e50a09141e2f285068fe7179c3f947eb8bce1faa3f7c5e70fdd34262328d089a5f034469742b183a20ac2159c1d105650abe0e882ae855b0744156510183a244020d9c5e9036506b62f481ac835f17a40d747ed8bce1fb23f8c5e70fe145763bb915ca2cf073c8b351198bd2446290fc02b14b604fc0b6521d808e135290dc11f032d06d62f481b4a21b17a488652198bba065a90bc4570a4e125a90ac01b0269484e25084d8836317a40d852118bce05341f4910ca41f176c0998196a41b163c0b7520b8bca115c2c8520985a60b6c79f5207912e211a56ec5e915b9236e470893a88eb236c23a40d781a6035c01552058b1a125a901c8b10815231649588c4a3f71dbc3cc51f7828202440b651f38f5617841e2876b0fa947c63ba83390f4147b62a48590a27317a422b852722710e6e2f483e90735230646688c08aa314fc2a8447988a211e2409c7710f39003600688ed1025479e16b8f42873b179c1ce517588ae45d2470c8ef11c123364a088cca3bf073c8ef51e5958624528eec79922ba19c2358c5430d61246648d8918a3b715f42c7879ca3b31dcc3358798902b0f9c2f38814a22f17a488b4875916621d28e9c525225121ce48d8872a3a324cc45643138942173a188c3110b1e0c4a8e7c38d0f8d472609781450b3e05ba8e3c5b90b760dea4b2c5e912c90e761f2839ca38713d40734be18b7616cc5f051c1812244ba8dec08900fa00aa8ddc17d11130bd41aa8889112f24d444b51b78a7e10ac2a751b38f4e2a9a443c941110d2aae2ed8aaa97bb2f740b551a78eee1dec30a51a58bce45a41f0858f0fd945ee2a1917a916322cc45851a1928e234e48d88d2a33717a41f391169ac317841e98d60a32f05fc5f151958a8e173a8c8c7750f39463e2f483d9222d462616b8f3ca30b0bd4445c92b1115210e4958842a2fb1dcc3b78614927f24fc4a089259156102a3aec75d114624a449251758dd213fa8b9c5e707c21fb42e681aea2d3179c1f0910ca2cb1ebc3d68614a2bb151c3d6874ea2b7179c3d883e70fe544e606d85008acb150c2ec8564a23f150c2b251098bba148c25084d4914f18b436145618a861582338c671114d440e3d483890f8d1b9614c90208dc71b8c37286149ad716940b74d618da21f5a67bc32105e92f8e2f483dd17c305340d74bdd80fa0224898489f8b4a227a5cbc17f03352c860a58d6095bb062406981ac911b22cc44648598726216256bc5a10cf21e82561c941127d2aee2f0876b07721f52556c18b0bd2445c1bd8147029a0aba555c12f03312a9e2f0876b07a21f52550c5a90f8d2a7e1e09036953b1dac1dc892694b704b4093802a926724d449948dd91ba1f1c495893694b30a6416f48db91b624d44614a1d8b4a0cfc45a4a1b925623724b2c3e3029a445a493c5e10f4e1fe442c87d5121b24cc49a89429083236c49a884092171ec43b885e710020f6c3f648b5828205ba453c7710bce19ac30a87af0dc61faa44fc14502dd21ee2a1876522661852431c1450efa0c5242cc7f910a31e9c3e348158282445a3d1c59d0f39076e02081da8ebf166c2ed85628d63176421a85628caf01d442c892d10390fe634a86f0873b1ec41cdc77d0fd90db630d866086131dcc32b42f98c12183408d82b0855308ec36141f385d2192417c41d78c6a1b22068c1f31a721194684830901a20b2415483591a8903462328d09199a00e418480d103e6070c1b6834306d60d648fd8d2303ae02744268851125a24a4431882d1146089c34086850d0e359c6b4871f143a35148e486c5073617dc8af915a86db07cc3588d4523a61e8c426884f125a24bc42c8891073a348c1b6915b07f20b8c45343f98d6235148e987a3109a24b4427892f10b20e74691836d1ada22440f98aa307f10e7618480d103a2119468481c3046208cc01080a30c121a54159839d19c635a41718d1904f6015c0f5436d8612105c3588d4523a61e8c4288929120e2134496886308ca34240e18815238e1c9c6b58d6905561a1c3af81251a32338c181836d03292056666809d0612105c3588d4523a61e8c4288929105a1194684803901a2466a36dc0a70b9d1ac6184840f0db50fe669c910908120cba194c1d123850c261948a1b065207cc69c84651a120c241fc82c9074635121fcc32906120fdc1a183f8880b465c42843f98f4621441d1892910f63512184c3290686354c06881f31a7207442328d0903862f7c5f184051a460c2468c88b5237a24b442687a3059e0b441648cf71ad635148e0836506c6076c31586251aba359c025918b22710c2610284651a12359430f84051a460ca46a980d103e634e40e18be307f20c2418583ff155a2a8416482731a8a35a48e0836503b62144494882d0d621fb456183d3222e296a358c727052a03b48ee43f98686354c0f98d3903a2119468481c307f207ec3298d690d0e)))) (q (q (ReplayFast.packedGroup 6 0x1274273524d829649329abc2830d8d4d562bd857d22e54a162dd85b907c24a149a9c3e10fd94d463d486a70f914d3e25585cea4e349c40d2534d830a0e8c0cc44c38ba610ac261534b8b6224ea441c3c1043a3fd216fc55311060b7a9a4c2991f8d4d1e8b5882ca68b1abc3e45343910629627e3c3c1043a3f1a9a0c11302a148560079214a67f012499ec63d10314cee99b9339a6720f4c1e48a70a67329841e58adea66f4cd41e283d114c54cd61e683c1079e29f2999ca55153206dc50753318022008409a532f8096458a995c5d30aa54c6e528932b1529101614c89ee8743076420283a0a3134c6c9979189205d4cbe16082c51eb54c6e7c4931b21794cb653d8a33036e27c2995c1b714154ca64f58a6f036e28a2993c5e90bce0fd2992c42b0aa14c8e46d8850a6431d2c880531f8e92440298ec37b22860dda98dc2bd20b14c662ee819aa62f08b430a488d911a252a441c8e1110529661c68a58a30b1dac8c28944a62b115c2928496a627025419a8145225d1d7e0c292f0887b10f4099875ea623460c112530f8b4219e4247530d854e1d9a985c011012d46461999190a4a7165492953098da21f62983c0a300554c1627a853aa6071a5411a51998d1e4662938d27109d14c0621385cea5ff1ba427f52fd8eb6473a97dc64b22c94be61e4926ea5ef45943f552f58d121852979c8011025473e3d491ce91d723ac8fe842e905f004441752f18f620dea417c5dd105d4bbe33f87a0a5db0f7c8b287eca5d722fc42b52e98cf61e6a973c6ed0dd61852972c63708914b8e0c480dd03594b863c6816a919711842c844c38a9e232c26152df8f52239296ec76b0ae6251296dc2d11b7d4b666fb82d11b694b5e31d8444913b0d5444e893ca5ab129426d52d38f621fca968c45709fd4b3e0a28172a59b050c0b652cb8b561302964c08302864a8a963c09102d51d3e3b7874ea58b16941a0920d25794b0e2e584d8a58318ec22552bf88a248c295ec5a50cf64aee1a087a0a573036401552b78cf60d043cd52b58bba442425092b3889618dc26c51258a424492958c7ff0ee21e82957c341011e05aa956c14115ba2c8452d52ab8ee21faa954c2a70e9d4a9e3b587d4a54b19d430a52a38b4a0d040b852a18c7e458a94fc141228d4a762c78172a53705040b952998cf2125a94bc0dd01be296a94ac143243d4a4e22b8538a5231a24362528f87d206ba946c8d3128e1f62945c74d22014a2646d87c2a4cf499c4a3528781be451a942c58f035d4a0e0a69146a503012c0cb527f8baa04843ad8552a4fb172426d477f83ee1dfc32c527b8eea1e8221dc59b0eca10ec2b052798efa0fa43f9527780b2025a93ac3e724e71ec43f65251830a1ec4928527191a62122937c6d10fad49b624a926b8b161e82934c5ab0fa5499e46984e6a4cb062c0da52638086025a930c7b10b9d13ee89984fb0955497e22b8500a4bb129426a48e98cc223a447d525b808e111a92cc6350d85495e25185ce8293053c0a452558126168433f921689c7468427152538856154425f88cb9196237a928c7eb09da173a927c4e923421f5a23ac5d3085611d42a8491d82fe065a40dc81b123949360a3802a8fab1e9c3ea524b8d4e1c52924c65b0f3d491e31d8448a48b34bc15b8d08a48703040865241894213fa91fc6d309d148f60bf923b8bb6065a08ec147023948e632981faa46f44cc379400d801a23aa91ac77d0fd948ce3188448907307d441c5137809a44da918c49d09c548be2d587c8a41315848bcc04b089145d62508500a28b1b441e787d8898f131c2e7513d8cfe124a88ec7a71ac14446318844493ff21548bf80be92831dd43cf49358086011c2b1492f829e24b602f8590888311042b04149829200aa495c4bf09c624a646688c6923f012c8bc487b8ec621ea48dc5e92279244e0e7911c8ce31ffc3384911836e28ea481c1d1228923d618f911091e70b6490448f18a4a45d20edc62b03b512660e6849891df073c24c483f838a20fa219c623086510060e7840091671a2c4ff41eb838a07aa151c1c905450a860e482a0853f072414f41ef838a07ba0f6c1c503d908960e382248443071c1104227838e089a111c1c7044508a60e38228885f10842174431884210c20ecc1c303b1077e0e181de89cb177c27245538a7e154a2a7c53f0a9d155629f85548fab17843ea41a58bc606923ebc5e10fad1f4e2f087d28fb717843ed44eb8bbe13aa274c5df09d1138e2ef84e289cf177c27341dd8386077244ec8b31139221645988848b6323bc2d848e791de239a410c929104123a649788e8916f24bc45b48a1925e2282427c92f109d232e48d88ca90df246c437474392561d0a2b9c92b0ae522064958880919324d4464487f926a21fa436c93510d923964a088e4912b250444a4871928221c2454c8a9122523b64548902917f22a445f483591da20d2412c8ed1049224e4888892907b244441e45f5925a17d2404c92d101120ce49688328e87247c3a145f591e217d2475c8f50be923a647985f48b6323ac2d848e591d216c22b9c8e50ae5239e4738572a45b191c0f8c1c503e148ae1b592298466182411880210561489e3a4811905f60aba912c17f244705040d747d98bc21f628f8c5a523e147de2d191f6913f0ce444f475f8a861d7a092c1c702491ad60e786b49643) (q (ReplayFast.packedGroup 6 0x26b435589caa8bb421c7c082c9216d516e14c8ecaa8b306449ce54578c1617f4a2986c328ab108c21385dd0a5e135246ec75b11b9428646d855291bb23742a949aba14242dc25e8e0c92db1674597496792ce1a9c357896c92cf26ac3548966a8a71774a255451a756183c2fe8766a757176c9d5544f867e1dc44008570a89b1edc2e752f3867e1694979544b8846109c26d54499d963b8415b8eb6a88f1bc4283544592b206dc4ae49798da61b3c4bc543f8a6250faa21c423084a168c24a53a7946e44ba9d2d3a7274951060e9939d049641021b7c36f0b9d50ce3be9432a757167c9d5543f8846109404885a3092150f629492ff884e109497f530f88461094987543b8b3a50e62ed8562a86f16742b154358b4a15142128775286705142c85431867e35aaa17c14d063150b612c86c4a85316849774f478c2a3d1c4cf87fd138550660dc89609f8f0d641584f478c2a261430a87f5002e00a4012801f2852264c1588f47081e1064a16898b05320a0ca0c8fc712d550b61888775062a15f410287a0a0371dd43f84f4780520ac400b942b0df650b4209942f13160f7c4bb86f1138e1b4480d94311e8e0af48325431856e0ad47ab542f9326005c0148025003e0a64141941912d60e2c7e2821d12ed50b63fa833d083d50a64859428a0373ce480d82c9205550ae1418818a853271c3fb89c2a84f25840db8958a84b03542548500a8471ffc9555421a76e1b0434587eaa51317549448552a497146c925533b8abe112a1a9c7f915750d461a985af06a14a9633792a48f9b192c34886148f8b1f142d387cca66b028c9814c35836e277a572c5e70bd24cec5728c35266a0f1c5a1541f818a2bf261ac5e70bd22b9499a933b14ed300622584d497db30d45fa8bed04963002a0ec1d1039e0dfa8acc1c522b1506e9b98660a833073c11b860b0055325e0dc8a5c97ef16142c385890aee325c5fb541798be08fc60354158372287a659c24d1965504e038882110cd504633d8806986b30d412682491915503e42a882500e1503603a940b904a215261acc2d049e30d264bc24d192d50262c385e70aee501e40394058e6a1e7aa01c5e70e62201a9f7d3ef150d4fa61e58b3ea6231a141124b5d8bd229ac5ae83d3079229e25aec5e70bd22a1c1e38b5c96031b3c5804b0d8d0e09bc9884a6ba7d229aa57fc3d316b929a6a018b0c93cf17942f489e714d2031457f54038fee2c12a00c6830d654f861df83d115c129ae2f385e914d62bac1df8a6294d7179c2f483b1076629aa572c5e70bd24cec53593e115c94ffe3fc8b08a7fb03bc0298070a7f747bc9f153f9877e0ee41d98a70a7ef4d1c05a53f587a20f1453c53f38bce17a45738a6507962bd29f8c05527b94fbe1e18b5ca7db09c404f8224a7d71fec3fe8bcaa7d3179c2f483bd07760ebc53e53e780aa07c29f2c6450cc54f8e02b827b27b94f861e18aeaa7bf056c03853dd8c9207ba99dc5e70bd24cea9edc6fb276d4f6635c8614a7af015c32381eea7ab028c37b53d38cc623b443053d1807246d22b8c5a50f410bce16582cf1eb10bc6179857105e14f3e0af9340a2ef00ec2179177016d4f3601990fe80d301a40318500a7971a3c12c86b4a2db18949e3916d0d654f2634486530e3a13d437953c7807243fa9e2c075278722fc41353c18db21f5a9dfc58f0fd61fb4329830d03f54ef69de8edd1e860b0c80b53bda77a3b441678f32a77b0adc15c8eb2a7774eec16782b91e6d4eee7a282c320314ee6286851117314ede34486c08dcf1b9c22e84fea25b037489653b5891618c4023844a8987165426153b38c5a18d43cc53b1822a028401552f98f564be29d7c59f011204c40b653ad825e48ea9d5c12f0ac53f1e4c589931f8e25da9d4cf2f034638f29d3d3a71ea208fc70253a7848608f46da53a59fca375c1248f1ea73b4e949ce8dd3048236ba9cec24727394e967048f55047e3fa2820d0410486092479150419bb608f46dc5025a04a37a41279040a747091c8534da19b424e8c7f982431c294e8e122824f1ba936868498fe1048e380201ec03d008200e46d053a1937a269428889b0a73f383c11f8feea73b093478c539b87860f0452f539991c622141705397858a3c1a9cad075056e3d8a9c9cadb043a2c7a9c8c69504654e3e04580830055373e6e7938f048208fc6f5538f9e6e091c6d54dcf9f963c541268dce9d973b2c9c78f3b05a63aa29c7c2d1059e3b52765d01d1d960b6c795538d8fde1fc43bd9164a62b19f498a538b81be03740155389809201342b153878c0a182c37953858bf21bca597c5db0ac12abe59786a90d4e2aba597cb2f0d562ad29a6c5db26994e0e0c2819aa7030ab43a6874b0fd94dfe2dc85bb06f94df622b84f5092d446629d86b10a71246e88c937d036a246c2e5845f0a014df62c6814b0a024dee254802a8d63166c358419f8bb604cc0cf44e38db2114424e84e30fb5035e9b580d6a6f30e3c59c528b86fa4a2c1bb497da26225f206bc0d722774dac0d981b1029644ea9bbd1a70fe106560ca85bb033d4dd6331937391da215a9b8c5dd03314dbe2e484d2a6db062c0d84a378afa163424a4a2f946e0f0c517536b830e051c0d7536985820bd29b3d2eb085d04760c3811ca6cb051c8c7536382fe06629b0c66326bf01d49aec82512014d6e27a8538a6b3) (ReplayFast.packedGroup 6 0x1df41ef87f0ab2f172c0cb559580961242ac9c12f02d54a762bd929cab232344462957aab1f0f4c5785467a8ce1fb2439c87304fd563631b9162a83b0614a0e558ba2a2029c11a5589806618940ee55878c4a0762ac2c42b149d4cee025933aab0707d4035555d876e5572454c8a910c1491e2b19247223d4ad629192b4ab03213c0ee4b43877e2d0aabfc1d1039e0ddaabec1b914854986252818f24c155ee228850b08ed55e631b86350ac155a62888451019255a2abbc6370d8555d61f587ecaae70f1c57a4c018c021b0a5eec5dd243205ac5ee85cb011217fc6005571830a55c25eecbdd24310de63478378aae30e8c98c556f8baa237290ec5dd0b964874898556d8b96066aab5c60d0d8555a61e386d324e148fe228923eaaaf0e5caab5567871e1f22a8fc5d52a3d2aa60328aa8a92b4734a4a55658e621b1aab1c5a30a5a125aab0c27504512db601981dc96c32d845b68b66a5674acc26a555f87e20c52aaec3bb15bd556e250852309b1556631581deaaaf1aa43e2555580c6038295fc50b257d554e0c28aaaaaa306e4529554fa42a498aaa6c38516e14b369d6859f025e4eac0c18181088600ac8de92ccaa971aa48e85549886a124a520c1852631275e1d486bd09b127564ea85150a3a29024eac9d50a22275aaa3c4f10b21169e35780b10b4e4d12aa2c5d70f9216ac25f554387264742aa0d3ab273204bc023816aa7d30f449f4553f960a1ba457e553d88562d420b8c93502e154ee3be83e525a554ce31b8444a8f3168c097843d28f24eac2119532aa730e940ca553788ae149ca425535a39a1252a99d13127594d162eb8395268954c62eb91029de740dc77982c31ec554be42e882caa5b1a64255552ba13212f4702552985f61642a93c5f70de5473621291cca92f0e54a4b55258a36206aa91c82b103d2db62158b6caa431df43f5551f824223728a8d151122554761df83b716ad546e8ac80550cad54162dc9504aa330efc1dd8b08aa2f14e4247551587760edc571551383722c9a965c50d01924b2aa88c6f729c2543e0c185ceaa1b54345ac83bf16e554361d883cb1721542e0dc8a2caa132d64a83c1b9146554162e6819caa070f1c578550183722942a7fc1b914a953f683382d51e9153ee44e91cea9f307ec22e86530a0d53462fb94d0a89b183c3058427289953de21384a914b5511e30284250c16109ca2354f5828a0c62a79c2590d8d53c602c80e0a9df30fc60e82c318e14a8602692a0a9db111c0258194a9d71a3c11c54e9809252e2a73c5f90bf61edaa72c1170561509ea13895ca9c7117c2c854e1815208e2a6fc68f046d53761d386c6a9b7536c1e583c316ad536e5b983d1168152f667c94bca9b352a452954d78af615f418b5469a8d224e2919c483246553560c287b106f9534e31b868d0d81534630086c0a99f012409a54cd8f522372a65c7470f6d532606284e499f3055c0ad8cf8a98f098c36353bba7763b7c75a82b71da5531618383050b21530e3d487a716e553062bb85ce8acf18d431b8566a97f17ec30486c0a97b3b7c0aa8d3aa5bf178c96f54bba4020dfaa5cc63910314ae606a92b8a96f08ac1be54b58d5e0e5c3e254b3836e2792a58d4b107960f4c57454b196e60f1c58454af88be141aa56c5db0b9d52ae10e8a24a95306dc50654a792622b0c8d954a585aa3ddaa51c21d1fdd13762bd84dc89831abc05884c0a3ef4ab48fb54a181b6451aa4fc3e101b606c2949c4952526124aa4ec637265d509622b9424a937140c28384570a7952662f387b122a20df2a4bc6af0f8951de2cf947686af08741ab54958102125aa38c185074a066a5a1c3b707622d0a9fcd3f928e229f28e8c40b23a21f1240dc6d32596206c38a52cb8da64d6277cc00f002203822a6d0e71df2153486945a78b4e4b2aa49c12b026600aa55ac38507120e1c55a4b758d561abc5ba54918306066aa47c4250a8a16429ccd3ab0b3e491ca3b52958afa4a52995d399265548362bd920ca91b16e42e68196a917060c25480aaa91307440e68316a90f16042a382b1062d51c61d89470a90b125c24894838c62458aa40ca0903762a4aa3fc9eb037629baa3ec51b0a1a281203dc943112e0d5203cc079000201ea8d0c7d923424d6296fc17d25bd4ebe9d59477275e491aa3dc145011e0cd40b95479828602140b65477825e45eaa3ac52724bd1dde3be8777055d51ce367850d0e294c962e99324a8e30eb41d98a76a85b285c0dd89d8a2db09348b653518bae4d429fac0a3046113ee2db84fa88eb165423a53f38d1e50b29f0c3b927e94ce61e993e096bb2d749f951458ed6451299bc14703590bce16982f2a23b4ce43e793368e871fdc88e45418a821d0a488c1bb122151862f39460a67718ec99d43538f4e0d4a9dfc067277d4f3e02d93cea25b12a4896525d8bba4972947c14d251d49fe2cb927e91e3179c47841db8386076a24cc259093151be12c88ee886700ec219546d8e96182430186f30e9a1fcaa35c141231d4dee282850308be4deaa34c9190e31519e3bd877722ca1b8c3f751b18a8646c2a32c5cf09f7029427d492b893a24aaa31c18b035951862a284250b4a517e3b88590a8bb0e249a84971875e0eb44b849cba0c637c425e905c935b165c4db496fa8ba25bc16682d71e8925be83190b705a23d524b3c96712de))) (q (ReplayFast.packedGroup 6 0x4286583968d0f525a545128771081e53f458185d50826105c2b88d010ea20a0c1479685042e2a945828af702d61aa42ca811f21421f2ab4ac3e12966299ab48c7230ce15a361c68adaa9fb04bc0ca4ee18fee2c1a479cee111e653f2795c2d71e553406680968985062a9269ec2c12039340620b84130f362b6c2078d3d041e5a24b48968d1a025a4eb4982bb05a23cb2b49cf3f058a404ab46c40f08265a3476c56918826103c56d96891dd64074680cd012d1d5a2617988f320cd52ce14694b29a7b0e5c5834d0195b61d24209874b082e00fc512879b2d12083c20984170e961d243d18b03007e2894090879d0b422bdc2078ee1022e04d4021828d13ca01bc69e8d0105ae34dab47c11722020f5c158568d882e104cb448a252d1705ac90682170ae15a261908ae3051a0f744f281b714cd52de015818d296d5a1e1ef877d10c6448c3f6527188a2144c0629270ad0b16941a092ee8ec30cac3b0964cad07567c33251ef80664f9c8f790fead0306141b49150acff0d8415854638c4a09349e350d3a1a63dc43118f64a1a718ac31290d2a4cf0504a3147d38db2031c93387d2acfb2454918c8cd158648c42b787d2acf70ccc3ba8314acf3051418a567787b2107a326c5f70c9a59d63b3879eac3f250c44b8356a2e70f840a09223036645cc2bd961eace70aac44f407b853201ec8f943578f520e3c1ab5671881e106c20c9074a4df1e9c937566f87361734947566d8ade13aa92bd2570c2919c633887ad284559ae49f92a6913b1ea444e87c6a9f71ea414c838d29f559a61a083d4accf0e4c18f840aaccb0f8c9125663829a4432b30c143010a44bab2fc6bb0c29597649a9246acb718b43cd5659829a06ba475c42111d5595e3d883a886db1c241b65655a34620fab29c7710fe159463f286f4ac9f2e345c887f7171d4fee318844aa73b12d4235842ea08321dcb26502d813a089e34282269eb34fec0ee4ed596ee144c5c14ecd82ca0652754cea9205a3b3416b82bd1da93aa675490411eb20b1c7965041857e0b6479d4ea99d523ab41608eb69d9b40b476682c51dd540b616d82d5058640b26d4d39d2082093c1228da8ac9b1d04151540b806a502c03a564b8c3e0772b24c1ef000e0892b23c5cd036959163fc95c6ac87168c8e6802b010a1242a66c5d529995906353881aa43719a490d53af8b3e51e496693aea69b04bc9a6563f85ee281ab1ec4b502022802b1dd63b059e0b0c80f563b9dc60adc76b41238222048ab1cd47f164d58de56081bd13bd58d6b159633a52614f2202c9f1080a27aab18d42d147558be6a78471214558b622c8494ac57168429e44a7894e141ab14c01b00420392b13ca07154604640b65625897a45b2a05d40b03b5588e0518238a78718742388079278610bab10c14122d1587e0b9816f2763016402193b09f3b3e747c582431b8558763a482aca437486c5ae561b82fa04ec1e181a4ac33014c01780ef00e9585e30c864708e61c2c33156158c3a456421788b710b5574634b8236a03b574479d902d05924072ae8d5d11eb20adc83355d1856a0af47a455b182d605cc09685830b12050cad8542b83965744a1553018bd205fc9805613ab8a31bab08c12d032949a64668ac324d1583e19891c8ac1b48949b1840d11693ac627f850308be038201fc5a50f3900f6a1b8766806f00f401b8d93007e36ca01bc03700763ac2755ceab058e3d22b05c17f0361582634b8232ac0f1d1ca738766ac0b3c1c84582cf1f11580e2a185470ecd4c261de9308ac0305fc1d1819aabff1df43f9526989d2139c2b79268abfb0e743be82390d2e1faaafdc7b10fd557e60c289fcabef00bc30c84bd2beb11c4217416980c201942c881690b3a4852af9ca07055a006c30181fa9dc33b6477082d71d5557c619f8570abdf1c84af6c21723e157ae3b887ff257957a62ea95e78eb6579646e856b124d1a6634c8234a9c3080c0b95489828a1dd419c9488a9a719cc3369164a8bb4a943d053f980c24d02220c7650b3a11025a1cb4327f14aa63fe945c89f7172c27d47798ef24aa2992c4c929a52d762ca932494d729ac5ae5337830e4cda8e2c69929c10ca6181836b0652471411c52518bca4942271c50b09c525f60cf897ca5db1df49764aadaafe2ab2a2ec5d728b955deabb84d4abc7128c34d55e18e921d9a935c57924d5577e32983f8abbb4ed4023844b0c761e7a9b8c185074a4dc25a3c32506422d1a69cd2451a71576e2a48134abb318f43b355d78ee61e82aeac75b2aad574e01480170269574600b8614ab9f18cc88255b98abe56e2ae6c3590631572e31a8766ab931f0c16687c8ab8f1e9c3e455c58a92151c15754a5a94a42b2ae1c7ff0ee219ec3cc55c18ffe0e72adfc45d0a0156f689986f0a95f1284a5755bb8b3a1592adcd25909b556de1e993c0a84b149ca1255b581de356aad9c3c7167d02ae25280aaa603151498055b1a262173aad7c6510de556b626d84d7094214eaad5cf291f06091c6df555f828a0cd4aaf4b5b87162d6aad4c63b09b5569e2508502aacf1ea435495668a43128429084d88627179418951258886158a373c5e50942148437391250d761adc8ca55a58d9a1c52ad1c58b00d54f169e2842eab43198c217959f916e23ea90ed21d03395676250851f25a1566e2f286e7232b185489f9194ab33) (q (ReplayFast.packedGroup 6 0x1fd47e28885066e1dc49399381067a0ea45608341154a5c0455a8393143e2adc7ca8acd076a1d6c84a4ab595722afc1da8ab50dc95c067e288850fea2a943b892730b3a570c1a08a1f1f2a2b427e2d7032e01325e36c87d2910b2b4419e8ac1063a2a9419b83412e06287c3fa87fd159e2acc55b8c972b8615f42ce8acd02421d6c93f81b911c62974442919b14b22af264bc33d15823e541f38c969f2b1d4419e8ac115660e4c19b8ab712d225ac18e83a9157a0a647ca8acd02424d0c93f4f95866e1d943b186e3055a4aac81596091f8a09bc1008f94ae072b443fc8ad2ae030cf456056ff8c5a1c6c361564d85765932b7ec35905595bee1368057108a5be6065883510bd568630e84690e0a5682b79c6890e3e4962362c6890e3e1b12050c1a901423ac675880e6addf1c2c2398666ac87191433188f919f609bc8ac53d3964e1fe459d53998c8e11c401a86232c2a456435593d2a5d70154916480b8c8e202a94cd4e5175a065a946c6090c6a0ea43b385db030a25ca936c58b0f3149a601784b72be947763b782ae964b082c3cd4557ab3e199a01ed105267a1d9c01e855727112c76231809692ff023c175491fa732111a475c5a124d9235e2d08775066e4bba43ac62b08624bac0ed4837a4c6065a3e9d6ef16b919c60de8551820628a224fd24d0b210bb6198877d06310bae2d291dc820748940a0914707560304b7996f1130a260459892ad15b627ac0818b27232e51ac8b48b17163e2cec3b587ab0db21f6c4a388d3067a5abc595828188a2144c274410382060a0459c87fd05d50a060818b3b0ff22ce2081d6f1130a260495689eb0282451c093812d15b604bc59a96f3166248941d5817f05022cac08185090a2a143c59b8b2d0bba590c21b82ed16761b6424f8019123e066c59c869d070617543d387c9121a1f5a24fc5a3130203948e6805925310bb6b78898513020a045958103255a27acb798b310a2a2cdc0979225102a484458f8aa3093e22b44998b390b462cd44c089850756175417691030fca1d44592449f82820a045958875102a2c7c91283ab0816114e1c48b3882072ce4b798b310ce2114c2b7856905025bc44c28981255a27ac0a0914715b604bc59a897f023e03042ea88d716761b643d392690fa620dc46c849d093e15442a986270ea623ac01d80350205235eb78812f166a17542b48281165605041fb811f244a0eac40a8b1f07121ea443a840b115a19a44998771163a1d44b344875863a5aba338c28116565bc40a0914715b604bc59a96f31662030491283ab251a2c7c33884e9119e235c49988b1167217541c487a92206102c9278751063a5b9459d4671a44a0eac0a0914701825bcc59896f115b64a3458f8281165604bc36686d90da62cec59b8b3905db168c59a8981130a17541c482ed126619c488142ed915a102c18e867f25610a06b78898513024ab44f58141228e2b6c0978b350a7e5bcc59880c1244a0eac22885950a264a3458f8b3907121ea49278b3b24222c5c14086d305d757ac59b42818bbe13a446888d7116221d4205828105d60bb42b9524f8db2493a946c81512ca2cec58b86d90ed64a34274546182825182260c49d098159b62d5966cac87049c096925d2c8547761a08172964b1dc48ee46718ea219c258ec5530f8e2c941c48b1c8ce316943b887ff0ce21e62b78c1412de15bde0bf9218adeb176c097859f2c195bce4c289810282451c06e928714b65bc61a08d6aa54701b495156ef91b2233495f56ed8ee249cab75d2a50f315ba63b89274adcf19fcb6456e58ee20f52b71c6d90fb55b862e681ac91bb17542ca88dc89571a4c255534b8f5214fc9a592fcadbf296c0cb56dd8b421e82b6dc6310f315b662fb864b0ece1e62b6bc5a124155b5609f8d6aada74a540b956d18bba05fc9568196ad9f4b34a3c9398ad9b4a7401f56cb87921b643d587daad93168424b56c789ea1bd2b62c5dd28e15b0e2ee956d09b55b069bf9382ad7f07440e68310abeb1874afa56bd83161ec41f3837c8017002c00382e705465aee2f981f0ad7303ec9ef56b781f602d2b24c6490d0e09bcb2445f199f6460c42285f1107d5ad67f38fa704da39da405c80b03dd437e7448e8c9aef35dc879847121bd3a2667184711d113fde7fb84711a453d962388f64a1fb00d487e56b3a1763fbc1378fac8ec30aec3b05407a80e1e8ab58c775067216948f8879d0c5e5782b57c095225d4a1e0a19286ad5b0adc82856aba68e02f2365c6cb04495aa60b6821302dd5a9e0a088b5042605b2b52c54705615a8e10b816aad430f0ca7d569f828206b2b4ec75b29f55a6e0968196ad3306140cb555d8d4e4742538c0a501c927fe12689ff28c52986aae969914e20ebc5305699875a0ed4531569788e245daa19c5e728655a560a1892caabb0ec4aae568d897a45da600c5f718012db63148b6c95c32b9c53283c315c12b7e1a7826b05de2b7aad7c591226656bab44c14502820faaaf7c739052952ce1ce960927221faa850c59d08953406680910f214a1bf48534d01a15242c438590b487bb5a241ee8ae907ae2b8c1ed8b091a021d441d5828f160a2c1c3fb92a7128624ccaab8ada87bb105c8508ae307ba57bc53394b31449428658390a1081e0652850c3431a020aac56d90a11612103c20b838d053240bc3fb828f1609) (ReplayFast.packedGroup 6 0x54630585fd0d921dc440085e70846005c30780290c26181437989672b321fc41f081510b3a168409a8767274214cc874854d1e8e26e24a8d455270e200495594570b9a0e9c98c48c7897e231c4cf494f8bae270a463c977051a253c4638950929f038ca2248c7a32e038c4a783c9136225543b596cb128a222c67b895289cb399473782e71cad1046a208da881c7177c19f83430052183c07182e3056613942d28423002e182c2fe93ab12f20e9c40c876725e61edc4638963082225c4a2d898488230d0c014860f05c60acc2c3879d0822261414c8c66918f050446349798c1618142ef80e312f20cfc1a180290c1e0b8c15985fd130a0a64a158c0fa03a279c795969293cf4074166969292f3108ca28496387860f144b14971884e151441dc1911075231e012801f2e55177e25f899e81c712fc4cf84e50b4a0d0c4d8860b0a8a10940128605003e262ca1994350eea5ca42ef80e304721be44b8853b2742231a4b8c0950cfe510a463cca9181e314c4bc827513cd177e40292bc8ac72004b2944e5897e0a344cf44bf92e2258427289b10bbe108c4ae8563093a270c0dd8959243626f4a1f89a50a163e3c25f93ab136d12fe2eb853f0856165496f88c711b212fc3dc854e9f1f175c0be842327563e3c4db521b8bae108c954893127564b7c29f89b69f1f4d2c4c2456392e225844d48563137a515452cc1bb12b1158e21184e512ba4eac4db897112c205f41d883430c16183c30986050bfa3d1c52c898b130a158c4e14a598b4a0fdc307854500521094a1987750562557a4b8c4e512ba17a41a194610a8a05fc4b889a90bba51324b8c5e9286a51844c58985070a108c9d589b7138e174c4e188cf8eb62a722b1c5d52d3913964d89419084613944e189b70f520e242ce896d0bb65ca43a88563130a25c44c5811f064a0a6447a8977027221f44438895119a0bd4178835506a215bc13685ad04de13aa272c9c30c1e184c2fe8a590c1618144d894191e8e26f40bf83430846009400f87f9138e08e4908897703f606f44ac94551352139429889a489cb1274228850b085648c436694230b72486c46784e504ea09ec7c752318856165c3e992bf02aa564252cd41914b2271c4d88a590c1e0d0c30589c30f6e4c042ed89ad0bba17441c487a9076626dc4d4853f246226f496e898b029a5ca42d089a508a2142c4bb91470182493a96ec5df25ba11440de89a512b214c6298930ea5bb04e496e91f294b306e44b08a5913861ea4b96898494b329644db4aa185320eb480a4a598bce1dc42ce97272e5e047c21184270a8a05fc4b685db0b9e1d443d289c313160e2419183ad130a296414c887d1102225449b8aa106a95cbe2119438ae5b165c1c9951ea89306141f74f499d96512415c82c31e915cae0729146ae531dd4b93c5e9029a523ab92c5c50b7e1642b91cdad1ba209046fd4b8796120ebc5b94af5970e1b4c57a57219fb60d3c80c571f92e6229a5b6c2d116d95c76080847300f1481689785a324095c6631e95e084b7096c99e57178d8e1a2436185f70c6e4424379557b8b2a21045ae4ed9a4e6065a460c45108561274abd88c109c934de0bf931899e734dc76c815b19e534de0ab81551a6d4c7698e82350c120aba446c3c50ed622348f957158eea19ec19b87a089e313c437a570387be1df4199880129a61fb2446c88d19ef04e414c8cf6ad6f04bc91e52cf86624b3a919c04b246559162d09314abeb16748bd5429812a0baa918c50d0d4e1e9cb2286cf246224c29c4c14107da06ba9a1c6a721ed4bb60dd8ac0a0370fa480d52d98d12549c9485173a7124cf2711d2d91c4505d60ba8380a22b0294a7848898276222255ac5d52e2923460a181728cd71dcc33587a0918b047c0ca447988f22b4cb818ac115a21fdc1478ace910b221c88a47bd81365ada23cc47915a1166601a95f482a3007c0148151291d11e63b887bd110a1fd44b4896b143e11e43d1879b159a19d433d866f156a2b0448592ed157a2adc55984e98eb6048493f8321268511e63de8a1f0ee222143fa917313be11e40379429158d11e623c87bd143e45cc4ef9717037a2b044b589690ee222143fa97190fda1ebc3d684e915964b9c31787a126aa5c4a274c771110a1fd426f81b70de6297432593550f4111e6b8b86cd22e6277c3de8a1f154a1dc444287f515ae1ba45638acb0b322acc22880c70a2613a446788d10cd2231493f8479159a196cb8dc59d0f415c5e3de8a1f22e6277c3fa9653037a5c5c50f5719956a5c5e56083e12e2706dc52e54d38ee21684a6987a0a4e31d9c2ce866f0f4145ce1468ac105222ad23dec7f512d625a43b88885007e15c4317866f22ca4aac3669685158e5c4c55a8ac122e6297497d83df156e04ec4858abd02fa2b3c1d5865b0ea22a94146821713be05ac061851d24e2047cb0d8acb108e2124973866912321d8c3898acd0f7a5c562ca8552ae271dc444287f50ae225ac4b49690ae231774b87c52d09b14bee3b8965325f61fb2b86c5cd035d5c2e08f948cae13171495557078b9a5c162dc819aae03010c09a52738096111a8ddd2330f313f1699d84d691130a640be838d11113e560d981b10b1e17349a9484190820572372c3ad0dc92afe3b5813b076e0e143d58ab9853246ea442c33d15822ad44428ab2956b2b443fe8ace910b))))) (q (q (q (ReplayFast.packedGroup 6 0xba40f6800110b6213c150862b0c4a18a430f8c4f18ae316c62a8bef27a208ec3968b530d8e4fa42668c590f1231443838c5c8543000442d884f0b020c742c181e7063207b40f5c1dd00722fba000c581063a160c0f3831903da3134174854303d621dc4268001245a07c462a85eb03ba01040198c4f276a2f4a000c543000201540ee964b17a618ac62a93b5189d07b615b95c5188907ae62681f318b20ba42c0831d0b06079c18c85c70b8a170c2da81eb03da4f9c13b8bd3181604147a491c317de314407f89e883d70a846248c4d05d2160418e858303ce0c642e385c50b8616d42f99591188a0a8c8ce800903d60f241d783c72b32106c3f68f4914ed56662e38583035e29caac8c581063a160c0f383192b890a8662682e90b020c742c181e70632171c2e285470a920e0c164837d056631141a2829f05420024b5d54c18aea5302a07c033059e0564a0781dcab03177426c48a9905602da36fc8a90dbd55a62709565a7c6217c41a80cea6eb1914019847326ea43faa96c2d12d595496a26879eaa43165c94455118e7214f2a59c4bd193552b631a9602a93317dc2fc86f0a90f12e464f545b8a8652b2a2bc01f004a03828dbc595236d40762ee92b29dd72e6428d89fa9d6f3adc70d90d70972437227cc5e50afe13e42e74eb79d6e43a425b8e2e9d6f12d425e8e249717028c07048f387d654841f842f391e63adc1798ead05a23baa5bccb7908562e2a607cc0f2d264072a2ac01b0042038269ecec91a5205647ef4c0f9a7a303a152c6f107f20a92a29d5ad0a793ade47982f305920b3475b54518c9247ba972c46325c9448689083ea8dc31a1c13786e0a89b1dd43b883f28dc34fc4370822486df0dc41b7544781fa01d2a22ce0b1eae093485a5443860657ca978c18b25e1510622292d72db550fe2388430a87b1ca49ad4ae194c22b82a1bc0352c294f0e01a93c2a4cf010493353fd805e4ff2260c5d709813e561f08f94957f0c7c55f4875808221d2176c14505d950ce3be94b2a8570e8cb3b539d8c464e72984c7fb26114bf62a492fc905f0094417519984ba46629f4c6892dfd4e861329564a70f0bdcb7e50fd80da43f29b3d447005113ee2e184fa86f3097c1bc5353815254b234cc0a90d3111062ec8440a5ff4bfc014534ba87a00a20fcd6bf03f14d0e34a95109037143440d5327818e5492987c18f29314bf62c19486a4a7174c929482f804620ba977c5d525f91d861df93e8800b186c3b0832b000a56044485161a64e07ec0339160a4e317dc301877324e14b76b8d87668ef31ecc3bc52bf82b201da937c5dd0bb6458a933c62b26ce076a918c1170ab2012c09a521ba4364d1ca31521b807212e407980b8a2b71f94b63411b86c6046c8b8512585860b1c7c44f8f8bb244927a4c5e90b9e160c0d74f2b8c1217e43b34ecb93b2294428d8a469cdf073c0088025014644ea0c4d3f5046206240d843a7874e4fd47374eab93b214645214e859f063c1416190529ce318949e644c18a1e1302737c40f2c1526c64198828935b118c23049938ffa0ef49374985867e169494d49558bb256e2467d0e521d21bf487547d9abf20652377c545289913962118425091e041c24a44e38db20ef43ec4415a2b6163c8cd40e38baa233a014c4e301c626c4012801f132600a44e3841507ca25dc075896113160324485899f0f62179c2138545030a173c2ed89b71386183c2fe81b912ba26143b3831f0eb60d04738441581c6264c01489c70ee2182c30296ed25a61ffc37940298052182c3e786051cde1bbc27284e312c226c4012801f12ee03ac06489ac8053183c30985fd0c16181473789bd1e8e1f3c37784e512aa267c271896101c6264c4d88025003e0f5c4bb80eb01923a8420a80289cdf25544dcc28f133d26b61e98e8489cb26c436c89768053183c0148605003e262c15784e492ab138c4b089b1138626141df8423135a26dc9d58954935b1e9c3fc85d50eb621644988ac3278225da467c393119d138e07184e3132626e44d6895c9373138c4ac81bd1371319e0588e1e9373267c071899307b2062c2718025003e03940d844e381c626c4305860509c6264c4cf818b28d60f644858be312ba271c4c589770df21b641e7833d20e20c844c244e39362038c63389b90f9e182c302899312ca262c4bb86f90ed60ee436c84ad0f9e0fdc30585fd13861fe43d384e3134a14c44de86c1100e4d0a4dcc993137226a2633c0e3138e319c4c94e578ee21ffcafd4da98b421252654c5d9286d319e3b88c53270e456a629c7710ffe49d24dcc60b0bfa5154a2996c50d8526b6012801f01ca499a4bcc1350329258e198968692ab06e44ae49539f0638bc11f900c92a30eac91247f182fa55a225fc14d03650e6e1f4839b029a591a071c7f10ee212fc4cf880101c6177e2d0833d25dd054633f849481c7054407687f10ee212fc4cf89b101c6177c1f0880126a617344a8898b12ba005c012801f012e269403780e512ee031c1e08ce092a3009400f814d01ca06d2463d19716a513960fd84e48fe3038c0a880ed0686182c30789c30f6e26143f885d12602509a3f8c0e312ba12fc4cf815101da509c1c69301232e176c4c589b7135a0c8414c875b02420b7a2efc0ed284d05464ac85df118e271c144895101c60a4c0a8454d9e923b2c15d82c51d55) (ReplayFast.packedGroup 6 0x1b4c57b4b9da79600042a184710856328c4d982050656310c653826f16052e6e5d2842b17812036a47859105222b1408485c30b6a135408284910b8e152414693b717362f6c2398c9d101a26d42858517177226ec19584fe901b04145ed8473193a04242e185b509aa2ec49dc8b7b134e2eac27f80db15f20cac5458c9f07761c34649880d19412e6e08481050b8616d426a84b708d611a45f28bb10212170c2da84d5020a4ee45bd89a7175613fc06d8af906562a2c5f383bb0e1a2f644068be8958b04242e185b509aa041424885c70a922ff45e78bfb08d64edc14486c717fe12d45cd8ac50d522e729dbcba513462ddc9dc8b9f01b64ae454481b92d36290a9cdcbb50ff22eca988c23f18654c162f385e50de94bf6017951aa5eb580c3cc447d8c6211f485085908d271a4c26c52bf95e22c143fe8b06a567296c0ca527394b605aa8ffc5dd242546f62ce8590a33b176490942ff85fe1642406c723082e20328c9c0612325288e0ad8a22a2c3389407d8d6ca2bf16842484ad5a002387c11f8f708caf01548ac84730062195a133c63904ce4412536d39b15aa29b2838c2f329ca303a820cd4d1a9e1ee46a4487588e221d27e3d0971f8e40ba371c7ad0f5e1b8c9bb4ad587860f1c56a4fc7869e3fba62ed4891311084608f816b2c76084462dcf4b05723cf262cc6a71719314614c8b4487bf167462887650f310bb61ef82ec953f0a6454f4c57a0de1bf48384c558afa313c8ed4c518c6218bc2b049638b9a16e42ce87a30f42192c43d4863859e3cba176c33105da258c4318117040605aa588c3af076a2c42184c30922c1313e31787a0989b18f48b24c49a37a05b2623c59705bd311613682751f553106abb86c6984322544554c158a925a92605c6a728d24aa24dac9b5296632925f7c48524b52f4e820884c93d3170c2a185b5254223fc24184d8938347fc98842a18c860a824dac4b7290d260e38e93b6912718a40ef47538b0615d40b94001800230842a385490ea62f4c449826117de31240fe820b050a3104623898305624bf462282b505ce03ec4f449838ea62f4c0008c2103fa310402a820f18aa224c5f7802f04c6315c13085c70b8a151c2a1854906fe03ec15782e3245a216c42f88b7104a57dc03a8c4f08c623fa449c75317a600046108893267e305401881fd0416083c6208c4718aa01543238983189e11c495f881d19f607c417182e703ca31124c1c001226e3082449c001184216042ba883d8416083c3cf47538002083461046a18c7a1e7a34fc0472b1917ce30f832f8c8e198a000c001188e0cbc2f981e6865f0004623821518aa0cbc34f8bd2865f2f4c019875310aa20948bf832f04760004623889318a220f462c86a10e52118c5f78983095a02e404d8c0b02124c124c1cbd308e2313c231854324e6079a41ec001188e2f4c019861f0ea62154412885711da224c62886450d4220f462b86fd0cc1224e23986a180ea0154350483d8a86118c2388c4f099a54ca3a9c32f0476000462390ff0c52187c62d878f18a91a7e07d8bee8657192c19545f38a8615241b6c1652e010cbe0008c470be61e5462a89b5065e18a40e1854306da1cc4363869f0ea620f431b84cd0d863144340868911d21c1462c483d8002311c2f98795189e31541978001188e151c2a4857f0aea084c19b8bd3092a0abc2388b2b058a31123a9c5430ea62f0c3ab8b388d3f224c4e0436d8002311c2f9879518aa26d41978c5706da1d4c34f8983107926d632386a18402310234fc69f0d061a8462c8727159d1d4e2a187550ea62cd24c1c32f0c52070c2a185f5112726d43ad8982907b2134a318bee86db315c1b68ad08be70cbc3a88001188e16042ba82150f3115162389436865f316ca56832f18ae0db61268bee865f316c0008c4708f21e3462e432b8a8e151431692f4864f1c7c151c6890de50a7e39b87a083db1ce427f41eb82b64ff20f3c5c70b6a065a004c893065d0006004800118820c742c08575040a1e7a004cbef007200240008c41295a315c312824d03be21548fe82052c06315431d8c4f040657dc5e940098a8e0b2416782d1056e312460a8c5b188a3f1ca728c4d295a315c5f7824d074a0e8c1ff8ac080030c740f3800100120b2415b81ed25fa31241ac8c448013150c0f58855104a002431586290c3e313c62d8c55276a2fbc5e9803900aa03ec03a807108c6056499d8c1480132fbc00081eb109a33ec43b836d189e01048af8853107a224c00483830247171c2da819a8013079c18e85810b0631247e38317188a0b9c15185f303e2002414f8343064e30540ab8122864f150c2a48043026a054c081832707ee0faa151c2e70a8615241518111182a010c09a815306553f1e2a385491f8d457e0f5836d189e010442a8825288e2f4a53bc5c30a8616d48ce436d90aa20945f792b310ae23b4000854314ee56445e993b5090a496c62a92c1089613343238c5b0bee17e462b836d0cc2317437d86fd22be3162ac8c039288f0154b5c52b3808e012c5e98c1500aa03eca074a7797de00e46288a77008e012c5e98c1500aa03f4a074a7798a22fbc42b88ed10aa20942e185430b6a29dc62a86470cca118c8ced2b3088d29de2a193b527f62f4c2318055288d0a86231866483d707ac30b86292c06316a000c1e7063a16042c18319189a)) (q (ReplayFast.packedGroup 6 0x862984d309077a24fab20c50d2c8122261e1888880f71eac03d537bab664dea5cec6191739270612089c0a87f1874a1f4ae181362b82a1ec1092879279e18e89e6ac9f4facb27572d8f625cb2bb1c033235910be25e842e98ab163c62a539d806a4e72417c019105d16f62cf976289f716f427d56818212470a55cc3c315711936301864cac831ff4b2048898f522222b36c3a52d0101ee1e2807a970f59b45c3403d8c7a00f2b7dc09f2df502862e580a0aa3f165ca8f576da39a125a0c7c18f094a46524f1c3ad076a278a0d9c4fd03655aee36c96baaed70474624576989e61642624c14115ba3122ae4c425084e5722bb3c325162d5d9601485292b65482634d95e30b6e482488f576382623e3abb0c45722bd5d7e5e287f917855d7639490acaeb71ba4a1157598a8611042ec9257a27e495aaa4c52b2a91501e3ba859d066e501ababcbb10ffa2ecabaac41108f15d4e2808028aea31ff459c574f96de1ff45b855498cf25522ba6c9730d855d2e2be81ac9183165428588c0ae9310ac85156cb877a0efc5334885828217a497196cb110a00aaba3c5c309b55d162e381b4ae87199c9ae8078ae8315f42c78798acdb0ef41d98ae889c70ef436c84e32cda4f02b9fcb570ff22d52b9ec3bd0ff6451418f893eacf31dd4b3c573b803207eab9cc14300fa05ca442c8852d2949269248718ae6f4c842c85733a646154a9f5d3eb2e655cd63ba814506725ac418a5733978e1fe45e451d38dd2474ab98c5ab06a94f6635f93d888eb11442858474a47f144491f542f8efa0fa4a17425f84be23bab86c57b0afa5c32b97c3e7224d499693a83e70b1e4992b96c3e703160e02465c01b027e232aad0c6452b415ca6514831f14595c36b8687ecae03180cb8049eda2ca4aaa4f0c9ed075e2782442c5c7035921f614c88f505be21f42b6856b11095c9e7d387091f515c8e08584d698430c7c610571b8b421e62b80c6090de55bfe0a69116adfb194432985910f2e0c62b6fc47326c15b7654b87fd15295b6e5a987fd16a91c463538710ad974b8c06f802aad77031c140522f87ce4db2273c715122a245c4668933245e139ab5cc5a3012254dab56c90d25f15a963558ad08c0f181c30686f2ad3b1dc4b49d3b328415a1ea4d8538a94f1e6c3b78766a8cf529c42846e38dc6519ab3bd609255530861d6838505323084205565f900a58c2610cc2106a9597619c8775007d591e02384daac7716e42e484d4ac6319ec8f8561580da1c8291fc0c9247d581635b965e8d4318cc35055c98a0e00a29b4c7710fe52efe1e5817d0f560e3403d4b0f837a2822580cb01161e3d4c1278db6961f092c1268e069603389c7bc8249215d2a9e3d3876b02760f445538943128a24cc44587c30f9257249b44a7194e22efc3698b0e94e31b4458044f980ca15fc2e784f914e157ce00a801d0b4a168404b50159c1e42e41238fee9a77091c69d4edb9db63d04161901497cf2f9c7ed9723047e3d12845c5bb06fd407e2cf81652cb9321e643901f1e7a0b4482c4c87990e3d2c162908aabb711c49b0c0550c8e4d82ac6c4272b19036623880d8ab730b2443255b3884a109c27f8028ab33564427f526d8af249b2ac8d3350d3214028dbc5d3236d56362129591005152c6ac694b114ce0f2454c55918a5214028c8c5a52322051444f82ab2cf55636a588a7a99db33b40aa81571a3933b6676815b1d8155ee88285fb29c955de11982310bf224828b9d1730ac122f63ba91db06311c6e344871b1179270604e89c128c5316eb1d8c5b1d7154ce3ba8318aa370aec61154b3ac0a3b8e77182d105a63ae2771cee305b63d2a431d4b310c63b3aa59c2b705723abaa47d1db2cf5521e1568a070c12008411b5469893a494aa23c7712db950de241933aa80320949fe48d581ba23528fcc1392af50df61bb91f906f94ede3b887eca71f479492552f1a50a2e5a95ac57d2219486e044816aa22717243f38506994f031c9274bdd97ba04b495a4ca58bb24b52651c0db2c15328606b8c9f82fe483a19dc33b271e05aa64ec3dd2445326e3d88380992737bc79e823f1f9d2a8618f8aa0990f0adc15d8f8897b358c45ec8c87036e2a02643d631037a2f62570c24d243519de33b911294c329845708c8707820f3453c4c87ab6629ca621cc43190e3c6c1238db0990f09341208dd4988738547ae823f1fe52f9eb918247049a3c5a5f2d46503692f6e19e92a50f352f66b1889f30372276a5e7c3e725e1041e02c84f5020e29da5cec6fd280110be311803b085d29de05180e493ff1c8c394849682db1fcc39387ec81ab164406a816d13fe012c0f349ff8b8e16d44ff819682db0414084816d02e6012c53b8215092d2b16454881e93ff150caed481b8d0e09bc112480d847e090c61540d5851a035206cc26f25f9035608281090b2220345ef8c9b291e0a4456285c30b6a135424880d5173211c4651810502122f7c64d803b0b8616d426a80ed01b2329c40d8ca5041e27fc617481b840a310c9e580010d8a083c61746c5813a08fc37040d981da083c61789ff194a18b414286c481ab04140848591101a2f7c64d948f05222b142e185b509aa124406085c70a8626d425e8b9b173a268c5bb8bcf1036036406a80db151206e4b6f8a4290372bdc5cf92d9103609942038c86979f170c27f8ca7173e) (q (ReplayFast.packedGroup 6 0x73cb11860b2565474e57c8af708562c0a3bdc77b12ea25dc50e814126c527fe9788e7d253e451cb058a1d0afa16342c789ff23a614d4a5590ad2f0b2804502850b13f5474e37491130fd527fe73e91d3295627bc4ec832320d208041098fad13fe5e12a55c1bd018e2932478c9f316b25e2414393f529551dee37480df11e217248e287eb2d661dec0fd5363a5c6037c4788a5b0b6e4d8abc4ce7d2f0f03c4707578584f642eaa6cd62f21654efe34b9622a7734ee45cf8517175547ae109810c86130c24a7d83dd850a3232184c28907ba05fc0d083092942036c0d8858d029a47ac280949f0a4e39f42c7858d01da137c6489113277e1fac7d684ed00ae516ca768c8d214608ec707803b013626c605a89b101990c261ee830929b22ec4505949f2f0a42b428c88d717495e161ee8309293e235c29e54d9a9b242b4bc188d72f095e0ebc19786af0b0c241ee949eaf07145c775577d8a2e2802b65cb7b0a3627caa6cc30907ba05fca4f814d29b206b450e935b21761b445c88a55037a283aa6cc3dd0612527c989853ca93f0fb484b8b87970e2614b658af086130f741848b8d17622dbc5058b05075e425c14a83e904762d4ca4f90691d96118c28c978aa93f0c7c59b4ecb842a084c10582012166353c7ad8fad0c3e4f349b985f286130f74184949f215a3b2cb3794d9215a146c28b89f313de3bac191845720d2084cb73549f8ee214f4647962b24160c241ee8a1d293e582c9ad9652a93f06aca4f55c793e627c41d789e4a9b32dec0de8a00a93f14f422b817f1cfa06b488993bf1f5a09b47f7946f2172383c078977c943b2bc44f289a7837a2892184cc8f192248940a0929f250e0fa497189a70b4a1dc4184920b0b2213f429e8a1d215a146c4f249a7934e26a4bc38a5b0b465a9a50ed29f2d66073cb11860b14b65a9a1eec3dd25e21b3eae386f5217612be25786d10d9d12be5de86d316110f7650e8b21095e465c0bf80db293e582c9b397830a4e5e141ee88c729b22dbabc2c9c5176a25f4a76978d21455e0e06d94a10b1a14042db8b96943b2874a7dc539215a53ecba4cbb11416143c5dc55c797722f2437a90bb0db22c12a7dc539215a51f4bc44a1d895e465c9788a1d215a571ca7d95851401571e50e90ad1416561607f8e0ea9f73b2ca7d851b2b0a27c250ed2f1095e28744638b6f17925366a6c8a50943b4bc40bf84af232e53ec1ee90972d9628721eec3dd0da242ec27a8e7d035a052c91c8fad04da3fbc1419390a9f7261484b841329f641a2ac2c9ef111a27aa50ecae9078a2b8a4c2cb7316ae0f0458444afa32e28744c2833f1546040c834902f056e08347ad428985125e142575509948e561452154abab8e3fba257c4af2f0546eeb188bd898a331445ac44af895e46ecaf58bd92a120a2ca198fef2b8e06e4a559414ab8f2bc410e8ac0895f29ec8dd95c70516299c2578a5cab8f2f645458a7b1502299c1d790972b8e1ba447985b90b9217344788aab1db25d24544578d978a10ac5d45785851e0a22ba4d7491525571e5338a9101ce276c0638e7caabf4e7c7ad550d847e383aa7dca5516ae0c8459d54d9911a2cda999c2f90b9d46ee53083eb212d12bea1994a285130a24152c28319190a2614482a52f062a5cbc284af21710a9615282892666571c7078195023e04bc09694d90ee2169425790b9097212f485690a3235646eaa6ccbb316c62cb45d7817d07621ea42ea956f0eb61654a7d8b99169a02443905333895e42e4bbe81bb18b22e3a257c5a52d390a96144950d212e0fbc3ba889f2cba0aacaaf4289854a4ccc14494d9152e5e1485c8a8b152a276c28d969321590a2699982a5191a0a2425754d98512323636396a5217112be996931b2f1a536464685d70d4e4d4485c8931095e4b7abc6ca01036e291abc5c53d21595a4e3b8962b2d2512be3b89421276618dcb1590a3095e42b2bc4ca010a722eac28a90acaf0f280429e8b990a3a42b2999c2a52666383c0ca811f152e5e1485c8a8b0ee2508431a86372766428c4b685a1096e12cc549925315114ccebc382a5191a06e45238a3314a629443b892a90d4e175c498933321715e1e54082a52b8f32345bd8b8d171e2d6462c85d726a242e4498877126674b7ca1086371c1e12cc85151c38bae571a53fca7f0d4e2a12152d78323860a9414486c6854b4ccc98d94d10d8e531ca5882a5212e42ec36883dca3875e0c85c96a50512470cbbe518da38a46328e1d333263652c484b83dd0da242ec70780ff01e242b48e18e7caf0b2a543538a8aaefb283450086a714155a96bbe8bc72d4a2eca62ccc5916f55df6bbe8acf0d4e2b22bc1c3f12962425a43cc5fb10f15e0634b87b69e7f37c479f823f1fa15dfe6f88f3f049a418abbec6a90d5e2ec2bbdd5792e99295e3d3951e8d9f1b3c57e4a4b879e4a9a524ca4b14ae1abc5244a4b8d521aac52557799b720b146f54b939eaa0adc8144b7f97261aa43558b7e97272e4c3578b7caeef3d5c705823f1fd55dd646d95d4abdb074c16e4b85abda4b3a579c5ab24a52bbe57986d10d9e2bba579cb850db22bcabb9c8052e295b2e1e483cf1681468636c850f018e4682ac6d773075e2d02a8cd5192d962a625f2c5e917c9278e01480db2b1a4d9a4f0c9e313c15dce1d683b515d15006a008854aee3112c26d576fa77e) (ReplayFast.packedGroup 6 0x12b4126803928c621548bf91cb017e02f47f7809b17f239f427a919d215a135c07e93b51a9d2aae01993cd10aa2094482c0550d9704049ef454583d212b485d89050d9608346a78aab21664bc47d68e0f054a00bc9398e7d27965acc2a293f12146216c266882b215a03f405b5273805e03bc93952f183fa1b2a555c20f0d973d6c365939f1eb62aac48281e9256f477c8f1c0a72631474e85981e9095a353c07791d308e658bc26690ac8d973d6c0f484ad0d9642cc30f91e31fde383c959d1cb268e4f1a94bc1e9095a5d8c94b8854a3c73d6c3658aab120a3d6c859861f03d212b48ef8e0f013200e48f146cb9eb6241485d81e9095a4acc7f78687040a5acc70782a50d96472a94bd17f252d4ace482872d1eb62aac34788a69557241485d81e9095a08ec12c8e0f1fde0a9434391cb105a20a48b59183044a5acc10291af216524164828aab041a4aca555c905217642e495b8aab1fde091c70751bb88e6590a555cd4f217207a425681fd1f5a083c85986190dfa46ec707802f25e22aac73e80ef013649ca978c02f0bb2132c47f90ad08c603f49b04aab991e324455552b7920a4ace85c8f5b2523093470751bb9a9e46ec851491f8bba0c4a482d0b9123e42cc9488905173b08346a74905a52242ec0f484ad173a241c45c88fd120a33ec6478c910b32428c0fe8fad2c2e45649f190ad2d6609e473e84c50996095484b836f27e94a4694890baa52f383c8e5c03923954a460f484ad173a241c8b58f5b28c6383a48fc20f2172247c10b8d4e923f3d6c3128e0f006607a425693cd10aa45fc48f528384764fa2939d3e32a5e02da8e9c02f01362b14b0c45578aae16628ddd62f0b32567c765514580664fdcbb1501b8c465a3238ec71d25213be60ad80789d971bf49f24eabac324d7433145f38be64dcca314c8d847644da555c2550146244a50ec255266927fe07f90ac936301240ca491f81f602fa478c0fd096e45da408c23b29711ba62db956c8d0711a434146cf821614f2341c4b70c3a45da2d3c619097a5a5a1eec23b0d8d0a9604e809b11e23fba144c2e9245907a6144829103d10a261ee828912ca07a414781e907ba0a241528af1168a267c4cd8b7b13e6314c5c883cf0ed646845c185a7253e4a5c96245a796f627cc5a283cf0ed646845c18a3b0b4e084c8348321164d169e6a7806f2c8a2dda152c1e907ba0a246298185054a05045558341256e4b14a1490692356040c851831f10210a9648f867b21661bec50e831d0402084c1058fad1a9e3d6c32380550066187c33088f911f633ec42781f121fe0ed420588ab115a2b0c4648933054a283c1a98a0c854b06f40808a470b4e294a0f4c3dd051225941448c8d04760f740d082a501da2c84b7494711c1e1b3c2db85db09be036c89c94ed1cfa53e4851809b1f5a474c408803b03d226c2152cc8d0476061434182a502822aac2d288b5285204b437442a5991a08ec152891f0d07084c10582150402353c7ad90b31f5a5d8c30f864710ae23b4332846308e65e2a152c2a5171a27cc5bd8b4515e25b2c856868317221b448a289471232492c5c74683ae5e4d6c93243dd85121a0c1ee491fa0d2243eb9483232ecd23c69e58e7c8d070a443414811969a54f45a54683851e46ec1478bd90d0657ac1f9465f89ea2fe21eec3dd0cbd1dee5c4842b16ed197e32f82888dbb54745c883d116891a0e84b86830dba0e74a8c958f17211b76a8a93392dda2e42341ca67150254641da839d14e9197e1528bd929f632340c28aab0d06197c73e8ef928aa1ba422b85a32626025436e948506fa425c9ad822b2176555413c8fac8dd314f448f90ad21465e0c5cd8bb08dbb197c73e82a517b2061455583f30f6251341a085a5255615c4b42944110225a0410b91f5214642b46a7963d2171197e1528bd90cbe425c36e944d068215c483482170e4227cc4f7831f2c711b7607c80f5215a353c04a853c8d07299c4f281bb15e1197e0d1978713b50c26082872085130c2414882890612197c374919702fe32443bd88f10d0628044f8963113b21b747f791c528de588c9df8e0f032a42e42fc945b097a4cbc85146dd843a0a1cb1b46838d061dec37481bd2c621b72341c77b0dd2465c5c88b7b16b227cc1e487ab2c6228ec487868316ee01bc28c82871a9e42b456093f5041a1ccc208490f81822e0cac291a10ade493a341c9f30a4a1a0a478c2890612197c94186e88ef71ba48cb963114391ba6147949e8cbf0c2437d82890cbe465c1f4839b2036425c37495c70ef623c4a1e90ac91e323c41d78b630a1e2da2478caf90a1e54fa3bdcb7b1706143cbae465f85120c243bd865f0a6a42b4ac297848cbf4bc447889ff01821bec231865f143a563436e81bd13e227bc1919069081622ac4388eab0d9a0a1c4874eab84fe087476546dd94660a1c9fa94a3143d197e231877b25e223c44ff87cf0282197c75587290e3e1b7485690b9140212e47074eab850e5abc487d3f504025aca36ec7290d075614856465f8df62be44f28afd0a1e42b4a1e87330e6e42ec85c90b30c321a0c32286dd121e23f432f477ba5e223c44ff86e901ba037c3bd9273143a3aac0de89f1050e58dc9fa94a29d57291c75590ad0e66294c85c86af050e287a939c17f155653b485191d325665acc0e681fb040608043029272a567)))) (q (q (ReplayFast.packedGroup 6 0x2ce1b881fd0165079684d84731a8502ce1b8806901661c8c39486fb041a082c14384791fd6429423290a71f4a417c02a86190c8e198447c8cfb03e20b8c17392e903ca40927f5c2870416083439187291fd61a5411a8011267a4ba27f5c47924d65b9c39f96311fd6193c5cc4feb9fd642747f596ca8c9f11a42358d4686e30a3c03480b32a7e0dc432782870801193e32986950e461ca437c8287040249acac84371816601a4a9f86950e461ca437d8371050e0a441098479266a08d458095852b8e0064008975d0c8e015c40582772d6649ac330959111f233ec91682e30c9e57ac3b896de8c9f1be41f9864f253e5b7e56b809686e354fc34a87230df60a1c10c847927224cd434c823517da2c04ac295c7030a0044010975d00ae202c13b96b306e2516c1a0897895c35b7c57090a51ea25d9c7d256df9b0a393473b89ab1c7d2b86baf975d15c236bc7868d0301e600bcb6f4ae1aece3ea45708dc4aecf26ac323941b198d5d7e8578f5315c2381abaec6190c3e3d52babc11302c204d2baacf191e1a09b471f572fa1623f9c13a8e76ae5303c407d8cdea31f463c6e240b38166083c10582872dbb1e6c99f8194adb3382c6e2826f1ba5567e7f590a72b3e3822b65c4b71c115abebaf8b88ac63427470182471fc54dde62293fe989b1dc4955879b24d6196462640b380d20a1c05949ab8c8e187c3309373278d02ce1478479288a2fb4a9f867b0d321cecb5793ff052202cc100820325d226acae3827d2d664ddc93585072c6214d431d88d715ae0fcc3b7817f2c5f516c3b355c79cf236141268e3e93571ad49fa85f90c121a5c0c2945b2c5d02ce148867b2d5e4ffc05f847917da54fc34c873b2b0a563435a93f50bf2182434b818528b6065499780b30426571a059d585160254fc37d821906821d9c90a89ab14ee186c29296cb1c12352484e80b10166576ab65c6af174e1dec701824d1e9d5ace7a690932d2f0934700558da31e56341269696ad5f59dca9f5697a16a09ec73c568d8fd657ecb045127a24e58243f756779cae59daac2d5851f5159565d387f91751506e30f941b2ec5591668f8d4b04ea337a9ffcaf127fe2c1ab1ec26f1a2946f62a191bcac63141c6d485348ef71dec215975eac5f0804ae3c76725d1567e25b909cab1b3d5c13d8e3eab0b37141268f0ca31f382c13d8d849f571a649fa80a31f56018403284ff231e039aa9fc2692ea954f68538f51049a3812a95cdc501e639327f5d52b097212d47014fab94ee038427f858d231d31166228fab1f1a09d47264c459fd631141378e7a9fd73fac13d8e58aa5f42a413d8e74aa471bac973951d9e8e26f25bed75716f95416bab8b7aa9f71774a259470a9f3191c33054b98c960fe2a55c7630f452a0eb6e8a82a947180c32796d8a8e3177425086ed25ce45942a39470a93f19fc29954858c065b62a38d3e50fd951be11d8232a6e320bc9b88238a8ab05fc5ec5441a26e5b0a9f4d2710f354f961b79342893f17a424f53b5a49a451a9cfc74d055906d692681b4a737193c37c4401a86610029bbc74706e25e0293dc33724f502fe9cd8b7a8177026c93940038176000c05f5363a68e4aaa9aecd3701cd4d1e2e6931896171ec43d7916526ee07dc1f54ab982762ae2534ca6916154ce60178074a5ef15e42bd865925ed4bc68d58798a52f593c93ad7072555474e0519192a397593ca8292aaa33b060409a51778f364aac3b887ad25b945062bc87989cfb460cb244e35830a4502648c1591c69323e1f1911693ff19143248fa68dbf177448942a588c611220f4c0ed01c106a632486df27e101a60d48069041e42cc1068d4f03d212b470782a5005e07f47d6805513fe133485680fd08e602dca91807493ff07a425681a900d208346a7820f2166383c15290a32c5e187407d91768a8b08fc8e540699eb607a425680691a9e27fc85685451fde383c01c823f239620b48b590ff0c3e085c8594545835215140f48c8f192209649e591df120a39f4707809909a203cc9f490a30d0642ca4ffc1a90a8a07a42568c8f1922133426790a31c1e24147f7823f23964d1c0ed49058d121c7c12c88ef2b161ec4a4c86c280d33d6c0f484ad00da00cc0348fad13fe42b48ce8fef1c1e08fc8e59297105a42cc4108905042a41a28cec1a90a8a09649e58e7d1c1e4fa48e949ff80da3d6c0d481e9095a13348518e0f0c5627fc7f7823f23962e769a393cc93ff06a40f48e0f099e151438f8c8f192209649e591df1cfa029cb8f91d280d33d6c036854503521a2438f81e90ca60c9c37884a113fe01a40fd8205073a42cc24c8fef2a1a4a5a4ffc1a90a8a4f247078e7d040a474a0d4c9ff03522e7250ec685048e59520d4d0b9233a42cc7078619005e49d47d681a9215a1c2c07e96de8353467485992751f5a191c0f485452172383c01789ff095a323c64881a91cfa026c07785a7016e428c41684c5099621748ac884504ee3fbc84b825506de4e420d4c5450e5207a485c919d2166383c01789ff095a323c64896812d8e28747f7916f105a217445c91590b3209ac8519097098a132c0d487e70b9d49d60fe89ff9eb607a42a290b91c1e00e412684ad28c621548bf91cb017a02fc7f7809901361bdc73e89ff0e525a0432f96c70c9e49d28ced19d041e3d6a8cec1e90a8a383c32587232172) (q (ReplayFast.packedGroup 6 0x183430580ff01f64e94a9784cf032a4ec40cd52c3812e02849ab964ea4b703eca9782171f4e09bc7f34ee1988a29a65348ee11611472eb65925b01fe472a383c70f0e0e42c28a0d1410cb12036000880d17e5028604b873325864bdcb29942301425c1297bc28708f2025c39993a5051e4bdcb6c925b01fe4bc297bc28f27fd4bc650792d78ff22832961c0970e6656cc396828f188a4ddcb298e5728464b0c96b92f1066e0faa978d6e128454b5e3b88219252e1e84af992f6a5871dc42be858d276619644ba9164a52f18d4b2d527d9ea6381c11f8fe69fc33d347f0823f1c0149ce5078a0b0fee283292dc0ff13e5472e505892d8ffa28321b8c92d06e1461eb6496309fd7163cad14f2d9ce20154a064e3586d658fa5e6c7eb2bc6469a5becfe52746381259fc26d1ba52b86231853c939717c442649c9a7c6217c0f5c82503d5038620480e092f30404853465f8c96197a496c92d1c0a03bc73a492d81fa03dc6c248e99cea09b47f2482f80b624b23ecc05526711f46b948d8501ea331a39ec6990dea0fe499a97668e1b040466346ff8b72461a330c5b924f919563258bf8880316ec961416985ca0d3c59f40e1820227ca059d6551375025e03480b301c2025c10281fd04021c34bc4879b2a7e194c34a83f90ee210043d082850b4258ac2ee9371267656b204bc1691c6a05a407080b300d254fc141828d08f2561432a869527224c0c00c8011012e242c3784097867a1dcc32585df2be2025c10c465588f22fb4a9f9789105e511410b867f0dfe14f46448e091a9212b436f8099014649ccae3416981c202cc0348169041e082cb9397870f36593c3b887a10afa1674b8c83170d460b9c8148709204d05a607080b300d254fc0e7964f0bce195434a8661050a11e434c9391046a50ccac281852dda1ec41b5801100420094a2d8f2d0d460b9c0b4978706821f620b4c1cf016601a4b278655042a19fc0b4911113965412351d6db16891986034953f039e02ccb2786550d2a1dc407082950cc21c3435182132f1a1dc497881948d471e84b1585dd15c24dc2330c0692a7e073c059964f0caa1a543b885e701c2192c10a867517f23d1ca7d860f24b6541232ac0e100d25e24955866f0cea1ebc3d68f4683c74e0cb6f41c38bba556a070c0b300d203840fe953f03860a3414286612c9d070e0708201040a01a405981fd2a7e1e6c10181e3050611e45f68b010caa070c330c4012d19070ea9f81c32bbe511232ac6990bba067426c84db267618ec24088d70bbe3fac32a973b0dbd070ebae86450cc223ec4278bb116fa38246d78df1198e1abc35181c32b1227245e688e9059e0adc3e8873d1b3a3794b4796b283c70384100820500d202cc0fe953f0f360734b2789bd0bce1dc43d085a103c648844bc85dd28e218ecad649798b42167496b897883c701a405980e1040a08043cd964f0ee21e842d091cb25564cec2dc85c909b625e2070c1e301c238d6141820f04165b725beca0b01622ec248fcd1f1a92091c66341e381c2078c107820b050a5b720f1c0690166593c3b889bd252e03840e5829504aa083c10581e327d21e843cd91650aea15f42ce85a12e321fb43b388ff1c6a0c5c30483eb0de605fc48f897996fa58acacf40e180d25634070978f0bba0a0c4bc953eaf1f038414680e100d254fcac680b30d2a073c141833d08f24e449819335121650ac01295c7293229a4505917d0186496c546514ba38e4e0a4bcd3832721038607080b300d254fcac693052c9e452c14283410d324e4498181850f620044010945b12f1452e03480b32a7e5634070964f050a11e49c894332b0a5bb41b58b531e5a0b9cbbf4f2da05237941268f2c81c302cc034953f2b1a0a54bc680e095c308643cd85710f42010c2ce85a1012e452cad641698ee24c1434a81cf0c9619d4a3886f281c301a4a9f958d01661a5498289bd2c9e1dc45be925b0426085414a823b032a048c9788ae127aa028c0b496e901c14bc6b1592f12c69496e034953f039e02ccbc782190f421674b1585a124b6567abc7c0b3254a19fca55853d2222567abc6c5dd2d8a5b7ea4886f6ab1b4a5c141929700d254fc05984792b0a5a3453496df2b1a1774146978cad1b1dc4b46578d867a3eac9fa80a30a7a50aca78867f04314a5e03480b3252d5e2e52987f714a95e26bc290af0dfe42c2bc3d0630e124182bc2c7030e1242d2bc1d43b0ecd5d9e3288500ad973e947f2826f215159de2b89277043159564cd87fd137d512e16890aaa6bb1474775470d8e1a429c38490a48e1b1c3438790ae905f20bc85486ff214d20be383870d216902ce9ae81fd26ba01a4a9f80b30bba5b2cb2a852b050e080423c869917da136c0ce933b0f3506762ee819d105e171c489535dacee4d7412a80b30bba1a64baf84daa6bb0a3cb3b80b30bba1484a258069041e5d9c394852f26ba4ffc626c20b18994d769ae8c44aecf135cbafc63f009a0a1c40c5677851e01a4059953f0bba55b4394828708f25614b6f967727fd5b7eac6938327e955b62ee956cad97177439b965589b20a1c34c556daada1362b1ed26b2dcd58c6b2a8b768aaf11c42ab4f9da0ca3f441378f9caa5f347cb1e8d4a989b072c62650258bd22f627f5c58125e9193e84f8fa304f639ca1b8cd45198e03cc66f41f1aa5e3e920f2c64f03c9) (ReplayFast.packedGroup 6 0x481e34495fe8983143c2604d6384261e822e9d2072c35114621585d308a124a69c891268983130449493589a3b1fdc68e492b8bae4b7246dcd6319ae12f46ba47cb8f96236c93f445188a224aa96ec42b0b2a1d6c991854ea58b1d444934b438eea051419c83168ec32d0c3b052b1823e2472626c5d51899498e13283a8951b0fcc1c0464f8d521abc546401f82fe193c00f88368c9f05fc41b864f001e007402c93b4a4b7175c5ae9253143616ac49b87c8a43b46ac9d3518796522d1c51f4c47a49a4432300c5d50eb6311a270c4e10c0140761e5901c95eb2bbc57a4b49969233240788ce0969303ec07a8d868ec31d849f78b48a2eb0e9414a501d8792299269dc5432ef51d863b08d3aa01310541f3972d1f3b4cd49b64f53ae4241ba69dd3e114e5232646489332a89347e06496409a3b1a9c8e14cf3a8ee04bc9704c918afe490217fc30105fd319e28d86ab18cd2a762eb8a9c989b175c5d74b3f8baa5cca585ccc51a7634723bdccbd19a20904660470f9c8a362c1268e9489c31384120823f1c5513262648d8f01fa3a42300d0091bba093479244e19efe091c6dd44c981ee03bc710419d833a375c07b8d80833b03bc07e8e5a81432094365406980d2025e05082030e1e0a1c23c82910142080404b873309c213240ce93cb0c011c3e270964f0ee2028404b8201252e50849b1809709c20284100819d040a1e6c9e496f3050a1c34496460191d23cfc07093a489c30a3c050819d012e08041418879040a018c3cd929724b218040fd877525b913260fe80a089331dec05f437183ca3e720cec0a104060672150c5f7167d067662695c90142080410281cd012e4a5c150828f033a4aac95885cd2e962c2a0cec0a1040a080493582a1051e025c399918727fe58f41438479189a57240fe8371033a1a3cb22972f08e64e920cec28f099227cc1438479012e1ccc0508201040a1e6c94b81fd039a1b248be85dd257a1e844ec85750aee13840fb973f06463cfc0ce849889c311e404b9297099202840e6861513d61d1c192958b1e7d0a860508205040249ac04b9297189a572426481cd09c20a84a2392ab2ca6180488986c30a760a0c1b8892c89c33134050820103fa0814264809714d2593c939828308f21b1c270972f095a0dc4266870e989b025c34480a10e3e080426492970d860a0c3e8892c8e1f5914bbb870f0e06155a56bd29722fa2b5a3bdc77b2c612e8625680b6967f180436449059eae38fc13a8f188e1f2cfc84f44c9850a11e414682910142080c100820503fa03b404b8905257e1c3c27084c90a5a58f2270c68f252e1b0a264c4ad2c8a3cfcbbb927d0e06155c59f84cd09924e94281847317421e6cba184e12676324259fce7304ea3f8a4e5ce59047e38fa482c2910142080410280970d12194c379870f0a461284935850091d3347c663470f850a0a443638096881300d4a1f42a1a52e27b2050ccf31ea6496c3b880b3012e028434482a10e1e23a414a892d04c61c3410b821300b2511c94b85712cee498c3608017081123a604b82852e2d1c3e344810909ea50f4379853b099a192c32894470b42084c24a42a19ea6496c3b885e7012e028434482a1139624b41b8820d042e084c3cd92972de61b0411d8259257e23a4b5a97552a561c3c2ee89ab1209272e34482850d8e1b0c2fb93b3064e15e48ba42a1a4b63d4c2f3809701421a2459f9693099e133414a92bf0476096413189052eaa24b480e89cb0c3e4f1c42b88ed189a1bcc150853a989b02847a9925b012e2cfcb4980b3052a24b480e86bf0ee21bb48959523188a1f441098571189924b6505892d13e52cfe344828524391c3659f80ff0e194b0e167905ea56f2e945d8850b177149d63b893470fd9496e04b828301421a2436188790bfa5bcc2ff8bda91d323a47d2521d8d8e1b0c2919526a3b3179c3f393e4a3971dc4b8d518f8ace1b0a770c119140d272e7d38e771fce272c77050998dba2a027a9cf5319e6025c05094990d120a0c361501d842e1f4259fce0501f63512482cdc517e636144828b3e9f3b42946a284712131347e68f823f1a053d4e679964e9dc33d4c0ed909a99e7025c38f80a0989b553c0ca419d846a004434c81cf0bba067492e901d031e4cec2ac91d8988b16743b18798884b05fca2441f1884a109cba940a1a4ea028404b93cb2b9209640f8868f039e311443c925917b531160f8964e9243097431c892123bd193e00c930a83e3025c05081f10d7a4ada0f8c09701421a3c399825927961b2431b828f017e4ffc8c781f1096e193a383c7f7167510262ee921c81430284106809701423134204828d012e028413191cb0e0e102419e879b14d24cfca9796d919e603ec51ec16b13b11c1e1478409812e02846268ee104c611e410682912396082c3cd92bf267e31147ce810919e6102495796cb0e0e28f28e5c20f0141313613186390bce5c2495585b90b9a5d3439687332b663132770c0a1012e0834131820f04161e6c99f964f0e664ffca9796cb19e6040496289d88143025c0508291051a0a14b2793630d8d028604b80a11dc2472c141925aa3973b840508097257e5b648e593632d25496e19e92ab252e1a2c3614ee18142593c14184792eee29a4b6c8ee10e06496c9394ee18142593c04b828308f23b849618a692db20cf494b86c31416))) (q (ReplayFast.packedGroup 6 0x5cc2170c96b153e277c4b480d70756084450f8ab3156e0c840d0847903560b841f383e1154a2af47708ac105320e1420588ab110e225467b82f106a21db4b7d826f1cd21f9473242e18756084450f8ab3064211e45698ad1111a4a9c55e894b2b4622c456083930815084654f89df12d225ac108817f2da247dc956929f02824eb45648ac70182036c5668acb25462302108c2110dca2b440c293ad159a2acc9768ab707462b040718ad30eb60c7c52e83b705c20e0c23c95eb2d4a4742170d2ed156e1b941c18a5d15662a7c4ef896912d64b345668211030a55c490c8ac115a2047c0718ad32bd62a943ad85d5063e0edc2568a9f13be11e456791d108161a7445588ad0386233443f8669159648fc17092670aa908463728a5d04220ea2976ca9f13be488e2d2947a8dcb2a7c4ef85a528f62a7c4ef808f156e169452e8ab324462af4108962715820fac3725223956e06540978acd024e2acc0c2938326322b442e8875b26462b041db839301c64bb456992230ebe480484a532395a22a7c4ef818526322acc23c829312165a945538ad2a5db11e418f8393068241a2911c3ab15a21d6c23c922315a6242c3ff8ac12d4a0c7caa1522395a211e40718aa715822014b524a9f953e488c0769637143e57ac14a5223953e2b04acf817f24464bb454f80ed2c6e4e2450f52ed95a64bb49918a5ca5db2a7c9765323953e2b049118abd26461dd444f8721024e04b42d283b30f5625a44b58479110a2a9456593c1128e234cb5d9313158d4c8e54f8ac101da50549918a5c953f540c55b944f143e488c55e8479153e2b4c4468ab2953f2acc4009503156e513c50f9223157a11e40db8a5d22d20f847708a9f1549540ea278a1f232e5c4aa27d223157a11e4a278a5d2dea465cb108ab3159a2adc56991f3128624cc9778ad0a89f488c108cab3157a084408f812f159a2b444b4896b08f21ea41c685d525de1d6cab788dd126215ac5638ac31ad62adcb818ad307961f526b5c17d2d41084619f8ab3157a11e444f8d6b156e3b8414c8ad1177e2b4ca27880104223b5a911d5d7143e488ca818ab72be60f6c5698ab315a251ac52e934d159a0e8c0c284790baa2a9c14795f0abe751ac52e934d159a0e8c0c2847915662b442ea890b067e2b4c20f8aa7100a57c698c96a4aa07575c50f9503244554ce0a283312a65540e0a2833107ae1dd4a818720a4472b04acf95d7143e2054569818524460eacb328ab7158211e4559831f15a2577e1c9966aabaf03b4b1b97132b470e8c0c2919706fb0f649b2837d1cde4c72991d1972645567e0dd8a5c986b287c0dc8ac1051a30d2751cea30f823a7a924c7510f82492221ec43d239a46c2ac6cb2112f9540e1018318a84b5984963942514b52f762918bdc891311fc2448590a62f201cb278f289e132d64a818a809ca3073c98b4e3b9cb639443708e909c73259415842759c763c2413a8e389c7709ec1378e3aa82f505c61f4cb3987e32cc6035589ab1235f41278e46ab13092c1248d8c8947128c26c41318b3e04c2903c0a30d32450c2e7518f8bce34ecabc85cd240e1b0a8b9c689231d05c689b9172826304c40b853e1a7c24c62ac2c423221200a29aec0f1199944769ae89fb2efa282a517d11d145d560e7358e6305ce3942a0fc0c3283d134e211802909ea134aaadd1b716952e162d28b84a6bb4d745d2851917614e3e59b8bc129522dba486d2f90da24e3a3a1c90d0e8555163ba85a5028a538418c55218eb60484a90553f93d62efc4f8552f8c0619bc3b99674a31b463411c552b855a58743a5879caa4f303c55182f2aa4719bcaeb54a7a94e1e82468c08311a12ad63ad8ab4930b26141e283c915c52ba6bc58a50879f26141e783c515d11c1e3838b36aa3f2dbc3fb8b72a9f715e42c68172a50b200494254b78bb62e5a817c299071a40baa55d707276d4d9e9b38a52a9531ea41c6951ea167025c8594ab98f561dac55c548f812e40bc5518eeca8e340dc1a48ff4a8af025c81754498f7e35ca1e7c3cf1309511e2cb8552a6cf52a454b52059c5e1f04719518582760f448c291b29893009400c801100421b5a3dad45726cd1b5eabf94b68dab025490245738c0a182c37895b2827b1b5c09e4187989205042f48187023a06b415680db0c061d2c3da4455a38a173a09ec6d5001a04f422a8572a88b16749f7866b2eb150fe2939760a8671dac1e796e2a63b4c741be542187ce3e7620a8f9d2d792bd637d8af4a3771c148dd48f188d623c29f4c66f27d14c263fd9308a5eb160497a491b83e2246a228c50b08a14ade9dc92b6a6bb03b49ae47bd805e1ef2765c6191d95053e0a79582988b1dbc622540f867259e29f7c76f295548262fc9208831f008c0c749638ee65bf243ec38510f9232e2df89628f6b152446541758f6a05d297ac57525e9302e3fe8c0a800b0adc002528da95a4a32326c7730c9913e62c284f886670ccca4746e5870a1b929f2c055281d025e3fa8096a7c31af42978400a79306e454553b1a8ee520280ec3b320394e8e6f0824d1e514dde2d288b4a6e316743cc489b82fa226a9b1c5dd062648da99cc3e924494c8eb1b8a1ea61706f452952f794a606f450652e194a606e454b44bf87d212fa96ed4771711174e1e1817d0186174c1ab480390060bb244dc3c706ad21ce36988731135) (q (ReplayFast.packedGroup 6 0x1e8c1188233014e17e4304962e862b16242c3831529ba0a0c1088ae517ed23de6178c310b9d1f16141939127ea106c20787a322ce239c3f788f7051a1f1247bcc3f18b630f441d48e785064e4420d87472ca65e02457c5cf2982160462796028f47103c3d1488795361aac54747a38506106420d854d03221e8c3cd91db042e08c417593308f8b526cb4392730eda1f140788db48f470a0c9c8841b0832459cb2987a327de161cbc0945a90873ccc7ba82bb1e851f6e6f38df3056e36c23e2c283042253741d18e8f1b120934abb8e428edb5d24a3e876d0a2a28023b6d47d17551d6694681d68eab3f7c84482471bfd184e02195948c1f4a0426b43bd802e0054b75431b8ee21dd41f642dd802e2c8456e949283f351dc50441c1ad8a084209cc3bd127e264a00ac015039e074430787b51302184c3e2895f2e5a04e404b80b302bb0a1c1d4413983a2073c30780150f6a26043e2895f2e5a26444df831b13120eb414c87a90c2607e44a681c11842102c2d488ab115a22bc443889510fe24cc421835125de440c3e489b30ea21d543ac86850bb61674a3b911f12b6570c08f813919ee26ec16e856b0eda559c0ae88f710ae4f323e2c9bf0c2607e40e781d10f8a26440c287b1283a0e041d283ab04221f6c0dd840b12ae22b449988e70ffe26ecaab95d50ea226cc0dc947712b5239e10889bf0c1a072c2ff81d1052226ec36195570d52414c1628f828fb71dc43fa80b303724af44ad47c5937e184c1a187c5012e02cc1d481bb0516255a3e2c17d0f5206e44ad8c2118b90c6e3be81cd03a20fa40a6831a8f6f1ec4a0e47b5802a266a377c73304d1184618f95de8c1f00544cd89c50c1e1842309c393137d18464e28981002a266c0fc89bf07261fe43d3840b115623345618abb131231744ad81bd0372255c4af814d228e25d4a5080c109c626ba0fcc31f03f22622307c3bf07720ecc4af898912ca2642305d125272e3ae20fcc3252912256a013c3931539005600b860b0c2218340138015004617fc207841903f226243058419081e0a0c108860d039e072c2ff81d1051e1b0c6e78c4305ca2f9a305c28f050618340e781cb0bfe1b0c1344605802e07ec00c8063276917f63838b3888f3459cb048479046117860a187810f1a5a540b945638bee4e12298c017067a5172272c5b926dd119e00b81cf260d109e1248f2088470e9410841f1aa720842014d1f31286225c1e2828304220e2c14c802906a205dc10e8c9c80530e2c03d4025875648d453040178c16183c30986050bfa119ca8e80170f6a1b3429880252b0a119c4de89a9136e270c4a7859d0d4e158c49c89190e2a1c4428485170cb607c427289a4802f17843da86cd0a620094ac284670846182c2fe854b002e26944de89a90a2e10ac36089c30d4e1c5486e8917100e23243f283fb2185005e01295850052005c21386ee8f6b0094ad981092b911bbe2d09475020a54da2f0c99f0a630a3401244679372009429889a5004a4d2c4e387b507ee25dc1de85e100520094bb286cd2696278c29485e5084625744b0943527565614377898b12d60fcc4db89a902761f6c29f842b0b2a252485f88e708ce023c6a847b5804a4d2c4f194188ddf1e9c4e14025804a25c44ae457388d235522b1c0290bca108c213896d0ea21f0c3e287a50f52516c0c2898f132e25ea012c959004a06f44cf44d387b24dfa012c0250c16183c4ef84d30f6e158c39b87b50cfe4c042ee853c8ac756cc391857289a7277c1418025084e182c30786130c0a17f43b8880114ba1b0c2ef8a1f1f2a0f8494285630dde134c4de8967223a3d1c8744a5d8e6e4bfa4efca1f13be1dc44009355067a1e824efca1f02fe17f41418017103200944b880290bca109c305860f0f6e516cae98767032a277c52cc4190f3500964858024943f25c4a13402587460a0c3058025143e08d41ec96c08ddf00a42f2817f0dde3e541f084f50ac5287e14787b492e317f450f8283002e206421193ab067e169401485e50c16183c3b392f313be529c8ed867b114e25c4a1849df8506182c2fe88050d86106c4ef497193be0e8c3db8970943f287c4b08a59133d287e21193ab00521794a1a94610206271c4c589b7133e038c4e14997870a0e4c4cb49df8c16009411a8268880f101c04b496b93161dac4e3441183465bea134c269082208424b4c96914c62bac1df8ae692d325a41dd8afe92d329f41de8a78924b06149d646e590020bb20cfc19f2d9d11e6a2d933085eb176c43d917a85c30e4c834421184220b8461a8a5c85c32acc1088a1f153e277c4b4896b08f20b844b29197157a2b44a5483a92b1a2b32170cab30422287c23c8ab705c2327c56682f515a62b4444680e3157a568c56042f595a20bd45598211143e0b8464f8acd0242165c55b832108f252a42ea875b157a0b7c1f383831f390bd61708c9f159a2adc5598211143e11e414b8299157a2b44552927f11b22b0c525900915a50b861088a1f15662adc1908139153e277c590896912d611e406b83ab05c22b7401586e515a62b443b592a712862514334888b24fe0bd4566829702560472372c969153e277c4b582e1228e2a94a508acb0182035c1d58211143e2acc55b832108f245a48cd8ac1157a0e142d6c92505e30a641908887112a233467b82f106a215bc13784eb0b5a) (ReplayFast.packedGroup 6 0x1b224cfc017002a050c01581410c12180c2fd858f0b12063c3d986090bf652fc4cf86c8831f005c2ee818e933f005c36b87310e3e57ec1f9499b802e0054a9382f3181e44043d98185022e050c015899b12de1774134822b2d4a0bcc60791010c06050c0fd815f0cf608624cdc5890b06173c0548268831b005c2c4858300c206348a7802a932f4074ab98a8692bf2ddc5c18511171922ce31a95e08d87593c4038c868c4f177c6138c81058a31822efc5df2a3630e22efc2b705a231aa2b3c8072c9e4c5c7c48dbf1eda3ddc688809d0c4e23c21e5c5a50f3d0f161d18b1f16760f2c1e28a6f232e2c5a2b2d36b12ca0abcb9642e585ca37f41628de285cb0adc1688dec800b0a0c43c841b0aca572c4af828310f21594ae5841b0bbe001464394b30746539201fc017188d00162b2828310f2572c002868f114e106c3cd4005850608442ef841b10f21594ae5800505ca505c20785670d8600fc7b146c38ace0a0c10885df083621e42b295cb000a0b94a0b840f047e385c01fc79b0012177414188790aca572c20d971f032200fa2b3c0090bba0a0c10885df083621e42b295cb000a0b94a0b85670f360644b8f46b19f1208fc71945678ace08fc7a581571d71159e6ff81571b4d0b96602823f187900162ef82830422106ca0b88790aca572c207800900023f7c6f08f291fea404401c8567032200140a9815b1a5217741d180432e3e539409a898f1926043cb2582e517a5001614182110bbe106ca0b8f290ace21e42b295cb2022103c7fa8fdf000200240c885dd07465c7ca72898f19260b9400245678bbe0a0c43c85652b96106c2078ff51fbe00247648157007f159c906803e8acf103c20d85dd0746065c0bf8bad144e0ccc5364565881e106c2ef8283001208442a185d9132e159c8b986b119521b0c45987ef099a44dc3479417231616742b2811b18b62cdc4cf858d0b1e49043d0828d042e5a8c4cd90031a7a27524cfc41b0012159408d8c5b081e50c4b3d899f040a085c4cd8f931a7a3fd48078279074648f45178a10933f00242b2811b0836316c59b82830422263c4cd90030e0a403a4cdc28304220e8c9c949978012176420d85df0506084413381910b3a55e469d86c30d1e505a4c7ce291efa08fc80345df8746177a473d36d1e92069c88b45df850621e44c795cb295a1fd494b86c30d1a1a2c2ef88e7132d177e00485d90fea20ec2af85870bca13542ef828d0a75265e14187f5252e25d44b58879131e572c2ce80090bb205c4361868f0bfa0844207923d14d208744cb94b110c5265e7e18f1705863b024c7c2830fea4a5c361868d0d1625d42fe80090f36263c1d189971336083c2a6499b8fea263c14192970d861a3434580090bba20ec0c894c10b021e724cbc5dd182a4cca4c7c5770b0e1e724c5c98b1fba0adc7e6498b85a20b147e149898fea4a5a150c5dd054126060198f2c92f74dac1ac811c92ef4cb41c5932892eb005c60086c30c1a1a244f649719e4a09246ee496baa3e2dc24b3c967047a54324b3cf5b048636fa4abc9571eb636fc1278f8292af255c94890b892af092c1248e2e910f3dc41248e1e8c9f1c843ba85a5042e1e7a19dc64f110d09f614195768013002420c841b12be09f2004c017001209f400a828304224cfc99e801100260cec524827d05060e8c99e8045267e0024a6e828304221064abb8ced048e255c58581551b35255e0ab815b197500261d1801704fa0a0c4ab933f267a004400a801306760114004913729ba084489a833d297a103c10781fd051a0c44abb896712d634c407d8dea92d70c444b58a31146a58d4633496b85323d4c51582b90162368a4b3c9cd139e4d244e8496188e24bf24abc95704fa10643fa895f841e1e6a4abc009050609f4a6e83a30836255c20c908892bb1824bc144118822257480c82c7210d257620882d3057241424acc96d0269255e4ab90f9267e44d478282b920a5255e16982bb1e0a55ec8294929857237aa208cf031da60aec76f400984fa002420c85fd05061fd4207820f276e1e6c99f948c80130a0c59b8aaf04fa537400443a78c8e1042004c283226e0fdc20c841b041a083c84490dd21e238bc6ba80fb02b611c403c800910450c561d183a684fb106c18a828304222cdc55794dd04fa254c494895912ae376a4acc3150506084459680b1051a27aa4abc28327260842494c90b0bf909f618a8283166e2abca6e89290746106c20790cd05064fd49c8960b1d3e43dc0d1827d14bd24a620d840f050617f44858928862b0e8c18a494fa23a4ef21a7c59d2876491c23f91bc862b0c541419229069d239e9f78bad247522f62d985c1032d0d3ea6e8283042210645f3840f1886106c18a834f05a20b3c47382ab1179239e20d840f05060844473917126d652349db94b091cf3b1c11f8da4869f106420d840f069e0a0c1088be70ea20b4c45e87a38f463a9a45ec79b1546081445e434f8506084420d95ab08322f9c207834f023e055ca4693b711ce25363e28f2691cf58748c88ae8869f0d3c3d182ab0f891e8e75a82471b250d3e75382ab1e4d0c56a6e828304220c546e7840f0832310c5f382b70f460d3cb528f228f470a0ca6e82110f4636e45b180b1051a27c23e2cf81048e36f23d1cb7516ca1aa45b343158832103c3d188e70506459c20787c5062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a52291c309007a2ec459b8bc7171a26ec5e0875b292e24ec47091b724fe2e9452885a30122485c10a8ac886132e345e3839502ee025c5e98a950612064c0dc92af14a10c265c68b3702ee1fd49f5839d16a60c7c11d8bc7072a025cb2b92ab2dda0d6c3b885e5007a5a94363818506124944a328b8d166e05dc3fa93eb073a2d4c18f8bc7072a025cb76835b047600f4b5286c7160a47ac7ed8e6d17ce09b40fe8f9e86132ffc0008c7d047e082c619403d82ee061411d8295007a03562ee81c30a461284613868b188100f65828b8d02ee0a543e38965152a0eec5dc80c9007a2f24403964f0dea1b640dc8ea10612294201ec7750bba061411d85e7073a1ec41f2953b2e2e5c0406a915126c6326c62189630c9600f42be82fb0f3d03562f385750b0615fc06a8c0c8f8f2cdc14a85dd171a2f1c1ca8177030a08ec58289bb16a60c7c1da8bdb0bce1ec416f8a950ee2309c5dc87c703721fd452892ab143e5a6c2d29717290a4d8c37985c30bf25c3cbb84c278bba070c29183132e2e32423e3cb8d063e0ed420588ad126622ac074813b137603240dc81a514a216a42d78a1f0f8e1d6c5e042df971a2c145a983b505bd0a5611d829497ef580ca5695a8912f06ec54a4177966e2e345b78387160a0ebc11d83a902ee025c205831f112e2d4a5eec1b91719225e5b78b8d04760e445e383a90f52025c0bb840b063a0c945289313113e47241abcba5023e23745e04177971a0e4411d83a9012e2dbc5e387a9160a22ac456889512660d5c9a2817726322ec216fcb8d04762c141c88b53063e0b7c5288897171a06840b28b532dd22f6e5e48b8d178e593cb3542df971a0c7c11d8b05072226ec0a982df17822f6c5e98bc7081622ac5618a4b17920f9c00b829497b72e3418f823b160a0e4444bcb6f043a0a641a88897115a102c1d4809697a71fd4b74964e979b21ec4f64b75873a593a16fca5105be2dbc2748bc685bf2c141da8a51024205fc16f953924322f1c36396a501c63bbc1f38bc885bf294419281210b2e17a45e383930eb6175407182df17920a5c8cd972d179e160c0c9966c96c306f45054029952a00a45c68bc902ca2dd4b328b6096eb00a45c68bc90cee2d865a980e3178d19de0a083390eea1c84b2e889f0556193e101831680532f24463864f14a251ac0148b6e8c9f0a0c108859702422f1c3ad8397167d16ce2ea875b077e1e9caf24233846650c40a1833f02d6065400a8009000a17740cb85cb2c8e26e2119cb37002a04bc093812d067e200414682830b4a2d843fa841704660e8c0c293832d821ba498c85b30b6a471ca7988d1138a119c1178677103254bcaf08a870de2193c0b683d50b22526c23046778bf644040a294e12a6508ce19f828d050616945ba8009000a177411989b3220a44dc35086772b5908ce00a812f025a58241199167146217e426d84d9090a112a5bac015024e04b419f828d050608442d286e92a8a23444dc93190d8e2dd49fa939104fa5a1c9bd876d110d2dd6a6d8da096c32a54912841716432e340b2cb2102ca2a52471d20311c505963b885e7102a484491281410fbe2cdc17585a52d4e04b400a929f024e2b0455189d1025e2d4c18f814102ca01644e280a5285214ecaee925d0eda405c63c9077053220ec5b0839320bd2d9e00a89c496cb1e9c1c995e896430fdc403450f8a1e46842b78ca695ff2a1c3cf4aeb9f42350484690912732424a4c5c98b1e2a3c9c15d8f1695d308fc1724ae799f639f2572c09721712b76a0681dc95af1a5430a4ad38eea052418c4ad195a20f2497c85a92c3d2b46b569566802f005c650419f802e067a17ac01705e92b3e00b958c959b005c7284acb802e2f72564c01728492b1e00b976a9583005c9c54187802e061a36bc0170dad2af600b9444956f005c56b4ab3802e2f32557c0172719127e00b849e954b005c9da41b5802e06d24f6c01713d92a7e00b9256910b005c4424a9d802e4f6254dc0172eb12a3e00b9604950f005c8be4a7d802e2f6a371c0170dc5232e00b88ca94f3005ca694a6d802e4bea531c0172da5297e00b92b894bb005c9264a5b802e5a4251ac01723ed28c600b95b0945f005c9d746e7802e1b9a515c0172329289e00b959a943f005c9664a11802e4a524f1c0172925052600b81488f9b005c3e649df802e4a924bec01712f9035e00b80d693ab005c89d49d1802e4ab24e6c01725cd271e00b921e938b005c52d487b802e21ea4e1c017234d26fe00b9164937b005c8ab49b9802e44c24dbc017227d185600b86148057005c01549b38506084420d895392a656ac12093a2935f0654a74944092cf259c7f78de104923ca24d2c5ff2ad5221ea9e88870496093c6da465f8526106400243738fca52620b6d527181e0bcc4cd826906e60dac00791010c12163c2be816d0cbe4d044d28283135e50148ed49af8b1e15f4403879c934b09a435a81b08cbf0bcc096899a82db0bcc4cd812d0afa163c3cf952705e6266c1348011181e44043d9836b0fe626940b6804b001e4d041428c0f04d20dacb72936d0cbe135c88e82cd20be479c83f49a98fe613b4a3649a5a60609a24cfc24b049e36b2166c2cd28963d42166c2c9059a3dd24cdd52705e6303c08b95f9002e0bcc60791010c12180c2fd81172a4e162400a81430056266c4cf8283031e) (ReplayFast.packedGroup 6 0x8fc7b64c35921e2c9a5b1cb2d16f62d8c5458bb503722afc5a6889f148d14a62948015094217740e186b70d760a4c4eb8185144d10f652e843c8477107c41d40d584760352150c23b054130c611d942088f308ec23c4c2f847646a2613c23b23ad25d611d8974934b08ec4d249af847626ba3acc23b0eb1303611d920684234f841084c018476463a0b8c23b02e12f7662482108daf1b5c1084283850608425edc23b26392f4e11d8c00979308ec69d473d84761cf25e3c23b224d2f0611d8faa97735e341084bb184765a9243cc23b10f11b7e11d86de8e3b08ec38e4a9d953a08425d2c23b2e992e6e11d91de971b08ecac84b85847656625bac23b2b9d2dbe11d957a96c308ecabb4b538476562a582c23b290d062611d8188914f08ec4534acd8476310254ac23b29bd294611d971e945f08ecb8b4a0b84764b624ddc23b2519075e11d81d692c708ecb7949558476595a48dc23b2bdd244e11d95d091df08ecb0448c784764fd234cc23b0d31225e11d8954911708ec99e4819847649623e3c23b22a11b2611d94e88d8f08ec47746bf84764e4235ec23b26051ae611d93348d6b08ec99f4677847648aa291c23b220911b611d86b4883f08ec8b343db847611b21ebc23b22690f3611d914287531ae410843a58476441a131c263042107860f0821086fb08ec40c426584ca0842130c2610421097612e821084ab0954108425984b20842116c22d0421095e12b8210846308ec118428b85160842143c28704210dee35e821086af08ec3644237847608da11ac23b04690cc635f8210854f08ec489428584760ea2115c285042100f6115821080530a9c119803d0052231c98d423380522d4c01e82330fea2e12119cb37178e00a45a9803d2c1e2f041198b6f232e2a54141821125de24c444a889b160908ce01e83a3007a00a45a983d7066208cc20f433d812e41a2014cb37160a0bec5e3803d050608441cb8097067a0d5c54a96212dea00a45e0435785f600f41418211178e0e5c04b82a71416174c1e68b6f269a2f042ea875b06ae0f6ca338bc886af08cc84b433d854e294498d82fb05c600f4141817f06fa00f417d828304222f1c1cb8097296e4e3a17dc2a714162f1c01e8283042226ec1c183a300122cdc5b78299160a0f0410e85d306a22a5444c888b05f62944274832119ee2f04b38876b08821fd45e491a5067a4fa44df42fb807a2f1c1d18b6f050608441538a0b160a174c54a840f24490a9e146803c82ef05547744165ae02159201ecb8d08a22f2401e816523362a540dd8a0b037225fc5284165807a11445e48771160a0a9c5a98177166e2f1c2f38b8d16de0bd454a914702ca29449c7859d237a01948a380c1178e1ea41538b530a462e3459b831f02ee0e4c4dd840b184222ac45685a905e224cc5dc91cf25c61d444f1917a82cb2e345e38b3702ee0a9c5a9803d16de0bd42288bc90ee2059436342f58f520bea01ec2a716a605dc59b8bc7171a0bd45b787a9007a2a5417dc17d184100f65c6803d0422050452881bd0ced0bd65c68b37178e0e4c01e8211074a01a401e8211074a11445e487b1030a2e3459b82a716a60c7c5e3839313760bd41f38a9517ba29449d6813f02862f04a9c875b02c22714833822b29750bd601e8211074a11445e487b1030a16342c1857d0ee20a9c5a98523171a2cdc18f8bc70726179c4dd875f18924b4c82d81190f2a1e3415790950bf6180ca36875b26c62f04a2d82f512da13b44f19179010e5b22153cbc7171a2cdc1c98451179200f4108835716de06143d883e5074a0dec58287c7152a0eec153814505f62944192905a854f00f4108835716de0e942288bc907ca2f1c5c68b3707262c141ce87c7152a0eec64281850f620dec15394d52a761df42f38963159a2fe49b18bb1112e516c27b91bc912f32145e0875b212a18ec3c5908d24162e6a3e3c451179206149474357978e1ea40bb8b8d166e0e4c4dd87c7152a06ec0dc8a0b14a2051419c889f145e47041ab47c788a248445e44177807a08440bb8677850a282a0bbc45117921dc43fa8177152a19dc52881410d8f16941a082eb042e1e8233bc1bd1719148e5c683b51609114659b87cf100e2e342288bc7072601a2228c7cf007a08445c683a5166e2dbc403845114a2148c9128a95157e2d4c0a297350eea0ce48f8831904122c52291c45114a21f3c01e8211100e0e94291867707d9148e2918a0b112e2e32291c45114a200f410883a50f9e148c91183ee8a47114452887cf007a084440383a502fe19dc9c44451971a00f410883a516de1f3cb278bc7166e26ec0dc888d271e2a545a9817f029a114416e923a88a32d845c643098fea2dd216fc2ad2c3a47ea0bbc1bb171900f611d8b8d02ee061401e8bb12d4a0a541848bb905be2a5429187f527d61ec43b892ab0d9a06e452893ad17821144b428ba48a472c145c68b37178e0b7c54a829506122ee4064823b007a5a945d8839502ee06142918b532a024eb43908bc100da02444608ba48a472e341dd831f23a206e43a8875b14a251dc5e042df966e05dc4b282de861308ec01e96a517622cdc5c68bc7072a05dc0c28b0513760c2429193ad14a20c9436391d108161d4445689330b3a25b48e1917b08522f2409588c90372142454a804b14be0f9c48d46c7971a26ec1d583bb002e)) (q (ReplayFast.packedGroup 6 0xa4ca8387f506aa0e74a7f87f92aa10a4ea838293027e542c0dc84510052108c24483e52a76179c0d080e90706293c5128a5307761aa43ad91d1285a28bc8658c950a523bbc0c986b505e914a615c82cf20665c647ae4489805203a4a7f81b9149e289452984230e865752228d5c129fe0684a8c80e9070606e45278a2514a606ec3ad85d50f4e27644288927126224ec2b58ac311c256dc2a78a4d0a524954a844293aa0e06e414981a1052250b21aac13f2a150a4e09f950b0a86176c14985e7084606e42ce83e5180205c417a83bb14490bd6211966d18850a4e21181b90052294c1fb8a5505261d44a03429381d2555c4988ac313262892145c9730c6e0d5a09fc1a107ee0a4c5ec85af02fa03a4149813f005206e452987a90ffa308209fc13f05150a4e17a813f08460a4c5b887fd005206ec14589f085270bd43fa8451027e108c074831f076e0b8c0d083f707060a640be82930f5222243fe83550ed200a444c957511020a2c244970b11e90a4e09f842303420a4a17ac13f05ea068421185af052706ec50682e307ee03a44bf834107d60a4a17ac0e905ea16be09f8423037608ac4f84451827e108c074831f03420fdc00a838308a22ae45b880e3037606e45b589f1146651dc0978a1f0ea2009c5b14451827e108c5b98bcb02fa06ec507845105164faa228c7a9184203a20e1cfc11e260b147cd413f8342070c1fb813f09122f6422880e9063e0edc1c183f50a6357ac014448987ee2f6407487510eb64ec2228c13f07ee070c142818501d206840dd8bd9141e038c1f0d3ad290104fe148813f07ee070c142818501d20c7c1db838300521ff41fa966703721d443ad88ab149e2b0c2a185db0b3a483c0b8917b236604ac52a85e71792179c01480e9002a2894b368be71886254c1ac82010fca373c27082c504ea1b4c52f8a4c827f0fdc0e1828501d20c7c1db8015070616941f085e712aa1dc4af5834112fe023c95780292e72160c09f812d032620ec1fa89c5031a53dc3a884a5021a59a429943f58ffa552a1f0c3f703860a14074831f076e0b8c0d083e10eb60d0495783f318ee31d46f9819320e659b435a8fd3047e3d021f0c3f703860a140c293ad076e03a4b578bc52366252c4589666878f1dc496942fb8ffe4eda0e1c2fb07ee070c07481bb141a2f2c4aa85e7063e55445838285002a25fc95783410b06050c09f812d032620eca7b89c5031a2eec25280c907ba2ec473642fb83862f2c3b887ff03724af452942939dc22a820e1c0e9070606ec1fb8a0d160e5cf4148845081d3070c593829301d251fa09dc63b2bba580c24440e985f628a4074831d0b4a4abc097813b078b17dca97413b85f628a44bf858f011e1694a3d80e9063a5ce40fd813b0cea1a8410c413b85f628a4957822b011e03a418e801503861694a3d973903f60a4414289c5032604b44bf813f0b12160c4db85231076063410c84a9094a527c08640e98526070c59380e9194251fa074c3c505f628a41498a6f03862c9c1c18423030a2ce4074814506722b6c1dd840b115622b4561893302762cdcae08b3b03761e9c4f593452b6e4eb48e08b2d15962cc209dc29314de070c5938adb077603a417d8a2906722ce421183c50b4a0e0c354813923a22cec3a883e52a762504941906e81d30a4c5378b170276070c59383b71672061421183c505f628a400a838315b606ec4f5840b275a22ac4568b3501d22b0c49985d523662cec2f387b1078e2cdc35487c90b5e06940648b3112fe4abc2c1814329ee20ea1e3c2fb2bd628a21e2c2fb1452070c1e28b372bd6311a1e2c1c3062b5d4459342fb852629bc0e195128527070c593810314520a4c0de89ea85db1754428429383860a4c62381c305261fd4b748c8103862c9cba88b3685270a441158b3703862c9c081838316720a144b28c3515b604e420a8b3a8387106c1d18b1f05da29bc0e183c715b5070e149828316720a3c59b86a9081e070c32f90cc85db0e8c58f840f03860bb4141429385060e8c58f840f0526070c99482eda32e0c5458b888315b50a4e0e1828316720a4c59b86a908360bb4b38831d000a103c86642ed8836040c53783a3163e0f0c1e282ed162d0a4e4028293078a040c53783a3051a27ac0e1828305f62b6c9c980c31fea231c74342fb8526040c1d1965f07e90a4e0818a6f07462c7c14689eb05062ce440182fb162d070e14781c314de1fd459c80150e0e0f843b893b70f5a1ebc9aa853083870e8c59c81c30e0e0a4c0e1828316721c1c58f81a113d62b6c2e993292cbe2c5a0e1c1a10fea070c372828d2651070e58f828316722c5c0e189eb05f7174c56d41c385062ce458b8cbb05f6002458f83c303862cc456d9393113603244394cbb963e2c5c1418b3915b6174c14989ea882b059420a4ca98266150c4f18aa500ca127a653c015002e0f9c650c2850455327e2ce879f0abe125264ec58f06364432648c1331f1d32161fb8c81850a0a2a0b2c3e726da1ae40b241c38386442431b897488ab0f9c3ef8454865f1864197416581b605920bac17516a52dd635a8b75164931e6acb84da98d729740d64c67950e46f2630c72d0e621e6a62ec61d2bb5313e1c18b7b17122c9c5c78b9112562dda624cdef1b4e0b1c7194c47a7a62ce2620c98f1872155c66b8d11047e34a261ccffd1c36) (q (ReplayFast.packedGroup 6 0x4154385870904d6411482c915b206917ce07d809d04ca54b4738885522fe2ae2094c31d05ca00e44f38a5104ca54b415b82d10a9a095c4c5809d184a399c09485f31a664fdc73845f3856e0b4410b8203100626ac7cc4129856e0b4400a80ed0322064c07f80fb208a34cc02c85f302525a0482a8837840627041378f988be70adc1688837042e080c23188030be63e62094c0ed0d0a03fc07d90451a66010cb12916d207a12b45f7848502522b0429a4c2584ca54b40788ae3813a00e43128a8294a30adc168831d05ca09344c49050932f265c16882b718d9265e61d82bb18490b961728ae29313303c13286270a9a311c0c8819318e2262415d8c251b5630d42e48c6114a20f745e993251e6a12b418984c71e62210c01d95a105463ce24c4cc71181e09942a68c471b7a0a143138191032630ec61a85c918ea0d6c4c5809d12e6265c6438c6113120aa24cbcc3b186a172460782650a9a36f40c981910c4e4e84398918b098e294414a8f6b1086265c7bd4c75987659b41c04c71981e15341328c4703260a1431382d1056e2ba4636966d1f99311e6078c61000930d660782650c4e153441d895518c21b0a614cc83058a30a2600c28506d220ea5e4ce6b01e237da431c8631db52da6900931f2da92d8e2f3913325552d5e37b95fc969f18f4a53497b92f648025a6c34107952c5e8868b0f829a3b822e9c0e90ba62d52571cdab057636f2565c9c32bf513f627e849e959321349e34ab9807202d2550c2c51985265e076868290070adc168904a8a9f153c07446e38ffe1b8a3b4c8030ed125a64cb896894d729ac64c4a83a7ee43fa536cf291d920b6c8084a63a70e4dac71c82ae92ff489c3a4811b270e06ba439c0e910e6584a4afc95f12fe0b147e78def1a6a1b147cd497fa02238cc7e086c51af1257e82b82c521f50bc617888aa925f15d4a56879890e730f41628cb480bf20dc02f805b23791b96372887301d204fc51d81211711249e60a862691eb04b44e2969514c51f2e07483830eb617543e5489d8a96572a2f6c0390bd922662f295468bdb02742a2882d105245ac8c190ff0bda0892444cc71187e0b1465b44c7899e131a441c8831d663dd41698f429107220c77d82d11db9220e16782db20fd22064db83808dcb1b94439ca1701d22a5c54994a914f51b9609f8a3b16b22e245c785970525182e3058f3d0dca4162428c5a10a65200e4018f61058e3cba401c2db058640d23b4cecf1d5e0b1477846a18d423dd479982c71d651a86350904505863bea3a9d0171e860b1483f47439eee3bf416190468e0f3ddc87682db1df91b9616d8ed689d313a45c746a1858a0b6c768464f81d20a0c4f98a0d13e227644f78a0f0ff222322e9cb41145a52a45a844e981d22d6451d8b4509d22e222d7c9f30b13146c014454f93b22834a5489f08a6303a45dd8b69176e52a4526452992be04fc01484a90a222a22273c13f15061ff454b44a9952204fc5c14489951604fc5bd446193b604fc4f94451a9022e221facf111d4a0b1c78543b18e721e6a1aacb0f17110cee6758cfe86332dfc09f833a85f70ac4790824d1bb10ac612082471b6d08ce7ec9083048e37e20d0cfcf058a404209fc13f03420fdc5ec83f704660d0c650413f827e0ac41aa83f5027e0ac418c947716a208cc1fb80e907062d5435187a905f623742d98b4b16ae1dc4b3442fb81d204fc158831928ee2d445aa823307ee0fd435192ef127a22c41c183b102fa0bec2ea889d0572102a1fac2330686321218cc45104660d0c1fb8c81056204fc1fb80290d4604fc1588b5506320c7411983b1070604fc158840b115a24cc3a880e9002a55749778b4d143e2d4218cc2b104660d0c0d083f7002a0fd4317878906320fac536431987ee0684158823306860fbc09f8b5706320fd43c485a5076205cc3a9816b0b12064c0c8867b0cde2b8c01486d10ff656f48674451856204fc1aa43f5856204fc1aa808f056208cc09f80e9070606ec4f7959329f64a740b58b510ae2047c3fa8b550f5223745a5956324390c66158813f0376023c4f742f58e56201a158c2b10e4205143ba83390c9d0ac6119834305ea06841fb83f10bce1c843ba85a5002a3054a62892f0116025418c9123056200ac3018461095220ec44f4319824e227a17ac14506721dd418c872104660d0ca0785a5041259cc4a0429381d20e0ca66423385ea08cc149814506721dd418b82030e410c5eae6831684670a4c09f83f704665cfcaf586a2846704fc14982f516aa0614074838304662d5c0dd89ef275a2d442d9811f255d0bee07487510eb651dc5a8423385ea04fc0c2842305261ec417d975b2a2a0d541198b5501d200541c193ad01aa2d445a6875b2baa0fd449d831d11c22b24aad42fbaa2a0bea1aac1bb13dd0bee09f8b4f05ea1ec45aa818508460a4c00a838315c6032417d8e5704661aa4b2086d3169a17740dd89ef275a4864b4d8b51024e1754273850912fe023c0c6810c85f704fc5a78ae301920bd421187b116aa061414980e9037627bc9d68b510eb60d5417d82332e0228bc3548e8321961ae4aec8c4286ab04fc0dd89ef05ea108c5aa8185052616941c1835b0fca0d5449e88b108160c74af592af102628bc1ddc6b512a50d56074813f275a2d44aea853085eb04fc5a08293028a06ec4bf89f08527) (ReplayFast.packedGroup 6 0x447492f876c89730c4420d88050506221c1348c3b10d230d20f2c06d049e12e407e81e513ed0f3e83182471be104562a4811523150c46188841b14690c46188841b03290c460fe820d082e107414186b500920f3c18884dd022e4b3c6468b2f02690f3e5b0841708360a0c1e78a7306ed0f3e400841716c20a0c20d8da1130a0f3c5a04b6183fa105c20e841b050608340ca8c6d18ba049c5b0852323d2452a62ec19518ba452c5b04c6d85060c4426e92cf18bb012408b95f916c1311e88b8e6f14b930ee2ee93192706060c1184c358a121db4894911c984b2cac2888b3097df1a3c15445798d1e229a035c5790afa01aa5e0ce1f04864002569c1952632010c4dc49cb93962b4a5b1c5dd11f92d565aa8dd9049e40125aac2450486389a568cc7d18fe1bf463d499f933e5dfa213d27d084e090c5684b339e2e37441248fd0963738ac85a82491efd2b5e9c1946f04d114de29b8ad695ff32245ff824918652b5e4fc888695a736046be823d1b092b4611e8db6958f1a641b786da95730e5c269499f933e37ec1248f449563374411e8dac8db71a6447786db0461109e2138dd895075624ae344d3851e134a539c5230bf64402528d379163d28d614186718d9206520a4c14923da00aa269c671164d0f669b2919702fe0a0cb0083d909a639bc5ed4a2796660e2458d467185220fde4f583f70ce258e250eca29037229ba509c7af16c517b611f85ec93cf08fc95949d38ee645024e8d6bf15a50c66004831892bb005457f460f8bba183a09cc7f9027124362fc895c8acb0f9c2b247f78fee24324c2c34313090f3e17183ce939f00d462e49bb8fee2b424d9c9b304d1142e285946893570244ab147598eb209924c4c9bb04c918863a6862092530104aac42a7839e0a9a483c81904c9075e0eb826481130bf4990407d811201f447ec9b9033521f60e887490c29061e51a89d1116a05048868ac705ee06541ac818690d74c149b1486997820a0a428c31f10f920fe2dc908a90370fcc94548178f4e0e4caf34803802a05fcb4f933115491f1613c82731a251c8e6a98d1904f235a2367c73104d119f633e820d2ebe124a361ce6b0426338a35dc37b09ad1ace23484731a4208f4683462186ea5e022efd0410bbe51246bc45df8f761f046ba44ab89421aec513409f8d0e027cab043339252368a174c95d04690b966f782b91b4d0a9e3258ad682531dd41e540e193ce0a1405b82bb02520c7407089e7063a15340c985df2cd9089e27684aa81c3262c4c487c481735e049f79330816f02dc09480b9063a279c20d8c87081e3cbc79d83330f360824785898905d23cdc3dc8b5481730c742a680b70086279c0708105011e02e499b81350522329c36140b9817202dc070808f063a15344f385df0326089c2ce933113120a9c6e74227825202dc070808f020a0c7411393a9042e5492113c31d05ca0c9418f822714250b9618e8a15064229cc113c217128103864f3831d0a9a064c0c880b90bbe0a546308dcf050a0da43e340b782520c7405b8843044e0b9467f89e702b6040405c80e113a62f6418f89cf12ca0a12070c129063a02dc421822705ca33fc0708f3d01724a741e585f38e6a0a52172ccff13ce0c7420d810102b65b344ec4227816e089c08640b7863a15344f381930322177c05c8227025233fc05b87331b9e59b447787c6816f0c740ad8e3d05ca03bc04d802f13123cdc9fe881f105602dc355802887631cdc1d842278172089c05189e7063a15342ef8699079a20ea113c31d1312373a05cc31d05ca04a44f382651e6e02e479a82271e721bf4278c2870051089e0948f3b01723cd44f3826513560c744c58f370c42089c37d87270e52321c42187b909e2446a113c227005113c648388fd2dde53e467f82031e15112641587bc844f04a405c8f35063a26ac4c5809d13ce099479b854d0e161c244218f3d0be612b425e943d1e6238f4113886710d2208441a84490a7a1b3c299917901da33fc26f837300a64ea4066444988c61214b0c8cfe844f012ca1e8e3d0d0a0a0c113883f27da0d0c7858f2f04061f941b984f10892458c18d8c9e8be7279c094826513560c744c580b91e6a3cdc38588430be61c2479e86851e760a0c2a685df22de20b441888b9102e2ac479886c30fba1f8441d879f09da131442845f39e6e00bc01d8cff1e62042c10184851e1614ec32384f5143a38f205cc9e704ca26ac18e898b02523cdc2f986b30df621ac4018f390e4602e2401c09d1036219c42e82051e1609bc9f888028173027405c8f31007645ba05cc4830456085c29d8cff09ea00bc71e80ef017121ae359831d0252279c1328f370be626ac4c5809d10861c0479c80ff0e4602e40178803842e33fa391c64b0d661bec18e812913ce099479b89ab13161a1479d82830a9a177c00a882d106222e440b8ab11e6218c436181910326457489986148d670c7409489e704ca3cdc4d5898b013a1a14359881b1e721c8c01445f38a9a12b425e85f28d673cec310854d10ce21ac45c88170d662ac4401481b9036081478549ab84ae279a401c4ad0be712e47989233108504a64f382d1056e294409485f304ae3f322f9c31d05ca279c132952d056e0b442f98d3310062b8a41bc0391505200e15b82d1100603c4733480393821bec15b82d1042e080c41b88031f32)))) (q (q (ReplayFast.packedGroup 6 0xb4c3d14c859372065a19dc33b19d634cc16d8cee98c713e40d64927924e03a2614c4d722be161422b934e860b0c147704623805e01c201dc03b0c4612f48c04997932e30a4631475381d214f488e87529907177426d4b3789a62cda50fc5db143e51e4aa0901f19e50b863fe82e099031ec440349f59312241a4eec9f513b92b56403964f12a508ce56a8c81049a08ca3abcc83047e402c16d8ec48beb03a45c78b892eea2d42210d255151255f45bb41c796b611c421080e9038e31fc332875711f223ec48085f5116e209434392690b32586425681fd1caa3ecca1e8fba96b711c45ad4c8390160b6c6d182418482365a405cddf048238b23bdc269083203a46dc81d50426080410a877b1b96389c02a8c8301da321414a86fb1015320e1008dcb042a389c32382690832320c4f28c8584de0a543948e2a990704246c6826d2df604fc5784c819b6a387c1208dd698ff11c430e968308112fde8038d7121e63ee43628f7c87b7170c5fb43cf87b604fc1e74c7dac66136cad684a52a6905d61ad836106ce05d263dd33b0cc131de1d595ff14c12d865b08fe098eb31d46818d0f058233fa63acc751a660b5c6954c75857a0b146a64c658f0e4a720a1c14313891ac635890108287050c04182ea95bb18ac02a8adc8cd719ac30a4c49ac222d8a615d55317b1308e096889e98333274b6b418d8f620f9c8cd818d2c151b8e2f386350dc62e925a8c0e9171249fc51d461182ca0a5220aca55037a0d56148832e82730e8c074875b1712293c5a8890f06aa0e8c5c480e916060ed409c802918a62f14b57861082732c0c1d18b8907061bec09c84151789305e39c8731110d2fce07b80f319a2092c65e43fd87fa025a4cac387072a2652585c4d30722275a434c8691616093c1258db096175a5c7a648e791ce3cfa52bcb8914ae2e3a158cf2105623de24facc49048e43e482982c71e0927767e78ec9058e40421edc07b13e90f3e03d89dc865f01ec507429b9f0e403c11f8e3084673c7c1238db4843f0d6414241c597ce08cc006820d1615003614d8be7001a071412381fd1f1507160fe8dc2801b0a6c1e78035084218645f381c50c8e01549cc829d25d60b8c1978dd1048a1a14135821f1be237cc07483db001a378a197c29b079e01542388035048e10bc59988bf2c2e0cbc4138fd70e1201d43aa80ed02a2246a1e7cbe7079e091c1278fd518ba3f421e7cbe71bea374462e8245079d0a7643088ed10b622dc23885990d560cba14dcbe71fb637ec1068bf31615003614d829d00192fce121906318ba41e430e847103fa3e7c5adc6470cca2cce23888fb120222dc412859901621f6230dc61d0c36186486d46418416085432049d7872e2d6a4ddc20b1665167e2cf89bb182e0b5461149bb857e0af4609489b97e62fac15e8bf08c9f085c6b1459f98ca30ac1618c1885db1d6c17644eba4222f62230c59d193a32a2227c5c7105e26e20fcc7510eb607e203dc0e9070631d4506807b089e28243ad82ed12622254561846113e20a148f989ef232e276c44d89e488c3113c5048a0d01d20e8c4f9846101c612764b289ee889f283463a80e9089e0e8c4f9846112ca27bc1dc8610889f113c4ec8c7501d227c444689ef0b3a01ec14289f1141a5dcc01489bb13c9113e63a85db141a03a42cf812f089e0e8cb0689f113b62efcb0789ee889f04bc91e846080f728343e78c7501d20e0c141842313e627c41d9844f13de193c3b580e300f628242d492c528ed113e141846118ea05fc211844f113e153c91d8a08889f1dd4141846118ea05348a380c113ca17a421189f113e60ecc50687a7002a03a41c1811f03262d94504859d237a04bc099812b1952113c4ec8ac1014a0c94502813927821b649278029128e142446989d709d612745004c75a5ae27cc3e7828f24e50f661d183d897f7160c2ba820b041a05cc2e385b5032e150c2a494ce853f150c2e185b509b62ebc5fd85810aea1ce414f4bfb936a2fec5ff84b517f93176646826093d331742a18c75191a16d413289e9009a18fc2e385470a9216042ba87670f3e0d048a44c7598ba150c95085c7263131762bf8575041a083c24a4b33841e1e82473c8e704862cca5b0cc5d1e3609245b04c71851e0022636c28f26ad31767f0824316c1311e623823f04863ab2623cec304923a9a56fcdd71c22372456f8de896c33f846ea823d1b612cbe61e8c3f0b9d12e625c8117181e134a56bc097217925c6bbb8971048608f46dd4ab182a201a2539c39726cd2616685823d1a4925de75484d2900339bc35e44b985e6134a1c5c39707162dc20a8c28d02a11076886858d02fe177425092410fba3d2220dd41f14ce031c54844179c9239143828e428623398472e87051cb5054620b8151100a0a0c4d2841b097234dc98c8183130a0c4420e8801032a5b04a588fe112ee28d64e285a511a127de9b58ac113a92616141841b187612e2473cab11be11376b3089c489730544141880507b9054614188050622105c20d82690d3212e426e8c3b032a14e429e968708ae231c23693830bf2176c2d0932f02a2028c0e7808d188e53c2434cf5d1c2a092484943cd8d32062473783cd11cd1376141841b062209a434a84b9100a107461d8ad70bb62004a4c86f12c5654ba25cc28308360c441348699100a221c25c86b91876) (q (ReplayFast.packedGroup 6 0x28cc977893d116205fc1c1910d251e0eac487840a82c305bc09f80b70fea0a7c0c383ef100e2c8454b8161027e137449e88b1027e165444f8a748b7b1a9cad24595827e16540744161827e03a408f83e10eb6175426e893b11c22ad4544816114f621449898a7482c305848ba4595acce0ed453341618682058226ec0e92baa4bbc2118a7a87df04fc14f81870fea1ffc1f784dd023e2a5c074875b07062a242ca8b3f1531137609f80e9113e2a5c54c80e314e90fbe05b873906821b520c3c1872de21cc40c98015253e0504912817f0bd202dc074815d08460d641ad835f06820bac51a81c5041a02946e785cf056e0004619824717d5061e00a85a5030e4a7c0a0922502fe17a405b80e9100e2c843b8933923361f7c3f2828504ca0fbc26e825704c20d045a696a9146a2da40c9933b225a4b54052876d0b9e23dc56882b718d113760a0853b0a7a4a1c97189c52ded0fbe0a09428853f169409f8015016e0a7c4038b210bce1dc41f7817f244a050494f81872d6e466c3ef828504ca300c3c693772536064c093812d0b7a137409d84f9110a4b54a8b45bd8f1a4ddc403814123360a1413280150b4a061cb5b8a090b7a142428e8fc51dd516f6403814123360a1413292250fbe5adc00a85a5030e4a7c0bf87710bce1e349bb81932676514c27c95ad0b222ebc4da8bfc87df04fc00a85bd07dd058604892c7238253ec4d5816087df0a7ca4088070bce169400a854328ee04bc2ed8cf30bc224d464243e1827e2a5a14fc7ff0b4a005405b85ef07c217a40bf922502824a7cb5b83ef0f8a0d7c1a093772536064c02c89c5014a173c2c085470f3e572c09d829e8f8b48943ff83ec87df5adc94f814102fe17a42d2812906721dd44b28721113e581c09d82850326099427c829f0b210f862f787ff07c20fbc19c87c487df0054074948128ee04bc9d5878d2c3a0fbc02692c918c91f168e4948087c317bc0c283e08bdf169409f8015030e16f650f8a9282df16f400a816f0b4a061c5c787f50bde1f143c685d501d21d6c1c18a8116b21ea46b58b45028a227c8e0811f11ba2dda3e2cb8f0bde1754074875b0b7a00542d2816f030e02dc3fa812915022d646b58b448bdf00540b78a1f171105860b08a37235617ba2dec01502de287c2d28187171e03a41c187f515022e242de8b9105da24c456191b317e22d122dec42302de02dc3ff880b0fea03a45c78bbf0052555c49d88e10d5200540b78a1f1712175405b878d1e560c14483888b0b7a047c55a855516ee10a404893a68b7b03a444f8b69277505be6278b89124a2c5c5408b8f177e05bc3fa80b71806313c5c487c5168a04bc2a185e70b4a00540748b591ad6175c24485e10b7a31964dc923a989f2e3c5df816f0ffe1fd405b8b1718061e343b885e715021694074853f0a9617547958907189e0514390813b22ea2d64977893112764b7c470849b190612248db809516ed313e3fa8b8f162e2efc0b787ff0baa2a040748b451ad645d45ac4c038ee22d325dfc0e90ea21d6c96e416f971e2e4458b8a8101d20e0c3fa816f028a2d148d98bbf12862d64499818505da4eb45c4416f97222c5c5408b8f0b4a03a41c187f517e22d148d9894312660bb45c49477025e1e340b74bf197221e9c07483830672227c8e4811f171255bc176856b12622b0cac787d4962f2e3c3fa8141285203a4b5b8b890eb605045bb8595162e466c5ac92ef052624ec08f88e12dee46dc5bd4b17ad6e2e245bb859501d21d6c1c18c4f172217749588b3e8f8b0cd48e44129867204a2139c27904e61f1407e8dc0940f36cc1238f1c929b246c119486383a6218a441cbf1058a300a431cdcf058a0c5a421c26d12c1202e0478c651699195e0768f0f04d63de432b83a70212391a163c2c7101641441618f0290170b6c1628ed2858f3e0475a82c71e6d1e1607d80ff1a11195e6868f711e1e195c75a47538ea61c2c3828f7e8ea73dc437e8f728e574e5481b43ef8ec20fbc4314305825a486a17acac1154902de17a826502a20c1400a80e90e6a098412b87890f2a502440386270a9a1e4c8ae819103261cac33f80b70096277c9fd91330f5e4822395c2f5045502de07494532b5a1cac88e80b7056e210a395d5ad0ea50bd61078151060a0054074878505ea18b4395887917a6179c3ca828507ba1e2431381850bba2a7a3c2c78910161e1418280e90f2a1532405c30501d2373c3c4831705761e545f347858326054418280e90e6a1e543c48627132e0a1440387b102e90c160a88304862f2534405823f049a402a182d411062e108c18287e5162e1e145518c79042e1c823c2d4110f260c5c21183050fca2c5c3ca878518f10ebe5198a3b075e2892182c31708461e54a088305140e2a8c4414a07840a50ba441c7950f1257d4a0883170846098413287ff140e004c115867f27f6220ca8885dd28a5220e074888309ae4472182d411062e108c18287950f26325410b8172992b0c5c63cc22b17b1153e2a78a08860b04647708305224657fa3c2c16f028a3b82308c5dd18f10d8e51d813f142d0c5ea08828506b21ffc1e387950f0a0c5c3088362862f160cae28205062d0d8e3c4879528221ffc142836106b20f1c941820f192a192c1b189550bce173c14a886b246e085c27d84ed0219325607481930bba2f9c18c8757129a) (ReplayFast.packedGroup 6 0x38600a8193022e20eca3284a1014a135c307852924625db2055c285100e02341e38295145e310c03d8161016e03a4055823f0eae33443c680e1038902ae686865701c208040e2400d850a201c04683c7052a28bc621818519361dc42f3807b016e5a0408580ab063200347918e4704e2068c533400d81b2310c4038285030a326c3b887b10bce01ec0b080b701d200346938e5f034603840e2878d066e1d5c88089a9107503861ff815b1429003611f8e2719a236343bd800d04e20ffc51140d980024c445ff40ab945e177490c80d501565c048808337107208644de81f700965d1c91b40bba7761e34163408d95b20a141af835b06b2061403d8161002a03a40468731280621e49d08bd3100e12b42ee8a9b2a761f8c0cb92152662572c14a80d504ce07ec07080eb01b2084c08684c7000205c405d8c1e82e307544f3888281772fac6048c3701762f4206cc0e907aa189c4c58529098e2ba47a1408d95b20a141ad835900f6058405b80e90fea0234646820d031a04e4403953b052a03b410581fd038a00a40b886a9034e191c0f081c7057643d48058d731c5a036486d41c7991a186c7e58deb1a6240e40e3905083c31aa464681d301d20e0c3a886b52aae33e4199893910de09440f0904f1a62036481c41e185720b9c780826f1441069e7cb82b905763af435a8fbc831b01ec0b0809f011a083456c828506b60d6403d8161016e201ca9d8029041607f40e281710d52412487790051ade3edc137815b05ce28820b8c0e9230e2d1c09f8a18811b023409cc07b02c2027e1488bd8811b2b64142835b09c20d646e78343016e03a414a802901da02340e282b705621d4c37e8109021636e47918e471a1a014c04f815b005e504a046c28506b600a456c84e106b202dc074878d10c6023437e82b0811b01ec0b0828506b6082c0748359062e5de44318f23013a02dc1588bd90686023479186870c8a1b343a9820102123c3c13a8e47234608a2046c291005101ee074808d00f61e340d380ed031a0a1409c835906b61cc4109820b028e253209cc18d034e03b40bf81af2c1616340a5891b02721a645c28a76827301ec0b081e1042606340d380ed0402082c04687270e620a140b8878d129a138418b8c4304e604e458341a7811a1ffc1aa4171811a1ffc148832f0bb601ec3cb808d0f1a57d400a87871952057421181710a8617a4b36829102fe069c398894c834f069ca2d80a501fe040407c82131971069e2ed842302e203a41b28213028d061e90a93312e55051e0c380ff02022a8465e407b834e25940a3807b17221fd40b0808d040e01ec05b8a3b053e176c2a185e901d22d144468b59084659b439881c4853f03a41c18a5680f7081c0a3808d02c21fd420a829f052206f403d429f94a60e0c3d38a2d15760ee449f420782c207844878a3b01d20c845a241e1acc60f8c0d3c285031b0a1c046418781fe040466a416fa3160a2a0a3c7ff011b051c0468807245e32820a3c807011a48bc14281472c161f948a3858304ca05fc2f480150a1230d42ee860f08aa02ac52e41478052201c046960b0fca48bc8a38b0f0b1a05fc947828504ca005405b80e904ae09840c38aa502de051c0cb804b008636a4a29416f8a0a05ba0c3d48b015614e40b7c16902de27942028a050da6410a0b7c0fb01e2105c36182b71cc505a670f8e1d0dfa38820a3c5b70bba5a1a06bcc5101d102360b781ab100e02340c38955045502360b781ab100e058400a80b7031a17244aa8265011a035c29d853d13ee5bdc0258c8281af06ac0a3801501ae28dc0b489f70a72523421a813482d3012ca4640d784ca172400a8485190614e44fb804329190236403818d12aa09943ee85b902de051c2c6857d0ee2058400a80b701ae007c247808d291a1bfc09a91ab08761e7c4df82070cb1035e0b7814d028e052c0d580d7031a201c3d887dd12aa448c2e4858d09fe02dcb64816904ca058407280111cde523437f813503c206f40d38029075e243c14f41e193c21014818416993e60394132816101d20044737948d0dfe04d40d38d3904c203ec3ed8df71bd205a46eb41a7802a1e344b691790bee181456f878501f61c8c6b389c11a4506360b781ab034e16342c188070ee2005405b87f3031a17a427a853b26b61774b7b85cf014a131401f80431b510636403877102de06ac3f981a701ae0a542118b0f0b0617a400a80e9031a29744fb80a50ac65c04a2d883b0ece0984350418d900e1dc43f9826501d2183c27d883b03c21a843c693bc81af05bc0d581a7028e16342be88070ee2005428480d705ba1fcc192876d05e2177414286b9031a159443c860e864b142400a80b7083a27dc88e808d26f90bc61328509034e00543b685dd0c1e13640528a5c85bb142440385c90fba255427f82650dfe1db206bc509002a036c06b8187291a2554309804b04ca139495b41878ee21fcc1158165050905be0c3816f100e466c0b0910d07d213a20c3c80702fe1dc42f480150bb646f40c3910d0fbe13e214fcc5720d9061e2ed82dd123905be403919b018205843fa816f01d2294c1928b7102fe0e0c0de910d251e28341d585d329422c1c2d6853082df466c0bf80c101d20e0c0b781bd221a4a3c1d585d3030e2dac5048b0329422edc1789666830f03a4192838311c649fa0b7c0e9149e))) (q (ReplayFast.packedGroup 6 0x16741ef923d1426193c654912d05ba19bc5e683ae85bb0264099812b0bb600341ef859d04ca00543cc8c450abe1854b168ca518fa0b744fc8eb720060ab671290d313cd09d6211827507da1674006927a84eb1674006927b0846176c2ce800d188a0f54132801501d20ab41f090cd219240dc27886fb0e16431c1308f6304ea3bcc162812b02664344109822b0abe31f21f0c423170d0f56143964e87a300340748c6f187a0b0c60d43cf97ee38a21e1c519065d0ef63638b6084932cdc12487fb0ffa2cf2124c3bd07ee03a484b840320ea385c115824904163d8a1dec3fb01d201a21d7c675042a2a1c3ce43a5841e082c5a78332827304e40724365832a46740cd42f9874a08d211bc19b2706060c17c823686bb1c0c3848b1a86ab2df45e0824f048a375a199c20f16490c967b28d08863308ac20782850456103c006835906ba0d6c1af8319066e082c109820110e60034074860b1112064c4a98a2f02de4aac4af856686330034074879b041e321a17dd61d263e25ea178cdbf01f6344216ecdbf1a223e0c7be8f6d01f6169a158c00d01d20c64b278e8484eb003439580e884e30fd413882db05863e62138cebf058a3aea119cb9507a22a120afc00d12a502a6b9f8b44814b003405283412d15029600a8341146a04bc09681270322064c00685a501d208cc047820d042e025432791f10f3616042c3877104761d4490092c1252e4b5405285cf29ce0e8c1b4842306be373c4a98be7244a114415b9631017e12641e785190162281c26140a5825e04b41198095001a0d0410b879b2582064c00a8a350b4a0644327823b252e4b542fc877123e2057c106808f11a202a4a7b80a50a6a06b49cd873b00122b54a26842304e108ce00a8341146a00342d282eb253a31548ed92bd2d0a15c44dd8205025a04bc225929b253a02644688193002a00340748f2b0ece241c3a392d51462002405494f7014a5c0429485330fd604341198d39079e03d471d4271801a0d042d2952b011e085c04a864f0f36161c3b892c1047617e494b94cb25aa22bc638800d01d21d841e787db01e20a14143911502ba3a1a11dc00d294d0576b2780178fea005c13896ed04760572138c7f5295508ee1478017802e00a206bd3b70f5a594c34887712e1a0ef200bc23b0fea4edc3d696530d22005c14180d704e2072c53e80d705064edc2e685b90d6a066206bc283276e1eb4b2986910012035c2e48661291a225c0d9c63b0ecd035e9db87ad2ca6005400485c90b7210643cd87cd0c62136a00bc7710fea0b7400b87990b4a06ca00bc23b0fea5bb413a80d7276e1bfc2e48c8305e202cc3d685cd0b8a16e43b896530bce1e4431d89cd0ece4afcad7855f086a446409b8017064906ce3fa96ed04ea0bc416e877126e21e642be910d09ce0cdc27440d784ea0b743fa93b70f4a1dc406b81b326e21e6495a82b081af0b743fa96ed047647c491293810d46139c5ac8b8f1502035c62c83c3206506ce3fa93b7036646aca4641b385e21e4413a82dd0fea5bb405993b70f5a17342e285b90ee2594c2f381b307be50e4099887b139a53943298651257e56bc09b82fb277214cc1928ca719522754b37892d00be028c3518adf01f634bc6a982ef1a310c9627384a916b22a043f88b7685f758b4247810b0a7106ce178879104ea0b743fa96ed050a4edc3d285c50ee2594c2f382b1045606cc1099292836703a429e911d03662c3c0a684e90d46442cba741b383661642178c27505ba1fd4059823b276e1eb42e487a50ee2594c46585710f361e843b3863b19065c3415842dd8fea4edcb2980b30f5a1a444ef42b189ce0d8c5c78b8918b21f2a13ac7f52dda025c18a8275053f09cc5c74275870a5d3a11dc7f5276e17342dc823b04ca066a139c38d16b108ee3fa96ed04e64edc4aa809716161fd49db827312aa08ea139c7f52ca64a0c9db85cd0b8a16e400a86e314b21fd493a8c6c84e31fd4b2996ed0d7e09a212dc9d716320e3c5944251931a0e3c4d0423b8fea4edc9a383dc845308a46a990bf08e24312114c2291aa211cc860422988d615ca103c397166d07de9e184710d5e29120f0cc25166d071e5d6819a834f0a0c1d1823a801b0544006418d82b627620b0c3e1171d04fe0748161027e05c6549875b152d05865c7875b17110116022881082731794bb440bb8bba0f7205bc0e906c2265c05b407b8846176c372400d801a01ec0b08c78816f03a41b483610d321534313883a811b34841238cca801b04e40068285100e02341e38295145e1ec42f3818500f6058407483610d7a1a64008802128b604d490c8319017603a4105825b082100364038285011a061464d83c7052a28bc3b8807b02c202dc074800d191a083410581c502e20c640c6923b297a5c641ea95091dea0b4c86d418d991a045c35a804912b105c690c80d50ac6148a070cd271bb640147fd8f91015718745ad400d82c201ec0148807050a02340c28c9b078e0a5451787b10bce02dc074800d046605c4086818d01b202ac0708f231d8a1d5c167878d0389063638582fa82e30a14403808d078e0a54517800d0466310c0b0807b0052061405b82130126071429483ff01aa2dec28b842081570a14403808d078e0a5451780d9001a08cc0b0807b0052061464d87b10bce02dc3fa810d01c248ec055813f0be9) (q (ReplayFast.packedGroup 6 0x47c13a8359001a5d0488b42b1a1f21abc244427d8bb6047cb4c4275814e00344ee80e884bf3174053800d04c2091c7fe820f200e57dc45f882708e207f43ec8f9284af004c053800d1a52091c6ba4233851e0012049c013001a03a46888cfd05b635e2009c20d0026084c0068dff180e024c05380e91b7e0b4416782b71c66369c6f7811722e206844a984228343262431a823313e9024e1098013014e005400680e90506301c6ff820d1b7e26cc16882cf056e31b47198da71926045c08d917111662af400240138426004a02fc97f04e9007e049933a80270834074800d0026007c0d08c5b042e06440c9805e8027007c0d08013050608ee0528bd8802708ec17d823b023606840a68965035e06b460a9171060e004cb1480a52dae49da11dc213042e00343cd4231814e0034358401f84620a3c00f423384e2578200fc00d041a029c4a9941701d2084c11989890c6a49c443e8c5b001a083405381a10466084c4a99271002a18d414289b7282e26243ac818f0bba52b411887330086064405284ab153e2f6452e8745003e061c63191b08467003410680a70426254c6308231801a08340538953282e085c109823113ea1e6a118c00d041a029c4a982130009068610b81a1041a029c00682910462505c11f8953131e197c4fa800d020a392c08582031e26003407683a706323d8a118c1a10462083400682651f0643c4082861f1d3e080c7df85f115910686118820d014e00348068c5f0cbe085c0d0829113e90686053800d1e5203a40d0901114da045c1688fdf06da02249b84231841a029c34e800d12a608aa0d3c00d01d2369c1698dfe82eb029451d40b9802a118205bc5e90bce0fc2053c257014e02dc1d1825e816f029c1bc868f050a0da405b863503ae52b448385dd0e5a1ccc0ba8699173615dc2c3858509aa004400687a104265b9c99d923b0895029e05382330172323435a888b0c7a004417440b98d3202e4053836906ce0d6c1b081a7014a08c4a2d8f2b08da08d4998823b07a205d42ee960b013e0ac211dc0a706d21a641b3945b06b60d8407493ff058608ec77793bb1c6e09dc1008ebc84774ffc1b4835b06c208ec60981750bba02fcb0582ee847703a41268d9f1af6366413b82b71b2a08046cd4231814e0d6c1b480b9034e17a4052800d1966027cb2741a7801a4eda05cc3a3014f107c14281a7017251bc11888ef014e0a3c20c80090bba4b5426c94c104764cec0cb423b8bf210d4241823a834f0a1420786bf001a2f1a05cc0b928de08c430480212cfd02e620c827d124e0034074854d132e069c05280b912250b0e07480a52d5e0484150ca3b14aa1fe45294271802a00349f7859d0cd508ce1d180b7801a02dc3cd827108460da41b080e90d320cdc11988730c16222441d40b784e2108c10a80b684e30034199423385860d6c00696ed0152108c1b083690e9e029400a80e905be4ffc13886bd10021a5454386150f324dc48aa93310bba0a843b482c7017e0ed4357823284e30d6c211836106d21d3c006879b05be1a6497a96ed015203a41d7822f0d1e0804138858f0b0e300436f82c7017e445c177c6af02c109c61ad800d2dda4ffc211869906c203a43cc93710aee168460086df0ed209c4222849905de09e481d43af801a1e6c18dc0150c2a08044e942df85be17e42fb835b001a5bb40548423014a0da41b3836101d21a649ff82350032028c0fd831b26624dc42c3945a86371da413882ef04ee09e473242df8bf217dc006926d06b6057421196ed0e522e3437c42c38586108c1b48361001a03a4439860b11121a6441d42c386b60ab600696ed0cf6593a13ac275001a03a462d822b042648f415682dc84eb00340748def058636fa06bc4230b42024c06b8213001a03a404984230b4219fc13a8c4504560b7417882ad1bde0b0e1618da685bb0294211854e855b003407482f101f634d41618cfc84eb003416f40d7801a03a4a958c5a812719fc0c9819101ae024c02f40d783260644143822b007d017e0cb80a50506409406b954f04ea1dc402f40d7801a16843278283014a108c64e8bd8807f065c132800d01ae00fc19b88d70f364cec156403f814a065c14182752662108c1328015001a0fb45ec803f035e012c2c68da9055b514cad6911d22c20cba06bc0a5050608ac0069025050e095c13082650ee251541d792f506360ab43018bd905ba1d9c06b43af8506098411580a50ee25154143825704ca003430b83df07c20f3c2ba887307b618ec94983ae879f1dc400683df0c2e17dc0528283204a09941e793b72ca62f6406b960b2e1a48dc31d937d0cc20eba1f0c0a509d50f3e0528771001a0f7c0cb9215084617ec94c86170bee0a0c812826507d607ec1f083cf07de16848e583f50c7628dc0c343f5a41656748d58a3687df065c132800d01d20ebcad6933b12be00a47c186fd1f0d0ebe0068ed90a7a0eba1f0c1970ee200341ef86170bee1f9c43592370b9e519427b84ed10065b2402583afa23a3adc8018f7713ce389218dc2830846098411580a528aa065c006902506360a1c12b826525ea0ab430193e904020cdc1f582dd0ece1e644e9857d0dda061a156c015137e00344f68197142621ac91b85cf0c2a13dc2768c452d924cbc88e8eb720060ab47bb42dd82fe08ac143825704c2005400685430bb6) (ReplayFast.packedGroup 6 0xe8c05280090002029c534896b043a00a401d96f729624d9c3548ff280770e8c053838328b22a8c6218be3296100de207828f0746004c00080a701d2310c5f38dcf056e00dc534896b079208740148bcb0d523c8a01bc0170001004e1198001001a004cb27929712e9004e1428015001a0a4439687330e3e318431a9271136e004c01b85770b0e1e8201bc32f0002029415094ad030a005400680e90eb226240d085dd06262af455b963100de007c69c954f2779007e0de8ed4802718d400691768003029c00f8037003e106401d8001003e0a0c12b800d01f6083c646801303fa097c0ab403b8466007a000c01f083200040068e330076007c14180e91bfe069c15d80928077000400f800d01d238cc6df841905a237fa000c001003e029c01bc9b3083208ca000c01f0506000400680e90d6a0f5c10582e51bfd007e053800d007e00dc02f803b1c660eec05d8013006e003401d8cd7007e38cc00f8e1b006a00041558def00be38bc07480f5020245846c882611b7e0adc6ff91b90f1e215442b8e2923fa23b423885991d9612b4a1e8e308177098401d8037001a00fc719801f1c3600041558def00be38bc0098cd701d236fc15b8dff0f1e38a423889810402373201dc05f006e00fc053800d01ae04644a9811b0076007c80880bb1f1100ee08d802f001a00dc053805f0232254c06b811f007e05ac80890e1013a00ec07d846f203505ae08d803702320034053805f12a6000407482ab02d63ff47b6903f013a0adc07d907b228a1e3c86c416b82360034053805f0232254c06b84bd02d610bc45f883101f6000a0b5c00d006e029c02f811912a60004155811b005e035c08f80e908e211bc01d8f291f9e401c15b878f1fbd00ee25e809d0d0a45bc01d882d105222e48c18433052640b208dc00d006e029c02f811912a6035c01f80131a5235e4688801f0c4a236c4f3411980be046412b82608233075c06bc05f006e00fc00690f901ae1ad413040d78026003402f8d75014e403404e803701f600fc87c89531f06007c86e862b106d017e0009262806f00dc130805e815711c4803407b8be220a43de405f806e099401f8013014e003406b805f202235e471980bb21f1017e01b807b0156029402f8bd881af00dc009800d1a223ae41788155014a08ac4ec407b80020a141328013014e0034130807b1d9233f475c8f051b4e02ee07d8ae280f7035c1308013001a03a41678d111b7e029c79480bb001a03a41308c5b000252cc8b881190236004c0cb816b035e01ea05dc00d01d2316c00094b32c3a0b8c13294430175035e01b8261001a09948448f4b0c4a029c7ef8dff013a004c69f80fb106d00fe0008285007d024e0008013001a099c5b78d3520a6075c6f7403f807e029c00680e901263f7c16882611e51024e01f8013001a03a40498d3f05a20984688409384ca00fc3a88001001a03a404982611dc6321c55182e301764b6c6ff40bb813a00bc07d80b5105a45ac05d8fbf28c63c4a05dc0fb005e02d4416882110ba01549f386230bd6056c41b8f4a8127098401f8751000200340748ee3190e2a8ca7283032cc64fbc09f403f807e00dc130403f8ea202ac0528bd902fe0004142800d01d20cdc01f80930c1657d4b7b8a6305ba035c0808707050e14f201fc01303260a1c10a803e815700046504037850a00060fb800d014e00dc05d842312a6000431b8c390c5a263c31a82310bf6004c07483372202080464981c3058a36fc0558d1083ef108c05d800d014e254c94b80018002108c00680a70176254c0fb82a918c2091c000c0bb001a029c2118037282e254c0c981850d161a344b98b2f000208fc6024247884602ec0fb80a7001a254c154872d0e3e0c6c211800d0176029c01b8953184e12b443c872d0df6151ca0b8193030a1ecc0b78013188107de2118037001a029c05d941712a6064c0c283a3002626243ac89f5295a12b437d872d02be1d1c0b78c4082bf0054006842312c62b2c39981850746029cae5859d150e04ac2af827124ba58ec19b8ca924022a3201bc0bb006e108c053800d1d923ae411f8da6817700dc21181850026029c0068c8d041e057c7648cfd1dee3bfc30e8da7183a2fec123809d1e0a23c431c8efd0e6602ec5d2415f8846083c6468013014e003429186b504ce082c2fd875503fa055c0af825703af03ec12f415f802600340748cd71c52386c7198dcd05760a749758def05c644020abcd7521ba43c471780ab1f7d00de13e8275023e108c053800d01d2055c01b8c8d2e325764107820b02be075c0fb86fb0536155c23884ad0cce309c47d8755116e0ae417295f720a50a6e009800d01d234fc15c8d3483ef108c1d1829483af0034074907b057240fa0afc00d01d2421415c904c806f108c13e82751e56047c0c280a7001a03a40af88b32b9652b40eb881912c653bc3a384ad098e462c3968743187200dc4c795a10535057e21180a702bd055e076827d04ea3cac21180a7001a0a4440c895304fa09d405284230026029c00680e9191a5c64107820b11d61d5415c815720a634d482681f7207d09d6006833304ea047c00680e90c1652cc1ac82152e82443213ac275023e029421181850746065c2ee809f07b909d613e811f08460e8c053800d12a6323413a861102c204fc1584275884600340538953041e))))) (q (q (q (ReplayFast.packedGroup 6 0x17749978147227a27ea01fc0010d32188433b8b05030a516c0ca8001022e4cc45ed403b8002134c1348699006e221c25c899f181e19dc434823707fe16ec4f980f91506231c0518eb12dfe2f6a00fc4d325d219ec0008957012e0e5c1c88037110e09a439d97410d72007c541821317e627ca01bc0010a121cdc60b83b112ae5d04269809707220e5c5c7801f88260cfc8869366802f00042034013800255b2004c009201a093c6f0400d800226c2004c243048a38ba002c1950003000420c801304c2083c62e800d0f360a3c35a8009000a1842000c0170076004c1308285001a0e7401b96e9003e000201bc20b0025000600b801304c2083c00080a701d20a4402f81c4803f005c0098261001a18e41488974802f004c1308017001a029401b40178026098410581fd052a31741068001001a005c36487330cfa0294199943b11660cbc1d282a12c620b0ca6b806f007e33c200bc013001a0ccc053801304c2083c10581c503fa317400686b50c7a4fa448680a5287621f401f94d70749004e0098419003e005c01dc0010522593a00fc0130832000400b83d5050a000400b964f030a007c0498013014e0054006821504021c7c11d910d0afa16342c79741244e19649d98880803f02945ec8001002e007c053923d0075024e0498013002e0cdc212801f0002029c91d803b858600ea049c013043e005c19b8425003e024c00080e92c9e0cbc39983f30bd248643ac833b02021a8201dc7a300760934120401f8172000400b80a52c9e027c054869d023e005c00980010bd206440c980b1081a029405d835f2c9e19ec06a85cf003e15f42ce85a12d5e58c405f83130522061a05fc49b0002593c05f925305220f0a00fc013081a000400b964f0cf603541af8359003e032206ac00d0b0224ba064c0130002005cb27867b014a0a842f4826501260054074816f0e660a442498c63065e58c42c8806f0ee61e0c3b7896d028e2a3c24c8d5c803f004c2068001002e593c33d80a505420d7c2f482650126005400685830b1a06acba0816f0eb21b9c24a8291098e58c4197806f003e35949ae8e888177004c058840d24c602a2058c013083202a41328285001a44342be858f0152004c9d985e90322064c2c1897304ca005c00080a7055a593c1ab974112fe0e043d9815e815302940098419002e0004b2780b10326148400984190126005c0008291066e0a849ff832f015206f45c88b83171e1e9c06394330db2250c4a3866911a62d4414095492c6102c600984190162000400b83d48163004c20c80170002593c0098419002e02c405d829100020a8405f93ff065e06f45c88b83171e031c36c84c08163029c0098419002e000400680e9062e0a8414280bf0cf60a44ba08bd9065e445c0de80b106b22e3c3dc97788177029c0098419023e024c00b831d000200543c88783262a0a4419b8bd9225a32a4150832f2c6202fc05496af00de47e205cc4190025024e1098012806f2f64b748284802f00dc1438037001a004c0008017081a029414296e9013d00de0068013006e000400b840d042a1dc40499371052a00340098001002e10344aa92ab014e0a145178165027e0c5a049c013006e000400b840d001a255419b821504260a5495582010ee202942f3831d014e27d43c88285257e06140b284e7005205843548a810126064c06c80b901aa21ac25495af0c86528c06493f90a96157c3878ce718fe3a2a05cc0a701b2064c0c2800d0026000400b840d12aa4aac3b885e723565194070810d0ef6494411f84a90192391a049c001005205841b186a909ce0a140c289f50ea2029c07483832432541491d8b890242165c995803b9d8a08fc6d140378846004c01d878f0f2209940008017081a1dc400a800d04260cdc11583eb125a05fc01b854b0a861d943b185db1426185405d80b9247a024c99d9505223a035c6da8e191c3a21d466640d781f6357425e8d66817758b42af923c8173150c05380150a7a14ec648912d08ba127a01bc0130002005c2068337014a00da01dc0130002005c2068771014a00342118215066e08ac9b88037800224b4014800109d21ff49854013806e004c1418001002a003401d86750cf619bc21189272c9e26fc4f680bb10d602e205dc013045602941419454817300ec0098217000219ec141822b125a003401b964f102619fc074962b223a34e407d8e22807700343cd803780260a1c00982650506000400a800d2c9e00dc0c9819100760f6c93880b914f231ea05cc86b2555024e21182650506157c65280b88077108c155828304ca08ac0c980012c9e1dc40ae80a5002a003449684eb17b21a8c938803b255627b42e48a790c5e0f7c62a853d24d613fc0c3403ba35606440c985e7014a005400680e90fce21ec45793311e5648542e184fb044e48e45528043185244745e4958301ea491201bc01305060004b27877102ba108c05280a7002a0034a4692ab007613ac5ec92712c3a5bdc91e817f1e56065c37985b5225a00dc55291470afa1e84327867f2222013a01bc0e9232650f401b403b802608aa01bd6d7129d004e01b828500260004053800d01d22f9c052803b007e5ba404f805f8d46139c1908174807f000407482a1064202a201dc037014a0a14000800d06125c5404f857d191d00de207801300020a3c1468037002e) (q (ReplayFast.packedGroup 6 0x334109906301b22cdc000810f042e42ba087c0010df61b3408c805f2f0a42e414a80011eaa187c066821320c60364050805f03b2213467d887704063ea457381f31fd2424c8e9810f01ea3ba2087c0010146016402f8c890086119c087811720520b9cb2690b70f161e0409c40a1800202846a48213028d04fe09f90ae828f00040a390af0142085c6a44147800203340508d4920c603648538705166d036600080591eaa2e4c1678ee90086045c2338268814300048538f55006603640a38205042a3ea48318aab0c2e18ac314909d216e02848da8b93059e1d2477482ab2202157c98640a1800201547aa8033014221520a3c001214e1b348578d010c3e4dd206cc001214e0334366805f02ae051c05188c70d323ac470480fd01b2017c0c6800100be51ac2f98ae4828f00047aa82051f5200cc7f4814702bf09bc9f8885f104a1a1c02a807700e2144c28e81a882af00047aa90a7019a1b348578d010c3e1914239866311f6240445b882502ae3fa48dd8fa90402418c0ad971c82af000408c90af00be322464580a308da231c14a86990bf2182400f8eb1031630343b3854b0ab6102484e40e980022d8a066c0011cf23d5470480e9019a055c6a4807b00021cdc02f8295040a3ea49f1844910b5055e10b80cd8002033484e90af0c8a3d5430f8e0900be055c6a480ef00a611c4b0c940b104e23b408c86630df60a520abc20300023d548578e0900721b3402f8fa927c6216c430884f11da46b408c891b00023d54857861f21725e14a7c4119800201ea066c001215e046406682131a91033600080cd103a33ec9f182011f5103360008e0927fa05dc0008f551c1203bc029803900ea118c02f809b267608047d493e3019a216c26f884f10565d8c00f8ba10a6d04660008f55215e187c704803920c604646a480ef00a6057c774816500ea118c0ab933b216d05960008f5520c6382401c82691912322c40f884f2c965d8c4b78b9323560aac1ba84cb030a1f1a0afc039059e0564a00964a82af00048318b6d03d6215208dc4632675046600090631eaa12141018fa91eb20b3c4b7933b1dd103a60008e791c12026c85380f301d2352408c82031f5103a60008e79214e3824079809b01d242bc00090a7000239e408c813e81d3187c322870508e63aaa03dc15115c9017e000805f02ae352408d90af1c1201ec7aa803904d239e407680e91f520804831815b27fa207c411884f1096592c5c98329037e424a074c00101d22b941468291100d03a60008c890456055c6a4807b04d2322c076805f1cf2382404d811b215e05848498ac7021a057c074416180a609dc0d196f922b1057e00081571a92046c857805f1cf2382404d829101da1f9485a827b019a258497e84df213a118c265853282af000403d826900be39e4704809b052203b408590a704060a3411582131f52418c08c90b50d7e1cf4618815721261f94572415784ee068c1ff8a64827f08147d4411b800204fc6a4811b0c6218bc85b807b1eaa055c4278b6d0c82418a0abc00100be39e4704813f1a92207c9fe814782b6036606c9062827f000402f8e791c12026c076810b0412429c7d4813f023242d209fc00100be39e41048fa90216429c08d86312e4642747048291027e09dc849837315c904fe25b8af88237000403d826900be39e414882051f5208ac10b82151a92418c08d90b529720a9c35f8ae50fca1e24849877912de09dc8cf411b8002017c73c89c91c11033602b827b2ac901ee00080cd0c6607fc03d8fa8819b0004857811b0002051c09f805f1cf208346a480531c12026c14880ed0c7e526484e84712c32207441980cd15ca068c3f29092827f137c09f8147800242d41068d491c12017c73c80ed03fa3ea403d827b0c7e18cc84e8961215d04fe00082910ac6046e03d81fd1f5101ee000820d1a92382402f8e790236095403d8fe88237000407a85231dd1046602b827b2ad103d600088c481b31e5457240738c5e21f202fc00100e63d5402f81051a9238240178109214e03b411586b9118e42d406c8205042a3ea483180550c921b2c40e8cfb03e64f9c84982e706d640a206cc001216a429c8578d0108e6191430f93610cc63ea44808201104a3be483140738002017c7048109214e04146a481fd04aa3ea402a80d90002046c01780ed08d601cc40f88b724d203d202fc00104d2042485381051a92017c23980f480bf00047048fe9013a09a40828d49005e042485380ed0232017c84e8493096e07fc7d4811b00aa2b14039405f8002042408c82690396013431f86e9032a49bc26c92a10b36083c02f411b8002056c10590628233000413480ed02324274ab6873e823300047048fe9013a09a4853868301eb083c85740e980022b92070d0af139e0366646909c81af000469b40d58e3e1cc43f540c9800230c205fc00107261d6c85540bb8002290205cc0150c2902c600083fd12d102a60008f77215a08f480140a78002255a052c397171d017e000897d02560064a4a403f80022bfc125824f17d500ee0008198806f4bdc5c7401f800200dc5f68269003e1ffc40287270e6a134c01d821306820cdc01f897701265c1402f40938b76171c0c286da80bf0004580888718ea11cc134869917da516c99882350bf2017c3e384d90afe226c57f932f2dce079202fc001110e) (ReplayFast.packedGroup 6 0x23c8b189c703fe1bcca1f803d041e0e5c25c8b7f16f20b247b44283807e2e3a117c5db07c1061e5fc826882eb2104a234151807e0c5459b4069853e0c5201fc28d02a205d401f809700d20a0c19f890b07b229cc0c3417586e20a0c0ba80a682d70f840b5403f807e05d603480bb18d900fe141841b0d32073c1ae8175051e0544034890b06e250ac0c285dd014e0ebc01f803b09b6303436f87c7098608bc3d983f914fa44ac99d441b86e209a21aec28f02a20dc4141835d0a66548a1fcc41b24e50d76147815100d2242c1b88283014e09a41fc85350cfe0fb41ae80288a6b447429e84208a671684b15911d08410dc60a8828316ea0012000c00106e114c600086ee86bb00041ae43bd80020ef20e3c001038d0d9600083648a53000448f45238002272a290c00112e1144e0008ad6867b000419e4505800242ca170c00105c113ee000859e89f3000463a44f78002311a276c001182d13ae000955e89d30004473435580020d52273c00111f913960008c2a89c3000445d44278002109a26ec00115a5131e0008ecc83c700040f144c58002177a261c001150513060008966897300044cf44ab800223a2254c0011875126e0008b9680fb000403e44998002206a244c001107d11be000914a88db0004338446180021b3a22ac001135d0846000821088a3000457544498002536221dc001292110ce0008bda884700043db44218002221a20fc001133505b6000816c883b0004a2b419f8002067a166c001059910660008ace882f00043744415800241c2209c00129a91046000902e881f0004a47440d80025b2a205c00117b9102600086d6812f000404b4407800220321ffc00112090ff60008bb887eb000438643ef80021f421f6c00116010f86000938287bf000460743db80023f1a1ebc001179d048e000812287ab0004b6143d180023aa21e7c0012bf10bce00082f287930004a5243c3800255fa1ddc00129d90ed6000930e876300044b743af80022fb21d3c00127490e96000928a874700049bf438b800225f21c1c00123110e06000875e86ff00045564379800227f21bbc00120d50dd60008dc486df0004786436d800230b21b4c00117e90d9e0008e0686c700047d34361800238321afc00121550d6e0008e0086b30004701433b800239ca199c00120b90cbe000908c86530004851431b8002350a18cc0011fc50c5e00090228627000484d430980023e8a181c0011ce90bee000909e85df000485442e98002352a172c00121610b7e0008e0a85bb000485d42d3800239ea168c00120c90b3e000902a858f000475642c580023d6a161c0011ead0aee0008f18857300046d742b180023d3a134c00104d10ab60008d02855700046ce42a180023b0a14ec0011dc90a6e0008de48527000481342858002312a140c001211d09f60008eec84f30004809427580024082138c0011dcd099e0008bd484cb0004639426180022f5a0cdc0010335097e0008d4084af0004852424b8002351a123c00120c109160009066848700047d242418002381211dc001198d08de0008f50846b00046a2423380023932118c0011a29089e000905e843f000473b421d800238fa104c0011b0907fe000837e83ef00041bb41f380023f920f5c0011cb107960008f8c83b700047f341d78002374a0e1c0011fdd06fe0008fec835f00047e841ab8002337a0d4c0011be1069e000905a834300047074199800242b20cbc0011f5906560009068832700046a74191800242f20c6c001212d061e26985fc80d300040a8828300d205de1c58a5082d700040b5417580022ac20b5d1e31529059612790e880130004004901482af3fdc7ff4147800242947ff823d1edd04fe252950e82731284adf411980024c62083c00100d103c600a80e18002312206cc7272ca1033600080cd1e860b2c7a840cd80020b5496140a18c3e475203dc0010ffe01a203cc00129f9017e1f381b480a3000457281510002014485a8ae500f2017c56c909280bf000402890b500be0ffc8318727052a08541098201041642bc6a48fa91eaa191c02a8033235a187c42691ef19f60ed40f7407980f2017c4f94079800202846a4800100f239e402890b500f6041c106826880f7000470480ff214d01e600080f11c11014606c80011f5200040668051023201ec6a48079214e083c88780e08233000403d8d4900f225e2087c15902bd03360008051019a08346a440cd800203647d4800100a209540668fe881b307f402840798232014403c800101b2095203cc00100f23fa2066c0010dc2027470440798002014403d8d4900be082c10781fd20c627fc7d4815b00aa09bc0f7885f104a02844ec807100f2564c01a846311fe4272050c00101f6382203dc20d00a302840668051000201ec00080d980be246c57240cd80021924322813e80a3000470480a11eaa01448578205042a3ea483180cd10b6213c9e881db12de0b3c84e94371dd103360009063019a09a40518e0901b235247aa805f27ce07cc17182e7212640a4481811701f6056c51e405180020a0c0668269014603646a480a11eaa017c6448c8b0c3e5d8c426885719f623b4a0d86650df61c0c231847121724274a8884cb098a01440bf85cf19024632028c0010146017c6448c8b171655540288fa927ba48b413c82e321260dbc1f540d98002))) (q (ReplayFast.packedGroup 6 0x24ac1fb43c182fe0464500921108ea279450783c100520054a98875109a61d6c504859d06a10f061c48993128604644998d1d14010d7e22b807c85b70b6c1af4371adae01f21aac6a906e106262848517060902de588818907820fe2046c00106aa2d542348473011a357a01fc03f016d15ce01f90988ae300fc63b4567807e30622b2c03f14d5156e01f8c9c804b00fc0124557807e3c222a7c03f15e9153601f8a7e8a8f00fc62c453d807e1b7229bc03f16fd14d601f8aee8a6700fc5304531807e23ca297c03f2241144e01f944c8a1700fcb4444fd807e500a272c03f1221138e01f899c89b300fc4cc4295807e0a52257c03f1701126601f8b7a88eb00fc4f94455807e2c8a224c03f170510ce01f8b88884b00fc51c441b807e28fa20cc03f14750fe601f8b1887e700fc5ac43f1807e201a1f5c03f07e10f6601f8aec879b00fc57843bf807e2a021dec03f07e5094601f83ea843700fc5c840d5882e1362058c5dd0162172c08c40b180f60dec26c407b80f604642e084010a123234049821a80f701ec08c86b70e62115401f85c10b8e17342dd8b53098205fc0c280b107e20ef203dc11901aa01ec0c2825081ab04642e683bf0c6e1adc4e180d4877f00fc08c85cd0b82171c2dd84010a5e246c39487ef158e09a431f8ab284a300fc4ca8250877700fc27243b38b4242821d7c54313d223fa1a8c5db22f610ec6544249812e112210dc531074d0246048807c81b7036c1ae8b2d0bba0f8458f8b3902070e2408340db86ba0fdc00a80db00f2106450e40db807e040c59884ad06ba0fdc2698069166e2cd406d8a6f037228a410d85a52d722ce403e83bb0d4e10ac86e818b000a52fcb4e83892b96092458f965d084a53cc24c40db966a040c598835d07ee134c0348b3706a2528406d88df0b1a246420b85010a0e2ce428485bc82072cdc1ae83af02062ce45378d1f15b50ebe59b850d09be0d741fb84d300d228a40dc8a6f16721a9c0838389163e0ad459d84af28e61e9cb3e4371872a01421aec03f164d0d4620b80052272047c5ae807c867f142c3e986fd08e90ca642691b48637124c03e4095812a01f218ac4a1060b4b4403e42c5846a354c1a28d2e8317025c194405f87ce0f0c0c584fd00bd0ad63d883e707ae328ca36837e853f00fc37d8807020d0a663538050851f0e3c028421b825a001205dd29f250e247406e89c480fb00fc03e8b5f16ee02ec5d4828f1512086c5a5829914865adc5d1829f16550a665d3803f05322ddc1c98b2a853300fc5bb80bb04362d2c1918ba90ed62bdc984802905320a444fd4299807e0b1210dc03f16ee02ec03e8b5f051e259454440bb807e2ddc00f80bb13f60cfc01f801f017627ec5bb807d16be0f9c9128314817700fc5bb8029174e2cac1c9807d16be02ec5cc86a700a20f74115407d974e00fc5bb807d15120ad4595803f16ee0e2404b807d1512268c0dc8a430b4a067c5d185d50eb635aca3d8b4a80fb00fc03e8ba916562ddc5d383051696007c0148299075a0c7c1c480970f52599c61088ab115a16a444a887f1266473c3e4835125de4d443a8869d04362e8c5cc95bb023e57b4134430580fa48445d442c5837a2dda03ecba7007e2cac5bb830513460c6c4fd807d151210645d183b316ca038ca54811f1696290c19c937680fb00fc5bb957d007e2ddc182831b13f60ecc4d18b2b157e2d2c19c807d0b760b145d3431b807e2ddc19f803f16562ddc182831b0f565adc5d1835d12624bbc5d3435d807e2ddc94f80c1134623345618abb1696227c6118af7024e2b042718b9e867f06ec544431b807e2ddc18ac1bd14850c1604b838516550a3e147957c856b06ec4fd428f96562ea41478ba7056a2d2c19c8185077e0b160cd80052392174408f881717450ad60c28ba701c64eb45d1429f81c62e9a147c03f2c6101f603e8720851b12f4238836684fb0c6c25e823a84b709f416d8512814b029404f42119f7211c47d841958d1a516cae540a585ae0b54783409f9f120b1416c8eb8806f17040cd401f8ffe007c3b8801514b61e841a084d3050e0a4401f8037072e01ea00fc287007e169404f80a509a60e4400b85a50ffe314cb378291003e243c0ca401f814a005c3ff877109a61e44105801f07064e7c06a41f187265532052c5a10b4a16743ff877104b6314c3d895fb2eb61b34052803f17b208440f88b7b023e0a345c487d317050a3601f8b76814b00fc26980a500f5096e01f828704b601ea139c2b5208d062601f8b1282bb00fc5a24151a6be3b2a09cd36b03120f345f08e6f031610ca059c1391246569a034c03f00d2025c0a883910166275a034c017007e2e3c034809702a2070413940b3817601a600b803f171e00fc0148097016600fcb278069012e05741f3807302a20e5c115427f8b7217340cd4073807e2f62034c03f0052025c0398068816709cc18a4073830a4eb401f8b8f007e1fd495f80292a0a02cc49685af030a593c3b895fb0d9a05741f387b10b4a5a741d580970f761efc54080c329460a34375828f053e09fc10d834103fe01cc2b8429f807e1694b2787710fea21c448a87130cb64aea147d0e709ea3a72146d7010ac614e43b390e6816700fc3fa964f0ee257ec1ce87b10b4a5a74a8280b3012e01e40c294a302a20d044098571060a5ce45b48f2b0c5e) (q (ReplayFast.packedGroup 6 0x1cb4000402f805a0a54017820f000100be28481d3022a1a74017825310da245c01881fd06ea01540168359006a03b40848209041e0d9c1da847100ea207404b8cfb27c61c52017c115006207f4017820f005a00040a8836902120eda0a8c63900fa0a5407681090a5a0cec10f823327e61c744b081eb04de0b4a017c03101de00b4107815100a600bc08a863903fa05bc03e81db04f209b40aa820b048e056c038881d19f64f8c61782e482ab014c23893d710be209403881550d920a720b7c03101de007c016820f000204540acc52d07b905468cc8115841e00b401881fd00a2000408a810702a205642388367052a042410f809b01da0a3401a827900aa082c123816182b62b140384159806207f4016820f00a2043c0008115020e054413c805506b20c4c017829501da042419d809b02c20cbc105833302b601c440e8cfb25d64f8c17382fb062e0dac35f415182b20d641848313052a0154017807d01da042429392fd02a20cec13b82fb01b20cba0acc07d052a03b4084852702b210bc45f882702de1f64119416f8136406a0acc03504120d9c1ba80532732054413b82df01b20d6a08ac02d041e0004394873900a207f401880970492062c28281a1032e0b745998eca821f083c0fe8051006200b40e2818d063a00141ea815b0d6a292494e8b4c8197026c04e81ea806300c4255846d0a51024e06083ee806300c4049872d0af1024e018802d00021ccc130826717361b1c1ee81bf099e4982018c23b005a0144018809300021ce414a823b00a209341568031005a09f404980010e72092c0fe823101da04240d5809b021e0ba4065827704be1f940df40cb80ae00b49eb885f106a032c06781a309be0364228410f8dfa09ec2548afa8127093410782ac8063025c0c9402d812e00c400f802d00a2043c04980a709da0564126811482b30ae407e82ac812707f410581c3012504560e181a0821f00c414a4101846a106c1814093831a0cf2018c2910062012c0024031806200b404988ff088e12a41344093805a014420b9711176100c62ed802d000a066c64685c101265162016c2ab02b200b42a181010c6e0f7443c9325134a30bc15484cd09a210d4221868b00fa00c499d8559021e083c10a8285074e05bc08a82c7030a10540f042c794be140a087c10f07d2082c22681be806300b408083dd088618dc0ac8031021f0df42554031805a04041ee843500fa110c266863702b2101c107810f006200cc163440786fa0fa61d38473084d0aae080801f07ba13341fa42a18f1a08620dfc3f1020d056608083e8805b040431b840711fe112c222802d009613345f7810f80fa0e9c2558473185e109c10a8521040a13a408781e5037e056427b82aa83cb079411f8374837f057c0eb82a101fa4f9431481bf0f12041a087c2c70576043c1b74407880e0db6266841086d303ec00f428586d20a1411f836c883703dc0778240880f18dc080841109a2106c5f78406883717142df85cd1749101e0808411020e106c27e8406883710e40c18181134a4734b734407991a101c8c54411a93a0012080c7330e620402207c291003d101624a807c87ef0c6423581f287d318dc5f743d78a5601f21e3c7dd07e1076e0ed84710631070e39c81c2876b0d644e7836683870a440e14101852204020e2c269041607120c6c291031a070e1fa801e8203007c04b8193020206620c6c097076a0c7437d87390e661ca42828193032e014416e80550c8e1864143821904923b2cb2188f9038633ec9f3828905ce063433b841c8493118c124807b0e7d0eee07b80fd04110ede10f847106750ed639a809703260a4439a80970e6e0664080801e852f0a5c52343ad8e5e0fc21b1d2e105050bbe9b483f085c31dc41f842d180520b3e21286a708350a5e9e4849884f308c4184847106c50006249800100f90916177840320f907e616b8892834f00544dc40e388e201f2039c17f07d212fc93c8ac10a922f9202fc5a50a16164202ec90900f9007e02f801f02a601ca00fc1a713b2007c02e847500be28344f78a0f13d6038c1dd8a08834f276400f827900ba017c50689db13de54fc507401f88ea017c4ed805d13de0edc13c8a0d13d60c7c0fc801f06820e4c01482e1034e09143c487e5048e0b4437e91d08527021c03e412984c6135a02ec47504f2017c0398721113e04bc4f58a0d0726276c08f8a090b66283c00f8029024e005410b8129052601740708a0126261a9c03e911d24b50a4e19c8775168653d41f2917084f311d450687fd25e209d600f802880bf017c23a40df8a92127a02fca0d01be0fdc02f8297023e0b8c0bf85e913e20e241d683b514125adc48784051546103c13c82750fbe1f943c6879528b6508c167896d05264c9401486fd00a10ed608f85d513d61d6c428429793e20e2404b82e313d6101418f96f113b2115c50495f52c3a10443c6827880bf00141fb83d7022e047c1f383c701be20544ec8323052e0b8c50689eb2b8a1ddc1c9805f0c02282202fc3d7022e108c1f385e90bb604cc2ce83b5087a017a1fbc0df02fe283450783c11412038c1fb445793e252a44f543f982fe0f062ed819a81bf12744f78a0d242205fc23a89f113ca283c1c494c3002e05342ad80152cc60eac8a3811914020f044988ac32782281406f838b1412126c2da856700fa) (ReplayFast.packedGroup 6 0xc0e048872085f70eac1a38413007d0be610e882f00f90ba69ea84fe83ef07dc01f42e786be08ac13e42e58eea2aa40a742dd849200a2132c1bd001105263be85e7029107c625082b6812700a412482e4811f05dc016403f87e6264404782e716822c7c18f877105ba28cc1a085a503e2099417483c5012629ec94f922502824ddc17588d1028600fc04a80dd13590ba616e807914650b9e173809314f50b9e908808e85cb09e416fc35f0509023e04783f305be06f451942dd85ba023a16fcb7307e6024c53d92252d6e0eac5b58b1f06824ddc08f82ab16e1024e04781bb07e5023e082800907e605dc016808f01250b760de83f285a7150c01742c784120d7c03e42bba50e2d9a15cc30723b90ade1af850081db03b458e429b81da2b8214ac0ed0535096e076853881cb03b4072410d81da0a52073c0ed01cd007e086801e8457096c00f40818102007a048c091003d042e085801e820b08ac00f407f80fe007a02fc105003d0026004801e807f00fc02f42b58b82113a158d0df0635034e0698418855b289c22a42ab8ff22d92154d20503410a861ce8b56827f177409f4025804a52c214ec03f0ac90a6e231853a8523118c225428d88c6111a03ec49700f90a16247807c84fb124403e427b8a3e01f213cc52500f909de241807c84db121403e4267886a01f2130c43900f9096e293807c84a7121c03e424d88fe01f2125c47b00f9092633c807c848f10dc03e423f887e01f211ec66d00f908d6339807c8467122c03e4231890201f2114c48d00f90206040807c810b021403e421f8b3601f210ec45b00f9084622c807c8413168403e413d8ed604f20f7c7bb249107ae0e6860483cb4c1491b41e1872a00b20cfc19f003d07768b5892883b7118427541d7882604541f2910082d705ac6b641ad958206b20eac67f00f9023e047801e830f0a8c0c341d39c2e56d474341c5838a33240798ce0838b03dc07e8d86838739fc70880ef1aa502860e180ef1d0639047278e81014239c20e1cdb11b8e384cbb180a1a6e60282066c0cd03863acc16482708387033476e41af9ede0b5c87141a9a35600120d1c2fd2a51065e1ef841f2e6d064e7fb846908e634820c6cfff1ff211ac692418b8f120a820bac07b0d32223a0b7c08301c1051e0168147092601f47fb823d064905ae872847121ad05a68788d7508e243720b0c5832e89057e077816882b300b40ac815f08d63d9c11e8ff882bf261401641598d6600b2087c3870059038e70c8ccd1c3a124c071406b80d63fac3cf40c98ae252c2004c2910012035c0ac80c9056a0414a63822b118e05dc08740c981ae00240ac822b01920f74463826882b300240bf800501ae17a4b4f81b107ce08ac1ee815908f209a20acc22b228e163c2be80050d6a20f2069ca53071228ca004c29101ae005c1f8815901ae001400b83f102be034c11583dd05f200220afc17f0336176c002815f07e2005c06b815882bf0124401415b9606205c5844159845605561ee80a6814b0a0c0dd8a96813f005c04f80a504b5025e2d28a1129c6271a034c5a300f9005e0348097050e005c55c8282810f01f4043838a82a30e0c06d4115830a07fa084c2290635033e2cb8174819705fc002804306f1024ea838a7a80eb36a403e4071937e0fc2029c2111a3500360e585dd001a139a018c41709a900be2ce8aa913c500b6018802f00e2024c03a821d01de007c016810c806b0d0ca72402d805e032c0388031012601d410e80ef0576026c0298115006a00b410a820509d20dbc0ad826d27fa207467d8833108a4f8c06786430586137c151402d806a00bc06580710062024c03a821d01de007c15d802d05620454213884308e20dbc03e82010a5a149c51b84e9225e282c0ad83ff1449032e08a803502120454347802d006a229c0004075806a0a5408a8075006a032c084c3dd099e05aa065c093021901d608a803500ea12b41ee407580e200c4049802f0a4603bc11f802d21fa014c0658109035e22a440f807503b61e54083410981de056c56293fc812704549e58071006a00c4016802f21fa0a54076810900020e9c1028093042a1484274815b02aa08fc0f2815106320fdc56e41558576057c1b7415183aa08fc0f2831907ee015425b93c480e300d4016807104120544102815482a301c4104802d006a05440aac00102120a520a8c031005e0dd402a811500e208249e581d7005a00d487e809305be192413781ef10be209414a821501da4f7c0d440938c5a30ba038c093006200b41ac802f0572045401a90fd003e05440ac80530c5601f423883670c5a081410a83750352056c038881d103e33ec42793e316da077416f8361056e1a24325887d05350546921801e822b00d4018802d005e43f40288155022a0004210939d08d622fc4138151040a0a541ba80ed00aa01d20a8c051273a22fc413846b049a03f410287d906dd0456016802f00a2055401a803121fa04540a884bd052a03b408484c300a6026c10a81610971054601a8295006200bc15c8115020e1e5425c802d21fa03b408484c300a6056c038881f109e2db43c48360822b00b401783ed006201440aa847100fa00d414a852d176100d6017803502a21ce408a415586b209341584151805e00d401680010e6a045604b80a6806b00b401a402f805a045401780358e66)))) (q (q (ReplayFast.packedGroup 6 0x131415480ef1d4500660bf802f0bfe08fc00c85830a9206b200cc019005e08fc31d86170bfe17ec136810702fe0604082801704ee092c118800d00764a7c02b949907364994039802105660e0c178809f074206f4069409f898a03ec1544073893e1fa40da4057801a00bc118826d049609dc00c863b047e00ec2ff817f11aa31aa01dc5ff0bf6005c56080dd093e00ec06d809f22020e0a01dc05704320c3c185803a80af0bf4180803b8092047200cc02f04f606040828277049609b4118800d033a17ec2ff863b047e01cc01d80bb00320b8424f40198bf617dc00c8021013244b406e803d11aa07ec159837300922b6c05b816d014235646968cc91a0a33d4670825f1a2e46fc3e081c9022200e402b884d130e202205dc5ff0a92170c560816106e6141a039c5e90eea05342c897250b6a01cc1f8403b8bd2068c05d81d3032e1e1c01d8590832f065c17941d38a92571409a84fa807705fcbab803a834717a42da83f10ee2127c2c8879f00425d5c15783d0833b4cbc0024181805e13340f38181082205fc13c85e5099a18dc2a185db140506060ce84cd0c6e070c0c0802f03ce1794082827704da08c40068005293a15740e6843b03d22aa43c38218833b00bc0f38279099a18dc125819c830306041b6419d8d821a2425341818302079c017824b099a0f042e581d30a0d060601781e7020a09642a1826d020e1794266801704ee092c118800d287a073410c83f90782060c0d88185030207a40ce8aa90e96068c15941cd80c607341c541e7820a1334399825a83cb0bbc86490cf0dfa43320e9c6371305072e00684cd04d1071650b81bb0831070e2a1932f03cd00be0178104837f0e341c4835c805f0a1c01741b18b9a06140bf8530805f0a5414d84cd0996070406b802e80b330145f480ef182100be006826900b200bca5883eb001a005c002811b07e206fc17890d102df0b5c06d4059839e011c0b780ed00b20ff4a57402f801a09a40e785e5000a012c0d8829108760e2c1fe802f295d06c62fc8193887608e20c6ce291d3203bc6b8416d9c2a3a0c0778d5682b3073c37b82a1047209442fc8aae8293071400241438a262aa2043c05901c9013601f838d06c500ae17c838a801b098c00681048037179c12891d9029e05243bf89bf22a5003604381cb009a18fc937800d2542006c152821f075e5d7c12a820f03fa05b40ac948b06be00ac0a78feb093e050a0acc0290396096c189807d0422119410e89b903ca05620b6c16d0936039a0b6c01b043e17941af8ac100fa5a04277838b04fe1a6c035401b803604ac642414387c209442998b48810f0034950863f009a0a940e58086801b0034002406b950e2aa2006c00d0c7e01340a183af242a157c2ac816d099a006c1bc85c104fe035c0e5820d04aa082c10781fd00d65a0455495e3150d05b60a1804d001a006c1bc82630801057e54382b482b3057c18841438c7e013493781cb0876050c002415184f200a20a5c489007d04e61f3803e8227103c014410981ce0562065c3e5007d01c618d8193031901260bf81b1021200fc03881d3221a052c0a681130b1a15f4912817f0012119c08c827f08de032c09c804b00920dfc98f8151050e16342be8309297e08540b680da82a309fc0a8802905de52fc27a83f504fa1474068806f01f6384470f83fb05a1054620b872703d9042603881cf002e074c886814b029a044c2c683432c16119c9df93d52c460e2c770804905d23cac0a8873905dd02e600b81c3020d01c605c8071007d02e6886814d02fe0e92038c343002e0b140e9910d029a16342be8009002a3b848968a5d00960124021846104d201c4202810901ae0a6a038c0150c5a01c4344864b0e3602e43c4915c80e318b4337807105dd0b16886814d02fe0e94770803f033a0f6a0fbc4610981074e886814b022648940bf80092c16039400883788387074c1a28e691bde03bc69a419d862e07da080c2c50202070c1a3819c863314842138705074d042618d810900020d1c1a281931f9109261248279058d0ba68e282e882d705ac18d4317863251c20e8c1d1039e0f0c01f83db062e0c661a383451f9d0c5e0e881cf078600fca3883da862700a42c48515175500be00a85430ee200ba0abc1570001037e06f802a86233a4474686fd1d1d0bee6dc80fb1a1908ee39284f5052906ae1f387e307ca4d042c840fd9582140207cc965007d03de0ea8b4c81e703e4284802901ee03cc28d80fd1b1e043410682171c923a5c385861f1d36279c12c831081fb00a407b80f30e021c1407e82171d2903f601487050a1203dc079851b00520434101820d04b2085c1888e451b160c4c72940f7805214241dd80fd01ee132408687010e0a36346c5825904c60854102819d1afa360c6bf803305922b9c19440f3805206ac11d87010e0a0c5c0798cd1199e043412c8263042a081417d8cbd198a56e465f431780521c14380851b1972339c672810d04b2098c10282fb19b2336c189c26f0bd908ee66980f319d106ae11d80f303550bee66080f319b90ab601f81011a5e2f7c1a485cf238a348a063cadb055a1b4c06384c919d107160258364838707140e14159819214c40e941578636042428e82fb02ad051e0a3815906350846108807c82d714740b54309802e00a4202851d053605aa183c5190931) (q (ReplayFast.packedGroup 6 0x1cb401440a183fe00fa04dc185007d025e1b5803e81031bec1f8407f87c600fa031c34304a1016e2f3945e80230044072405781365aaa012c0a1003201fc050805704d20ea41988005002a009408c805b0452010c0af405b8006009413d80d70bba039c1f0803f07de06fc05240578142006412c83d4809f000c06b80e6809b070401f402f810a03c2012c5dd0142006400180a7052a128426d8331075200bc00a811901c20014007802502ce057a012c02f0bba028400c8003014e0a5425084db002a038408c85c7087609fc1f080d707520cc40148017009e0eb402684f5229a098c012404f801e0a542f289c3012d01362ee80a10032128426d800304c6096402b948b010201344e2804f1909013638d94ae805f000c01780a10bba006405382950942136c1d483310bca001402180ed003a117c02d8a87237a0d92017c04d020e17741f080d70156000a012c02503d2018c01740ab807e0294047c38d01b5013605081190b8e177421d827f07c2035c00c8003014e0a5425084db0bca013411d84f305de098c12881e903ea0cdc1728793043101362ee800307de0f8406b804c8103000c256818d010219744f3808e814f028400c837b07a9028e354828e8143000c08687330e72005c0538003021a005c03d83d70e6e1ce4399820d005a05a41278e29011f335c2388e1a81033ff40558d28800704142ee83e10006042c047404d807e01341ae838508a501fe13183d4805f06c40174065801a04a200fc5632e02192c15382a3003e135a001c5dd01aa17741f08003007e041410b8059805a043c1c782828007000c2ee83e1011e0412001c003081e00a42ee820d02320f840c194eb0632041200fc00d04d1000e20785dd0006046420b840109aa1a2431b82610412016400f81f10102181c26e40598b8e103c9828059034d000e20785dd000612849098689159a0412001c40f0bba181c2b197010006192c19386930c29000e0508003081e181c2b186f50fc201fc98280090232001400f81830802012c075806500c21a24633829080ff011c08c80050522156415a4003881e181c001807f09b9000e00b80a1081e158c01484ad020e028c6b690e51c4a19740018c2f02c9000e0068003173a3dda051c40f005214445dd844903c20412050c5dd006100f601e803e80d71c6c32587dd0fce07444df4059803a01aa01bc5dd2b4e4904250857f00ca11740f486150146060c09f818f0e9a1eb402c803f296200da04fc5dd0752128a033c82f01d901662e78a2b0fbe0faa01bd03105020d247f8402f9c2e433c6ad8faf1ec61b147fa402187120a6200dc61f13cd0066006802f04da092c13b81050302006413385db0a8609a4143825b003608640e683c10bca172c2e681852686141a00dc02f0032060414382770bb60cdc24d8029001a09a42ed801704fe0f840f182510a66079200cc02f0042006413d819c80330414143825b099600dc0108287020a096c265802f0302006400d800d00b209a4136819b002e17340c2934301760422010c2870bf600841f085fb004200340c085f9032609a2010c02f048e041412d800d030208fc134801b003209dc125826d046216d42db85b9000a019c283949900422d24050846f022e10240a79100804300340c08269003600640828017005e09dc125826d04621f9405b818d06d60082033c02f048e041412d85e50bf2006413b826d04620034b1180a303d2018c55482190112144c2704059802e09b42da81c304f602ec07380588037019c091801a80cf0014006818104d208b404f80190d2e1a540648105005e09b48d5827b01ce2d2200dc00d030218ec13481b3003608e401dc011030604648b1401b8e921d143a3800d003200bc125826d0462138403383e50bce006c01d8590813f019c00c800d0a26179c0178277049609b4118825102460bfc2c8830d0431006e006818104d2073c31d8105002e00bc13b824b04da08c404f91c502b20044051926f00b2006a04fc185023206a2033c287003200bc13b8231077a0fc493d403b8f1a062c033864d03f500861438019030204140178277049609b4118800d004200ec04f85e7017209444a0812305fd02e60148017068602e43f282fb0c321bf47c28f3905861f0416087410eba0e7a05ccf830dfa3e1cb408056813f005c1f883bd187e30f417f879a807700841438029003206040828017005e09dc1368231001a00ec1c083f11f061bf47c396c700ad00ee01d809f014314cc19b8940813f00a47ae8d050dfa1dc47af879f2d020804050403b802e0fc4a588f628043187c010802f00320414073827b030208c40068269014607a400791630bf208e40c2846f04d2028c0f480e70bca066c2da814280430a1c0828019030200bc125826d001a008412d82610996072c05d803b01720d0c04f40bb87e21dc407b8148813f073c128814f01d10086143810500320604017800d013e00fc13d801704ee092c136823104d2471428386f7002200848b19499016e02e43f080f7026a001205bc5e50a5e09443f2911300b2226417f976e813f17941438105030200bc125826d046200341a1803b07e21dc41c080f7000a048c90a81aa8077005c0838383007647840ec4019850e0062039c2f722010066082801901ae096a00cc02f04f600640ce40579c9634440778dbe8077) (ReplayFast.packedGroup 6 0x25406e88c11779007659b80250052044c00e875128ee06ec0b8401d800600940148275004e007454b8a8b1532175c42c893b11c2000c13a8a99152e1e9c5458029002e044ca8c8a670a1e2a4403c8023236e2a4a00ec025003a00a2013c2750052044c0dd8003152e2a2c54c802714e900a600180170226138c24c84d9077e178c13a82830436175c3d380290a7a0574953876b128625144a389490cd224cc4698079086614fc0178b37154e1d6c176802d0d5a46dc25a842d0962002c2d8844902f605e406294c926b215a42a9813d057e1502017c003002e09d410d8283254e250c4998079086619a424c85d708522cdc016c75b05da155416582bf230900a6001814506721dd401485db025e2c5409888bd069d00a61df8003086609d410d82830f4e005c0148943079a56dc01684490046308c146402d8006250c461827504360a0c3d38499002e044c1e995b70faa11242b5856f00160c1c215961508ed00a60018283166e1d6c13a821b0f4e126400b81130cd246dc0118449079a0f4c28740238b4a05440114025838a044a011c14506be179416e800b058e1dd419c8941237a04ea00fc1bd022500760dd81128037000c9724013872e00b2008c2070059002e1048092800f2ecc001c01f0162001c001800b009e03cc00b801301ae0042009c01f003a009425688cf1c4a439403282591eee006c80140118bba0094018801104c2099c009802f068253ec01440138bba0d92008c025003e027c003801d000a046c0258417009a09fcac081a70662018c1d9833712b9002e012801f013e177400380030bca569c18a92412426035c28e845f066207a400b8023006e000c28e801f003a009425688cf1c4a439403282590cba3ddc4f39002800f007c01281490022001c04080530fc201941018213003e009400185dd00ae0014021804907fa105c08c843b04d213542e389d106620ecc03393cf049a016a003c025002e004c0cc801d21ca3894008801f095a019410182131eee3ed484080390c3e46bc16489e7109a21548018cfb10ee45fc05e8099000e002c0728289208e025c86340138022005c001851d0026068410982931bfe100c3da84dc802703fc0014011802600440024013802e007c00e8025000600340e6816b0102014c0ab4011803a00940088209058e08440c340118026000c0128011007e035c44784a101cd00fe012803e8023000c28e8149004a004401fc04b052218dc8ff8196802317740084013800614740a4801f004a150c2ec84410b3a005401f87630236004c26a801107522a7425284a101ce003c5438651093d00fe001851d002a167422085430292007c00e80250006027c5438799037e014c09f803f05a603940804011803e0074012800309ae58ec26a82b101c6172c07781b501a20964050400f801e004202cc0df03d1014e3f2808080530074012809500b9007e001810d004a05d400f820d004a05d400b8028803f007c001810d002e01ec00e80250636051c038808d03fa02e405d80531aee09bc4d383cc803f000c086801700f600740128059003e05d402b814700e20c6c0fe808d017202ec0298d7704de2c1a02cc003021a01ec00e80250002015e04180f0803f000c0868206803b085410b802500060fd402c80570bba029c06480250006075428e801f2426096400e95a701661f94080401d8bba009402c92130c5a128426a80a70006027c02b810901ae04642e3818303d2003c00e806108be2a1c23e401f809e009402c80c9014e015c0ea801f041e1fd4001851d0386031a02cc21700b2032202bc0c900ae05dc0834057814e000c02b85150192041c035844907122eea035c20f004a027c06480a9014e000c02b851d002e050c134818d046a08f42ee84a1062a135403580ab04c2094c00a832b1386059455489b88153029c00180570a3a1454064802503e211240818bba80af005c10780a7019200940e18f7701523a4c0e48025095a389401c805727a102a6012820f1eee12b4054809f1c4a00e49e8885522fe151405e9003013202da054c18b015104262f38080814f032401280a7041e09a408495808193072c00b8025014e0324107804d02ea254a058c0250162064a0e6c025001a097426b41cb809a07260868002838700940e18199044e1e2416641c3804a070c8408f4305ae1e2483f41c3804a0b2416687891eed070637d8654830f1bec0c3401f8df6007a0dfc6fb078d00fe117803e805307dc01441b586860ab20d9c6fb053506b612480288357076c01441a98df6096a063c343018d069e37d82ee83471bec18940f38df603ca086c6fb021906760eb803e83371bec184417582ea00a208ac115007d034e1a180d282ab1bec0aa40b1816200a203dc07b005102ce37d80b282ef0d0c0bb41978df6158a0c9c6bb0051063e237803e831b0d0c14e418b8686231a0c2c3430ab5060637d83dc82db1becb8041698686155a0b3c40b007d059637d886a82c31bec2a3415f8df614da0acc6fb0a69053e1f0803e82931bec98241438686588a09ac6fb140504a637d91f4823b0f3c01f41118df65342087c6fb264904261a191c481f71beca6340ed8df652fa075c3a3007d03a637d922081cb0d0c37b40e18df61bd206ac7b1007d032639a802881771cc401440b98e3e00a205bc343047102ae37d86f0814f))) (q (ReplayFast.packedGroup 6 0x8d4b01837080c3005c030828280eb018c20c4071800e1f3c014801706be08240318071058e0a140978075009e024420c4075a1d2025407e40718cb6001c00b806308320f3414180810f4e034448a8ac3011a1f5c4a883be80cb005c07680d7005243a200cc07d00321012031c007005e0024141806301f2038c1e64063850600bc004801700c3001c0ae83cd14960204098405d9232027a026c007009e1f3c08c80d3010643aa024c049000900be1df8153036e02241b1401d80c60d72003c01d000d007e00a819e803b00740a9810100ba099400ec06500e2017401b8003005e00141c981bb00c2489400e8111009a046400f8031033203641224071807e0172036c0ed0145011e3cf879b0ee200a2009c57b0b1601f400c810c8007000c009804700b306ec0de855114dd00d605082590339004e009800307261e1c01a810f002225b400c810504260fd201ac0130f2e004c0018011006a011c3ca81090246046c08c807506be164400280432ead011e01f8002806b000c01a803f8022041201ac003002600540878797006a0444027803f037606f40308065253e1e541af82c705be011c042816325c6016201ac0bf037a0d04527402b80de2322001c01302121fd408787950f2e1e1c044800306ba10cc3ad805d009e175c06e8035063a01c4015811b023201d405d835f00da10640918591024204dc067402b8eb6017402780dd21aa10ac16f83cd01621122001c08900ba013c08780130f2a1e5c3c3835d01ba00d408480150a8625b4afa81330032000c01540bb898e01d2044c08906b901c605d8071017a0012038c05100e20e5c00c40898112017201ac0ed00690226037808900a20e5c082408981da0412039c1af04ad006e02581128007006c001863f00e3014487382d71ee1019e02580430635018e0768071006b0e5c0284013802e004c01a80ed00a20e5c06d40358026043c10580630142096406d8005070600d40e3406380a243e40b78f828027082c037869d021e09a4002827f01b60e0c04481171c6a01243f6801303221d6c03194770201004e03787c10726434406f801307a6019a01ac03501d601cc0a541259d263ddc80188651f69043e00280ff8f221e343c189bb0116005c3c780ff020a084c0878075823601d2085c63500d502d605095ca8073042c01c90e901ae041201cc10b03323894076825904c6017c8018f771d26027401c80b5105a20a48b5918303f2049487690eb0c6a025a098d1e5013d04be31b80a9012e0c12096cf771ada0814a288fb480eb046400c835f00e9014e1af81188017014c00541098212002a051c0a3001504ae0e0800a8253061c0054127919e002a010c0210015000e00182a48237000c0d9800a8233002c00181a88227000c14641118006068c005410f82d6002a086c0030336002a083c0032905040e0c4800a8203000c14b40ff8006055400540fd80060b3c00540fb853e002a079c33f001503c63a9800a81df065c00540ed8006060400540e982da002a073c1ef0015038e3fb800a81c3153c00540df8006153400540dd8006058400540d78016000c0af40d382b2002a068c71100150326538800a818f000c34f40c59816002a060c00b000604d205ec003293902ee00192a08173000c094800a816f000c9a940b38016000c08840b1a64e002a055d2cb001502a6087800a814f002c00180fa8143000c076800a813f492c0054099a552002a04bc00b00064f6a049d351001502366b0800a8117000c8d5408781d2002a041c0e100150206368800a80ff1a94005407b8d56002a038c6a9001501be353800a80d7000c407800a80cf000c25740658006291a031c003175d01860018a8a80bb000c24c405b8a1a002a02bc5170015013e28d800a809b000c5d540458e2a002a01fc51d001500de3fe800a80631b4c005402f80062cb2016c717001500a6040800a804f1c64005401f80062be2009c00307b10046001800b03020d52005c4f10006007c24c82830d5e00440058017166e0e5c0288635008a0d5c34781aa8023007c141801109e1002e59b80030016007c009843309320a0c00b927f0eb6286c49b94b509e1004e00f87b50506002c08985db004e01b4037821f0ac20b7459b8013003201f410e838a804f25b4afa80030ab22cdc09581330bb6150c00f87b509320a0c0058113036e0efc2f4817f0092009c006835108760ae417a8aa5010e13e2013c0030d5e0e5c1458050803f007c0054025803a0012011d29f0682020c0459377024e119a00ec14125c60aea005c023001609d452a400b802e008c5298419001628b41a9894b11620ee4b338b36801700740bf96590006008c0128a4f14a6007413a8a550f4e05343ba8a4712b617a400b8113075601fc51280d30a1e2934013835f041206b400581510b22011c2a485c301f9009e00b892b166d00961fc801c8047007413a801500460a0c10d87a7000a000c24c922507564a7c00b8113025a049c56084490a1e0f32011c003003a2cdc00a85a504ea48941d596b7253e005c0898023004a2f0c5d78c4d0f4e0d0446888b5138a047c06e815b0a1e2eda012c341003a008c59b80150b4a48941d5929f253622d408f812d024e0aac5608007160e2eec64b80948047000c00a85a504ea4a7c06096b702822ed45e2834111a20bac45a89c500da) (q (ReplayFast.packedGroup 6 0x1c00d8011023200dc1668013002a000416b801720fe1e540334001800e006c0088119006e089c3ca82130001003e00380290ee2006c0088119006e003c16680130096005400b82270f2a2d3400c4017800e00a43b8801b0022046401b802505ae0af483f90450f2a045c5a6811c802b006c01b80110232004c16680070052002c11b8f751e860094160879501aa3ccc0398035022e03c419b80e9055d004e00982371eea0b64759401380260b6c138401385ae0b5477d400f8f1a022c06640078036004408c8037002e002c0cc80571eee001c00782d7079243b40458efc801f004c003800b002e006c008811900ae00dc00785db043e00b47da90e900723ddcac38855104a00548758127046608540968d6d210200fc019805500ed0056656808304d202dc8ec805304260052016c0130016005c00d80110232015c01b802c801f003c016c2690232005c0438205024d003e08c801721d200e47bb81991f6a09a4712804903be21344298cfb114a00f400780ef00760392007d0eb024e4f8c083800f1d25004e003801b0022046400b80370016015c7bb8cad196209640548637012e01ac875860d0d16014455787eb03620304a2d926f018e01740078013040a0492003c01b0022046400b80370016015c7bb8199195e32ac86b862b0082001c34e82591c4a400c0268043008e016443388a300b6213442a8cfb23fa10c42a5805d007a0d341a5804511ca3ed448a820300590176050819905ae019202dcf770332077c0fc83c9059243b477e80ff2101016600380a10036004408c8017006e002c02b8f7721ae0104315819922d622e40fc8431113a43b2022c34d069600944728929122a21345868044800f006c0088119002e001a016c31b0cb6081401696491f69015e053800d000d014e13481290256084201bc037005d000e001836280a3000c06440079d6e001a027c7d3000d00561bb8014809b02b40034049815e001a023c4b3000d010e25d8006807f0c8c00a403d80060e7a01cc07f000d00de02d8006805f000c5dd402b80062f0a013c003167100961c280148047000c5834021812a006200dc0110036009400ec0030149006e0088019802a000c9854011820a002e0038015000603b403d805107222ce2001c015000e00dc008806f00420144011800b0cb618b405c80970d021a3c34680190006006c0cc80c5004e07cc113878904c6088c48b82cd046e219c0ee802a8037001c02d810315f90066003806f0042014400580b90d1e18b404b80230032015c0ea4019840a1032005c015000e008c037802100a200dc008801b0032066412c801d0002080c0f9840d0486002c1358280803b001c00a80210046006412b806f00a2004413182370c3e09640f98241013a006c31b8097081a20dc10183f48033001c00a802300de0084028801d0022013c02b805b041200bc0978a91037229340018018805f001c00a80570412016c02780230042007400082df012200ba00dc007004601bc01080510072015c02d820900362bf201cc015000e00dc011806f00420144008825704b2098c0f98241046e02748d7861f109a20dc8c18221044a0264343805d1271008e00a803d003a004401f8039004500fe01e811b03a900f601f801480330244a7d801880430054008810500420052011c023002900e6029811b00c100be52681b91521008e0dd81bd142d007600a8009003a00861c98058803b03ec00a8007006e0024027817f0bd2004402483890042026400180c50166028449c865b1232027c00e811b0412011c08587af0329007600392110012013c12c826303e600141fa8241046e010c8d7884d03d62b9c121401b825e0b7a00ac015003600740a081852d6e0bac10b8213041a008c1e580b504d1007601e80a5000e006c01e83cd068200e43b88017002a01bc3d4801d00f2001408f83bf02d210cc1ae817d01861d6c0d2856d2511007600380150f52175c037801b002e169401e804f0039006e01780170506106400a83f9003500be0178418807b0054141806d020900764238849126624640268092803710cca54835c802b00140038039003a01241df8283000601bc1e6835d0ee203542f380150036032c0348071263e045401e805f029d01c6003801d00720d74141806f000601a40ae877112da10cc3ad8071210e436c190842b01ee1062038c0d5014244040ce892107bd01a6006808b07be0ec40509100803700e400e8049077e0a0c00183cd06ba1dc406a85e7002a059c0a785db00be006c025808b0412041c023405f800e047c03780170bb610cc3ad805f0b260824944805715e5017e00385db086616d408f806f002e23d420c84e524fe548446c85ab119a02ac224805f00ae494a00ec01d05050196ae590ec807300e410d405f882e08ac173805f056d012609c804880c7001c07a80f280a7046c029406180d2025400c40398f9e00a41418039011e03ea026c0e70f8500e600387cf009a015c0308009002e00a401c80750e420ef41a080790b4a4a740b9879d18aa57840c74061800e013402b809b00c61f3c00b802900ea018408d82e30332019419a9081065a224445093ad07325ac4139404d8f9e01c404180e1009a002400b802900ea0c0c1de8573219d01363e7801700520132038c7cf005201c4115807500c205148f8965d0eea) (ReplayFast.packedGroup 2 0x46000c00080190011000600096b7003600bc031802a80070074002811f0002006c001801f005e00ac018804e8003002c00d8011023200040068013041e0c6a000c027000e006c0088119001e00043c4831b002700840084001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39750 : (runProg 6 (evenMask 217) (s39750,get4 s39750 0) p39750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h70 h78 h84 h87 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3297 124),Z7619,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4878 u48 48) u112 112),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1632,(R Z6088 u70 70),Z1632,Z1632⟩,⟨(R u113 Z2511 113),(R Z7001 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3566,Z7758,Z174⟩,⟨(R Z1173 u24 24),(R (R Z5272 u48 48) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1874,Z6562,Z1874,Z1874⟩,⟨Z2681,Z7147,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z371 16),Z3799,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1393,(R (R Z5570 u87 87) u126 126),Z1393,Z1393⟩,⟨Z2044,Z6783,Z2044,Z2044⟩,⟨Z2843,Z7287,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4450 u48 48) u90 90) u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1518,Z5767,Z1518,Z1518⟩,⟨(R u107 Z2233 107),(R Z6888 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),Z7484,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,Z7697,(R u65 Z28 65)⟩,⟨Z1063,(R Z4967 u87 87),Z1063,Z1063⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7024 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3599,Z7780,(R u65 Z231 65)⟩,⟨Z1276,(R Z5421 u87 87),Z1276,Z1276⟩,⟨(R u109 Z1918 109),Z6650,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2743,Z7171,Z2743,Z2743⟩⟩,⟨⟨Z475,Z3842,Z475,Z475⟩,⟨Z1416,(R Z5609 u90 90),Z1416,Z1416⟩,⟨Z2078,Z6811,Z2078,Z2078⟩,⟨Z2871,Z7418,Z2871,Z2871⟩⟩,⟨⟨Z724,(R Z4582 u126 126),Z724,Z724⟩,⟨(R Z1545 u14 14),Z5798,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6910 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3103 124),Z7531,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,Z7719,(R u1 Z45 1)⟩,⟨Z1102,Z5022,Z1102,Z1102⟩,⟨Z1774,Z6350,Z1774,Z1774⟩,⟨Z2574,Z7074,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3652,Z7798,Z300⟩,⟨Z1314,(R (R Z5468 u48 48) u112 112),Z1314,Z1314⟩,⟨Z1967,(R Z6718 u70 70),Z1967,Z1967⟩,⟨(R Z2781 u126 126),Z7217,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z3881,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5658 u48 48) u112 112),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6848,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),Z7445,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z830,(R (R (R Z4703 u48 48) u112 112) u126 126),Z830,Z830⟩,⟨Z1583,(R (R Z5853 u48 48) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R Z6946 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3176,Z7566,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z7736,(R u65 Z125 65)⟩,⟨(R u88 Z1132 88),(R Z5223 u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1833,Z6494,Z1833,Z1833⟩,⟨(R (R Z2650 u20 20) u60 60),Z7104,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z347 u87 87),Z3713,Z7832,(R Z347 u87 87)⟩,⟨Z1333,(R Z5522 u87 87),Z1333,Z1333⟩,⟨Z2006,Z6740,Z2006,Z2006⟩,⟨Z2813,Z7255,Z2813,Z2813⟩⟩,⟨⟨Z594,(R (R Z4236 u48 48) u112 112),Z594,Z594⟩,⟨Z1497,(R Z5723 u126 126),Z1497,Z1497⟩,⟨Z2202,Z6866,Z2202,Z2202⟩,⟨(R Z2972 u60 60),Z7466,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4814 u87 87),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1608,Z6007,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6970 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3242,Z7597,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7627,(R u1 Z9 1)⟩,⟨(R u84 Z1025 84),(R (R Z4889 u48 48) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u16 Z1644 16),Z6110,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2515 113),(R Z7005 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3574,Z7765,Z178⟩,⟨(R u88 Z1241 88),(R (R Z5280 u48 48) u112 112),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1878,Z6586,Z1878,Z1878⟩,⟨(R u113 Z2708 113),Z7152,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3816,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1400,(R (R (R Z5580 u48 48) u87 87) u112 112),Z1400,Z1400⟩,⟨Z2049,Z6787,Z2049,Z2049⟩,⟨Z2851,Z7398,Z2851,Z2851⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4494 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1523,(R (R Z5774 u48 48) u112 112),Z1523,Z1523⟩,⟨(R u107 Z2237 107),(R Z6895 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3089 124),Z7488,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z7701,(R u65 Z32 65)⟩,⟨Z1068,(R (R (R Z4986 u48 48) u90 90) u112 112),Z1068,Z1068⟩,⟨Z1731,Z6312,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7030 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z7784,(R u65 Z239 65)⟩,⟨Z1299,(R (R Z5429 u87 87) u126 126),Z1299,Z1299⟩,⟨(R u109 Z1931 109),Z6664,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,Z7191,Z2749,Z2749⟩⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5615 u90 90) u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2085,Z6817,Z2085,Z2085⟩,⟨(R u88 Z2876 88),Z7422,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z764,(R (R Z4632 u48 48) u112 112),Z764,Z764⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5810 u48 48) u112 112),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2301 45),(R Z6933 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),Z7535,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,Z7723,(R u65 Z69 65)⟩,⟨Z1112,Z5032,Z1112,Z1112⟩,⟨Z1780,Z6414,Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z7079,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3672,Z7811,Z320⟩,⟨Z1318,(R (R Z5483 u48 48) u112 112),Z1318,Z1318⟩,⟨Z1975,(R Z6723 u70 70),Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z7226,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z3885,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,Z5671,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z7451,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4715 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1587,(R (R Z5865 u48 48) u112 112),Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R Z6953 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3182,Z7583,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,Z7740,(R u65 Z130 65)⟩,⟨(R Z1146 u70 70),(R Z5231 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,Z6510,Z1849,Z1849⟩,⟨(R (R Z2654 u20 20) u60 60),Z7127,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z351 u87 87),Z3733,Z7839,(R Z351 u87 87)⟩,⟨Z1365,(R (R (R Z5537 u48 48) u87 87) u112 112),Z1365,Z1365⟩,⟨Z2021,Z6745,Z2021,Z2021⟩,⟨Z2821,Z7261,Z2821,Z2821⟩⟩,⟨⟨Z607,(R (R Z4350 u48 48) u112 112),Z607,Z607⟩,⟨Z1501,(R (R Z5733 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u43 Z2212 43),Z6871,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7470,Z2999,Z2999⟩⟩,⟨⟨Z953,(R Z4826 u90 90),Z953,Z953⟩,⟨Z1617,Z6026,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6986 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3255,Z7601,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,Z7632,(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),(R Z4923 u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1655,Z6166,Z1655,Z1655⟩,⟨(R u113 Z2519 113),(R Z7010 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3582,Z7771,Z185⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z5293 u48 48) u112 112),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1885,Z6600,Z1885,Z1885⟩,⟨(R u113 Z2718 113),Z7160,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5587 u90 90),Z1407,Z1407⟩,⟨Z2055,Z6792,Z2055,Z2055⟩,⟨(R Z2862 u24 24),Z7409,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4534 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1530,(R (R Z5782 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u107 Z2241 107),(R Z6900 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3094 124),Z7497,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z7706,(R u1 Z37 1)⟩,⟨(R Z1089 u87 87),Z5004,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,Z6328,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7035 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3619,Z7788,Z263⟩,⟨(R Z1305 u90 90),(R Z5437 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1949,Z6672,Z1949,Z1949⟩,⟨Z2756,Z7195,Z2756,Z2756⟩⟩,⟨⟨Z500,Z3873,Z500,Z500⟩,⟨Z1445,(R (R (R Z5633 u48 48) u90 90) u112 112),Z1445,Z1445⟩,⟨Z2094,Z6835,Z2094,Z2094⟩,⟨(R u88 Z2881 88),Z7437,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4656 u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,(R (R Z5828 u48 48) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z6938 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),Z7551,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7728,Z88⟩,⟨(R Z1117 u24 24),(R (R Z5047 u48 48) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u43 Z1789 43),Z6426,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7089,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z326,Z3683,Z7817,Z326⟩,⟨Z1322,(R (R (R Z5501 u48 48) u112 112) u126 126),Z1322,Z1322⟩,⟨Z1986,(R Z6727 u70 70),Z1986,Z1986⟩,⟨Z2796,Z7242,Z2796,Z2796⟩⟩,⟨⟨Z559,Z3984,Z559,Z559⟩,⟨Z1487,(R (R Z5693 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2177,Z6856,Z2177,Z2177⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4740,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z5970,Z1591,Z1591⟩,⟨Z2329,(R Z6961 u70 70),Z2329,Z2329⟩,⟨Z3220,Z7588,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3536,Z7745,(R Z162 u20 20)⟩,⟨Z1162,Z5247,Z1162,Z1162⟩,⟨Z1853,Z6532,Z1853,Z1853⟩,⟨(R u124 Z2665 124),Z7135,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z355 16),Z3765,Z7845,(R u16 Z355 16)⟩,⟨Z1381,(R (R (R Z5546 u48 48) u87 87) u112 112),Z1381,Z1381⟩,⟨Z2028,Z6754,Z2028,Z2028⟩,⟨(R Z2835 u87 87),Z7270,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z615,(R Z4376 u87 87),Z615,Z615⟩,⟨Z1507,(R (R (R Z5745 u48 48) u112 112) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2224 43),Z6877,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7475,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4854 u48 48) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1622 u87 87),(R Z6058 u70 70),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2495 49),(R Z6992 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3262,Z7606,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7693,(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),(R Z4935 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u88 Z1662 88),Z6198,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2523 49),(R Z7016 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3593,Z7776,Z194⟩,⟨Z1255,(R (R Z5306 u48 48) u112 112),Z1255,Z1255⟩,⟨Z1889,Z6628,Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7166,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5598 u90 90),Z1411,Z1411⟩,⟨Z2062,Z6800,Z2062,Z2062⟩,⟨(R Z2866 u24 24),Z7414,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4569 u48 48) u112 112),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1540 u14 14),(R (R Z5791 u48 48) u112 112),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u43 Z2251 43),(R Z6906 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3099 124),Z7520,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,Z7714,(R u1 Z41 1)⟩,⟨(R Z1094 u87 87),Z5013,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1770,Z6342,Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z7068,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3635,Z7793,Z270⟩,⟨Z1310,(R Z5452 u126 126),Z1310,Z1310⟩,⟨Z1959,(R Z6713 u70 70),Z1959,Z1959⟩,⟨Z2770,Z7201,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z522 43),Z3877,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1449 124),(R (R (R (R Z5645 u48 48) u90 90) u112 112) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2099 u112 112),Z6842,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u88 Z2886 88),Z7441,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z783 16),Z4680,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1579,(R (R Z5843 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R Z6942 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3169,Z7560,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7732,(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),(R Z5208 u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z1818 107),Z6438,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z7098,Z2626,Z2626⟩⟩,⟨⟨Z333,Z3707,Z7826,Z333⟩,⟨Z1326,(R (R Z5513 u87 87) u90 90),Z1326,Z1326⟩,⟨(R Z1993 u70 70),Z6733,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2807,Z7248,Z2807,Z2807⟩⟩,⟨⟨Z579,(R (R Z4032 u48 48) u112 112),Z579,Z579⟩,⟨Z1493,(R (R Z5712 u48 48) u112 112),Z1493,Z1493⟩,⟨Z2196,Z6861,Z2196,Z2196⟩,⟨Z2964,Z7459,Z2964,Z2964⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4746 u48 48) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1601,Z5998,Z1601,Z1601⟩,⟨(R u109 Z2360 109),(R Z6966 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3236,Z7592,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3555,Z7750,(R Z166 u20 20)⟩,⟨Z1166,Z5258,Z1166,Z1166⟩,⟨Z1862,Z6546,Z1862,Z1862⟩,⟨(R u124 Z2671 124),Z7141,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z362 16),Z3793,Z7851,(R u16 Z362 16)⟩,⟨Z1388,(R (R (R Z5561 u48 48) u87 87) u112 112),Z1388,Z1388⟩,⟨Z2035,Z6760,Z2035,Z2035⟩,⟨(R Z2839 u87 87),Z7279,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4420 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1514,(R Z5759 u126 126),Z1514,Z1514⟩,⟨(R u107 Z2228 107),Z6883,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z7479,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z982,Z4869,Z982,Z982⟩,⟨Z1626,(R Z6072 u70 70),Z1626,Z1626⟩,⟨(R u113 Z2507 113),(R Z6996 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3268,Z7613,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3299,Z7622,(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4879,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u16 Z1637 16),(R Z6094 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2512 113),(R Z7002 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3569,Z7759,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5273,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1875,Z6564,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7148,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3800,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1397,(R (R (R Z5572 u48 48) u87 87) u112 112),Z1397,Z1397⟩,⟨Z2046,Z6784,Z2046,Z2046⟩,⟨Z2845,Z7288,Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4451 u48 48) u90 90) u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1519,(R (R Z5769 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u107 Z2234 107),(R Z6891 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3082 124),Z7485,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,Z7698,(R u65 Z29 65)⟩,⟨Z1064,(R Z4969 u87 87),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6306,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7025 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,Z7781,(R u65 Z232 65)⟩,⟨Z1278,(R Z5423 u87 87),Z1278,Z1278⟩,⟨(R u109 Z1924 109),Z6654,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2744,Z7172,Z2744,Z2744⟩⟩,⟨⟨(R Z480 u14 14),Z3843,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1419,(R Z5610 u90 90),Z1419,Z1419⟩,⟨Z2079,Z6812,Z2079,Z2079⟩,⟨(R u88 Z2873 88),Z7419,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4602 u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u78 Z1548 78),(R (R Z5802 u48 48) u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2277 107),(R Z6913 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3104 124),Z7532,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7720,(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5024 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1775,Z6378,Z1775,Z1775⟩,⟨Z2575,Z7076,Z2575,Z2575⟩⟩,⟨⟨Z308,Z3653,Z7799,Z308⟩,⟨Z1315,Z5472,Z1315,Z1315⟩,⟨Z1969,(R Z6720 u70 70),Z1969,Z1969⟩,⟨(R Z2782 u126 126),Z7218,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z3882,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,Z5662,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2916,Z7447,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z6949 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3179,Z7578,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,Z7737,(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R Z5224 u87 87),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1837,Z6496,Z1837,Z1837⟩,⟨(R Z2651 u20 20),Z7122,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z348,Z3715,Z7835,Z348⟩,⟨Z1360,(R (R (R Z5527 u48 48) u87 87) u112 112),Z1360,Z1360⟩,⟨Z2017,Z6742,Z2017,Z2017⟩,⟨Z2815,Z7256,Z2815,Z2815⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1498,(R (R Z5727 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2203,Z6868,Z2203,Z2203⟩,⟨(R u124 Z2975 124),Z7467,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4815 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1610,Z6008,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6982 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3244,Z7598,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z7628,(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4894 u48 48) u112 112),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1647 u24 24),Z6118,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2516 113),(R Z7006 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3575,Z7768,(R u84 Z181 84)⟩,⟨(R u88 Z1243 88),(R (R Z5287 u48 48) u112 112),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1879,Z6588,Z1879,Z1879⟩,⟨(R u113 Z2712 113),Z7154,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3817,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1401,(R (R Z5582 u87 87) u126 126),Z1401,Z1401⟩,⟨Z2050,Z6788,Z2050,Z2050⟩,⟨Z2852,Z7400,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4496 u48 48) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1524,(R Z5777 u126 126),Z1524,Z1524⟩,⟨(R u107 Z2238 107),(R Z6896 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3090 124),Z7491,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z7702,(R u65 Z34 65)⟩,⟨Z1076,Z4994,Z1076,Z1076⟩,⟨Z1742,Z6314,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z7031 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3614,Z7785,(R Z244 u70 70)⟩,⟨(R Z1301 u90 90),(R Z5432 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1939,Z6669,Z1939,Z1939⟩,⟨Z2750,Z7192,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z492 78),Z3861,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z5620 u48 48) u90 90) u112 112),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2087,Z6830,Z2087,Z2087⟩,⟨Z2877,Z7434,Z2877,Z2877⟩⟩,⟨⟨Z767,Z4636,Z767,Z767⟩,⟨Z1572,(R (R Z5818 u48 48) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R Z6935 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),Z7536,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3472,Z7725,(R u65 Z70 65)⟩,⟨Z1113,(R Z5034 u126 126),Z1113,Z1113⟩,⟨Z1781,Z6416,Z1781,Z1781⟩,⟨(R u113 Z2602 113),Z7081,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z321,Z3675,Z7813,Z321⟩,⟨Z1319,(R (R Z5489 u48 48) u112 112),Z1319,Z1319⟩,⟨Z1980,(R Z6724 u70 70),Z1980,Z1980⟩,⟨(R Z2786 u126 126),Z7238,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z3886,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1474,(R (R Z5675 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2155,Z6853,Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z7452,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4716 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z6955 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7584,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z139,Z3525,Z7742,Z139⟩,⟨Z1159,(R Z5234 u87 87),Z1159,Z1159⟩,⟨Z1850,Z6526,Z1850,Z1850⟩,⟨(R u124 Z2659 124),Z7131,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z352 u87 87),Z3739,Z7841,(R Z352 u87 87)⟩,⟨Z1368,(R Z5541 u87 87),Z1368,Z1368⟩,⟨Z2022,Z6749,Z2022,Z2022⟩,⟨Z2827,Z7263,Z2827,Z2827⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4352 u48 48) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,(R (R Z5738 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u43 Z2213 43),Z6872,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7472,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4833 u48 48) u90 90) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1619 u87 87),(R Z6042 u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2490 49),(R Z6988 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,Z7602,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7688,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4925,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u88 Z1656 88),Z6174,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2520 113),(R Z7011 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3585,Z7772,(R u84 Z186 84)⟩,⟨(R u88 Z1247 88),(R (R Z5298 u48 48) u112 112),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1886,Z6602,Z1886,Z1886⟩,⟨(R u113 Z2719 113),Z7162,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R Z5588 u90 90),Z1408,Z1408⟩,⟨Z2056,Z6793,Z2056,Z2056⟩,⟨(R Z2863 u24 24),Z7410,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4536 u48 48) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1532,(R Z5784 u126 126),Z1532,Z1532⟩,⟨Z2242,(R Z6902 u70 70),Z2242,Z2242⟩,⟨(R u124 Z3095 124),Z7500,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7708,(R u1 Z38 1)⟩,⟨(R Z1090 u87 87),(R (R Z5007 u48 48) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,Z6334,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z7036 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z266,Z3620,Z7790,Z266⟩,⟨Z1306,(R (R (R Z5438 u48 48) u90 90) u112 112),Z1306,Z1306⟩,⟨Z1950,Z6700,Z1950,Z1950⟩,⟨Z2757,Z7196,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z503 78),Z3874,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u124 Z1446 124),(R (R Z5636 u90 90) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2096 u112 112),Z6837,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u88 Z2882 88),Z7438,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4674 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R Z6939 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),Z7553,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,Z7729,(R u1 Z89 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z5049 u48 48) u112 112) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u43 Z1801 43),Z6428,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),Z7090,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3684,Z7819,Z328⟩,⟨Z1323,(R (R Z5502 u48 48) u112 112),Z1323,Z1323⟩,⟨Z1990,(R Z6728 u70 70),Z1990,Z1990⟩,⟨Z2797,Z7244,Z2797,Z2797⟩⟩,⟨⟨Z565,(R Z4000 u90 90),Z565,Z565⟩,⟨Z1488,(R (R Z5698 u48 48) u112 112),Z1488,Z1488⟩,⟨Z2178,Z6857,Z2178,Z2178⟩,⟨Z2952,Z7456,Z2952,Z2952⟩⟩,⟨⟨Z883,Z4741,Z883,Z883⟩,⟨Z1592,Z5978,Z1592,Z1592⟩,⟨(R u45 Z2334 45),(R Z6962 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3232,Z7589,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z163,Z3540,Z7746,Z163⟩,⟨Z1163,Z5248,Z1163,Z1163⟩,⟨Z1856,Z6534,Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z7138,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z357,Z3767,Z7847,Z357⟩,⟨Z1382,(R Z5547 u87 87),Z1382,Z1382⟩,⟨Z2029,Z6755,Z2029,Z2029⟩,⟨(R Z2836 u87 87),Z7271,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4392 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1509,(R (R Z5746 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u43 Z2225 43),Z6879,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7476,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z962,(R (R Z4863 u48 48) u112 112),Z962,Z962⟩,⟨(R Z1623 u87 87),(R Z6066 u70 70),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2496 49),(R Z6993 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,Z7608,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7694,(R u65 Z25 65)⟩,⟨Z1042,(R Z4953 u90 90),Z1042,Z1042⟩,⟨(R u88 Z1666 88),Z6230,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2524 49),(R Z7021 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3594,Z7777,(R u1 Z195 1)⟩,⟨Z1257,(R Z5308 u126 126),Z1257,Z1257⟩,⟨Z1890,Z6630,Z1890,Z1890⟩,⟨Z2731,Z7167,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z5601 u90 90),Z1412,Z1412⟩,⟨Z2065,Z6805,Z2065,Z2065⟩,⟨Z2867,Z7415,Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4570 u48 48) u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1541,Z5792,Z1541,Z1541⟩,⟨(R u107 Z2270 107),(R Z6907 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3100 124),Z7521,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,Z7715,(R u1 Z42 1)⟩,⟨Z1095,(R (R Z5016 u48 48) u112 112),Z1095,Z1095⟩,⟨Z1771,Z6344,Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z7069,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3637,Z7795,(R Z271 u14 14)⟩,⟨Z1311,Z5454,Z1311,Z1311⟩,⟨Z1961,(R Z6714 u70 70),Z1961,Z1961⟩,⟨Z2772,Z7204,Z2772,Z2772⟩⟩,⟨⟨(R u43 Z531 43),Z3878,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1456 84),(R (R (R Z5646 u48 48) u90 90) u112 112),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2100 u112 112),Z6844,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2887,Z7442,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4694 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1580,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R Z6943 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3171,Z7561,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z7733,(R u65 Z116 65)⟩,⟨Z1126,Z5212,Z1126,Z1126⟩,⟨(R u107 Z1819 107),Z6442,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7101,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3708,Z7828,Z335⟩,⟨Z1327,(R (R (R (R Z5516 u48 48) u87 87) u90 90) u112 112),Z1327,Z1327⟩,⟨(R Z1994 u70 70),Z6734,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2808,Z7249,Z2808,Z2808⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4102 u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1494,(R Z5715 u126 126),Z1494,Z1494⟩,⟨Z2198,Z6862,Z2198,Z2198⟩,⟨Z2965,Z7460,Z2965,Z2965⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4779 u48 48) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1602,Z6002,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6967 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3237,Z7593,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3557,Z7753,(R Z167 u20 20)⟩,⟨Z1167,(R (R Z5263 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1864,Z6550,Z1864,Z1864⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7142,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u16 Z364 16),Z3794,Z7852,(R u16 Z364 16)⟩,⟨Z1389,(R Z5562 u87 87),Z1389,Z1389⟩,⟨Z2038,Z6762,Z2038,Z2038⟩,⟨Z2840,Z7281,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z633 45),(R Z4428 u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1515,(R (R Z5763 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u107 Z2229 107),(R Z6884 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7481,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4871 u48 48) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u16 Z1628 16),(R Z6074 u70 70),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2508 113),(R Z6997 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3273,Z7614,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3308 124),Z7623,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4884 u48 48) u112 112),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1638,(R Z6098 u70 70),Z1638,Z1638⟩,⟨(R u113 Z2513 113),(R Z7003 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3570,Z7762,Z176⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z5275 u126 126),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1876,Z6570,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7149,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3810,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R (R (R Z5577 u48 48) u87 87) u112 112),Z1398,Z1398⟩,⟨Z2047,Z6785,Z2047,Z2047⟩,⟨Z2846,Z7289,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4452 u48 48) u90 90) u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1520,Z5770,Z1520,Z1520⟩,⟨(R u107 Z2235 107),(R Z6892 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3083 124),Z7486,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z7699,(R u65 Z30 65)⟩,⟨Z1065,(R (R (R Z4974 u48 48) u87 87) u112 112),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6308,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7026 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z7782,(R u65 Z233 65)⟩,⟨Z1292,(R (R (R Z5426 u48 48) u87 87) u112 112),Z1292,Z1292⟩,⟨(R u109 Z1925 109),Z6658,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2746,Z7188,Z2746,Z2746⟩⟩,⟨⟨(R Z484 u14 14),Z3845,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1425,(R Z5611 u90 90),Z1425,Z1425⟩,⟨Z2081,Z6813,Z2081,Z2081⟩,⟨Z2874,Z7420,Z2874,Z2874⟩⟩,⟨⟨Z750,(R (R Z4604 u48 48) u112 112),Z750,Z750⟩,⟨(R u78 Z1553 78),(R (R Z5807 u48 48) u112 112),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6915 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3105,Z7533,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7721,(R u65 Z64 65)⟩,⟨Z1104,(R Z5027 u126 126),Z1104,Z1104⟩,⟨Z1778,Z6406,Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z7077,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3654,Z7803,Z309⟩,⟨Z1316,Z5473,Z1316,Z1316⟩,⟨Z1970,(R Z6721 u70 70),Z1970,Z1970⟩,⟨Z2783,Z7223,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z548 107),Z3883,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R (R Z5667 u48 48) u112 112),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6850,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),Z7449,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4706 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,(R (R Z5856 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R Z6950 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3180,Z7579,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,Z7738,(R u65 Z127 65)⟩,⟨(R u88 Z1136 88),(R Z5225 u87 87),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1840,Z6498,Z1840,Z1840⟩,⟨(R (R Z2652 u20 20) u60 60),Z7125,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z349 u87 87),Z3719,Z7836,(R Z349 u87 87)⟩,⟨Z1361,(R Z5531 u87 87),Z1361,Z1361⟩,⟨Z2018,Z6743,Z2018,Z2018⟩,⟨Z2818,Z7258,Z2818,Z2818⟩⟩,⟨⟨Z605,Z4332,Z605,Z605⟩,⟨Z1499,Z5728,Z1499,Z1499⟩,⟨Z2204,Z6869,Z2204,Z2204⟩,⟨(R u124 Z2986 124),Z7468,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4821 u48 48) u87 87) u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1611,Z6010,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6983 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3246,Z7599,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7629,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z4896 u48 48) u112 112) u126 126),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1652,Z6138,Z1652,Z1652⟩,⟨(R u113 Z2517 113),(R Z7007 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3579,Z7769,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5288,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1881,Z6597,Z1881,Z1881⟩,⟨(R u113 Z2713 113),Z7158,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3818,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1403,(R Z5583 u87 87),Z1403,Z1403⟩,⟨Z2052,Z6789,Z2052,Z2052⟩,⟨Z2854,Z7402,Z2854,Z2854⟩⟩,⟨⟨(R u109 Z663 109),Z4514,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1526,(R (R Z5779 u48 48) u112 112),Z1526,Z1526⟩,⟨(R u107 Z2239 107),(R Z6897 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3091 124),Z7492,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z7703,Z35⟩,⟨Z1077,(R (R Z4997 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1749,Z6316,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z7032 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3615,Z7786,Z251⟩,⟨(R Z1302 u90 90),(R Z5433 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1943,Z6670,Z1943,Z1943⟩,⟨Z2751,Z7193,Z2751,Z2751⟩⟩,⟨⟨(R u78 Z496 78),Z3866,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R (R Z5627 u48 48) u90 90) u112 112),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2088,Z6831,Z2088,Z2088⟩,⟨(R u88 Z2879 88),Z7435,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4644 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1573,Z5819,Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R Z6936 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),Z7538,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7726,(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5037 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z7086,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z322,Z3680,Z7814,Z322⟩,⟨Z1320,(R (R Z5494 u48 48) u112 112),Z1320,Z1320⟩,⟨Z1981,(R Z6725 u70 70),Z1981,Z1981⟩,⟨Z2787,Z7239,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z3955 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1475,(R (R Z5682 u48 48) u112 112),Z1475,Z1475⟩,⟨Z2175,Z6854,Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7453,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R Z5871 u126 126),Z1589,Z1589⟩,⟨(R u109 Z2327 109),(R Z6958 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3184,Z7586,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z141,Z3528,Z7743,Z141⟩,⟨Z1160,(R Z5235 u90 90),Z1160,Z1160⟩,⟨Z1851,Z6528,Z1851,Z1851⟩,⟨(R u124 Z2662 124),Z7133,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z3756,Z7842,Z353⟩,⟨Z1369,(R Z5543 u87 87),Z1369,Z1369⟩,⟨Z2025,Z6751,Z2025,Z2025⟩,⟨Z2830,Z7264,Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),Z4356,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1504,(R Z5741 u126 126),Z1504,Z1504⟩,⟨(R u43 Z2214 43),Z6873,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3019 43),Z7473,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z958 u20 20),Z4838,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1620 u87 87),(R Z6044 u70 70),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2491 49),(R Z6990 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3260,Z7603,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7689,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4927,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1658,Z6182,Z1658,Z1658⟩,⟨(R u113 Z2521 113),(R Z7012 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3589,Z7774,(R u84 Z187 84)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5303 u48 48) u112 112),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z1887,Z6614,Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7163,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3826,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z5590 u90 90),Z1409,Z1409⟩,⟨Z2059,Z6797,Z2059,Z2059⟩,⟨(R Z2864 u24 24),Z7412,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4546 u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1534,(R Z5788 u126 126),Z1534,Z1534⟩,⟨(R u43 Z2244 43),(R Z6903 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3096 124),Z7513,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,Z7710,(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),Z5008,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,Z6336,Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z7044,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3632,Z7791,(R Z268 u14 14)⟩,⟨Z1308,(R (R Z5441 u90 90) u126 126),Z1308,Z1308⟩,⟨Z1955,Z6710,Z1955,Z1955⟩,⟨Z2759,Z7198,Z2759,Z2759⟩⟩,⟨⟨(R Z509 u90 90),Z3875,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u84 Z1447 84),(R (R (R Z5638 u48 48) u90 90) u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2097 u112 112),Z6838,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u88 Z2884 88),Z7439,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z776,(R (R Z4675 u48 48) u112 112),Z776,Z776⟩,⟨Z1577,(R (R Z5831 u48 48) u112 112),Z1577,Z1577⟩,⟨(R u109 Z2314 109),(R Z6940 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),Z7556,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7730,(R u1 Z91 1)⟩,⟨(R u88 Z1122 88),(R (R Z5050 u48 48) u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u43 Z1802 43),Z6430,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),Z7091,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3686,Z7821,Z330⟩,⟨Z1324,(R (R Z5509 u87 87) u90 90),Z1324,Z1324⟩,⟨(R Z1991 u70 70),(R Z6729 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2801,Z7246,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z576 16),Z4004,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1489,(R (R (R Z5700 u48 48) u112 112) u126 126),Z1489,Z1489⟩,⟨Z2180,Z6858,Z2180,Z2180⟩,⟨Z2953,Z7457,Z2953,Z2953⟩⟩,⟨⟨Z901,Z4742,Z901,Z901⟩,⟨Z1593,Z5994,Z1593,Z1593⟩,⟨(R u45 Z2335 45),(R Z6963 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3234,Z7590,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3543,Z7747,(R Z164 u20 20)⟩,⟨Z1164,(R (R Z5253 u48 48) u112 112),Z1164,Z1164⟩,⟨Z1858,Z6538,Z1858,Z1858⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7139,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3773,Z7849,(R u16 Z358 16)⟩,⟨Z1383,(R Z5550 u87 87),Z1383,Z1383⟩,⟨Z2032,Z6756,Z2032,Z2032⟩,⟨(R Z2837 u87 87),Z7274,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4402 u48 48) u87 87) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1510,(R Z5748 u126 126),Z1510,Z1510⟩,⟨(R u107 Z2226 107),Z6880,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7477,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u84 Z970 84),Z4867,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1624 u87 87),(R Z6068 u70 70),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2505 49),(R Z6994 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3264,Z7611,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7695,(R u65 Z26 65)⟩,⟨Z1044,Z4956,Z1044,Z1044⟩,⟨(R u88 Z1669 88),Z6232,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2525 49),(R Z7022 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3596,Z7778,(R u1 Z200 1)⟩,⟨Z1258,(R (R Z5418 u87 87) u90 90),Z1258,Z1258⟩,⟨(R u45 Z1892 45),Z6634,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7168,Z2734,Z2734⟩⟩,⟨⟨Z455,Z3831,Z455,Z455⟩,⟨Z1413,(R Z5602 u90 90),Z1413,Z1413⟩,⟨Z2068,Z6808,Z2068,Z2068⟩,⟨Z2869,Z7416,Z2869,Z2869⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4571 u48 48) u112 112),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1543 u14 14),(R Z5794 u126 126),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6908 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3101 124),Z7522,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z7716,(R u1 Z43 1)⟩,⟨Z1100,Z5017,Z1100,Z1100⟩,⟨Z1772,Z6346,Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z7071,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3639,Z7796,(R Z272 u14 14)⟩,⟨Z1312,(R (R Z5459 u48 48) u112 112),Z1312,Z1312⟩,⟨Z1962,(R Z6716 u70 70),Z1962,Z1962⟩,⟨Z2776,Z7211,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z532 43),Z3879,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5652 u90 90) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2101 u112 112),Z6846,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2893,Z7443,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4696 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,(R (R Z5846 u48 48) u112 112),Z1581,Z1581⟩,⟨(R u109 Z2319 109),(R Z6944 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3172,Z7562,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z7734,(R u65 Z117 65)⟩,⟨Z1128,(R (R Z5217 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u107 Z1827 107),Z6446,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2640,Z7102,Z2640,Z2640⟩⟩,⟨⟨Z341,Z3710,Z7829,Z341⟩,⟨Z1328,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1328,Z1328⟩,⟨(R Z1995 u70 70),Z6735,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2809,Z7251,Z2809,Z2809⟩⟩,⟨⟨Z589,(R (R Z4104 u48 48) u112 112),Z589,Z589⟩,⟨Z1495,Z5716,Z1495,Z1495⟩,⟨Z2199,Z6863,Z2199,Z2199⟩,⟨(R Z2968 u60 60),Z7464,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4783,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1604,Z6005,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6968 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3239,Z7595,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z172,Z3563,Z7756,Z172⟩,⟨Z1168,Z5267,Z1168,Z1168⟩,⟨Z1866,Z6554,Z1866,Z1866⟩,⟨(R u84 Z2673 84),Z7144,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z366,Z3795,Z366,Z366⟩,⟨Z1390,(R (R (R Z5567 u48 48) u87 87) u112 112),Z1390,Z1390⟩,⟨Z2041,Z6763,Z2041,Z2041⟩,⟨Z2841,Z7282,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z634 45),(R Z4440 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,Z5764,Z1516,Z1516⟩,⟨(R u107 Z2230 107),(R Z6886 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z7482,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4872,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1629,(R Z6078 u70 70),Z1629,Z1629⟩,⟨(R u113 Z2509 113),(R Z6999 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3279,Z7617,Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3314 u112 112) u126 126),Z7626,(R u1 Z8 1)⟩,⟨(R u84 Z1023 84),Z4885,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u16 Z1641 16),(R Z6100 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2514 113),(R Z7004 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3572,Z7764,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5276,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1877,Z6578,Z1877,Z1877⟩,⟨(R u49 Z2694 49),Z7151,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,Z3813,Z386,Z386⟩,⟨Z1399,(R (R (R (R Z5579 u48 48) u87 87) u112 112) u126 126),Z1399,Z1399⟩,⟨Z2048,Z6786,Z2048,Z2048⟩,⟨Z2848,Z7292,Z2848,Z2848⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4463 u90 90) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,Z5773,Z1521,Z1521⟩,⟨(R u107 Z2236 107),(R Z6893 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3085 124),Z7487,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z7700,(R u65 Z31 65)⟩,⟨Z1067,(R Z4980 u90 90),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6310,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7027 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3606,Z7783,(R u65 Z237 65)⟩,⟨Z1293,(R Z5427 u87 87),Z1293,Z1293⟩,⟨(R u109 Z1930 109),Z6662,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,Z7189,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z486 78),Z3847,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1434 u20 20),(R (R (R Z5612 u48 48) u90 90) u112 112),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2082,Z6814,Z2082,Z2082⟩,⟨(R u88 Z2875 88),Z7421,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z761,(R (R Z4630 u48 48) u112 112),Z761,Z761⟩,⟨(R u78 Z1559 78),(R (R (R Z5809 u48 48) u112 112) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),(R Z6916 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3108 45),Z7534,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,Z7722,(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5031 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1779,Z6410,Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z7078,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z310,Z3671,Z7807,Z310⟩,⟨Z1317,(R (R Z5476 u48 48) u112 112),Z1317,Z1317⟩,⟨Z1972,(R Z6722 u70 70),Z1972,Z1972⟩,⟨(R Z2784 u126 126),Z7225,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z3884,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R Z5670 u126 126),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6851,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7450,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4708 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R Z6951 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3181,Z7580,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,Z7739,(R u65 Z128 65)⟩,⟨Z1139,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1139,Z1139⟩,⟨Z1844,Z6504,Z1844,Z1844⟩,⟨(R (R Z2653 u20 20) u60 60),Z7126,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z350 u87 87),Z3722,Z7838,(R Z350 u87 87)⟩,⟨Z1362,(R Z5532 u87 87),Z1362,Z1362⟩,⟨Z2020,Z6744,Z2020,Z2020⟩,⟨Z2819,Z7259,Z2819,Z2819⟩⟩,⟨⟨Z606,Z4340,Z606,Z606⟩,⟨Z1500,(R Z5730 u126 126),Z1500,Z1500⟩,⟨Z2206,Z6870,Z2206,Z2206⟩,⟨(R (R Z2997 u90 90) u126 126),Z7469,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z936,(R Z4822 u87 87),Z936,Z936⟩,⟨Z1614,Z6014,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6984 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3252,Z7600,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z7631,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4897 u48 48) u112 112),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u88 Z1653 88),Z6148,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2518 113),(R Z7008 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3581,Z7770,(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z5290 u126 126),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1884,Z6598,Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z7159,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨Z1404,(R (R Z5586 u87 87) u126 126),Z1404,Z1404⟩,⟨Z2053,Z6791,Z2053,Z2053⟩,⟨Z2857,Z7407,Z2857,Z2857⟩⟩,⟨⟨(R u109 Z664 109),Z4516,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1528,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1528,Z1528⟩,⟨(R u107 Z2240 107),(R Z6898 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3093 124),Z7494,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z7704,(R u1 Z36 1)⟩,⟨Z1088,Z5001,Z1088,Z1088⟩,⟨Z1754,Z6326,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z7033 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z260,Z3616,Z7787,Z260⟩,⟨(R Z1304 u90 90),(R Z5435 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1944,Z6671,Z1944,Z1944⟩,⟨Z2754,Z7194,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z498 78),Z3868,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5630 u90 90) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2091,Z6833,Z2091,Z2091⟩,⟨Z2880,Z7436,Z2880,Z2880⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4654 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1574,(R (R Z5823 u48 48) u112 112),Z1574,Z1574⟩,⟨(R u45 Z2311 45),(R Z6937 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),Z7545,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3489,Z7727,(R Z87 u70 70)⟩,⟨Z1115,(R (R Z5042 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1784,Z6422,Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z7087,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z323,Z3682,Z7816,Z323⟩,⟨Z1321,(R (R Z5499 u48 48) u112 112),Z1321,Z1321⟩,⟨Z1983,(R Z6726 u70 70),Z1983,Z1983⟩,⟨Z2795,Z7240,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z558 107),Z3976,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,(R (R Z5688 u48 48) u112 112),Z1477,Z1477⟩,⟨Z2176,Z6855,Z2176,Z2176⟩,⟨Z2942,Z7454,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,(R Z5954 u70 70),Z1590,Z1590⟩,⟨(R u109 Z2328 109),(R Z6960 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7587,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z159,Z3531,Z7744,Z159⟩,⟨Z1161,(R (R (R Z5242 u48 48) u90 90) u112 112),Z1161,Z1161⟩,⟨Z1852,Z6530,Z1852,Z1852⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7134,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z354,Z3763,Z7843,Z354⟩,⟨Z1371,(R Z5544 u87 87),Z1371,Z1371⟩,⟨Z2026,Z6753,Z2026,Z2026⟩,⟨Z2834,Z7268,Z2834,Z2834⟩⟩,⟨⟨(R Z614 u80 80),(R Z4364 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,(R (R Z5743 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u43 Z2222 43),Z6874,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7474,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4844 u48 48) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1621,(R Z6050 u70 70),Z1621,Z1621⟩,⟨(R u49 Z2492 49),(R Z6991 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,Z7604,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7691,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4932 u48 48) u112 112),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u88 Z1660 88),Z6190,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2522,(R Z7015 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3591,Z7775,Z189⟩,⟨Z1254,(R (R (R Z5305 u48 48) u112 112) u126 126),Z1254,Z1254⟩,⟨Z1888,Z6616,Z1888,Z1888⟩,⟨(R u113 Z2725 113),Z7164,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R (R Z5593 u48 48) u90 90) u112 112),Z1410,Z1410⟩,⟨Z2061,Z6798,Z2061,Z2061⟩,⟨(R Z2865 u24 24),Z7413,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4548 u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1537,Z5789,Z1537,Z1537⟩,⟨(R u43 Z2246 43),(R Z6904 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3097 124),Z7518,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,Z7711,(R u1 Z40 1)⟩,⟨Z1093,Z5011,Z1093,Z1093⟩,⟨Z1769,Z6338,Z1769,Z1769⟩,⟨(R u113 Z2554 113),Z7049,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3633,Z7792,(R Z269 u14 14)⟩,⟨Z1309,(R (R Z5449 u48 48) u112 112),Z1309,Z1309⟩,⟨Z1956,Z6712,Z1956,Z1956⟩,⟨Z2763,Z7200,Z2763,Z2763⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R (R Z5643 u48 48) u90 90) u112 112),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2098,Z6839,Z2098,Z2098⟩,⟨(R u88 Z2885 88),Z7440,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4676 u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1578,(R (R Z5838 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z6941 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),Z7557,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,Z7731,(R u1 Z100 1)⟩,⟨(R u88 Z1123 88),(R Z5052 u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u107 Z1815 107),Z6434,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z7092,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3688,Z7822,Z331⟩,⟨Z1325,(R (R Z5511 u87 87) u90 90),Z1325,Z1325⟩,⟨(R Z1992 u70 70),(R Z6730 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2804,Z7247,Z2804,Z2804⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4030 u48 48) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1490,(R (R Z5701 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2195,Z6859,Z2195,Z2195⟩,⟨Z2956,Z7458,Z2956,Z2956⟩⟩,⟨⟨(R Z904 u20 20),Z4744,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1599,Z5996,Z1599,Z1599⟩,⟨(R u45 Z2337 45),(R Z6965 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3235,Z7591,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3553,Z7748,(R Z165 u20 20)⟩,⟨Z1165,Z5257,Z1165,Z1165⟩,⟨Z1859,Z6540,Z1859,Z1859⟩,⟨(R u84 Z2670 84),Z7140,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z360,Z3774,Z7850,Z360⟩,⟨Z1387,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1387,Z1387⟩,⟨Z2034,Z6758,Z2034,Z2034⟩,⟨(R Z2838 u87 87),Z7277,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z618,(R (R (R Z4404 u48 48) u87 87) u112 112),Z618,Z618⟩,⟨Z1513,(R (R Z5756 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u107 Z2227 107),Z6882,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z7478,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u84 Z971 84),Z4868,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1625,(R Z6070 u70 70),Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z6995 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3266,Z7612,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z7696,(R u65 Z27 65)⟩,⟨Z1045,(R (R Z4961 u48 48) u112 112),Z1045,Z1045⟩,⟨(R Z1674 u80 80),Z6294,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7023 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3598,Z7779,(R u1 Z206 1)⟩,⟨Z1275,(R Z5419 u87 87),Z1275,Z1275⟩,⟨(R u45 Z1904 45),Z6638,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2736,Z7169,Z2736,Z2736⟩⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,⟨Z1414,(R (R (R Z5603 u48 48) u90 90) u112 112),Z1414,Z1414⟩,⟨Z2076,Z6809,Z2076,Z2076⟩,⟨(R u88 Z2870 88),Z7417,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4572 u48 48) u112 112),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R Z1544 u14 14),(R (R Z5797 u48 48) u112 112),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u107 Z2272 107),(R Z6909 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3102 124),Z7527,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,Z7717,(R u1 Z44 1)⟩,⟨Z1101,(R Z5019 u126 126),Z1101,Z1101⟩,⟨Z1773,Z6348,Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z7073,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3641,Z7797,(R Z273 u14 14)⟩,⟨Z1313,(R Z5462 u126 126),Z1313,Z1313⟩,⟨Z1964,(R Z6717 u70 70),Z1964,Z1964⟩,⟨Z2779,Z7213,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z542 107),Z3880,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1458 124),Z5653,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6847,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2898 49),Z7444,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R Z4702 u48 48) u112 112) u126 126),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1582,(R Z5852 u126 126),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z6945 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3173,Z7563,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z7735,(R u65 Z118 65)⟩,⟨Z1130,(R (R Z5222 u87 87) u90 90),Z1130,Z1130⟩,⟨(R u107 Z1828 107),Z6448,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u60 60),Z7103,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z344,Z3712,Z7831,Z344⟩,⟨Z1330,(R Z5521 u87 87),Z1330,Z1330⟩,⟨Z1996,Z6739,Z1996,Z1996⟩,⟨Z2810,Z7253,Z2810,Z2810⟩⟩,⟨⟨Z593,(R (R Z4234 u48 48) u112 112),Z593,Z593⟩,⟨Z1496,(R (R Z5720 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2201,Z6865,Z2201,Z2201⟩,⟨Z2971,Z7465,Z2971,Z2971⟩⟩,⟨⟨Z908,(R (R Z4808 u48 48) u112 112),Z908,Z908⟩,⟨Z1605,Z6006,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6969 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,Z7596,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3564,Z7757,(R u84 Z173 84)⟩,⟨(R Z1172 u24 24),Z5269,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,Z6558,Z1867,Z1867⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7146,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u16 Z368 16),Z3797,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1392,(R Z5568 u87 87),Z1392,Z1392⟩,⟨Z2043,Z6782,Z2043,Z2043⟩,⟨Z2842,Z7286,Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4449 u48 48) u90 90) u112 112),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1517,(R Z5766 u126 126),Z1517,Z1517⟩,⟨(R u107 Z2232 107),(R Z6887 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),Z7483,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u84 Z1019 84),Z4876,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1631 16),(R Z6086 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2510 113),(R Z7000 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3295 124),Z7618,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39750 ok39750)
