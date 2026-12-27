import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s19639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351522422836) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 738665109437841416) (lf 64324987297813) (lf 64324987297813)) (node (lf 729113) (lf 8781695117560772362300) (lf 729113) (lf 729113)) (lf 8658067577)) (node (node (lf 11476770955) (lf 109955995140136) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026805) (lf 8781397853597086302220) (lf 35738222026805) (lf 35738222026805)) (lf 7315693637) (lf 3342661)) (node (node (lf 1253401) (lf 1004407179635572744) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 9002857866071852417044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114718415) (lf 3408255)) (node (node (lf 57728185999397) (lf 1044951123436044330) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920481182758551566) (lf 8707709970787567370278) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 70926621122617) (lf 139648178307096))) (node (node (node (lf 1597587) (lf 16643981370) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 7231889363602151653384) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 8707908152260916215888) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 13892706443) (lf 112155286781998) (lf 13892706443) (lf 13892706443)) (node (lf 35738356244527) (lf 8560136003903971360780) (lf 35738356244527) (lf 35738356244527)) (lf 7047274535) (lf 3424597)) (node (node (lf 10671579275) (lf 950363984375562252) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877828) (lf 801730897383931940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846332147) (lf 1597486)) (node (node (lf 4093943821) (lf 140752454680632) (lf 4093943821) (lf 4093943821)) (node (lf 1712335) (lf 7674692304856976687146) (lf 1712335) (lf 1712335)) (lf 2056315) (lf 9150404799263056248856))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220062870) (lf 9445579717244617195528) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1024093) (lf 3309861)) (node (node (lf 3422740499) (lf 9372062981116543303732) (lf 3422740499) (lf 3422740499)) (node (lf 69823216672815) (lf 6125057700878335901710) (lf 69823216672815) (lf 69823216672815)) (lf 16712016103) (lf 3195235)) (node (node (lf 352291) (lf 950373880517230612) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 8781496945983028166692) (lf 5302231115) (lf 5302231115)) (lf 136905641320629) (lf 14228414548)) (node (node (lf 1466419) (lf 1062965523690389572) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 8781713122063677227050) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672121417788) (lf 138549069316126))) (node (node (node (lf 40134926082057) (lf 9371765731446508404766) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524279119913) (lf 6936615359831718608908) (lf 66524279119913) (lf 66524279119913)) (lf 942187) (lf 3211577)) (node (node (lf 954846693886673028) (lf 1117002666804314176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8657575993) (lf 9445579720543152078862) (lf 8657575993) (lf 8657575993)) (lf 8389501005) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 950352991003951142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 9445795905419894161444) (lf 130306155323589) (lf 130306155323589)) (lf 9298276040562678857908) (lf 1135017070347386952)) (node (node (lf 64325255864371) (lf 6936606350433440595976) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728711) (lf 1153029265336860728) (lf 1728711) (lf 1728711)) (lf 141304358985967) (lf 475182)))) (node (node (node (node (lf 1106053) (lf 12214337590) (lf 1106053) (lf 1106053)) (node (lf 134702859460787) (lf 7674584199774221926408) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368537) (lf 9445795918614033694780) (lf 14564368537) (lf 14564368537)) (lf 141304359002361)) (node (node (lf 13624500363) (lf 139646432968744) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860085) (lf 7674611223571009454092) (lf 68723570860085) (lf 68723570860085)) (lf 6778560549) (lf 3391821)) (node (node (lf 3825410057) (lf 1062965519663857672) (lf 3825410057) (lf 3825410057)) (node (lf 13893181639) (lf 6936723459416915230756) (lf 13893181639) (lf 13893181639)) (lf 1958121) (lf 3539327)) (node (node (lf 3959808043) (lf 1071979318270083114) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125265038) (lf 8560226090190170095654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 113643749955258445950943320) (lf 810731499300388888))) (node (node (node (lf 1409359877) (lf 13690830912) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 8781415865796572561416) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827027) (lf 8781713156148537688168) (lf 1827027) (lf 1827027)) (lf 3293455)) (node (node (lf 113810124955787) (lf 138546787123246) (lf 113810124955787) (lf 113810124955787)) (node (lf 35738356211743) (lf 8707718963693170966540) (lf 35738356211743) (lf 35738356211743)) (lf 15638257831) (lf 3408215)) (node (node (lf 10551816850382935736334) (lf 1044951121422778380) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595147973) (lf 882795691481956388) (lf 128106595147973) (lf 128106595147973)) (lf 68727597867123) (lf 13087719478)) (node (node (lf 1351139265865875468) (lf 1044951124644003900) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1728595) (lf 9445579735936314867754) (lf 1728595) (lf 1728595)) (lf 8523833451) (lf 7527172385566955733016))) (node (node (node (lf 13221666949) (lf 138552290541646) (lf 13221666949) (lf 13221666949)) (node (lf 31339772813337) (lf 8781505937789120135176) (lf 31339772813337) (lf 31339772813337)) (lf 16980353237) (lf 3227943)) (node (node (lf 1220629) (lf 1144014369366474806) (lf 1220629) (lf 1220629)) (node (lf 12819284126) (lf 8560027918612425900046) (lf 12819284126) (lf 12819284126)) (lf 16712016073) (lf 3342697)) (node (node (lf 1400995) (lf 950352990869733412) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8560145024297365651492) (lf 13893197963) (lf 13893197963)) (lf 139104933028053) (lf 16912769148)) (node (node (lf 92487031301390908245950482) (lf 1062972121565462608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 7010609522600271380530) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664527037) (lf 12214255656))) (node (node (node (lf 79791760605869319544422404) (lf 1144001175226941470) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 66524816023577) (lf 6272631652368769122316) (lf 66524816023577) (lf 66524816023577)) (lf 1990885) (lf 3440955)) (node (node (lf 954862087250813060) (lf 1117005965339246656) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1630403) (lf 8707908115977032499214) (lf 1630403) (lf 1630403)) (lf 16980484325) (lf 3449251)) (node (node (lf 100066766635142) (lf 1062972118746890278) (lf 100066766635142) (lf 100066766635142)) (node (lf 121509793800333) (lf 7010528451209908797478) (lf 121509793800333) (lf 121509793800333)) (lf 8523800631) (lf 10200875032)) (node (node (lf 29140480991253) (lf 6272532570977943535624) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 8707718990081450033212) (lf 2023647) (lf 2023647)) (lf 9445881521099734106334) (lf 13825065006)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (node (lf 134702859460773) (lf 747672308692598792) (lf 134702859460773) (lf 134702859460773)) (node (lf 761931) (lf 8560172060188781084734) (lf 761931) (lf 761931)) (lf 141304291885304)) (node (node (lf 1207006482449645572) (lf 1117004865827602472) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8389140541) (lf 9445498654650347634700) (lf 8389140541) (lf 8389140541)) (lf 16443613413) (lf 3440975)) (node (node (lf 972861642219094152) (lf 1004392886252634124) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893165191) (lf 765702100364902436) (lf 13893165191) (lf 13893165191)) (lf 2105581) (lf 954870333587488792)) (node (node (lf 128654337392778) (lf 950362887414054962) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465229) (lf 846770192461004842) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445145505848) (lf 918817891967893528))) (node (node (node (lf 4630618117) (lf 16912449600) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407757334) (lf 1044909887320424456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056403) (lf 3277077)) (node (node (lf 1171593) (lf 1135043453861691438) (lf 1171593) (lf 1171593)) (node (lf 69823350956063) (lf 8560226075896518934540) (lf 69823350956063) (lf 69823350956063)) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 999903581552427150) (lf 1098994316951322636) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107668906181) (lf 1071946878650089508) (lf 128107668906181) (lf 128107668906181)) (lf 66528305913909) (lf 1335360)) (node (node (lf 61027123585067) (lf 1098994320172548156) (lf 61027123585067) (lf 61027123585067)) (node (lf 1990867) (lf 8560172049193664806954) (lf 1990867) (lf 1990867)) (lf 16980599019) (lf 98966650126366))) (node (node (node (lf 2617319431) (lf 139654620758136) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023607) (lf 8707800026287440527368) (lf 66524816023607) (lf 66524816023607)) (lf 2089183) (lf 3359023)) (node (node (lf 10182981059645284720644) (lf 9298276005921082507318) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 139650796011678) (lf 6936741461720796839950) (lf 139650796011678) (lf 139650796011678)) (lf 16040960235) (lf 3211631)) (node (node (lf 88255274414891845003001860) (lf 1004406082002976804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 8560226089090658467876) (lf 44535388872717) (lf 44535388872717)) (lf 136905641074869) (lf 10939269160)) (node (node (lf 1089971177462849698) (lf 1099005866588143720) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974919) (lf 855787287454646328) (lf 974919) (lf 974919)) (lf 9445872513899808129212) (lf 13690830888))) (node (node (node (lf 13490004103) (lf 4295344168) (lf 13490004103) (lf 13490004103)) (node (lf 34638710399019) (lf 8560027917512914272268) (lf 34638710399019) (lf 34638710399019)) (lf 1925283) (lf 3473729)) (node (node (lf 10671562903) (lf 9372081006510169096264) (lf 10671562903) (lf 10671562903)) (node (lf 97926681079912863791333380) (lf 9002749779680795328532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 3219847)) (node (node (lf 1035927981061849222) (lf 122606955462698) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 846767993437749286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712130743) (lf 10201022488)) (node (node (lf 33538930286613) (lf 7674485120582419595272) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023575) (lf 8707746011679214305340) (lf 2023575) (lf 2023575)) (lf 9408965512754617893054) (lf 17046683694)))) (node (node (node (node (lf 1204363) (lf 13422362682) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 8707610875103090622472) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007691) (lf 9445669822222513602628) (lf 1007691) (lf 1007691)) (lf 3252619)) (node (node (lf 1171471) (lf 1144052852273938472) (lf 1171471) (lf 1171471)) (node (lf 2064573) (lf 1152998479011184652) (lf 2064573) (lf 2064573)) (lf 16443547813) (lf 3244369)) (node (node (lf 118757524668552) (lf 116007872430092) (lf 118757524668552) (lf 118757524668552)) (node (lf 57729796874309) (lf 8560054952304818077732) (lf 57729796874309) (lf 57729796874309)) (lf 2105553) (lf 13087522846)) (node (node (lf 7315218469) (lf 122608297689144) (lf 7315218469) (lf 7315218469)) (node (lf 14027448525) (lf 1062942977796014122) (lf 14027448525) (lf 14027448525)) (lf 1153058410315284696) (lf 810731500105793560))) (node (node (node (lf 9463472261) (lf 116561655005256) (lf 9463472261) (lf 9463472261)) (node (lf 855784546461073558) (lf 7674692286165279014920) (lf 855784546461073558) (lf 855784546461073558)) (lf 2056347) (lf 3244321)) (node (node (lf 1712269) (lf 9150404814656219037748) (lf 1712269) (lf 1712269)) (node (lf 34638576082975) (lf 8707908114877520871436) (lf 34638576082975) (lf 34638576082975)) (lf 13282196222757368004648) (lf 3473761)) (node (node (lf 532505) (lf 1004407180038225934) (lf 532505) (lf 532505)) (node (lf 8560226109437932765320) (lf 7231970443788607258660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 112434676543674628493180980) (lf 13423370312)) (node (node (lf 61027123585039) (lf 1071979319612260414) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 8781587021274110623786) (lf 64327135043605) (lf 64327135043605)) (lf 70926889558077) (lf 109961766567966))) (node (node (node (lf 11208417415) (lf 86865713938462) (lf 11208417415) (lf 11208417415)) (node (lf 35737953542185) (lf 9445777875628221857800) (lf 35737953542185) (lf 35737953542185)) (lf 1585337443753328720) (lf 3359031)) (node (node (lf 117108257235077) (lf 139646432968762) (lf 117108257235077) (lf 117108257235077)) (node (lf 8657575999) (lf 7674692289463813898254) (lf 8657575999) (lf 8657575999)) (lf 16846250155) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 1062972118612672548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114947140) (lf 8707908128071660404772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298276040563618513108) (lf 1135014320695902262)) (node (node (lf 1482805) (lf 1153051261139943532) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 1062952873400696888) (lf 1827033) (lf 1827033)) (lf 14093889002893577470062) (lf 16912449576))) (node (node (node (lf 1006739467) (lf 98960341893160) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550665770) (lf 747674507715854348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7852597349) (lf 3178821)) (node (node (lf 12282159251) (lf 1004392885984198664) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 9002812830075578630164) (lf 117111478853765) (lf 117111478853765)) (lf 17114718443) (lf 3441021)) (node (node (lf 31338833174537) (lf 1004407181917274154) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1153012772662345766) (lf 1695823) (lf 1695823)) (lf 17114783927) (lf 113259898847256)) (node (node (lf 64325255864341) (lf 7674512142180183867400) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901717) (lf 8707800054874742849596) (lf 8120901717) (lf 8120901717)) (lf 70927023841345) (lf 109963242962996))))) (node (node (node (node (node (lf 90119) (lf 138550545711156) (lf 90119) (lf 90119)) (node (lf 93091568025198314593222676) (lf 6936714436824497684488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901705) (lf 9445777904215524180028) (lf 8120901705) (lf 8120901705)) (lf 70926889590849)) (node (node (lf 13624254603) (lf 113254932676648) (lf 13624254603) (lf 13624254603)) (node (lf 4362575931) (lf 765688906225369100) (lf 4362575931) (lf 4362575931)) (lf 7315693605) (lf 3375433)) (node (node (lf 1677893641) (lf 950367282642059272) (lf 1677893641) (lf 1677893641)) (node (lf 8412670172895966150788) (lf 9445579723841686962196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144045712696983758) (lf 3441023)) (node (node (lf 57727112224777) (lf 1062965521945559082) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 8781496947082539794470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306077753) (lf 711652307900809240))) (node (node (node (lf 7158066364012550996100) (lf 16912449594) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638441930803) (lf 7674611221371986198536) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810635) (lf 9445777915210640457808) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 10671480967) (lf 139646432919598) (lf 10671480967) (lf 10671480967)) (node (lf 35738356244511) (lf 8707709956493916209164) (lf 35738356244511) (lf 35738356244511)) (lf 7449927719) (lf 3473749)) (node (node (lf 1302559) (lf 1004407179904008204) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 6936777502612443775012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443662515) (lf 12080930868)) (node (node (lf 7315365925) (lf 1004407183125233724) (lf 7315365925) (lf 7315365925)) (node (lf 14027432137) (lf 8560136020396645777450) (lf 14027432137) (lf 14027432137)) (lf 8523849851) (lf 900803493190123544))) (node (node (node (lf 11074117765) (lf 136353133035596) (lf 11074117765) (lf 11074117765)) (node (lf 9076653868811560468630) (lf 7231979435594699227144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820749) (lf 3326245)) (node (node (lf 3422773267) (lf 100059853570102) (lf 3422773267) (lf 3422773267)) (node (lf 69823216672799) (lf 6272631653468280750094) (lf 69823216672799) (lf 69823216672799)) (lf 15638257865) (lf 3178857)) (node (node (lf 417827) (lf 1062965520469164052) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 9002857874867945439268) (lf 13893214411) (lf 13893214411)) (lf 139104664576213) (lf 14228676692)) (node (node (lf 32439284441139) (lf 1153037516237963332) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406084) (lf 9445795908718429044778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 114852675792886373586534460) (lf 139648580960286))) (node (node (node (lf 9740061028098481635332) (lf 86865714036766) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279119897) (lf 7674485122781442850828) (lf 66524279119897) (lf 66524279119897)) (lf 106994141370981130044981282) (lf 3277113)) (node (node (lf 954862087250813074) (lf 1135017065582231616) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11806492703664705601592) (lf 7674728318260832927758) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13429788191944845590604) (lf 3375481)) (node (node (lf 88859811120685952419553314) (lf 950362886608748582) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912724033677) (lf 9445804912619148918820) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 927853686511222860)) (node (node (lf 33538661834789) (lf 7231754255613330292744) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 1153049056546455608) (lf 2023635) (lf 2023635)) (lf 141304358985919) (lf 524334)))) (node (node (node (node (lf 1138821) (lf 109963377180726) (lf 1138821) (lf 1138821)) (node (lf 99517816152213) (lf 8560027915313891016712) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 9445804925813288452156) (lf 16711885001) (lf 16711885001)) (lf 17249067261)) (node (node (lf 7453250302387237781643) (lf 918844280247222312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389107771) (lf 8560054939110678544396) (lf 8389107771) (lf 8389107771)) (lf 15906709733) (lf 3440973)) (node (node (lf 84628054252196339615170568) (lf 1153037512211431432) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 15503794375) (lf 7674593222366639472676) (lf 15503794375) (lf 15503794375)) (lf 2105583) (lf 10939990040)) (node (node (lf 11476942986) (lf 1098994318964588586) (lf 11476942986) (lf 11476942986)) (node (lf 8781650092016033906830) (lf 8707800042780114944038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955258445950943288) (lf 819738698689347608))) (node (node (node (lf 2483101701) (lf 13825065024) (lf 2483101701) (lf 2483101701)) (node (lf 93694038668630720082395158) (lf 7674647250169005228040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 9445804950002544263272) (lf 2056415) (lf 2056415)) (lf 3178773)) (node (node (lf 927828394254614662) (lf 139646432968750) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823350956087) (lf 7674728317161321299980) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 3424599)) (node (node (lf 999886538786652302) (lf 1062965519932293132) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147913) (lf 936838887815708708) (lf 128106595147913) (lf 128106595147913)) (lf 68727597867093) (lf 1335354)) (node (node (lf 25841409253391) (lf 1062965523153518652) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 8707718980185845383210) (lf 696403) (lf 696403)) (lf 8523833403) (lf 9150485864056349065240))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (node (lf 66524279136309) (lf 7674728314962298044424) (lf 66524279136309) (lf 66524279136309)) (lf 16980353229) (lf 3260711)) (node (node (lf 46732801155093) (lf 7527172402059630149686) (lf 46732801155093) (lf 46732801155093)) (node (lf 17047216310) (lf 8707601871202370748430) (lf 17047216310) (lf 17047216310)) (lf 1117020816129425608) (lf 3195245)) (node (node (lf 1466531) (lf 116009483042852) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8707718976887310499876) (lf 1679437) (lf 1679437)) (lf 139104933028021) (lf 16913031292)) (node (node (lf 100617462112403) (lf 1153037517043269712) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 8707709977384637136946) (lf 729159) (lf 729159)) (lf 9445872513900345131228) (lf 475176))) (node (node (node (lf 9740205152083657170950) (lf 9150539910550412492830) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 66524279021593) (lf 738667308461096972) (lf 66524279021593) (lf 66524279021593)) (lf 1925351) (lf 3506491)) (node (node (lf 3691192343) (lf 1135043453861691456) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 6567779561946705330196) (lf 1663171) (lf 1663171)) (lf 15906676941) (lf 3506553)) (node (node (lf 126456052375714) (lf 950357389318963242) (lf 126456052375714) (lf 126456052375714)) (node (lf 130305886822541) (lf 7674611237864660615206) (lf 130305886822541) (lf 130305886822541)) (lf 16712130803) (lf 10200924184)) (node (node (lf 64324987412517) (lf 6936615357632695353352) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 9445588753031174275132) (lf 1826967) (lf 1826967)) (lf 9445881521099733975230) (lf 14227767342)))) (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (node (lf 134702859460757) (lf 6936723444023752441864) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007709) (lf 8560226103384309628990) (lf 1007709) (lf 1007709)) (lf 3162371)) (node (node (lf 13758472331) (lf 1117009263874179112) (lf 13758472331) (lf 13758472331)) (node (lf 8389107765) (lf 846753699786588172) (lf 8389107765) (lf 8389107765)) (lf 15906676933) (lf 3457359)) (node (node (lf 118757524684948) (lf 950350790235832332) (lf 118757524684948) (lf 118757524684948)) (node (lf 8486430125394151096454) (lf 6936741473815424745508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941713) (lf 1135014318682636312)) (node (node (lf 128654337392778) (lf 1062965522482430002) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465225) (lf 882798990016839722) (lf 5436465225) (lf 5436465225)) (lf 113643749955257345633878072) (lf 954846689523728408))) (node (node (node (lf 2483200005) (lf 17046683712) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730988573316399126) (lf 1062924286098341896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1728667) (lf 3424537)) (node (node (lf 14026924169) (lf 1144050653250650158) (lf 14026924169) (lf 14026924169)) (node (lf 34638576148527) (lf 8707800028486463782924) (lf 34638576148527) (lf 34638576148527)) (lf 1908841) (lf 3375457)) (node (node (lf 8191210140077751713934) (lf 1153037512479866892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 1098968476816965668) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461) (lf 548928)) (node (node (lf 61026049810447) (lf 1153037515701092412) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 9445615764733333897258) (lf 1728659) (lf 1728659)) (lf 17114816755) (lf 100066161770526))) (node (node (node (lf 2617368583) (lf 139654889193596) (lf 2617368583) (lf 2617368583)) (node (lf 31339772715033) (lf 9002947931467330224136) (lf 31339772715033) (lf 31339772715033)) (lf 1826975) (lf 3457327)) (node (node (lf 99516071190675) (lf 116553870213178) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356260921) (lf 8707628892800135020558) (lf 35738356260921) (lf 35738356260921)) (lf 16846266603) (lf 3285391)) (node (node (lf 98967120789636) (lf 1004407181514620964) (lf 98967120789636) (lf 98967120789636)) (node (lf 59928820162573) (lf 8707800041680603316260) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461525) (lf 136350381572136)) (node (node (lf 8929043885775664726162) (lf 1153049062116687976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 882808885621522488) (lf 974871) (lf 974871)) (lf 9335178535360133824700) (lf 13825065000))) (node (node (node (lf 10268778629) (lf 113254932529192) (lf 10268778629) (lf 10268778629)) (node (lf 33539064487979) (lf 8707601870102859120652) (lf 33539064487979) (lf 33539064487979)) (lf 8929278100447367282850) (lf 3506497)) (node (node (lf 10268893319) (lf 9372081032898448162936) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 765693304271880212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69826438094895) (lf 3375485)) (node (node (lf 31338833174565) (lf 950362886877184042) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 936839987327336486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783987) (lf 10201071640)) (node (node (lf 64325524332597) (lf 8781289765007005958152) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002143725928598) (lf 8781532987974186729532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2105473) (lf 100067638165556)))) (node (node (node (node (lf 1335435) (lf 13690830906) (lf 1335435) (lf 1335435)) (node (lf 1098981675319574676) (lf 765686707202113544) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007643) (lf 8707908145663846449220) (lf 1007643) (lf 1007643)) (lf 3178761)) (node (node (lf 43433863667727) (lf 100059450884142) (lf 43433863667727) (lf 43433863667727)) (node (lf 16912982196) (lf 7010609501709550452748) (lf 16912982196) (lf 16912982196)) (lf 15369543845) (lf 3293521)) (node (node (lf 1269787) (lf 122604942196748) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 8707628904894762926116) (lf 44535120437257) (lf 44535120437257)) (lf 1153052362330144976) (lf 1335336)) (node (node (lf 4093992973) (lf 129756532932664) (lf 4093992973) (lf 4093992973)) (node (lf 14027448525) (lf 1153014971685601322) (lf 14027448525) (lf 14027448525)) (lf 1121531563521933528) (lf 9150395792063801491480))) (node (node (node (lf 10000343173) (lf 136352864600136) (lf 10000343173) (lf 10000343173)) (node (lf 1107989974220161190) (lf 8560136001704948105224) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9224371956932425629850) (lf 3178789)) (node (node (lf 1712265) (lf 1116991671687970868) (lf 1712265) (lf 1712265)) (node (lf 69823216705583) (lf 9445777877827245113356) (lf 69823216705583) (lf 69823216705583)) (lf 13282128667113555558440) (lf 3490145)) (node (node (lf 158333969612824) (lf 950352989795991572) (lf 158333969612824) (lf 158333969612824)) (node (lf 8560262138234951729288) (lf 7674692301558441803812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 112434676557187076642734132) (lf 13691805772)) (node (node (lf 11142112669538808283150) (lf 1153044112905076798) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632900) (lf 9445669807928862441514) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329366077) (lf 112160789856286))) (node (node (node (lf 13356032135) (lf 1144001175226794014) (lf 13356032135) (lf 13356032135)) (node (lf 35737953542169) (lf 9445804897225986129928) (lf 35737953542169) (lf 35737953542169)) (lf 843877) (lf 3408183)) (node (node (lf 117110136316053) (lf 1135043453861691450) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575929) (lf 8560136005003482988558) (lf 4362575929) (lf 4362575929)) (lf 15772246187) (lf 3178869)) (node (node (lf 1026919682161262724) (lf 1071979317867429924) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344237589254090412032012) (lf 8781695104366632828964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9298276040563618513076) (lf 1144021519950659638)) (node (node (lf 33538930286643) (lf 1153051261945249900) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777863) (lf 1071960072789655608) (lf 1777863) (lf 1777863)) (lf 14093889002893577470014) (lf 17046683688))) (node (node (node (lf 2885787659) (lf 1116991671687872552) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 6936723446222775697420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047258181) (lf 3195205)) (node (node (lf 10671546503) (lf 1004393985495842824) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172896167502018) (lf 846758097833099284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943823) (lf 3506557)) (node (node (lf 57728185999399) (lf 950367284923760682) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806735) (lf 7231970444888118886438) (lf 61028331806735) (lf 61028331806735)) (lf 2039929) (lf 116558433779736)) (node (node (lf 33538661720085) (lf 8707529810309797806088) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385241) (lf 8781587031169715273788) (lf 5973385241) (lf 5973385241)) (lf 8658083961) (lf 112162266251316))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (node (lf 103915996995749) (lf 7010501413119470108680) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368585) (lf 8781713131959281877052) (lf 14564368585) (lf 14564368585)) (lf 8658067521)) (node (node (lf 11476787339) (lf 136347495432232) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311931) (lf 6936741460621285212172) (lf 68723839311931) (lf 68723839311931)) (lf 7852564549) (lf 3424585)) (node (node (lf 3825410069) (lf 950373879711924232) (lf 3825410069) (lf 3825410069)) (node (lf 1630279) (lf 6272640672762163413028) (lf 1630279) (lf 1630279)) (lf 16040960233) (lf 3473791)) (node (node (lf 57728185999369) (lf 1062972119015325738) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 9445579733737291612198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528305946681) (lf 7526983234382605828120))) (node (node (node (lf 1089541) (lf 17046683706) (lf 1089541) (lf 1089541)) (node (lf 31339772796967) (lf 8560054936911655288840) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 8781713142954398154832) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 13892706439) (lf 109955995140142) (lf 13892706439) (lf 13892706439)) (node (lf 69823350956091) (lf 8781496932788888633356) (lf 69823350956091) (lf 69823350956091)) (lf 7986798631) (lf 3490133)) (node (node (lf 2080563215) (lf 950367282910494732) (lf 2080563215) (lf 2080563215)) (node (lf 99135754527527676485877768) (lf 9002812838871671652388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9224480056519836713138) (lf 13087703092)) (node (node (lf 7315169293) (lf 950367286131720252) (lf 7315169293) (lf 7315169293)) (node (lf 1712333) (lf 8707709972986590625834) (lf 1712333) (lf 1712333)) (lf 8389615675) (lf 918817891968090136))) (node (node (node (lf 13221601413) (lf 139651667968076) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558581) (lf 7674701293364533772296) (lf 35737953558581) (lf 35737953558581)) (lf 8389369941) (lf 3162407)) (node (node (lf 12013707411) (lf 1144014369366425654) (lf 12013707411) (lf 12013707411)) (node (lf 69823216607263) (lf 738668407972724750) (lf 69823216607263) (lf 69823216607263)) (lf 16712016101) (lf 3211625)) (node (node (lf 1351843) (lf 1153037513016737812) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 9445579732637779984420) (lf 15772262603) (lf 15772262603)) (lf 139104664576181) (lf 16644333688)) (node (node (lf 92484965266054652776169490) (lf 1044951125986181200) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8117540287063797563540) (lf 846774590507515954) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304224653501) (lf 376872))) (node (node (node (lf 9740205143286557491204) (lf 1144001175226892318) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953443865) (lf 8707502790911056789516) (lf 35737953443865) (lf 35737953443865)) (lf 1892581) (lf 3359035)) (node (node (lf 7822230218758660702340) (lf 1144024264971190336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 565315) (lf 8560226076996030562318) (lf 565315) (lf 565315)) (lf 16980484331) (lf 3408249)) (node (node (lf 88859811084653856798556166) (lf 1004406082137194534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 765703199876530214) (lf 130306155323533) (lf 130306155323533)) (lf 8523817079) (lf 1144052856904466556)) (node (node (lf 33538661834773) (lf 7674476113383164837896) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 1153051255569743928) (lf 1728663) (lf 1728663)) (lf 141304358887615) (lf 13422362670)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 8707601867903835865096) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 9445831947411052724284) (lf 14564270233) (lf 14564270233)) (lf 17249067257)) (node (node (lf 1155085) (lf 927851479636181032) (lf 1155085) (lf 1155085)) (node (lf 4362575925) (lf 8707628891700623392780) (lf 4362575925) (lf 4362575925)) (lf 15638241477) (lf 3457357)) (node (node (lf 119307280490633) (lf 950340894631034892) (lf 119307280490633) (lf 119307280490633)) (node (lf 13490512007) (lf 8560036937906308562980) (lf 13490512007) (lf 13490512007)) (lf 1958097) (lf 13087473688)) (node (node (lf 15704875170) (lf 1153037514493132842) (lf 15704875170) (lf 15704875170)) (node (lf 1712209) (lf 8707908129171172032550) (lf 1712209) (lf 1712209)) (lf 113643749955258445950812216) (lf 83567179005976))) (node (node (node (lf 4630585349) (lf 14227767360) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855654) (lf 846751500763332616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 9445804952201567518828) (lf 1826971) (lf 1826971)) (lf 3195157)) (node (node (lf 9597722761) (lf 927851479636181038) (lf 9597722761) (lf 9597722761)) (node (lf 35738356146207) (lf 8560172032700990390284) (lf 35738356146207) (lf 35738356146207)) (lf 16577781927) (lf 3490135)) (node (node (lf 999903581552459926) (lf 1062972117002059788) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035269) (lf 1044925280483213348) (lf 128107132035269) (lf 128107132035269)) (lf 68727597867061) (lf 1597498)) (node (node (lf 61026049810471) (lf 1062972120223285308) (lf 61026049810471) (lf 61026049810471)) (node (lf 1745107) (lf 9445588743135569625130) (lf 1745107) (lf 1745107)) (lf 17114833147) (lf 10603528222))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (node (lf 35737953558569) (lf 8707745983091911983112) (lf 35737953558569) (lf 35737953558569)) (lf 138553297895628) (lf 3326247)) (node (node (lf 10182836929063844724740) (lf 9298059833138968330294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139650796011678) (lf 6936723447322287325198) (lf 139650796011678) (lf 139650796011678)) (lf 7449976939) (lf 3309933)) (node (node (lf 1351717) (lf 122606552809508) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 7674728330355460833316) (lf 42336231399437) (lf 42336231399437)) (lf 136905641205973) (lf 17046986878)) (node (node (lf 133602945179827) (lf 1062977069569114216) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 9002857882564526833714) (lf 974937) (lf 974937)) (lf 9445872513900345131196) (lf 524328))) (node (node (node (lf 9740205152083657170948) (lf 9298113863140357341214) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 94298575369917379513745432) (lf 6936714439023520940044) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1990891) (lf 3350935)) (node (node (lf 3691241495) (lf 1144050653250650176) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 738671706507608084) (lf 1613893) (lf 1613893)) (lf 16980484301) (lf 3539321)) (node (node (lf 126455045701766) (lf 93464058855466) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 8707628905994274553894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114800375) (lf 98966247473176)) (node (node (lf 64324987412501) (lf 7010402333927667777544) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 7674728343549600366652) (lf 2023623) (lf 2023623)) (lf 9445881521099197104318) (lf 16643981358)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (node (lf 134702322458773) (lf 7674593206973476683784) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 9445804926912800079934) (lf 761883) (lf 761883)) (lf 3187075)) (node (node (lf 13758472325) (lf 1135043453861691432) (lf 13758472325) (lf 13758472325)) (node (lf 1548468) (lf 1044912086343680012) (lf 1548468) (lf 1548468)) (lf 15906676901) (lf 3178833)) (node (node (lf 972861642219094152) (lf 950352989259120652) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1646665) (lf 7010528450110397169700) (lf 1646665) (lf 1646665)) (lf 2105577) (lf 1144021517937393688)) (node (node (lf 4093992997) (lf 116011093688376) (lf 4093992997) (lf 4093992997)) (node (lf 5436448841) (lf 936842186350592042) (lf 5436448841) (lf 5436448841)) (lf 9445854497302812360920) (lf 1116976278524985368))) (node (node (node (lf 4630683653) (lf 112163608428616) (lf 4630683653) (lf 4630683653)) (node (lf 105015642841255) (lf 1152996279987929096) (lf 105015642841255) (lf 105015642841255)) (lf 2056395) (lf 3359007)) (node (node (lf 1712271) (lf 1144052852273938478) (lf 1712271) (lf 1712271)) (node (lf 34638576148511) (lf 8781587004781436207116) (lf 34638576148511) (lf 34638576148511)) (lf 66527500754985) (lf 3408225)) (node (node (lf 253977) (lf 1153044109549633548) (lf 253977) (lf 253977)) (node (lf 8560262142083443769540) (lf 1153011673150717988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 112434676557187077582389300) (lf 1597504)) (node (node (lf 34637770711055) (lf 1153044112770859068) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 8560226092389193351210) (lf 1744981) (lf 1744981)) (lf 17114816747) (lf 10603675678))) (node (node (node (lf 11208302727) (lf 819741997224280094) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136297) (lf 9445669789237164769288) (lf 66524279136297) (lf 66524279136297)) (lf 761937) (lf 3162419)) (node (node (lf 117108257235091) (lf 136347495432250) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592317) (lf 846754799298215950) (lf 4362592317) (lf 4362592317)) (lf 15906726059) (lf 3309935)) (node (node (lf 125356406513826) (lf 950373881590972452) (lf 125356406513826) (lf 125356406513826)) (node (lf 51132458639373) (lf 8781587017975575740452) (lf 51132458639373) (lf 51132458639373)) (lf 139104664461493) (lf 10939269166)) (node (node (lf 1089970077883973778) (lf 1071986468652433516) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12618104419557378146326) (lf 936852081955274808) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 9445872510601273245884) (lf 14227767336))) (node (node (node (lf 13490135177) (lf 138546786975784) (lf 13490135177) (lf 13490135177)) (node (lf 34638576115755) (lf 8781388846397831544844) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 3522881)) (node (node (lf 12282175639) (lf 950336496316022792) (lf 12282175639) (lf 12282175639)) (node (lf 117111747322053) (lf 801722101290909716) (lf 117111747322053) (lf 117111747322053)) (lf 13503584176538450182222) (lf 3391869)) (node (node (lf 22542605918217) (lf 1004406082405629994) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1044926379994841126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880247) (lf 109961363914776)) (node (node (lf 31339638464533) (lf 6272559592575707807752) (lf 31339638464533) (lf 31339638464533)) (node (lf 729173) (lf 9445615774628938547260) (lf 729173) (lf 729173)) (lf 70927023841401) (lf 12080070708)))) (node (node (node (node (lf 1597579) (lf 13825065018) (lf 1597579) (lf 1597579)) (node (lf 1098977826827436180) (lf 6936741458422261956616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696388744587329562) (lf 9445795923012080205892) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3211529)) (node (node (lf 9961593105863866925062) (lf 100059853537326) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564735) (lf 7231970430594467725324) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3375445)) (node (node (lf 3959676955) (lf 950362884863918092) (lf 3959676955) (lf 3959676955)) (node (lf 57729259970569) (lf 8781415881189735350308) (lf 57729259970569) (lf 57729259970569)) (lf 1990771) (lf 1597480)) (node (node (lf 7315365931) (lf 129757338239032) (lf 7315365931) (lf 7315365931)) (node (lf 14027448521) (lf 7010609518202224869418) (lf 14027448521) (lf 14027448521)) (lf 1153058410315186392) (lf 819738698957897752))) (node (node (node (lf 11074084997) (lf 138551887888456) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220161174) (lf 8707709954294892953608) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 761941) (lf 3195173)) (node (node (lf 114358739894408) (lf 1144013269854847028) (lf 114358739894408) (lf 114358739894408)) (node (lf 69823216705567) (lf 8781713105571002810380) (lf 69823216705567) (lf 69823216705567)) (lf 13282196222757367775272) (lf 3514795)) (node (node (lf 303139) (lf 950362885400789012) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 8560136017098110894116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104933028083) (lf 13825761358)) (node (node (lf 11142328850567594852390) (lf 950373883738456132) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762089264516544363790356) (lf 8707908131370195288106) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 114852675792889672658419772) (lf 113260301500446))) (node (node (node (lf 7305658333200028598407) (lf 819741997492781086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023605) (lf 6051171644292049518604) (lf 66524816023605) (lf 66524816023605)) (lf 827459) (lf 3424567)) (node (node (lf 117110136283269) (lf 918844280247222336) (lf 117110136283269) (lf 117110136283269)) (node (lf 70922862567481) (lf 8707709957593427836942) (lf 70922862567481) (lf 70922862567481)) (lf 9224444023324234301610) (lf 3195253)) (node (node (lf 1368103) (lf 1153037514090479652) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 9445777891021384646692) (lf 130305886871749) (lf 130305886871749)) (lf 9298276040563618382004) (lf 918844288233209928)) (node (node (lf 31339638579237) (lf 1153055659186454644) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023641) (lf 1098981670956531768) (lf 2023641) (lf 2023641)) (lf 14093889002893577404478) (lf 12080021550))) (node (node (node (lf 2885804043) (lf 100059853537320) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550600218) (lf 7674593209172499939340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047258149) (lf 3227973)) (node (node (lf 12282224791) (lf 950352988990685192) (lf 12282224791) (lf 12282224791)) (node (lf 7822338331541218279556) (lf 1062930883168108564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114718439) (lf 3359103)) (node (node (lf 57727112241161) (lf 950373881993625642) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758551622) (lf 7674692302657953431590) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 66528440393785) (lf 136349643374616)) (node (node (lf 64325524299813) (lf 6125057697579801018376) (lf 64325524299813) (lf 64325524299813)) (node (lf 729161) (lf 9445669817824467091516) (lf 729161) (lf 729161)) (lf 70927023808577) (lf 113261777895476))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12214288438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915996995733) (lf 7231862342004387381256) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885013) (lf 9003074060844199149628) (lf 16711885013) (lf 16711885013)) (lf 8658034753)) (node (node (lf 11476885643) (lf 138546787123240) (lf 11476885643) (lf 11476885643)) (node (lf 4094124085) (lf 7010528436916257636364) (lf 4094124085) (lf 4094124085)) (lf 7852564517) (lf 3375437)) (node (node (lf 31337759285257) (lf 1044951121154342920) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302198343) (lf 747687701855387684) (lf 5302198343) (lf 5302198343)) (lf 1958125) (lf 3506559)) (node (node (lf 1400875) (lf 1071972721200316458) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 9445588740936546369574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 70926621024313) (lf 9371657641756916432920))) (node (node (node (lf 872488965) (lf 13422362688) (lf 872488965) (lf 872488965)) (node (lf 34638441930791) (lf 8707628889501600137224) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 9445795929609149972560) (lf 1810587) (lf 1810587)) (lf 3326221)) (node (node (lf 13892837519) (lf 136347495432238) (lf 13892837519) (lf 13892837519)) (node (lf 35738356211759) (lf 9445579719443640451084) (lf 35738356211759) (lf 35738356211759)) (lf 6912794663) (lf 3359063)) (node (node (lf 4228112399) (lf 950373879980359692) (lf 4228112399) (lf 4228112399)) (node (lf 99135754527527676485861384) (lf 846766893926121508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2007157) (lf 12215148598)) (node (node (lf 7315365901) (lf 1004417078730031164) (lf 7315365901) (lf 7315365901)) (node (lf 1712329) (lf 8781496949281563050026) (lf 1712329) (lf 1712329)) (lf 8523833459) (lf 1116976278525181976))) (node (node (node (lf 11074183301) (lf 136353267253326) (lf 11074183301) (lf 11074183301)) (node (lf 31339772813353) (lf 8560145008904202862600) (lf 31339772813353) (lf 31339772813353)) (lf 14832804045) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 1116992771199598646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 6936714440123032567822) (lf 140200551833759) (lf 140200551833759)) (lf 15638241481) (lf 3309929)) (node (node (lf 1368227) (lf 1004393987374891044) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 7231979450987862016036) (lf 13758980235) (lf 13758980235)) (lf 139104933028069) (lf 16644595832)) (node (node (lf 92487031319406406334308386) (lf 1062965524495695952) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9003002018649834406036) (lf 1098976173398360114) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224522429) (lf 12080021544))) (node (node (node (lf 9740205152082650513412) (lf 918821190502973470) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023593) (lf 6125057699778824273932) (lf 66524816023593) (lf 66524816023593)) (lf 1925349) (lf 3391803)) (node (node (lf 954862087049461892) (lf 1117004865827602496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 8707800029585975410702) (lf 1614019) (lf 1614019)) (lf 15906726093) (lf 3424633)) (node (node (lf 88859811120682653817520134) (lf 1062965521677123622) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629957) (lf 6936741474914936373286) (lf 130306960629957) (lf 130306960629957)) (lf 8121147447) (lf 86871619387416)) (node (node (lf 64325524299827) (lf 8559919828922833928200) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827015) (lf 7674701321951836094524) (lf 1827015) (lf 1827015)) (lf 140204578824383) (lf 13690830894)))) (node (node (node (node (lf 1335429) (lf 113261912113206) (lf 1335429) (lf 1335429)) (node (lf 103915996881045) (lf 9445471630853560107016) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711884953) (lf 7674728344649111994430) (lf 16711884953) (lf 16711884953)) (lf 17249050873)) (node (node (lf 5167489029) (lf 1117002666804314152) (lf 5167489029) (lf 5167489029)) (node (lf 68723839311925) (lf 8781415867995595816972) (lf 68723839311925) (lf 68723839311925)) (lf 15638241445) (lf 3359055)) (node (node (lf 84122707067016) (lf 950349690724188172) (lf 84122707067016) (lf 84122707067016)) (node (lf 15503843527) (lf 8707610890496253411364) (lf 15503843527) (lf 15503843527)) (lf 1941737) (lf 107212584632344)) (node (node (lf 128654337392778) (lf 1153044111562899498) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523156041) (lf 8781713119864653971494) (lf 44535523156041) (lf 44535523156041)) (lf 113643491687329514818043960) (lf 900803493189976088))) (node (node (node (lf 2483134469) (lf 16643981376) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 936823494652919816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3227925)) (node (node (lf 1171597) (lf 927853678659469358) (lf 1171597) (lf 1171597)) (node (lf 69823350956079) (lf 9445615748240659480588) (lf 69823350956079) (lf 69823350956079)) (lf 15503777959) (lf 3440987)) (node (node (lf 999903581552459918) (lf 1071979316256817164) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455598217) (lf 1062939679261130788) (lf 114912455598217) (lf 114912455598217)) (lf 66528306044981) (lf 524323)) (node (node (lf 34637770743823) (lf 1071979319478042684) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728707) (lf 7674728333653995716650) (lf 1728707) (lf 1728707)) (lf 16980599027) (lf 10603577374))) (node (node (node (lf 1006706695) (lf 138555109113976) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558553) (lf 8560226073697495678984) (lf 35737953558553) (lf 35737953558553)) (lf 1827023) (lf 3457325)) (node (node (lf 83418980840614172431630340) (lf 9298077847537477845046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17047216286) (lf 8707610878401625505806) (lf 17047216286) (lf 17047216286)) (lf 7449960491) (lf 3162479)) (node (node (lf 3557105701) (lf 950362886474530852) (lf 3557105701) (lf 3557105701)) (node (lf 59928820162629) (lf 8560172045895129923620) (lf 59928820162629) (lf 59928820162629)) (lf 136905641205941) (lf 17047249022)) (node (node (lf 819754100241744018) (lf 1062977070374420584) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729111) (lf 9445579740334361378866) (lf 729111) (lf 729111)) (lf 9445872513900345000124) (lf 13422362664))) (node (node (node (lf 10268778631) (lf 9298275992726942973982) (lf 10268778631) (lf 10268778631)) (node (lf 94300641436780481776877592) (lf 7674584201973245181964) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 1925315) (lf 3375425)) (node (node (lf 10268893331) (lf 9298077857433082495048) (lf 10268893331) (lf 10268893331)) (node (lf 46734412161093) (lf 6936714443421567451156) (lf 46734412161093) (lf 46734412161093)) (lf 1135037413930598604) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 116009885696042) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 9445534697741017825318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712130791) (lf 100065759117336)) (node (node (lf 33538930286629) (lf 7231763262812585050120) (lf 33538930286629) (lf 33538930286629)) (node (lf 1630359) (lf 8560172059089269456956) (lf 1630359) (lf 1630359)) (lf 9445881518900173848766) (lf 16912449582)))) (node (node (node (node (lf 1597575) (lf 524346) (lf 1597575) (lf 1597575)) (node (lf 846776247694688404) (lf 8560036922513145774088) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007699) (lf 8707800059272789360708) (lf 1007699) (lf 1007699)) (lf 3219847)) (node (node (lf 112159649513604) (lf 1144050653250650152) (lf 112159649513604) (lf 112159649513604)) (node (lf 16912982196) (lf 1062926485121597452) (lf 16912982196) (lf 16912982196)) (lf 16443547845) (lf 3211601)) (node (node (lf 118757524684936) (lf 950357387305697292) (lf 118757524684936) (lf 118757524684936)) (node (lf 44535120453701) (lf 7674611236765148987428) (lf 44535120453701) (lf 44535120453701)) (lf 1908945) (lf 10940039198)) (node (node (lf 2885984269) (lf 122608163455032) (lf 2885984269) (lf 2885984269)) (node (lf 1513254010252525640) (lf 1044928579018096682) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 1153058410315284712) (lf 83566776401944))) (node (node (node (lf 4630814725) (lf 113263120072776) (lf 4630814725) (lf 4630814725)) (node (lf 135802505322663) (lf 7231970428395444469768) (lf 135802505322663) (lf 135802505322663)) (lf 1663131) (lf 3408159)) (node (node (lf 1155209) (lf 7527091336166825705524) (lf 1155209) (lf 1155209)) (node (lf 69823216705591) (lf 9445669791436188024844) (lf 69823216705591) (lf 69823216705591)) (lf 66527500509225) (lf 3440993)) (node (node (lf 532511) (lf 950352989393338382) (lf 532511) (lf 532511)) (node (lf 7969930299079227113608) (lf 7010609514903689986084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 112434528969722038816768052) (lf 13423108168)) (node (node (lf 61026049777679) (lf 1062972120357503038) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 8707800044979138199594) (lf 64327403610181) (lf 64327403610181)) (lf 2072701) (lf 10603724830))) (node (node (node (lf 11208351879) (lf 86865311285278) (lf 11208351879) (lf 11208351879)) (node (lf 66524279136281) (lf 8707908112678497615880) (lf 66524279136281) (lf 66524279136281)) (lf 1056849) (lf 3424565)) (node (node (lf 99516071190661) (lf 138546787123258) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362592313) (lf 7231970431693979353102) (lf 4362592313) (lf 4362592313)) (lf 16040943787) (lf 3342703)) (node (node (lf 125355399856260) (lf 1062965521542905892) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551661581) (lf 9445669804630327558180) (lf 59928551661581) (lf 59928551661581)) (lf 139104664330421) (lf 136350381572142)) (node (node (lf 1089971177395601554) (lf 1099008065611399276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777875) (lf 1044938474622779448) (lf 1777875) (lf 1777875)) (lf 2089087) (lf 16643981352))) (node (node (node (lf 900803497552822404) (lf 139646432821288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 94902964506261946789871642) (lf 9445471633052583362572) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7315726437) (lf 3547567)) (node (node (lf 10671546515) (lf 1004379691844468744) (lf 10671546515) (lf 10671546515)) (node (lf 112713432342661) (lf 6936777493816350752788) (lf 112713432342661) (lf 112713432342661)) (lf 13503516619794991923246) (lf 3416479)) (node (node (lf 57727112241189) (lf 950363986388828202) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1062940778772758566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783975) (lf 112160387203096)) (node (node (lf 64325255864357) (lf 6936642379230459625480) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 8560226102284798001212) (lf 5973385289) (lf 5973385289)) (lf 8658083965) (lf 12080119860)))) (node (node (node (node (lf 1335443) (lf 14227767354) (lf 1335443) (lf 1335443)) (node (lf 1098981675319459988) (lf 7010528434717234380808) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827037) (lf 9445804930211334963268) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 10671480971) (lf 4295442478) (lf 10671480971) (lf 10671480971)) (node (lf 35738356244535) (lf 7674692288364302270476) (lf 35738356244535) (lf 35738356244535)) (lf 7449944167) (lf 3391829)) (node (node (lf 10671579283) (lf 1004406080392364044) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 9445498667844487168036) (lf 57729796874249) (lf 57729796874249)) (lf 7852679219) (lf 1335342)) (node (node (lf 7315218445) (lf 140751649374264) (lf 7315218445) (lf 7315218445)) (node (lf 14027448521) (lf 7231970447087142141994) (lf 14027448521) (lf 14027448521)) (lf 1153058410180968664) (lf 819738699360550936))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (node (lf 1107986125593821334) (lf 8781496930589865377800) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761933) (lf 3260709)) (node (node (lf 3422724115) (lf 9150485879449511854132) (lf 3422724115) (lf 3422724115)) (node (lf 34638307647519) (lf 9445795892225754628108) (lf 34638307647519) (lf 34638307647519)) (lf 13282196222757233557544) (lf 3539297)) (node (node (lf 319523) (lf 1004407180440879124) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 8707709969688055742500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136905641320661) (lf 13826023502)) (node (node (lf 11142328850567594852366) (lf 1044951125180874820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632852) (lf 9445777894319919530026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852675792889672658288700) (lf 136350046027806))) (node (node (node (lf 1122313) (lf 819741997895434270) (lf 1122313) (lf 1122313)) (node (lf 31339638497305) (lf 6272532573176966791180) (lf 31339638497305) (lf 31339638497305)) (lf 942183) (lf 3506487)) (node (node (lf 810731505810817156) (lf 927851479636181056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8657575997) (lf 8781496933888400261134) (lf 8657575997) (lf 8657575997)) (lf 1941613) (lf 3277173)) (node (node (lf 30239724216359) (lf 1153044111160246308) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 8781713118765142343716) (lf 112713566560397) (lf 112713566560397)) (lf 9298262528114529304756) (lf 927851487487967304)) (node (node (lf 31339638579221) (lf 6051162634893771505672) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777815) (lf 1153024867290284088) (lf 1777815) (lf 1777815)) (lf 14093889002893308969022) (lf 12214255662))) (node (node (node (lf 10403029131) (lf 1116992771199516712) (lf 10403029131) (lf 10403029131)) (node (lf 1548349) (lf 8560036924712169029644) (lf 1548349) (lf 1548349)) (lf 7852630117) (lf 3293509)) (node (node (lf 12282159239) (lf 950362884595482632) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 1098959680723943444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911055) (lf 3383707)) (node (node (lf 31338833158153) (lf 1004417077522071594) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322785372643846045710) (lf 8560136018197622521894) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 70926621122665) (lf 138548666662936)) (node (node (lf 64325524299797) (lf 6272631650169745866760) (lf 64325524299797) (lf 64325524299797)) (node (lf 991321) (lf 8707908141265799938108) (lf 991321) (lf 991321)) (lf 8658083905) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p19639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174252ac5690586176a2fcc569055617e2529c6f70de91a8635085bf0dd21be236fc6e90d4117e62d185f90dbe176c37a8a4b8dee1c02517c56d08a2130423985b509f217a2515c0f5022528a629e854708e5287e35d86bd0dd5285637f866e93f303d42bc823c8dbf17e436ec5a30b7d1b6e2b6867f8aa2101c2cc4661888e0bd41e2464580ce1914377861a895b12bc25683f28cab15e42f5416f828e12bc0b7447188e211ac02a816c8c930fbc19b462b892e0f042b04623810e10ea30cc3f10229160624b855a8a6b160429a41d78296075a30bc4a904411856042818e8c271ac433f45e58102064a2eac30d0045173606281d5829607520b7c05b02dd167e0248c468b2f165c1ee859e8b931bc431140078c26001a0e3c13f044a071a181c2e706d60c0a29dc36706ba10ea242c6ef0ca90ed62f282ca86ef10d41b942758b9a10942ea427185ce0c0a137c05b07e5088e36986de82a7051402181528443015c0b641c582d205ac009827482b71bbc32240cf9472033c4fc41418c321922067c1f1145d00d60a28a2f06ee27e401a81d9145100d61bb89f9145e05140ad8191149612140a084db14460714522803502ae00240b681690952088411a8a4f145611ec05f80cf04e628e41088a530772160c28f86170391033e0ad84db144607145228145006a055c0048169046a010c4f28221028212140c88a4b06ee033c108819b147107160ad8141090a09c4111403586ee27e424c8a5302b606442478339076a28bc527858308ea119426d8a2302821214525803505ca05140b5816d009a015c4f8807d038a09bc5228235145602fc28f80070a6e14ec30941c584420ddc4fc849914a6056c0c8848f06720ed45178a4f0b0611d40a084850446291411a81c489b7051426d4141828a050451184db88fe055c233818c88ff0024005816d04eb11ac0c74271890a05141378a23031a062c233847e84df09c413a826e890b05140aa84db02a5088e0ad81450446002c009815708ca05b2137ca2b040a28e2111c37713f2064452585c914a60ee42428a2f028a088c0218157091e12545278a510b0618541378a39040a0716515851f038a185e29b86550a771bbc36d426f93f20ee42428a2f05a616ec29d86dd0c2e1984617826e8c2b11940ad814518b1088e0ad8a2f028a185411082231456081451c8c51092a055c00481688c2b0ddc0c88a4b0b92033c1028a3918a63142067c9f914a60ee401a8a2b017e071432a86150c56033a2e4c1450932055c0aa800b008608444f28a39034e066c52881931445071605f81c48b73051423fc00b02ad0cfe24c829b828a11fa0adc33f14a60a6c0ad8a39093205140ab8a510086069c4f2415b94a212640a2821102b6002c02189e5033e062c511429b867e294c2dc8a390422172414d45b9867e294c24c814508c2288c0cd89e508ff010c0ab446189aa063219fca15028a11fc515833f0442287c51c8461149e123c0ab80430a1e3142230c47f1456088450f8a3908c216ec2dc8a510a22295250fc145040a287a230ca2f0b0611e40bd84a108c212e262ec2e70096126c17f4c5b86820dfa1dac3b50772292c28ec2e70096126c1804461945e160c23c847f14560ddc4fc81450d8a185c36586dd0a7614d41da83b908c2147452582e70096126c181815b0696081462d84e314a1316e51c822106d627940cd81d7144600640c9433f942a0ddc4fc8a2f0322292c24280350772316c5278583094205ec19f862d8c8a185436184b8867f28bc0bd84a1027e27e419f800509721b1430b862d019f30bc0674c5393ca05146294c5b88fe28ac0a2848f02ae055402182051472316c628cc5113c9316e247847f145605140aa820502ae010c4f28a390016314e0c9819b144531460d38a5088ff04fc1bb89f9145e02fc28f82250392195430a86db0322292c24283b90a6e160c2c08a4f0a2a29521bbc145008e0ddc528849502ad0dde0238a2f028a31444f28c5703b2083c1058215147228ac52985bb0286147c23f815708ca119c2478a4f0b0614d436d86150c8a19541bb8a1518b2071c1398c5314453166110816a86ef050c0bd822506ed315e0238c55828a054a629c081031d3146023814502a6083c0d38a3886ef0cfc00281c886e30ddc2118370989f0d1c1b94c4d8c4a19f6370867c89b7010c4f2800b028a119c24a8a51031e067c5114191828a012c24d81568113136c04481909493148c0ea4a2983be07e45158a530932148c0ea800d02b5287e0e781d1001a11a40ad49f38282014c0d581648c6b1bfc31a478b84ce0944134878a8f3f0954135879e917f014425081648f5723843d5825b117d27b6042819389aa064a4f4c9ed13d227cc0d78a2893d306e40d889e893db287c4f681b3149130f62278c3c9243248449183f2989713640c74c498242008a19fc4a102cd0ce619f83db0671311e17383c1092e0c0a622c40d0229310e206811698831ad425fc6f70d3d12f625f845b09790d6e1a0835a987f246448e82dd126530f6184838898770d0c1b64c3989ae064a61bc579059d04662078116821f04641ef810e8d2f19ec3788696899f127c26784f6986b03dc08f81329867091414f8c31838608ba45ccc311172231c12488ba98631e9c3d082450f3522e612d824f117130be4fc8105145d01fe03f80830875) (ReplayFast.packedGroup 6 0x125c1804d15860e1bfa63bc43d07ea0e541778c769a270c0424983728ad7183c2b5417180ae05c2688c4b7198930ee1cc8c3a9a1f18342b6859c9a1b18242d68d0b8ada17a265cc3db1971126e24d82709a130fc408b46b98d261ae2683c0f1022d341617683bc9a070b1c0964d0199360efa676c04505fd330e1ce8cc299d715e416385f099cb0f4c2c6457587da1672292c03f00720dc20e6c575039a1492354c4190bb103e61d5833d06720c1417686a9097e0eea063c0f9018d337e2d585650bf6176a661c309070932be65785b10b9d1a1e01f82fc81ff03fc3434c4198820eea346c68d0d4528ce0818a32996f19646184c77877a12fc35a845898eb15942d185da818f072c063456186860e0a2aec56108d21572634c0f7018d31860408096945f012c24d8158917f14043cfc5ad0bd1150e2a185e88dff0d041be46f786860e12343c0f900450d661ac837d0d1e1a1a378c4c118e91bbe2048cea8a83103c2a046e98882337a373ccc318d11b862068ce48db315a465b46d78c1a28ba369c1ff19d91b3e2278c768d97114c6304461828e11820e2c14903891b260a484608d7b099c3cf447f82fa22fa0e4c14908fd06360a3818c82c304fc0b04143828607220b2c13f02c9058e09f816285e30b9417842f385ca0bca1dfc3ab077d0eee1d583ba82a304f40a846ad8d7a1ab2317c6e10c5d118e37884628cf71bc433d463d8de218f2360c6f10d951a3636c868c8c9f1b6432743d58dd20f52358c6e90dcd195e37486568d131bdc34446658dfe1992328c6ff0ca119b633686d68d5f19b436446818cda1a0234dc6b10d3518a635886288c3f1ac430f46638da6198a318c6d30c61001e37780068d571bbc36744638d82118a20ec6af08390f5635583d48d5b1ab41ea46a98d520f5267fc4a102cf04fc0b343c3880a111c1e14cfd81e204b267dc40f199118560a486148443051c11049ed829227b2524c14b1491312e0a48c4a9873052461c4159828a056217dc2e705f50c0617383008a4b0ec429240c78766031a0aac14502a9055e0a2815682e3051c0b8418b8292062a0b6c14702d905ae0a3816a82d3051c0b443c5875a0f121e4c3ad07910bf617382fc85ff0b9c17f4385889e0e12189c2e9062533e60a4818c831f05240c74387889e0e1a1c1c44f07050e2622783888717113c1c545f188a217c22f4c4510bd117b622885ec941300d450441d38296074a0e7c14b039d07460a581d0823303d408c413188a604c2095c453025504b6229812c8bd711442f545ef88a217ba656c5ad195917960a485e48c2f051c30b40898292022261ac453186933de07781108ad716642cb8caf0ad631d267ac40b0992166a099c453026533ce2648594825f114c0974c81990216322a9c0eb0461150e2a9854318bd33c6272867699df0fc40894ced83f208045934ceb8226045c06a8c8a98a7114c62946fb80ea03c462146a58d4a1bea674c15f1709314622c8c510bb915062b685990b3a1504517458f991a163a673c09f0146008a672c3a700ea0444671c3ef0679337e1ff860119bd338612a85670b19337e37a85be9927036c6494c73828a31ca66ec67505c5336e50a82e28b6316c42d7847299b3109c21c85d28d0b1ba43424cd788e628a42b5859499ab13a466a4c6f8a9631ba66ac4e508e5334e2a2855518bd33462c886e30dfb1bfc37e85da999f15c4666c54b0b31332e2d582b70ad2176a664c5710b39331e2a5859698d3114428085e90bda15e4164439f88a60c241cf8c68998b09542b38590878f10241e3465588a60b1c32a4cc388a6140405385e907da31da660c09500450ef61d583bc997f182465ec56d0b3131be3078c6e8aaf086465e821a878f155c1e34a0f830a283a65ec04702ad32ee19b8cb987de0442352c6bd0d491a3e37f868e832705240c94cb78582328a635c59518d628ba65ac6590cdd0f0e1d683c28cc30eb43304cb387be0fc42cc4cb1889613b42e54caf8ade13042ca4cad88a218242b685ea98df09d4637859899572e041a98a7a878f0eb422483c6994b03c4229812b022e044c04f8ca498df13a42728c6e9953183c6174ca788961742652c0d31915328e0af823099430e7461e46538e0a1b643294c9f89da112c2e94c9d875a0f1a37ac58d047708ec37a4c9b991a163264cc343087508ee37b86e4847308e41f8823a992f16942968c95851216fa649c0f50812044a648c3ab0a560efa647c0751885323625f86e4991701cc0378022991308bc643c27b0cb6199e37b8666990b0eac17783ba9907168c52a46598dfe1962640cc470dc531fe18386a78dfe1a9c1ea46778ae615dc23946758cee19d2349c6d90d2531f627683a506e531ee2ab84490b9d31e6296858c9863159c1258c30878f036c1e34c7787420e2263ac4c508e613942d885ca98e7123c0aa4c718872173a32ec6e90cb918ce35b86e90c6531be2b7856b08e5285650a86fc98db16d42d9847298d70ec42d9852498d3029c1c24c67875a0f1a1e1c2f5078531961d683c28d771af435d4c6181f60c341f94a2f898a28ba2a3c5410a9e11ca29ec60d0ada114429e85470b5a3182631c5a5050a16fa5e4c1c3179131862f48c5f89f213f42394c59881e28aa629c121013e04aa525c40b0992167234fca4b0d3d31463598c478dfe1bf2617c44b09da)) (q (ReplayFast.packedGroup 6 0x1144255816d0a0600241f5491f8f06368448f48e989e623a248fcdad19f2248c4d184d5034e26da48dc18b19f2002c1f54085810a062a488c46719f124066e5891f1222068c49648fb91f625d40cc89ac91f706540d1898488ff04fc23f48f9801e025a102c45308a20b3c10248c5936a263c0ce89da8f0f010c6bd45c58102063c02183eb88ce055a102c20507d636b44d143eb85aa0b6c4cc42058b8a0fac1028db7041e36844cc87871189081610288c48f0702040c5420587d61714102820f0f0636843c3420587d6171414c82050f06099c132877d07d20f642a5859b043a2186247829a8f0736844cc420587d617142288453040a1e0c16789988f07114422987831b4e1e1e4a9817f016e24023c1c0b711f205fc0b988fa87d70fa41f5829d10c208f41038db7027204dc22884530f060a943c345c5928e0fa41f58da112e2144448d85c505ae2534102823d10c117166d08971128e0f9c1f483eb08a60f644cc89210b8a044c49f8105026e1d9a4b8c97113320b844dd497185ae0b644d0491b92e20b5c48d81a5133925c61f383e907d60f646dc8920928f25c44a382db123606844a64947928e247c16d891a928f251c4b8c99705ae36844d1494788a2114c16a819b05b626644b884db128e0b426ecc4a902d50d6e201835a9baf123c6eac03d02ad372e6e581a5034226b26e9c6410c3e018a6e5c951034e25626dcc1a5136d17161f483eb041e084c1038db9047a171443089b7034a254a6dcc3e908a20f6430885150b3536de1f583d9022536d641785fb106536ce09a877290c3114422988611b6636e46da88689b672184228845310be232415e88c2928f0fa41f58da1048123e647c8179128d36b622884531b5a372c6d98db69ba312ac0b54dcf88a222d42fd88b09b9b015c0b44dcb9b9a36b66d68dca9b9b11442298db710c6236616288d89b9711442298dcb11460ac442b4dcb88a2114c15182a510b5133e1bd84ce9b9311442fb86011165371e2288dc58bee22aa6e1c05502d9370602a81689b7f01546dec4a902d936ee0278062918b114c09b87ac90c3114c43082b105560a9442e486188a2114c6dd88c5054621826ddc45108a60a7c15488649b730b0c15b88629b6f1144229889f10b20af44554db5856a23626d9c2b9057621a26d8c0551b5f12ac0b64dad88a2114c6d5c2af055a0a844324da980a2059a6d3c2350599369624f84ba9b47014c0db8d9c9b43114422982ce9b3f04240314d9d894605926cdc88d0722222a6ccc0851871365e0b284bb0d5e19326cac1050ed1364e25582209693103c2ce4a0583e207d45a1422d845a06040bf8a46845b2d240c28a04845708b41e9822a989b00c41788c4d012136460338d8f8d02188257acd8f15ea07ec5904d8f83ca078c5764d8d89e617726c5c30707260dfa6c4c52303a5361e20384490a92319263ac5f518e90cce199848d007e0c02195c3ef065604426c2c3fd072611626c1c44108b12dd638287070d261aec1be83cb08b10366204807301b20442586c51f038d28c601f848d06660bfa50bca17165a2c340bc8a0a942f28c40b9817f142d28c6518817516e93606224844b04e135fe249849704e90d6e1ca835a96ef135c69a4b1b96362cec0cb8a9e9637066c0ca8a6e95532e8454481a1162d2a365468aa9150a06645364aa9833e2dda546caa3167e065c5d24a7394e6066c0d08b1a94e72a340ca8a729537067c5fc4a8795362a1c5d5819b15512a1e0ce81a7150d2a6e5f48b9d033e2a6a6bec4951ad6055a6bdc49502ad35e65498587154d35de5538197175135d624c815496ef0694589468b960e2ddc3458a78943f287c2c84d7389ae33e26b8c1890fd935be24a81549adb01040734d6b801e004433b4171895605c2054c3ef01ee03ec05483849ad310fc22c4ce7887e0e5422c40a98152008a2e7c5d119ce173a6b3cc6518ce012406f4d6587de03ec1c28d638692008a6b0c389070e0fbc21b81328cc310143304d5f880a0cf2624cd571891339e2d68cf10a8531266738d57026204bc07d8c48982b13cc60a468d8cee17ba345c0431a8d1a262d285be86b70bbc183843d0d1a0d6c34586890d0a1ad4190857f08b135762d586fc9ab710d41b64d59862202941c24d57823e03dc0964c69823e31a2618c11d051216946184d558976019c6a9c61f0d8d321e3008c0c87030d041c04c3183860ad464380ed056a30c26a8c60108821bd25d6c2b303122eb237ac52d0de9353e0238d4d893205626a5c04904e1352622183be8dfb1bf422c4d47892a056236ec0a702550ef617783bc8d4b1a9436e4c818b4632042ed4d458b1a287e50f84589a87002c0c74d0187f214ac2228d008deb1bd464b439d86120e7419e4d418bd617b42b98cf118be34fe2aa82748dfb1bf43594d3d8982165a074c44b09da0db2071c0e9001a038a69dc52b0b1934e620584c9066934de2d582bb0bb534ce2a58d3304e934d6040818e87330e641c34d338a1e165a698c03f04e134be2808382992b169464a4d2d98ce31942e580d91a57124c17f4d29824202a4095431386260fca346c44306b61a341dd4c8d877632342c44d27892e0bea290c5210ab53496125858c9a470fb419e4d2180be045a68fc0f5022d347662986ee99e313a4678461987ba186268dc04505f9346621b83729a2f) (ReplayFast.packedGroup 6 0x98c3c682610f31098e131826b10f109e6024827885530aa444d441785de20321f4c5650cbe19743568703082d0f4e1ee8d08878b19b4326406d88060c1c036413584ba099c134878881ab094412e87f28143182c2d68cb080ff04dc41880a100fe04dc06a8135104d0c5e1fc83ab0b12323437186eb0d4e1aec18b8458826b32ec40b83f90a56111409a86370dca1ad42c48d8510560d0c1e983c50aca362c41943c5823a026409482b90fc504d62d2844514a60a2c2df40d59b4e04dc03f807501aa080c40440d58a561b8203fc1371b4e20b403f8137101203543fb8c31102d0356404856707fe36cc3e686e304aa196409a87e280ff03d406c8c9301420e942bd81370e621fdc3e684410a5a01fc413852107d21b9203fc409088e0eb433082f500ea0f1406a833707ce175403f83471bc9162e183838f0645080e07a8c8e8143028409b8da70b1620a44168203101214ac03a86e18ace25e412a87cc8b17369c0508137105203d409b8c8f040711041ff882d1a72209a050c0a1026e369c41482030fed0fa65298c95102d080e29682030dca294c1f442038f9a0984296858b0a4212cc41386e10192080a09ac0ed057e328a050c135026e1dcc41487310e6a0ffc2208409192636cc40486e30dd6311c35d8c8308b220cc1ca8391104e20ac03a89bb014136ce64980db0f9a20246628d1109661b8441346f787361bda455c2b91155369e09b8db2997712dc3e64c75826a1e924bcc40d08820ffc680897906120324176838d1975148613085208d3f03d408789a71b4d160663a869f0b011a8622286a09bcb0e8c17a836e9a770fe469d4d11880634426f1c02b02a1344e689836e9a8b14ac6314d15874a0dc244dc2ad113532461a1839b06e51a8e17786a318cf0e3c68a4581888a3242290c4b70b150f1621a842507860bd4290849106d90c261ff8d44814b0f142c08c6681430e9c2808c3d06120284052833705f2008a672c3cf19c9316e1c88c5a8d471a8c1dd4de185de0eee1fc84430775377e24982fa8dcf182c3734ddd8b5a182c16485ea9bb7099c17146538aaa151423941bf8ca606fa646c3f9191933462b2811d057a16ac66883890e021c0c33386b10b1207cc0f0827a9b9f050431243218d0a0c82672c6b119c919c65f68357153d193e32786708bab0ba42ea4dcb8b9218726e4c5790bd11a8606586a08b1b159c128858c8a47087c24885229b8f0a3417146a38d261a8a6c5c5011b1536e65ee81fb16652bd657a8b27178a07a457d449b8096126a20ec3d5083936de6bf82fa99a315942d582bd19a136b604c8c3c946705a40b58059095927ee4fd8a3299230fe464849fb820a04244fd4afd8af217ba1ecc3d9087528ce5198afc9b4f26846454da186820e442798b750bbd195e1c88d6884070a4c1f4814f0df2195c10143e989c20a4c1f44d8b87420e1a6b1c5ad0ba131061ff843f0a623102677ccef0de5357618584b08da31b4427b4d4f85761bf269cc52b188134965fe8bbb033a309a681c5010b5a17a467885d099ef159c6924c41872a0bbc620845899df311c63a4c9b828a085a5e9c531077d2c6e259833c961b062413e4ad3857a3572554c28f0a5a16fa502c5670aca23224edcadd1596065456949d585d20ebc1f949c9872a0e4441b4719826e1c624ddc40901aa33da4dcc1370e2d26de1eb83e5022126be233846b099526b61eb83e50225269e1ee8cee9343052c0a3823e8e830f8c1d881d5047d1ca6380866704f5164e3a08743004504963948727004501b62b2868f024a2682035c06b000201b22c5c58b079a164a341c341060e0c84341868f0d4e0496092837e93470a0c17149a1988e1a9c20bc4170711267621b812a877b110c1de45418c1a15024ccc1e11619265e07b812a83f307e4502432b87b60caa4bfc5fd12fd25a62288968878310f41e04279892e09e24c7c03d18a9262607e8d02930b08546a7497f8b560a941c4c5650bb50c461c483870622358a2b9c5770ae631b462f85ec92f314ac64d83ba86fb0e4c183837c86b30d041ac4523843e085c291855892eb03c408b8c53191525c61a08d8a92d30ebc174840f0ada0fca4b2cbd915260d5c5e9495b8a9609d2350c5330d420efa4acc5651ab9254e21c85d0928f0e9c496493f96362aa249cc011003a025c497c3a501d11d8e0a68a8d034629ca3afc451075e0ba42dec5790b791d761c688fb01d21d741c883950ebd1d763b183930eb903a617382eb01d124b617382e900ea103419b49238742247e17582e91a5d23ee17382e91a71170e20783af05d215c42dec0f507e5166607e8240883f152c2078cbe869302841a4838487d7183468543c187ea116213cc3c1060109de13c841b04ed0fa62de84130b850c0e0228493060508166d6891f083e08146d089a3127202bc0cd8922840b247c10283eb07d206cc20f43eb840a247c28388fb07d6107e6d0897887d706ac20f819d12ca0fac4a8441f8a0e25a41f5895887d326244d7819b032a0674497895b0f0e2752102c91f083e24b410283e906f6144428c89c912fe06744d343e9889e1fa2102c2051b4226ea102c20507d20f6449f85990a96371c454493f88a2231645585fb114d107e21583e9083e0f64283850b0a121744462859d1b92373a496cda113712486254848f02ae00240b643eb889e))) (q (q (ReplayFast.packedGroup 6 0x1694296828f04ba070c2b3827b082a2aa437a86f3079e32da13dc56704f63224672866888db11b4437853310d511b6296853110d9075e23681d690ab0aa4546885d05422152546c29f054e215a539c31d189916f622885bc85530a8c154489d890e378a15ac89f10b20ad444e4a6989b235cc2f44a55815e04aa527c50911c528ae090812a943f05fc0bc8b088da72df40b98b3a8a5f14bc3698db883fb07f459041e783ce19320f5c1eb03c207dc59141eb964e07ac5e24a1589d234fa502c68f188e1bfc1e885d8937703d411e499798b2046401d80e68e53070c3948cca92f333c4283879e91e713cc1a08b751b1923c62078c6e91db1954475c4391311239602d816c91c71b5c2d983ea898f159c26348c1942a332a45ecc09168a22c60cc8ba889d713ac23942018916165a0ffc48d060107ee1a7831b05e107b61bd839683d3230430388bc83cb07943028601114d079645886071151078e0f281e903f607f40f18af883cb08040f28b4303da2c8a0f2c1e503fe2c92100caeb15de079c57841fb83d22bdc0f58b0083d308040fd81e91799230e5468a73034e067453448a58a3e050a44dc47d02a121e60b981508b2303f42c884390265132e24684ca8f3b01241b740b381661e6608f812a81e703cc051812a819b02fc066475f94820c745fa4751887a10fc42047338c0217ec429472f87fe287a378c47b063a01ac6c782f082b300f424781588d172dc45b2819d032a066c34546eb87660eb407346e781e23472370c5ad0c161952368c04f0d3f009c033466d88ee128418f84ba88ff11ec23f82f10cf6191a330c409193919363268b25179a07bc5e3464d8c9a2d0c0ee8bdc8c9b076c0f18b328c932f641128bca8c6b140468645a99872004c0b64313895a0c4a26cc4d919f1169e2b485ff0df9167e1d683b10abd16462bc85f08aeb0fbc0954543863a0bc2297cafb15fe07f45764521994a047c4ba44c787fe3542261c0f50ae226821ccc60f14950e261cc85f70c0a23921a3c3470c0a0e221dec3f70779113e08f89968837183c37843e981ee35921e9c34509b90e761ed85748733238c2ff88f0871323ac2ff88f283a70ecc1d881d2868f23b42fb88ea858b0ffc162430f898e0c3a192c2b911850c5e2208c96861f130c23942f78a0204a217ac14b19350b1621e8bd284d309a43ce42c387660ec40eb423184ba31e2094c343073104362278c9881d32f7c5f2819d1735031e33d86c4815b0e84697409b861e1b3a03fc44b18f901be5278b5102ea2e22036c07f00da01bc04d8403026e04a43fb87cd106612dc668881680df369c037807f00da026c09b83c7101220b41ce87cd01da159c21e86e3096e311c18b88170a4e332c050883280df04dc6d3807f078e01b4416843d0e621cd407480730136100c18a844b074a01bc1ed83dd021a17544198565015a344c21b8347018e1a7a056c735012602b434f80c7102e10dc5698385072620aa077c5210e0103a609b807f1b4e01b41e3882d087a043c064809b0806112c27682311066159440b82bd15a616ac1c9838910561c0461d84bf1a09026e04d806d1b4e0e941c080e9081a01d40878c8f07de03bc19b82f701cd08c605086370426043a074cda70702103403a807f00da08c41d280e9026e1934404873107f203b43f182bf058620cc1f487cc85870f4c2ea42319b4e03d4647838082530a5431b406f9a3e28ac039806f01a6008c1a380931a25026e6d3840900da0e941c0807505ea1924647406d826e20a4162806d013604dc620882c80db04dc4148325013604dc1ca843f058a150c50283ff08b21adc35886b3188e196431a883310121ccc39782c314aa03b41258cf70bbe08c420d84190b52169c29784a3025201b423181b70da1150e1ff843f01360e5422c82c51b4e04dc03f83250d6e16b4358840908920c541ff880919ee149c3058d2c858b04dc16287f6873b19b44044325826e20a421f81371b4e026c03f82c5064a0e744198565072a150c13087cc8a870ffc22c86b70d6232ec2c8439d826e1fda192c40901ea0eb422885790ebe0fcc182839d10520ffc1ca843f08b20c9435b439d8b5a10242248315096e1d4430585431a590c9634284091a420c9204dc09b070204dc41482c51b4e01d4206813710661fdc1ce88168a0b10fc6d0439d8aca10fc1ff8ad3073a33421c0c137104d026e09b8da7013601d4413409b81360c9e09b8828813701fc30583ff0b5a369c09b810f07a617a42788501013610341d38c8f07de0cf419b84c70a0a167c0248d810b95026e21f88a511be026c1c883810d721162162c2c5026e20a46d3807f0cc204dc201843f072a116435b868500be0f1c41682ef19760c9a330cda700fe0f1c09b8661021d162e34886850b1519b668887cc8cc303244148c7710590fa612a86d90cb20fa4371830516363312162c07f026e369c32683f90cc220cc414882700ea10341d387e31a3e202407682c50dc61acc3368d69073b12cc1c8839d10550b1616285650c6a311c2ef838909e213cc20d882b1b5a04a2336ccc50f99198603f81371b4e048c1e3866107ba0fb44138075074e0cf419b8619098e352a330cddd01ea323c413464d878e20b231bc5ad0c1630ba2eac5ad0c16028466985e88b1316b437345738ae617aa290c66704f9111e249827084c7) (ReplayFast.packedGroup 6 0x344c17e4143875a0ccc0ff88fd062a014403340698c861abc320861f02e60eb4022814313020ccc0ff88fd062a00ac028810900d1050e1d68045094212ec25c83150b06345c4c54033806621e4015802f11fa02dc48a4001800200ce241847d1306143c4c040018002192c33186470c7a0f8c1f2815d048205844bb822702e60eb41d98879004a00cc49d82d704da0404070400187c60f940ae824102c225dc1138173075a050c242863b000233fc0b3898108b621e401b802b12f60ccc47e400182e60eb4000805110f2226c47e848913020ccc4bd416183b207740e9896a828725dc11381730286058c6d481b511fa02c449b414392ee089c1f183e502ba09040b9845f058625ac0a181c7000a058415082b908660f94096885e85870f8c1f2815d04820b0a3adc75912ae06744a44759834606544c14697927a041c47f43d987ae0f6233ec175005607d40838dd310f10e5e1788697072d13de1a7867c878b128c6d183c509ed19361ab89bc8a5f099443d41fd86a627020fcc3f7190907de0fb8aaf18320d4c60e41f783ee309c1a88abe83ef0d3c1ab8ab683e70b246e482ce83d714bc0f981f915de07dc58041e783ce07ac32641e783ce07f20f9c52f03f207bc0f98af08d3330dc16442d18ae215b4168467d83f60c6c33e869903d91d3e2958de08e970c7452847478c1625e215ac855056909ee301827a88ff00b423f46f1805a1bc22eac92f0ba91d0e0138dba8797183c1e547418b6a2f4a39fc57914d107ee24081fa862f180418b44c78496131a38ac3b30e291cee30588be8e73247c008472592460042390c22108d61852341c38f0d051c763058d028463180c118471587ca1d02131c603155104d609a82628abf2f342af471381e203646244711808a0c0c1b58d5f1a551c3e596817d160d1ae60aa8c5508ce350a2f6c0850bd917e61f2843a8bdb04bc2edc1210315176640185f71009169e3e3815f0fe516466d387b702721d9a237c60b1a8110fe2d6860b0bd90f462078d06879b13cc15785de86830e4421f83cd07a2116435c86fe845f10fc1a08b75140a176435983cd08b10046008872c804315941ff85ab0bf6353a00ec0211a8900460088735128e0072010c23b1a75007609c870c80231ce4237873f0b221cd411787470e320ff432b86b3188e25fc3a7868f18ce13c44b880990d6e1ac40088021003a005c2c581251a221c72237c73f0e6a0e4c237873b125e1d2a237c46f003a063c2db82850e760e94390829903122e822c9c2a11615164611787350c0e1d1a2c5c2c70b2108be11787348ac71d8c46143c1971e2e2c1bd8ace83fb19341e081fd03d50f0632681f303d50b9e12682e2845f1c6409c858b0eb604e439f85930e1a1694229840f01e2275411786b3188e158c665874e845f11046c2822f07820e343ae422f8882361422985c30246110414282e70022008400e80170e9e1d0c09287390bf2149c5c483c30e4a08bc39d45938eb6114c09c85930eca1c4c2e1875919961c1c35d85a7087a31022d3c73f1b0a1d842d3838d1259169e1e08c408b271d6c09c873f05ce361c2c987150e2216ac15285db07821acc6238d8d0e1d164e39f84530b860044010801d002e04941738d870022008400e80170b260a7c1fa843d0e9e16ac2d3838d07261d7649687388eb717fc3a781390b171c34078896887f70bbc1fd8ad318ce040c2c545db8e7e0e4c1c6875d11f61d822b1c5630ae21d6c15285da98830b9c0088021003a005c2c98d870e9530ce1638cac8d430fec14786a0971310246204afb886210ac1f94ae394d62a0c0cc8a9692a7109c4a9444988923192107c047041e3152035c31f00d527de621840d19c514160238156879f1f943f382ef0fd50f2e1e582e71b0d0f2e2038b8886ff17d457142c185822bec08489f6858304140818a2c84670b04282422f887e070c66587070d761c1434987030cba0adc2b483910682195c5ba83cf079630cc117823306fe04ec1238da3028218e21cfc12b086e0e7a2d7c5450b5d31ae21b836c9883036c1e44c3b8ad2296a615cd2705f612342cb4baf81e20b2c0964687858e2bf2189cbaf0d0e043a137c26f0625307e22484070a9215aa190c6910afe0c822a1c02d0a852f4e27c84dc979b101c2ce4bcb943e284a471c56d11c62d225e4c43902592f1e2288dd1146610c46854baf80920bf25c4cd870a9211246bf8cae96cb05ac6e885770f3d0b1606582c4969b35bc6ba827496870a7c5e445cf889216b42e748a583c2229243ac8750c0a21c2599c48d19d900a6083802900d12c9635784ba96430144250817d02cd2c6e0bb84a100a6365a0b2c4a102c92c3601f8d2a897b031c25e421184223532585c28316192b4e56983bc95ff262421c8cea8bbb16ac2ee4af999ba1afa576c56d18d52b962b286a895c714ac2b28c808b5f16bc0e646a99b0a13cc359868f188e1aa41be4ad38d3a1a3c6334a8d881e1482059c0f118a602cc6454a5b8bfe0abc28248f3887e0e444794a2388160cf22a1c47b0a8518b65d18b7f03562b6a037c62d161605f4037462d829a060c03741658c5a0592437c86f15c927c652d8c2b063a307a437c9f1063a2b8a436cbaf063a288a435c31d16992176471851a8deb302c5d481ad17091bce0e1824903a22f12299c3b103a914c6078812a84f7)) (q (ReplayFast.packedGroup 6 0x7540e98113102e0a242d68297020216cc21c859113121bcc40441438492050a0eac1130fed032e065882c83a716b441881138b5a044c40181130fba16b414b811302c218140e985b508721fd40b180f103aa178c095861503122ea20eac1d3022607540b141d3822605c609c876c82c704dc3d84151893231b2089c17102c60a3c2d682970226180c12e822317a1044e2d6829702c6044c0e985b3087226240e8882102a2204a111c5e317bd074e0898163051e16b414b81d30bc6181409b87bf04ba2f7a0e9c11302e2058c2d68297051e04dc3df825d17a1044e0b1828f0b5a0a5c2d981d304461644113811303a22d0c09b87b2844f1c644dc85910bc6179c4714223826e1ed20e9c163051e16b414b8439086211444c481d3100e181409c877119fa103c2f187cb146633a43f041d38b6610e44c481d102e2058c14785ad052e181409c81d304462d0c67e876e844710e44c485b5086211442f18bcf03861f7c3b7840f01e2314c519818f0de9059e0b38b7e83fb322c0884171887205c44c481fd0b21083e2cd815903d507f609b817103fa10e44c487b483fb10e40b8898902c60a3c2d682970b66109415181fd0b9a3164052855d08da0b5c5ee40a5881202920fec171053a27e20b8c29d02e20a842d6829702c60a3c2d981d116861f7a0b8c163051e201c12281fd041e088c15385b303a20a742d68297087210d4212812d025e0fc407882270c1a09b411482d902e109b616c8bce844f355c6b38297014a18ac2ad80df0922010405a836d12ca2282111c2a90f69083e15487b5100e0a7421c812d01e2207c15381630b420b64350879683fb0a7421c83df025a21520b8c5ef02e22e120eac43919f9044e2d9840f01ea27e42e6811283a7179c2f08bea838f06ac0d98b8282c716b40b182970b66208c0e381d1102a09140a141c791d616b40dac1370f81059e0c18b0882c70a044114161850a1fd20aec3b30a65054612282850287070c5e240c1818219344e34117822e273209ec94313ae0ee44e0411793ae160c4cd40e58b762742061c3ad07c20f5c2238ddf007e0cf2060c35103f901ae1f283d7022d01a608b80e4800301ac47e800112920f941eb8069130a24ec4b78115020e03043b4406980d6262c06180011292011c4c588fd07c20f8c1eb819102ae25ec4b7848f1302166c19d8583030a01a2061c96f00d624ec1f283d7022a01ac47e8107000225241d6819112f60ee43c980c182f206144b08921130101ae4b78001129210c41f1842107ae01ac4c2898b1baa375c1078465092a26042cd89730ba6260c2c185bb112a05ec6e1896080d724ec4b78001129200f41d683e307ae37546eb8191093226044bd898b0b360ee42c1889302f601ac4b040bf807e111a045c47d02ee128425d4001800225ba035c3af0766051c02a8023086610bc05b80b10115018e3998346800f0c7423f4001800e25cc16d800112c2018c4c38db111fa12ac0a383b1075e0f841f183d700d61344239848b0922124c4c0898b0b3625ec19d8583063a2382035c0070eb225ca031c06300d613c4000896108620f8c1eb898d0bd202fc6e184a9130216740c08587112d02fe0038973131a0b74278843107c617a447e817f1111018e031898d00d7001c035897280c7001c4b9800112c20b7403180bf0952370c47e817f10e213cc44140bf8be60f8c1eb89810b3a161c47488a680c713c4031406b8a221d62031c42f07c20e2c05a8382800f001c0318041075a0ecc07083e507ae02dc08b4063800e10cc1f289ad006729542c840078066245401780c111fa05fc00389811136190430f898111fa02fc49b810900d602d44be4007818223f40bf8915005e018c019800112c2185c49b804f00f2001c05fc1090e85001e09e861b0c3a18f40a8889d08ba262c0038209042625ac05f893a818300044b08055018200044b0806300aa051c219842f075e0ecc06182130076008c0a186170115050e4c583e307ae26042cd80d18b061f5a061c93b135a3652034c31d111d018e031893b020a018c4d6800112c201a447e805500661e24060c1811b7a2602034c063127600cc1f283d700be05fc08381150f11018e1d680e307ca0f5c1d980e70076045a019c3b103b207d40ee893b0b9a25aa002c0410dd500060ae800103b21c540b0400182e60eb401986410c3e00042448483090e11f44bd8983131626041818333122a23f4017805100ce018c18a810704f224ea000c001122a00cc034897b006e190430f8173016e23f402880b900ce0c6c4be4001806601a44bd80370c8218fc11186310c7612140ad800102e6050c0d0861312e600144c5816312d6030449d81050199030601d82130dd500164b9829d02ba0ea41f183e501a224ec0da823f12d60894452851f1332030400280c302ce128c25381c7094a261c1db86ad0cd609f42d28535076a26320e3c2f3069a0d5429c85370b4a15f42c2841c836b0ec41d9820703a9034608283b901a1058e1d883b3041207520a1c03300d225ec01b86410c3e05cc0da88fc80d3190430f8069122a058c32186af02e60eb40a181c711fa0ccc19789811a2e12844c585830971071e0178173036b01446cf414380d2245401781730286058e01f804911fa24ec028867c8287190c35786410c3e10bc1d684210286260425084bb062a) (q (ReplayFast.packedGroup 6 0x13cc1a08a5a8b0b130c2e186ee870b0e140084549880e152465f457d8ae219fa2bac799007115ce278847e8587183c1614555881e15522b5cbf7167605dc5be455d87be0fc42ca40c581e2114c2078975018a047c36e43f38ae226ea173c24907e509be46082e6818b03c42078571048231644cb86fb0766031413745558162341a1dfc6a5077d089e1638226865f0b1c19785548ab7140465042778cca09da199c579058e0cca2acc5b9031d15562bc82c70b31130622884c30b8615020e6c60d0b2e130426286d718da073229ec50d16d50876070821c8a7331b4685453781760dc229ac0a7025114ce05386f68a5f0c7c1da452d8742029c6b042338ad208ca291c783154d059e0b385728a3f35cc26c8d0a89d719d44d1424188a6130c2e18a8c822b103c2cd81151b7e0902243c2c70af2121a268c15f16dd12e62b480ee895b109421a836e894f16c461743d38ae2112c497860f199e16bc2a583df13420c92050c0a10a8a15542d68451125e13b422585d50ae6317c1f186770d320d141e985db08750bde05382f6894b152c05044a3814a0faa243ccfd0872089a21bc4e709d5106e225854b0ad50fb624784990b350fa61c58010864b183c20d859683d3024c6604161864a1e3a084c10902c22cf40d38a7082c3068c0d28aa082132ae45ac81a117fd03a60bb8a1081b31cac3a482850e61033e06787f6813713fc04d40cf82c2200a065c17716e10256065877280e729045a28183180501be5538c090083067c5d4403980e60a5405383af074211fc28084ff09f60364004800f0a0e14242858c3902da01040748109012a158c01c81e908ae07ac2ec87cd00de033a0f5c5ff0c0a214a0f4ca2904e904264c78043017902562b18039012a011419c8d25021204e411183950ee904264138395105103a6020810900720254021804506720fa40f480e91a4a04d43d5839511cd07a603181e912a607ac07e812a87d304bc34580e905be12145c881ab15a904be243846c821302f401e85628083010401d80bc81b3029c06c83ef021210dc07e847f0a020b2c09740d98742029c1d783e908fe1404095843702120fb406c813080e7029c1d783a101e211fc0958131086e042403983e9086e04241f6850101b32684165407380e6036405e8d6d1971117e3eb860708bd07a60f485ff0bf622ea246cdd102de1b3a245c5f7111112266ac8343076d121e09a825b04b21e52242c6070bfe22ca241c50108fd0b7616e8b9915c6065c597447f814e0e841c386cf086e15d21f4c0a700460fa44ce8d5883d707ac6c48af5026a22e2236c1350f3614bc45d445f910a17ec444445d8ace1cba22dc31d076910766a38d4d04e90ede0048013012d0ed602884a11aa90ebe17583ae87070ba4175838300210ec617482eb00220e841c18d9901120e1205fc0bf066907e622181f8875f0ba408480108753006c47c43738a9634f21aac019001a025a084c3a1070904160848103020a286a084c9f502122bca1a6c18b010a021c09540ef8b56062415d80ef1a6d0d1e01d80de866703f4120832f95fe364c09843258f220bbc3c9430f826e1f32180c437084e02541cd80a706de00fc05e42fd8a7a0b5a137c26f047d0ad642a82b505fa0acc15f886285fb0c9442f42f38f92099c40942d984f21e2c16c42dd95c6067c0d28b1085b3099412687a085af102c2b6860d19e50b0e2078ccc855308346a642a3890200c4178427984f21e343c5879484f309e443e8257110909e6127878b10fd09b6284850d0679089e2f8850b0bd5088e41481390eed0756081806483a7065c0cd894e80930fcc21080b5015e02c42178049066e0dbc0e981d5124e23d44958925069e078a0eac3f3009202c405a833703a602bc217842106de075422b80b5138e067c042800083ab03040ea8515044626f448289c5063a20d2111c223120626fc18f88348447078c48383191069078e18d883483ab03044e1890b1396276401881fb06361a0446e86270c4204e403280030121074e05780b5085e10841b780b10a2227b4287800103a612540ab8047022207540f184571386242c4a283510636040c3d441e3937a00d44a089c502060c743ba41d383a6075649384571265074e0e9819708ae25520e9c19712b901261f98421016a02bc0588433085e0ec41d689d515f606440e9807f06e61444283850f0926139c2f48561067a0c04004800b001e01240558473025a12c40b482350b3a0a64291855900c6078c4ee899f13a6160c40041d3832202bc05a81d50186021400081d3033e065c4ab41d5885e0ec41d685090a1e123404282fb04e21374007830e83a724ac0cc890e83a3112c1b941678b6616d462f868c8227059c50940a583aa074c0898439102e1fdc3b98227105e02942f181d1101230c411141d1822602940e885e303aa27e43b941d1814a17cc0898227105e16cc21c81d1131208a603687b6814b044c3fb81d3044e20bc2968817051207543b985ad052e16cc21282290b9a029413642298b5a044c0e9829703aa1dcc3fb88170512089c11487f7105e14b4204826d8aba321a114c11303aa1dcc3fb88170b5a074c11382290386202421885bd01ea15e4228823f049312b447242298fee20bc40b8289052e18045e74227822607543b987350e6216cc20786d71a1d088e67e87b683ab) (ReplayFast.packedGroup 6 0x26941dc893c800f37144544003805e141c01780411806000c01480030082198a001c523000600bc60480411806001c0268a41017606441b8404d800600bc60480411806001c5538477004e01345c280530a5e2ff2029c041180601345c284a1000600bc6048007154e009c1a580b515c201e40488625028227cc6b98ba8809b000c01780411806148c1a5804c800f001c36b8029948236c409f4007813a014c5a2834b009a2e140038bfd00522f7a003cb7717520d2c1b18bf5000e06ac351402980a212842ea831f0d861b14363815b0cf6187c6d48543005208945fa8b03179e082c517404d80be12ac0b68191009a2fd43af8543005a3642020c02f00f62a9c60481e3168a123c02084d70ab1078e017807b02cb2a9c0d28c0880f730244308b4500a72ddc458402f82ca300c029802f0d32000c1a5878703222a9c5fa875f00f619aa039c49502ae00de0058192805f014c0018b4502ca300c0398b85005e2b844f68ba9032e2a9c1b2836b006e2ff45fa861306321b1c045402f968a05946018073170a05dc0298c0b00060d2c6d186470b9219ec01b8aa700f600bc048403788fa0d2c1b2836b17fa2fd401b867c80e7302c0b28c03168a11f40298003069601cc5d48197154e0d941b58bfd17ea00dc18c82f10cf21aac26786a280e705946018b4500a6302c4f68ae10bca022455380731b8612bc1c580bb17fa0dec13187d280e7300c001834b148201cc063831f0ebe0d845fe41658a1e014a04ec0b714810196027809c80a7302c0018c0900ca014c5d4819f03f504fe2408b8480a730241a581e31bae375426d81911806119c23a8499170a2fd430a8c0d05ca2b8402981b7090204fc24f84cd1b3a059432386c108c614a427141e398122d140d281fa80cb302c60480030696290429181e31752067c5538861180611dc0c886d700c9078e5208c09099a000c1a584db170a186c601847702fa01941e28aa7004e0214570807903c5186e26d8b8500060d2c4308aa70322009c1b880b515c201e40488625028219746d143c586c602bc5fe83c515c1148e6048b4503322ea40d2852280cb29040328bf4890305ec5ef41fb816e2a9a0f1cda31b9e0242063c02700f21b446e5809080cb1d7c2a180c71b49000e00180650d32000c03280b7154e2d140fd8bfd03c6065c5d489ed15c2141c6058c3d06f601d4196c779027220aa0f1c00300ca02dc5538b0d0c822fd441a83190c7d01960018a41065a1e1c55381fb17fa078c3458064865b000c31f8a4103f62ff41968aa700060c7c350432d83f62ff45208b450056000c0578ae1009e0cb418a8481180601cc19c8067008a186c04b85070d56020460584cf175112062878002865b000c0fd8bfd1482190c28780730f9d07ee289800283c731745fa835103c5000e60486a5154e0cb45fe80030c7a1a340324003865a2904326863d0006040e0c8833880072904326863d062a0cb45fe86a5154e3024001806583222fd2001c48f004e120433f81fb00061a040ab8621008e040c032464d98121a94553832d0c9a2ff2196c0bb14820cb428b86638dae300a196c6a5154e02d457080790c7a2904604832d1806198c5fa83a718b90cb63528aa718121f441ab8bf5065a317236bc18517bd18f63528aa70c7a3022352cc09017202bc05b8bfd15c22904352886118060c7c0c88bf506720d3c41a46a594822d140cc8ba9010230e404b8c0b008a13dc5fa432b86560cda351c0af15c116c60db85b08d432d1452081970a0e2ea460589ed0a1e2b84601807308fa127c3688d5309751a6624a8dd48d1b067c6ea8dd71752119c601861515c219b603c866c8d170bb428783388cff0d44626467d86320bc2336c31906a219ae23d8c4c8cc711dc1ab8a728c9b0d4c326888b034a067c5a28ba909b62e1432ec17917bd193618d8bf518ba18f60d28b4480f701ec03c863d1751192e2498cec8c870c7c18d8c0316662fd2320c35306a230245868bf48c7f143c601410382062c0a131c18117bd08ee11d82628c7b27b4570463b83121daa31ac7e30312205a1fdc829104e20ac1fd882c854f18d415387e1053e1f7a31ac8170fc60acc40445eb8bd618c631882a1055e2092318c7e1054a1fc2315c75f18050a9e15082a7100d189e17788188c3b35dc5a245f1832e2a9a2f5c7e3102e0aec41945e7905e14ac41645e391a6235429588d68bc32a4c59381a517b1176e5a08aa5032e2e9a2ecc7030cba1b62246cdcd0919004600880a7075d072e12e8cdb12fd034e06981cb18d1089e2bc822686431a8c1908c668b7b057c11544378ca633542e5426984a209a21b6c43706d908be1c8822e803b111400e45518c1a16f215bc5ab056d0c461c183108127024c2a843738c1e0dca27bc02d09ed16d622285b486ff0fe41bf45d582fa19b2151c357054507ee01681fa8b9f13f427c8501002211ca2e6cd0d09f213f431a8011145111be2d6846e803b180c00e45bd870621722dcc60d15d90ade15b87288b6b180c6a245b188fa2c6a267c1b3099d16663078d3284f70a7c13d43c586f606dc1e241fd98d207f22a8c3a5189d07f60788c5303f915363a385130e7114fe30585ce87d30ba417583e889472f6c5c881b315a90f26306856d0792154429f8c5f09450f26203854d098a165217cc2f907910d261a480388683))))) (q (q (q (ReplayFast.packedGroup 6 0x11945118009080e344c277409d85d20e74001850f002e0274031800709160d940e2819319f6186c09f81e2813b000c27282e9073a144c67c809c873b000c28983e9002e051c0d58191075e0d846e484ad07390ebe001801709b6143c1d7800706ca122a1d7c003002e35bc26d850f0b3205041b2845e873b12540d584ef09a637221c4c6130306157a1c1c38316810e1623083658c26128c0c281810abe0d942ed8383958e06cc589437789420db65f98ad703662e7a0cbcad1032e2b1a175c3950722237a00bc01705d3141c00141d397ee28e418e8bec82a30ba41758384802f000c36481d3002e000c34c815106da143c28981910916001c19c85230bde19041c4436d8006005c0e985991add05462878513070605420e9c0030a2616a40a041cd8002074c48e4141828207940e6854c86c333c43cf4201892208020e8c0af016a02720e6c7550c0e1d5a00bc003039a005c1b082f11a1a15343038752839b000c289850f08ae17bc2b58870813b115c49f40178006143c28981d08007005c001403588ca119c04e816c802f00d400b81cd006a0db400b41cd839a05b21b6c46b03190736009818a82b706145ec4017802e00d40e6856312422ffc0c8815b095636c4286816d147a2fe4004831f02ae315450a836c82b7073401a856303220e7400b8ba512422ffc602851b01760e9c05a8a3d15ba0c740d987e4802f00d40e6856302b612ac0b68017001236c40a381911242055c22d8469073a119c18e841d06db143424283710672190a0adc035039a158c0c8892108b634541ce851b01760e9c05a8469063a0db40ad864306ae14a21b6c563094e0ec423181850fad0d966ea84651b8507361bb80af097a143401a84ab028e0ebc0b5816d00120edc244836d06ca0cfc14d8c5508ce140c0e6805e897b12f405c851a897b218405c836486db24e41b6441d84ea194c20e44a1863a12f42a1447597422a6c54f43b187622a4a234c9e1033e2872231c5871af20ec60cf8b9086cb115c1b243778172115c5fc4353805e1e7c22f42e5884e31aa0f5c0510d3d00d601a8002838f05e45ec4175884a0dda029c12b0b2100d601a891b02ea014c01a81c70a3e00ba0e3c17500a600d40a483b100be293c250417580a6010203dc4271a31014e01a891b04ea00d40a48053038e0bc4029c275006a052423483b1011201fc0f580530b9a14fc03d848502ea35fc69841eb8a2e02ec089405388ea0b94029850d016a118a0e8c4570ad5014e0e88053108a17fc41441758a5e32ac0f58175167e0d4c53641eb947a0d4c4f041d1985e10d40e841c78b9a07aa01ac4690ac6064468a839d028a1514020872500be293c22d847b02b6071c28680351baa12642cb41c78aa202d40e3454588d2158c0a28275169a12642a2854b02ae098c2d685cf0ba21e7c21187411ad5129e13a854b169911a63c180030baa0cfc13a80af10c202e405b859703ca00bc31f862c86db129c617844b08d235fc21a836c8bab000c05c85d48b53115c2f74173895616a2029c4a102e602ec51880530c99197634b89948c9b1b4c5ea464797222f640cc8b268a5f14bc51c45ef96fa2e840d68bfa82e705cc5e58b7082e705cc0ba8a1f164d05ce50181731459175622b863c82a305140a844a1894217bc5eb8173167914be59d817516f912c65a08199174d116e5ff8ba3033e2a821c5c64117de0c7c51b405387162fc41c584b0806b00d45f68bef153a2dec51b85230a5d00d619c8053091614042ea8bf7006a2df454f847b004e116a2eac6411b35014e19c80530baa190e46e860511dd175632085d517ed190618c831b147518fe22b85d5806a05f45be452f804e14ba2d9c5d517fd122e2d98605091507d65018a3d033228720efc1dd1646077c57741dd83ba07d457b45ef8bde128231ec36517f1186e30d8b3d14060614593461b8c3605fc0c08a3a8c4b21c42ff887684bf04d4097825f0f4d186e5eb81831459184e6008ba303662b6a2fbcb9d166e06645f445ef82f605dc5934529954a2a140d98a60835705ac0b484650012055a029c52300a606ac5c0448587162fe42428aa289630d44551439d97e22a740cf8b9e80a7148c029817d17fe0d5c55041518ada342c2cb839d09620542089c5290225120656e8a61034a2b1a231c4630902069460281b715b9179e26c85e888eb11d45c045d5967a06645d145298a5205dc0be8a028b932b1c0cc8ad08b6722642ff88868abf287451f81b313d5001e00386050bfe22d2294cb3d147605d45bf452397de28dc0be8b7a89af01e42288afd0bde0f7451944a196fe2c240c08b70890b0d445f84481968206dc563447594f606945844463954a06dc53043c597f22cec0d28a9e871719c41a9834f1539071e0e38b8316ce06cc56641c78716071c0d68ade87172e9c0db8ad086cb2e840cc8b3a86c31f3430287d885e31f342ff87da85cb1fc42ff87e284c736d40fdc6070bfe21420f5c7d70c0e1f320f1c013001601da0d5c35714f5056e3f186050fdd02462f3883080bf017c303809082831214462413f8ae2292a04ec013031d0246302884e80f7210c3038828805f00bc4438601110901e61f184310bd101060f5804080bf20bc300883080a7278451e8357146d01362cb8d0b0ada16cc2af4041906217dc419402f8c0e181444a40299362) (ReplayFast.packedGroup 6 0x331a010c299010e023c09b802113721ed43d781890166107c3df86070c16048c2c480a11ae61ef43dd83910a1a2eea059c7b50f5e0a8413f82cf0f8617fc05987bf12fe1c2433a8ddb0f5902ce3da87af054209fc08a87b319961c2433a82e3049a1eb2010c08f0532021c1e3827f0042207c396872b0df610f454688191042181c05986e10b120a9c403881d04a209f2059c2990e5a1cac54688210df620641e3881f087a1f8407888250aca1aa440e847f014e13ec27f850b026204ac16584270872081a010c299011e021c01086e10c16107c078834d0df602cc30380cd0312085c5cd40cd8c0e0a642c483c70fd61f943ef87e9087a09442b383930e5e12dc3e240b38532021c04780210b1203c437d860b083e0d341e3874510961fb441d8847014206241c9884305de02cc1708313172502ce392860b177631dc059850d019218643cf4021853218c4078834d078e1bec0668263023a03cc0c4827f027605a43ed856500421054077416984ce12dc5cd8515172d0086078827f12fe00842b28709072603bc33a811b1bb604ac05387d282771bec13f883f12fe1c2411d87ce81e70624131827f0576214407982cb102633f408d84b881e70a641e3884b0e8a098c00880f118a60d3406982e91a3e043c1ed80c901ae084c63b8023108603cc22584ed074a14cc21c85cb009a211c28583931771047600887eb0fda1fc438f87e507ea10f42d585650dfa0e541c987e70fd2112c27680a70f320bf2066c0f102d1023e14c8087078e023c39a8731102e1f8c31a882d0f6e0ae408e80cd1066107c2c4860b105e20ac050806d1052115c09184f10442209c03a840d191e0fbc13641238c1616b40f9843e819b0a641e3882d04fe074433486670dbe1c0466f882f081e152c161860f134e106c65980c91052323c1de8826811f074c0df808702460a641e3810104fe076437d87e3105e1cd439888170c6a20b440482a70276209c2b386390c5e08f42c4860b014220ac414839306b6023c066822109e21e7c1ee8520819b10f46c28c770d66033413b423d902e09fc165823d04c633f408d80ee847b0624078834d059603c409888c9056622246e682f883a70a643708087037e00443f188330df6034c14c83c70e62205c416882f104e25d421e802107b60e541c9823d105106fe04380f10532107c0b4c241059615540984087853209fc2c8816902721dc43b5870b0542021c3be83ff0c0e06fc3b7825105c619bc3398c470d7625fc3c085890c1602843bc86570eed06fe14c877d0ee21dac150863b04fe03f437087810b561594077811b0256026405381bf0ef1021e14c87710c761dac2a581d30ede183c3b4815f0492343404382d7094a2d943ba8777072a14f2124c76f0ed61dc43c082cb0bfe17b45d641d385321dc431d870b0e1a03f42b88c33069a1e042ff860f07a6307c1cc877718561dec0e9877482d30a642c882f302d209243b988330e621f8c31a882f10120a9c04385890c16028441588290722095c2b380eb080225b45ca83a7104e0c1c1ea86ad0d22197c6338c5b036e058217ec343073632446ac81e8810f16b4229808904620d340c580870b8e17e2124c16905321dcc41987350e6234342788589094a0bf412483fa82d3164417985d7059617b400887310bd61f8c31a8809189200240b487cd05f3057c5b442f38b2203f4179832f10650bce179859101fa205c13f85d70b5617ac3f1863504c620bc2b280ef023604ac04c80a7037e20aa179c2990b2203f42b889a10a960d342d780110c1e0dcc192859719aa108c21284c508e6142426e4151874a01ea08ac0f50ae2054408a42e981ea0ba20b7c2a502dd06fe27981bf1b190ba6629801119150b2609c876e857b04e43c042bb8df620ea104c4150826164a08ac0f507e6082408a427d95f2361213cc1390ee1096e1d6840705cd093e306851e8493183436d423d8a6620aa11dc6751bb5042e085863308b108c66b9834d07e2179a06ec0dd080a0be2110c2ef07ee0c1c19041e385de110c0f1421785e6093412887d6840f16bc21b420184021db4122876e8403093c12d87f283c70c1c1ac41d385de2eca0e8c5ab04f906c60f4837082df0af415d885882c3159c2a94151840e08f20a0c5a30aca08ec118413f87f214ac22283be81571af413c409d85621eba026c7ed10a213cc423401787de0922003c04d17cd000e00b8007000627b40e8404d97f606c45d04017802e001c02b8003092a055c0d58d930442002c23584af016a0134277856101561a1c020404d9ade08840a3854d06e6098a017c38b03a5001e00b8147000601343c380b9016e05442f2850f0a0e001c0a083830c26157c0c1835308be33c401740078006141c00b804d017202dc0a8850f0bca1e1c0a3857b000e0d8426b8d0b0872134c04e8cc907b6080438884ef0696186c43a861306ee157a04ec1690592016452a40078006141c02680b70a1e17943c3809d000e122c1c48382813b000c2838017009a02e405b850f0bca1e1c0a384ed07960c0c19c809d19f6186c31286130abe0db418e81610272220204ec3b702d1013600b814700060ba41f4850f0a260e7404e8361009a05041c2802e809b135c03c84511a1615b4212843509a604fc11a82011496013436d84ef1a261e7410b413f82de05ac6e081691466)) (q (ReplayFast.packedGroup 6 0x296052865485b314442878cfa83630d24181415586621ffa07bc2870fee0a0c3fa40a385b220ba006c3a50322028c0068a550f0e0b92006c00d03220e9404f8d148147064400683a5028a03ec07b81b103d2027e34c80bc801b0034051836709ce12542258425014e0e940aa8dd50715003604f800d1af6028e1d2819105d1027e053809f01460e940a2802303d20dbc025803d07060d141b884ed1ade0e2e01085070a1e14441c58d7d0bd10e2e19c804107160e3c41e8837107e1f9414884f318150e3e4f8862b0522212442984f30fdd0e2e19c87e31056209c41984f313e10e2609c8774870b04e43bc437782721daa145c377102e0a2c418436f828a008c0f4836e870710d4212804306df012c1b7437785220a0c4114373800626ca1b6c47b063a02ca193c3270f750d960018bde86c328ac011435b930a12646ea810e83fb000c6044011802207f2047c011011d0d660088cd68433004410c4353802214e21a4c01107910cc600886e683d300440f441678022059a197c0110e25084e0088212864b004460f4321802214fa18bc0110ca50c0e00885b885bb004452742b780222a320f7c01103dd0a56008871c81ff004407f4293802225d2054c01101510a3e0088c48851300442a042818022151a13dc01119150986008867684b7004463640238022008a092c12517522a440d08b1e848f0fb4282424384862d640ca8bbc8487068c0ce8b188197090c0c080ca84872c240bd8b268037006c1e2423797ee069c558401b8036068c0d38a6e82ff05fc11b8181030628d211bca0f166907fe05b8536836300440d841df848e098446341cb85260a3441841658346069c535415380c6046a09ac16f115621a2097c1390ed101f609a812f1109019603287cd048e2022032c259048a1f2202cc30f0f5900d6207859a802f00d400b82dd0a2614440a98b2a806b02e40578b2b158a016400bc017165e1e0c0b48a6b034e2c9a00bc5130a2227b45958b35158a17cc02c8d73071a005c364851a802f01646b98b3102ca06dc5838099071a36fc50080bd002e00d202cc153162201f4285851100b22cc416e86d506f606cc05b862900ca28020b2c099071a02246b98b31070e0dec3f440598a2a142c59684cf166100d630b8ac5129a12a428785091bb236f45978b310012016427b8b2903fe132c2b8825a802f02e459580170a1e05945974017817202dc19c8191165602bc05c80b706720644562894d129628045968315002e101401a8b310a16054a01ac191008a0dec0e58271006a2c4403e84cf03661b54314806483970d2c0f686950d561e0c2678b10802f005c19e4165816e21844a581cb008a0cc46ec8d1f02c9072e0578861158a02dc5008b2909ee142459841658022051c2c88dd91b7a312411b86ca82a7115c59a4141963a06845474125824a06542f84125968a066c53b411b82362d1453b81a716c1046e0b281a303422afa00dcb5303422aca00ac731003600540a940df88820ffc0a0401b802a1d2400d87230606007c007828f0e56037c09b8717062e046c3a68295056d046e0a582430e4e09ec144860d0e89006e0ef8722802b04e409b87170396183c3918303003e003c00d81470296005408d86e10e561c7c09281c309a21c6a08dc72b03961c8c181801f001e006c00a82810e161d34261811b0249072e09b872306061d1438b872b06421d3418b81ca8643007c007801b0296005430586e10e560a3409281c302d22f3a18bc29f054a1d341218726856f1d14261872702370adc08d8bae862706241418ba886071c8c146823a848715e40a3814b058e03f412141df828a052c0ef8af485fb144c2b141cb8bfa0a040e541df828a052c0edc1db03bd0be62128d5a85eb169c3ee426f850609ba179c00317d50ba6057837080231cd4008871885c30ff467342df8632291a161c18f0ac50ac616f8002855b0ab442b88a30562227a156c2c3055a2362161c865055e218a160c3ff12b10aee30784ed12b50ae66ed8cb501410ace45e82b316c2067458f42b3832a068c5e14287850e0a3440b41ad835a2c140d98ac0835b06dc0d68ac2853305f45334297833a2b0a0f8c1f114ba069c56541f1834606845324105820a27ec0ce82c083bb10046c141db95ea07740f881db15d50a56677831682ff2d745f1817f14b1042e220840102150a260e18289179d09fe0018c0284fb1ecc0af87ae84ef15942fa8d0084db05ac6ec8a3308ca15bc2cf859483a303b42ec8c8281af035c087803b807a00ec0e842498c12103c120c5cd1979089e0528226822b02c409540d381e2314c0698011021e0454645423d829605140df40cd814e0e7a062c0f118a6114c06685c3018908ee0b4800284430e8411083ef01ee0d22110c0a718a615d210fc42718e1086e1c782208433182c1b04213804211ba0f7c02111e1021e307808683c70e3c0f1416184ae058209fc5f5027d07760f781dc841f11dc6d2420780421662102c021142907ce0108c7a83a7008410d41d18042087a0dfc021043105a6010829482a7008414b413b86d6192a002c02100090476010898e822b008417a410d8042054a07ac021040903ce0ec820e81df00842ab40cd81ea1612062c4c3018902ce0be83b4814309542de40038be6000a047c343073635640868121023e0c0401140878992) (q (ReplayFast.packedGroup 6 0xcda034c3ad07660f941eb8107008e0474068802100d1034608e810707c60f9411f842f08420eb4029851d000a0dd4219843101a2043408b8985044a174c0ac81a7134a26c447f835703c2232c46788b7063a03bc0724159875a014c28e892506da233c17788cc823b041c1f183e5047e10bc21083ad00a61474002837508620f5c08e89850ba6375c08b824702b20a5c0d385bb0429041e0028107023a0dbc19d4107800a05a44db83e307ca08fc2198431085e1084068810d022e08943b7865d034e243408382a0822f24640d38994821b26440d3891681a3258c0d38912800b0dc4000810d000a261408b819d000a265443089a904220f8c1eb89850b360342108c185016e23fa08bc3e307ae21842cd84310842174c1b88001075a264c08b89ab13ae09cc46d82910bc504361b8800110c2010c1d680530a3a0e0c4db810d1382266c4a18993027a27344848211063a041c1a282730f450436086819d06890e0e19f81d3131d0dc602181450693136c0408d35010a119c6ea805c868b0eb4029851d067e00a219dc421075a014c28e842f066b0dd419a40538322014a19bc3711356067c48e42979262069c4eb42159262245c4948913044a160c468415987c60f5c2cd89a5136226544d4891d12c60d5c2c1817b1121014e0ac8053041608541f083d701de0cec34c83d702b2014c10a820b01de0f8c2cd8021068a0cdc14b81a7033e26944d88995135200041ab858309b622440bd8962852f05640298215041603bc1a4802113560a5c1b884db000103be24780ee852f0564029899b0416264c4b3822507c60f9411f821507ae166c08b89cd052e21fa19bc15900a6085421884210042174c1a4820b068a0f8c1f28931123a245c48c892512560dc42dd800109b608fc4898225119e33d41a788d1124e160c28b892880a710cc1f28337188a0f5c1f0842907c6014a1b8c19d033624aa19bc33706df12646ea4337866e0d261f083d710c202dc19d433787ae0f841a4833b0a2e0cda1a4c69906910db648e85bb12610d261a2815900420cd621884210ba60d24014813d066a069c4984349875a2104426882d09c20a444d54335805204f40d3890d077224920acc3e107ae0564639833a82b30f841eb815901760cd21a2c3a307c20f5c19b8dd706690d0e21483e107c60f941eb80538092014a1a0c195121d0c0e0b281a115850c064ae895f087505062ed81410336065453a42fb82aa04240c0818513be186c0d38a0c85eb0c7c18d8aac85d32f640cf8a9285a7295c51d819d14490b0658381a114f103464ca80d113610a5e4cd817b12cd09ee5a881a3184101761f283e107660172067c0cf0bed08f64ed85c9034608f2137c63d04de06740d18b1684df2edc0ca8b5284db27fc0ce8a0c847b0a5c4ed415b97fe056c51e422f9566066c5db4197832e0592110c4950a09087e10f8a8b034e2ef210fc19d03362ae20f8cb9717ae066c0ca8a950f0e2cb20aac1550bc107a65e08c05032a2d7a0f1cabd180a06845af4171935624ac0d0895682cb297c52e819514c1058e12185b282ab059454b81a1165d04ce0ce8a96825b022426c8623031504860f8848081ab067458240cf819e06740ca8b4a819f2c540d18baa814b140410c403980121fda011c5ff0681007626f81e28013058c09c876d003a201400487f300721fd466587070d7600540788baf0046314c21c811f0ffa09ec05283d11001029638386bb0e061ac400e80a5007200243f981690af60ffc2c686110cae149c64f87fa803b029400487f3002a182c30688031002159c06a87f5027200740aa876c814b033c40083ff014a00e400487f302d21fd4090880519961c0c358858d0a4e087c5d7817082431fd400480cf100203543f98567014a00e400a81690b1218dc19087fd0fba1fec3a883910612149c13a86c90625033e0b880a5002a103c3e3823d100a00e400487f304de1fd2052c0a5100604e43b6840f00720024229816905ea09b41488b84814b002440080d50fe6159c4018171014a1ffc00e87f4814b0054198403982d2000e07b8002804703c406680230ff100260048333100900260b880cf014a175c01c87fd044203f400a832f018a1fd43ee86310ffe0a3c0968d57100218442d588f3087a002416087fb03d20e34276807a819f02942eb80390ffa088406787dd0c623052067c22101fa2f2427880a500721ff4110816902422fac0b487f5019e16ac617822f0ff5048615787dc807303f411080a7026630d40908038844308843fc81390df61db2110c2c7100a1fd42d587dd053a029411087fd09e6363438287070d261aec1be84111b09008e694801505c21fec053839b068604ac2278d590602008a052c5f30bfe029440241b1880e06c2160c5fb058109be14f826e848300b41b6423d8c160902077c23d01dd0b0e313881e84ef1254247851a827f377c24d8d1b05f6119c16140ab8b0204fc1698276814702ac05142e5832235ec1b842ad8a22158a02ec05d0045097e323825f1622068c5cc425f832a067459741998eb600044d58199129d0396218842f04be03944d4426584ce09943be409d9b5602743f8407d80fa11b2150c8f511ee10ea12fc9cf139a10ea03ec1d904be01f2018c319006211ec1a8839682df08cc41541678c1a059a09ac2ad026a05bc150813710b5) (ReplayFast.packedGroup 6 0x5a46db429582d20a5211ec16904790a5e0b4890084fb05a449f427582d22a1a139c169185d09ae0b48ca884cb05a44a8423f82d22a820fec169153907d60b48bf483db05a45cf41eb82d209d20e6c16915b1071e0b48bfa835305a4552419b82d2302a0cbc169168906360b48b40830705a459c418182d2158a0b9c169136905960b48b0282b705a45be412982d22e72080c169174103560b48ba2818f05a45e840b382d22a9a04dc16917f9022e0b48b8480fb05a45ef407b82d22902037c16917d500ae0b4802a80b705a411f806e80af05a40b28197033605a4181400382d213b4001834b0b6e015c15985190a161454137811702c6016c0138477099a138c366869b00ef05a42b180b7015e047411e831f03d9016e0b484ed0006015c159850b022e18dc02d82830c621f8441280cf09e607d429a881c80b705a4276800300ae0acc28581170c6e17ac41987e3019e13cc0fa85351055015e0b482bb0c6e098a001c169000605a402b84ed055a183c28c826f016e02bc2858515023a04a411e811702c60c7c1bd805b106d019e0b480d50225016e0b4825f13ee01f202bc16909da0aca000c169000207340cd834080ab05a431b404f84ca20bc1358772809705a4364812480632efc0cd8aba805b085c073882e8057046c3c182b2804f05a403b802d009628f40138bf1005601545fc831b1b7a0ce401880af15460d4441a403182d200b40158daf180a05b42358027009601546de833917fe28f45f88bf906362b7404d837b006222b455181b31a6a2e92015c169011605a40258a3d004e2fc45fc831b005a015c56e805b04e617cc28a850b17fe0ce460286cf06f600c444688ad11be060c0c281b90351009e0b4804b147a00b403b802700f62ffc0c880af01722cfc56e8bf90056060c23e804f063e019c31086af097612741db816c804f05a402a802700f62ffa02ac1690115009e0b4802d004e2b740c887210ac5009e0b4804b147a2fe418f8aa3004e00b40278191167e158c0c1847d02e6019c6028621093e2c92025c169005a015405b816d08e211946ea818d0ac500b60b48077170200b451e804b17e228c45ff80b7016202ec0c88add17f22cfc2b18177011209cc2858c05070e0dec0db8872809705a45c0802d147a01ec5ff80b7016202ec5518add0cda2fe2016c169038e05a4016804b00f62ffc18f8bf9011714640fe402d82d200b40158bf103222cfa025c16900a2019c31086af00f62ffc120808b016607ac5f88b3f08f2012c60382a90c9101ee0b4851503f901de0b48101167e01dc51e802b074a2fe40fe834b00f62a8c2b1851517fe0c7c0c1847d01662e0439080c715b901ee0b48077147a040459f83a517f207f428580af0a2a30140948add17fe0dec0c187d280ef02dc0b4815b074a14940808b3f03fa01ec2858515016230145ff8add0a6204ac07d80fd00ee370418a85b11701056e0b48101167e07f405b851517fe01640c08154820305a4006834b04fa28f40c88bf11a2a21842c88bff0202056c378427d832207fa139c16903f909b628385110bd109760b4828317ea0c4c1e7425b82d22d5c5fe8195177509660b4825883cf05a41598b770235040e05b88610205075e0eb8cf882e305a40b881a3034e243a068c16903ce034212cc45704dd06b60d681b70366068c5b640d582d203540b1424b96c6068c616424582d20ac211fc23f1786069c548423f8336067455f40e99a3e1642035c06b142e08fc0748a00847f060c387423387ba348a117c475045e069c0ce8a8881cf039c3e642258a9a182c13a421590d62822108c211148a303c18e8c1284230844521831f1821084618d82de841b28840cf89e282df083440487e302de20ca106c139057a1dac3bc82330edd01ae50b818100d507d630582ce835306a432782e283d701443228b2083d31f340f0c80902be1f8a0efc13704f9072e0e5803883b731d443341bf86f606dc457417b80722d340e5411783d2045c0ce81a3163904760fa826d0346065451340218072362401040d5823a01a406a826c82bb096c3a082610bd105665f281a71531054e12f829b0267054c0998b99034e2a0a099c19b0265054e1748b90829b102c2ca8d5d050104f60c18177143104760d18195029a058c0c18a2681ab05f406a4117896207a2086c5170a32165a083c61102a5039e12a880881cb20843e584b7103103460df80388183030412c825d048a21fa060c1df110a092c43e406b82f606144fe4069961e2d640be8a0c80530c74363861f03d500860ed8af4800b001405b806b0052001621983e507ae0f841f1842900a60eb428e8021000a10bc2108375108201a4024812b017601ac2c8406981822494495834f124d008600283ad004214441b9878700e60004416819b187d00860108d6e805310cc1f28032800b00a421980050d3226dc1a14029800a011c34c83ad076601ac0704005875a0ecc0028069000a0eb4029851d085e108407280e7041a0cd407283ad00a6147400280e7041a00a40688145008606741a4800081cf057400240e5800a00840ae40d1800a0eb4029851d0766034409e820d149103461d683b300d3011c10580e6800b05a4034899313360eb4029851d138210bc210800506ea0f8c1f283370002136c11f8967044a105c4054069800a01a426d800102d2)))) (q (q (ReplayFast.packedGroup 6 0x8ea026c3390011003e0078847105e1d1409b824502721efc3be80a701e214c406681311042109c21984390012001c14e808f10a2210c17086b3188e15cc2ee400f905e04dc00787bf06f2013402c8006801f1efc007805980b220ba007c82f0fda0024003839307fa21440fd82af001e0df420c841118a1003e34786930d661c146c284131b19001e0078061015615ec02f800900460ccc0038065102a0a1422082a71bb619cc35d84831b0a203a032c00f00c202ac2bd805f0046002425b840304ce001c14f8cc509d61bb2030c0230666003c004883110121104030806500be12dc12a845d07260e5441582f710510186007801f0012003c41884410e620a243b983331012008c12980eb090620ac1c9830700c207a400382a707fa077408586b30d6a1adc32c8a530d0a08ac19181c1036220b41dc828b0d1101f6164880880df0ddc3f1401d8f160072032c06f105d007640482570ee5003e30585b7003a0194417800f0b9a089200ec6e10c16015406982a10012007411d80c501b220b403e881081b308ec37080550c160bbc414880d00fb094403e40d38c1616b40f9801505510076003800901a60074141882c81a7015400382831051007614180f70e62182c06984f109fa13e42808317105600740f540d38c16081439882190f3e0c4c1f8857708460d340ae40c5847607d2003c8170156001c41186070e56031407886e118a6201c128860b00aa0aa440d813f05862f82062c279102d001e40b80070156181414882c7018a201c069847f1039034e40b82510af6181422080090726039422e40078156180c14880c5001214b440e83930156180c00484031b061afc33a86b5097e1acc3478291018a1f8400380d310360e9400686c90f06006a069c3070e56180c3a789710dfe207c04c81b9065e162c13482e2800f0c1c00383a5103625c437f81b9036604a2062c441001213c4280881d07260c1c6c286b30d6a1a3c52986ff06fa206c20c83a5001a17046b984df04dd02ae00480650b6e01bc24180ab018a0a1406c828904f10316302860d018a0e4c286809a815701bc24180650012031414880aa818b1cf414483848157110430283eb0b4218341c98d8501361ad452985bf0a4e0432037c00900ca1fb403785b700be04e43be80f1104202ac6b8834d059e146408040ab8726120c423406f850a2082032c0090272091403780650e920a243bf406582721824007824900ca1dc2037c745109e208430580550552210c425828305b9019630680550a920a0c150823b049e0972004c82700ca1cdc0048289071100261c08827107601bc004883c80df209c122882700ca0e043dc87e50c16206411882ce80cb20fc413813907021dd43dc882700ca20ec39b85d7081e0314149811f175d019640c897f0e1219d415282450506376c0114011850601ba004c7b907120044032880b107e037c0048c9301a620e406480aa80cb004441f873704a20aac1bf83311071004639b860300ca20e420481111016206414284c7053e1f9400480db0022008c0e082b882231cdc163832e80cb206429583ff0c0616d437c86b10b1a121c4054059827204dc3be86fb0f7d008e02c87cd02721da401180c50e360adc3e3806502221f6c3e485690f8a0abc17882010fa60f3438486751b8d008e3e681390ed2044417887d7025e1c1c35d820100461f4c3ec84411b0a0452011c7cd02721da407881110fb61f1410087d300461f44006834d000508063e681390ed203c462987c502220bc423f87cb1872142c167412f8f9a04443ed85650f8a0abc17883cd0bbe15cc3e941158df61f3a088c7cd025e1f3438d82890fae181c08882a900aa1d443e881150f92085c2b3805909061f4c1c883090a4e089208ac6e100b1044610087cd0fb21c6c14487d70f920c3c29587d50812149c11380db0cc2109c09b87ad01e20454088430f8f9a11041ff86070b1a1b945298c630f95089e3ec871b05121f5c3e382270f92131c3e54227861e089c3d642898512025216ec31506960bbc15081f484031f3409b83330f59038e0fa807b0636026a04ac015012a18342b682dd0b39025604a8039051a103c306859111da080419a4095881e101c306803901c60254143823b02c90a0616b84fd09f20a02060c519045d005e01c80c1002d087611e826f06f6045a0a5c14b01721e0c12c414b8f060aca00fc28b0475003e2d6814b001e007c0a280150e8a107c2a581f304390cee53e81a717150cde078834c82d3298c0d38ae682b3056419a402f82d200ba112c16904490bf60b482fc82f705a40bd413382d204ca0a9c16902a505060b48140866b05a41b2427f82d209fa190c16912b5044e0b48112863b05a430e422f82d208ba010c1690041041e0b48106862705a46b142fb82d20bea0f1c16903c506660b4819885a705a4169411d82d20472090c169024104960b48124820b05a4082411782d2045a12fc16904bd05560b48154827f05a409f41f182d207c20b1c16902c509be0b4826e819f05a406742ad82d20ab2181c169194d0bce0b4837285d305a4315411b82d2046a065c16901950b7e0b4861a846f05a411b401b82d2006a167c16906250af60b482f2856705a4159400782d2001a15dc16919b104260b48108828705a40a140f382d203ca158c16916990aa60b483208543) (ReplayFast.packedGroup 6 0xa4430802e8053009401b802f004a00a428a814a805f02e40174025804a00a4030851900a101de0fe81a5030501860128029006e00bc28a80518476046a014c0370051009601b80250053144c03d4025806e0094017850d0a32009c04c80770476024c03080c504fe02cc045819b0052083a012c027013201dc01b848f02ae009402385170a2a08ec06280b301c6022c0b282a300a21a0431081d4813707f40cf81ec8133026426d802700ee026c2478133014a061401140a581aa067c11f40a18a3208ec02d409b80ee026426d809b0046054c0c289210a3209fa04dc037124200ba04cc0371242144c017407b8a1e00ba03bc077006e145428c802e80ef08ec03d4037806e00040c8823b00ee01140378c61056501de0118191006e08ec08d851505bd014e0d481a5031900de03b85130a22000428780c300a600dc24d809080a7144c2878511013208ec13f8173013601ec18f800904661014029833c80ef01dc289850f0e2101de09d830d06160ca4288816d0131017603b805c8133008c049c23b04fe01ec0be808a812308ec18e4037806e111a030c31500c2000462e408f80da1eea03fc0f100a901f63d781370fc501e625b800e80df008c05b85190a2a01ba03bc13903b501be017819105bd019e03a859080bf082c11c82b4805f0ce4017800880bb1e1409b87a480ab113c1b040498322012405c80b70f0e0ce4004802f00aa017418d8c1b033a17145d8405d8322012405b80b9067200240178787184206742e28bb480ab012405b87870b8a0b4a024c191155a01244f3869903fe02ec55c8237069e08fc54a82db1051012602a8a8b09b6012453f4055847e06440c3821f0d32279c02e8ab10672015202ec23f030e144c10f405585ea0022024ca9502f2008a00ec01d0af215ec0248009000e1edc03685f300be0154069879f0e7620a441684f1043620aa024c3330406164200ec3ff0022164400e805501a61edc414875100da2024398882d0ace03b40248009074e103403a82250a4e03e4259805d01ce163a02ec40d0776352417680c906550126069882d07561cc430582ef00921a740fc85270afe07ac34180a510550126069882d07561cc43538c7f060a20ac05684230529007641880110c0208a2008c007003a205c008801d0fc6202414e8023009200e404a81c3001e1bec05084c70ee6196c41884bf01a60b14416404983d2008c4048731074e1bec3b982530092003c0b0865f0cb21aec371805d001e1dcc20085f30c1633844188527012207741e1822309060e44415405d83d2120c19a882b00ba2d94145405d96e62de41c8805f00aa20a2024c4c90c1a0b5c2b6840b178e0a042a7814d08d60d4a00ec01d0df601f200ec011053a0074011824d050608ec171866f0ce6194433286bb0092003c1ff805d0312057c09c8209037606f422c809906f6156c37d877880bb1bec0374049850608ec264860d0ada093c5a482cf00dd007637d8278802300741228010803b355c398828f0df620243988049001e159c40b8773003a017401c81cf01ee050a02ec049001e205c109883105161694374852701ba0242024c09505ae153c0b340118272012400784c90c1a15b45a48771054e0042024c6fb0f161dbc3b8829f0506031a019c0b703010066017822f043e0c6418f820d1499000e26a818f13da002c00c8310800306440198515000201242168433084e02dc02e812d00050176011828b05bd00ce0248033029501260198151000100ce019836b09ce13b4288819119f201040924033800200cc0a28149009206041b1805d0a1609640f3405d828a05240c0814700aa10e41f5805d0a2a02dc032c0670045017608b8181056608ec0f280af035a08f2024c0330292051402a800108720dac2838511024a0fac02f4033800210e4019849309ce098413640338002054402a80330a16064400f81e68067000421c83eb00660d8c02a85d7069606441378117015e0874011800f051608ec013802b099a14540b184b500ee13d43558694806700042168433084e04b2000c3a5032200cc024800100ba09cc03f850700ca1144031893512be06840b9406586ba019429d807900c501fe02f811a80bb145428882ad0212022403f802305f6008c00784b70012041c03a859113120a2c0e280ca800300cc024826b00ba0002043c1c900d101760c882ad0a2214540848cf900ba062a034c109022601a40d1813c80d3044c0848069034e0a644ef405d88d6008c009816d0516032a000c04904d6064401980010112008c02e80f5003e019608d83670a760c0417981a11265017601c81cb029e08ec0cb400184d600cc0008181024a14ec11d80f5039501260c8803302ea13b42888049003e0492024c0330d9205d2019c369008a0d8c1b58049012606442158431189609bc019851508ae0aca019c26f016e0474011806702c60c7c004823300ba0f7c206803280bb051c51980ff05cd014e1f782e68093019402983e506be0da41ec8a550091014e1d680530a3901261b4836b012610a41f083e307ca01140cc8049016e052402e80e9038901961af8369087603d401c8a2f0046053c143826480c308ec174405985fa09f200ac015010e00e200ac3a70992102c0ec8015064a016427684e509d20d6418580bf067901660ec83a70992146c15881e7050e)) (q (ReplayFast.packedGroup 6 0xe1c009c327062a2722008c0890002000c288800d1a2a146428a850b000e006c084801101620e1c2c8807500120c640098155064e0b6c175401380ee009a008c1090036009419c8009063e0c64005400d8002000c28a85110322060400680b10e4201a4011400d801a000c28585190a2200040c8818101120e1c090801b000e009c029837b0f7a04dc415400d800614440008191030214544888191052e06040b8812d004600346c0828a801b06440c0803f010d000600185190a2a142c28880af00de004c0008011015e000c28585110a2a146405b806f002606440008017001208cc0228199001a09c4202833d07de0f9c1738064801b000c288850b0a2a1464057806f0026064405b800d08ca125c032816b046a034200bc045062a0bfc2338d35023a09bc18f8242802702dc04683390012007c00b85c50026012200fc0b706720024046801f0b8a0124436819d0039007e19c800904f600740d18214803b1d2c60b4017802e0c7c18c8a070346293200bc01503462d3c5ad8a0b09ee2b2200aca570636306a009c31f063229340ce8a20801b000c03780af016e023428c85150a161444003800d00260ce40048783002a012400e8017037227a40d7831f1771007619c800910de0c7c18c89ee802f0b5409388588027000c05785190a1614440c88001008a004a00ac23d022e049c0dc82d510b1004e1aa83a9012e0c44040821d047a045c0dc87e8801b02dc00185190a2a14440068191019e0004008c04518c10036108804c8017278c0d38a4c800b012400289e504822aaa002c2f50632278a001c003001a002c0038591048a26e42a6822506b600aa001c00d0016000c00382cd013a0af41468039000a164412289b903de01b40074005800e003404e8003059a002c00280230f661eec3d787c31876057c2ff87bd091a2e1a006c0070f6e000c003800d059a1f8c40482bf0022003c131806c8023001c2c8800b000a20a439880030022008c192801503de20b400482a1007205ec177814f168d0036398800b044a173400e800e8017001c005800d0e62164400e8289001d00460118025047637040f0808a801b000c003800b026a0b34011883310621edc3f181e1101201045c381d1035637046ec822c8017000c01180070016009411d8dc103be022a005c2910369000e00380030e7e002c007800d01ee0a2c09185af040a00742e782830e550036012823b016e016c34c8124801702542608590800b13b400083a505f20c0a001c023000e001428785130016000c0c880730d320ce4012800900520b642c84003800e0014287800b001a144c2838149000627b401180bd0b2233ec03a800f04c6002403684b70f5e1f0c3de8c2308aa2b92006c591024a33ec131400b800a143c0038023016e1e1c2c88cfb04c605fa002c007000a02dc006800b016e009405780b9000e003c131806d03ce092c15987af0f86146c27980891a6a26bc66187bc801b02e40468023067e218408180490b2e0042002c007000a02ec0068191131e375401e8dd705ca1264102859700c6003c0fb808e801b046c22b801a800b001c002811b04c6002e08c8590800b00940c880051a2a002c00683210561003602081cb00b603d42be844d0259002e131891b00b5001e00980b7004a0034005850708fe144c288850f000e005c3f1882b0e62008412d801f043220cc2798bb9032a2d52010c3930722002441480010671005e011824502fd004e006800b0a22001c02c84570249004603c8008801b002c289800713da179400b80bc8017001c011800b001a142c28a851908fe004c010801b002201a401380b100a60cdc090837b065900860058013001a14540038023016e01aa009c1c501fa0d32008c007001a1454084850b08fe1464005802300d202c419b8021065900360058231069a17b407e82ca8017001c005814b0301002e0038033023a008c28a8163030a097a003c145001a002c02180b9015e0a6c08183b7012e015403f846508ce001c04180fd0152140c13b85f302de088a005c191001635bc4c786b918e6009400c851902f5002e016800b016200440098085001500b600580b1004a02d40c881450a1e14444f683390012001c016802f040e0a2a017c023001e12dc02781f0805b008c15b8029801e12dc13180308017002c289809e8017004400584671baa246c009c10f0059002e008800b06b612642ac8dd50059002e008814503a6002c0ab848f002600a2005c00b0076035c0c7802d804a041409982db0ee500a6227805500fe0f7c1f880fd0b36075c05181328027064400940118322315c110820b008e26140ab80ef08ce00b40088013802603ec0c7812b05760a2c0128027014201c4052809b045e0c640044011889e261402382210322051402a807f07be0fc407e80e1048e00442248611005100b605a80b10c2a006619c8019001100a6016806302b1008600d812106f6078c0108177034e29d2010c3c106f6069c5404017816202dc283847f0a261444287802101fa03c46e08011002e012c07e823b003e00a401681fb03d20b02014c54b0ab900866298193024a050413e8057048a0dec41540178a26144401c80290162113c0118347029e005c6298193050e024200bc0b1089e00e41ef83f101fa005c01080f2805302f44f6812508ae09f2012c025006e) (q (ReplayFast.packedGroup 3 0x17c13a400b800a000400185110a2a14640068019018234540038027014a026c1a78319001201d402e4005800e1644001850b0a320224002802501620e1c00884db000214440068d15000e01d4004807d002607340e381b702b5001600884db001a000400185190a2a142c288800700160cec00280b102d2005c0d380151569005e6128015836e01f2002c339001200140d3801d1841002e00680030a321454003800b0012019c19c400b8022136c0448001000614440068d150a321454285800b0092069c6148c1b002a2e341a880b1070e06fc574400b811200040018511001a345428c850b000e0c7c18c800b0162) (ReplayFast.packedGroup 1 0x70006144428a85190002003400282ad0032002c10f8dd508ca370c24c898f0046164403a8009096e003c01a82d1134e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19639 : (runProg 6 (evenMask 217) (s19639,get4 s19639 0) p19639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h72 h78 h87 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s19639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5124 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R Z6783 u92 92),Z1327,Z1327⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7788,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,(R u48 Z3276 48)⟩,⟨⟨(R u65 Z226 65),(R (R Z5373 u84 84) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1520,Z6956,Z1520,Z1520⟩,(R u49 Z2528 49),Z3641⟩,⟨⟨Z565,Z6000,Z565,Z565⟩,⟨Z1781,Z7263,Z1781,Z1781⟩,(R u120 Z2821 120),Z3882⟩,⟨⟨Z1004,Z6430,Z1004,Z1004⟩,⟨(R Z2020 u47 47),Z7535,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z3065,(R (R Z4920 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5145 u14 14) u78 78) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z6811,Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z7833,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨(R u72 Z330 72),(R (R Z5534 u87 87) u93 93),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1574,Z7004,Z1574,Z1574⟩,(R u49 Z2579 49),Z3710⟩,⟨⟨(R u109 Z659 109),Z6070,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1858,(R Z7434 u92 92),Z1858,Z1858⟩,(R u113 Z2924 113),(R (R (R Z4136 u14 14) u78 78) u87 87)⟩,⟨⟨(R u22 Z1112 22),(R Z6568 u92 92),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u120 (R u72 Z2085 72) 120),Z7599,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,Z3105,Z4999⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5166 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1411 u92 92),Z6855,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u48 (R u45 Z2332 45) 48),Z3495⟩,⟨⟨(R u1 Z420 1),Z5651,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1590,Z7068,Z1590,Z1590⟩,(R u120 Z2659 120),Z3767⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6210,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),Z7458,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2976,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z1254,Z6638,Z1254,Z1254⟩,⟨Z2201,Z7627,Z2201,Z2201⟩,Z3182,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z5257,Z161,Z161⟩,⟨Z1428,Z6892,Z1428,Z1428⟩,(R u49 Z2499 49),Z3582⟩,⟨⟨(R Z507 u78 78),(R Z5758 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u16 Z1644 16),Z7144,(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u22 Z2754 22),Z3854⟩,⟨⟨Z957,Z6350,Z957,Z957⟩,⟨Z1981,Z7485,Z1981,Z1981⟩,Z2998,Z4616⟩,⟨⟨Z1311,Z6722,Z1311,Z1311⟩,⟨(R u107 Z2232 107),(R Z7753 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3239,(R (R (R (R Z5104 u14 14) u78 78) u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5128 u14 14) u78 78) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1340,Z6787,Z1340,Z1340⟩,⟨(R u107 Z2272 107),Z7793,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3291⟩,⟨⟨(R u65 Z239 65),(R (R Z5381 u84 84) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1526,Z6965,Z1526,Z1526⟩,(R u49 Z2532 49),Z3672⟩,⟨⟨(R u16 Z582 16),Z6014,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u107 Z1815 107),Z7402,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 (R u88 Z2873 88) 120),Z3886⟩,⟨⟨(R u22 Z1044 22),Z6440,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2047,Z7552,Z2047,Z2047⟩,Z3073,(R Z4939 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5149 u14 14) u78 78) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1371,Z6815,Z1371,Z1371⟩,⟨(R u109 Z2318 109),Z7843,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3388⟩,⟨⟨Z341,(R (R Z5549 u87 87) u96 96),Z341,Z341⟩,⟨Z1578,Z7012,Z1578,Z1578⟩,(R u113 Z2605 113),Z3718⟩,⟨⟨(R Z750 u47 47),Z6082,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1866,(R Z7446 u92 92),Z1866,Z1866⟩,Z2947,(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R (R u22 Z1121 22) u24 24),Z6582,(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2102,Z7604,Z2102,Z2102⟩,(R u45 Z3119 45),Z5021⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5176 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1416,Z6860,Z1416,Z1416⟩,(R u109 Z2361 109),Z3501⟩,⟨⟨Z459,(R Z5671 u96 96),Z459,Z459⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z7077,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,(R u120 Z2671 120),Z3800⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6298,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z7463,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2984,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1278,Z6660,Z1278,Z1278⟩,⟨Z2205,Z7697,Z2205,Z2205⟩,Z3202,(R (R (R Z5076 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5276 u96 96),Z165,Z165⟩,⟨Z1432,Z6933,Z1432,Z1432⟩,(R u113 Z2508 113),Z3593⟩,⟨⟨(R Z511 u78 78),(R Z5771 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7163,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2771 120),Z3861⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6388,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1987,Z7493,Z1987,Z1987⟩,(R u43 Z3018 43),(R (R (R Z4905 u14 14) u78 78) u84 84)⟩,⟨⟨Z1315,Z6735,Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z7772,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3258,(R (R (R Z5108 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5132 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1351,(R Z6796 u92 92),Z1351,Z1351⟩,⟨(R u45 Z2299 45),Z7798,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5394 u84 84),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u22 Z1534 22),Z6970,(R u22 Z1534 22),(R u22 Z1534 22)⟩,(R u113 Z2553 113),Z3683⟩,⟨⟨(R Z613 u80 80),Z6044,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1828 107),(R Z7413 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 (R u88 Z2881 88) 120),Z4100⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z6498,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u48 Z2051 48),(R Z7588 u92 92),(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z3077,(R Z4944 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5155 u14 14) u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1385,(R Z6843 u92 92),Z1385,Z1385⟩,(R u109 Z2323 109),Z3417⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5584 u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1582,Z7022,Z1582,Z1582⟩,Z2626,Z3756⟩,⟨⟨(R Z775 u80 80),Z6094,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1877,(R Z7450 u92 92),Z1877,Z1877⟩,Z2962,(R (R (R Z4150 u14 14) u78 78) u96 96)⟩,⟨⟨Z1163,Z6594,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7613,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109),(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5191 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1420,Z6870,Z1420,Z1420⟩,(R u109 (R u107 Z2420 107) 109),Z3536⟩,⟨⟨(R Z485 u14 14),Z5705,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R Z1623 u87 87) u96 96),Z7098,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u113 Z2708 113),Z3820⟩,⟨⟨Z907,Z6316,Z907,Z907⟩,⟨Z1956,Z7474,Z1956,Z1956⟩,Z2988,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R Z1302 u93 93),Z6682,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2222 43),(R Z7733 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3208,(R (R (R Z5080 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R Z5330 u84 84) u87 87) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1468,Z6941,Z1468,Z1468⟩,(R u113 Z2517 113),Z3617⟩,⟨⟨(R u107 Z545 107),Z5816,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1754,Z7200,Z1754,Z1754⟩,Z2787,Z3868⟩,⟨⟨(R Z988 u87 87),(R Z6412 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1992,(R Z7522 u92 92),Z1992,Z1992⟩,(R u107 Z3035 107),(R (R (R Z4910 u14 14) u78 78) u93 93)⟩,⟨⟨Z1319,Z6742,Z1319,Z1319⟩,⟨(R u107 Z2240 107),Z7778,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3263,(R (R (R Z5114 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5139 u14 14) u78 78) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1355 u92 92),Z6802,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2309 45),Z7822,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3322⟩,⟨⟨Z300,(R Z5417 u84 84),Z300,Z300⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96),(R Z7000 u92 92),(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96),(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96)⟩,(R u113 Z2557 113),Z3691⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z6062 u92 92),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1849,Z7418,Z1849,Z1849⟩,(R u120 (R u88 Z2886 88) 120),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u22 Z1102 22),(R Z6540 u92 92),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u120 Z2078 120),(R Z7593 u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R Z3101 u92 92),(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5159 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1407 u92 92),Z6850,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2327 109),Z3471⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5595,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1586,Z7027,Z1586,Z1586⟩,(R Z2650 u56 56),Z3761⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z6140,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1886,Z7454,Z1886,Z1886⟩,Z2971,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z1168,Z6620,Z1168,Z1168⟩,⟨Z2175,Z7620,Z2175,Z2175⟩,Z3171,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5225 u87 87) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1424,Z6877,Z1424,Z1424⟩,(R u48 (R Z2456 u47 47) 48),Z3572⟩,⟨⟨Z500,(R (R Z5716 u93 93) u96 96),Z500,Z500⟩,⟨(R u16 Z1635 16),Z7139,(R u16 Z1635 16),(R u16 Z1635 16)⟩,(R u113 Z2725 113),Z3830⟩,⟨⟨(R Z933 u84 84),Z6336,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1964,Z7479,Z1964,Z1964⟩,Z2993,Z4508⟩,⟨⟨Z1307,Z6698,Z1307,Z1307⟩,⟨(R u107 Z2227 107),(R Z7737 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3232 u47 47),(R (R (R Z5086 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5342 u84 84) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1488,(R Z6949 u92 92),Z1488,Z1488⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨(R u107 Z554 107),Z5972,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1772,Z7246,Z1772,Z1772⟩,(R u120 Z2815 120),Z3876⟩,⟨⟨Z997,Z6420,Z997,Z997⟩,⟨Z1996,(R Z7530 u92 92),Z1996,Z1996⟩,(R u107 Z3044 107),(R (R Z4914 u14 14) u78 78)⟩,⟨⟨Z1323,Z6758,Z1323,Z1323⟩,⟨(R u43 Z2245 43),Z7783,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3268,(R (R Z5118 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5125 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1333,Z6784,Z1333,Z1333⟩,⟨(R u43 Z2250 43),Z7790,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3277⟩,⟨⟨(R u65 Z227 65),(R (R Z5375 u84 84) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1521 22),(R Z6961 u92 92),(R u22 Z1521 22),(R u22 Z1521 22)⟩,(R u49 Z2529 49),Z3652⟩,⟨⟨(R u16 Z576 16),Z6002,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1782,Z7264,Z1782,Z1782⟩,(R Z2839 u87 87),Z3883⟩,⟨⟨Z1005,Z6434,Z1005,Z1005⟩,⟨Z2043,Z7536,Z2043,Z2043⟩,Z3067,(R Z4926 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1361,Z6812,Z1361,Z1361⟩,⟨(R u109 Z2315 109),Z7836,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨(R u72 Z331 72),(R (R Z5541 u87 87) u93 93),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1575,Z7005,Z1575,Z1575⟩,(R u49 Z2588 49),Z3712⟩,⟨⟨Z724,Z6072,Z724,Z724⟩,⟨Z1859,Z7435,Z1859,Z1859⟩,(R u113 Z2928 113),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u22 Z1113 22),Z6572,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u72 Z2088 72),Z7600,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u45 Z3108 45),(R Z5003 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5169 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1412,Z6856,Z1412,Z1412⟩,(R u45 Z2334 45),Z3496⟩,⟨⟨(R u1 Z423 1),(R (R Z5653 u93 93) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1591,Z7069,Z1591,Z1591⟩,(R u120 Z2660 120),Z3793⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),Z7459,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2978,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z1255,Z6650,Z1255,Z1255⟩,⟨Z2202,Z7629,Z2202,Z2202⟩,Z3184,(R (R Z5072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5258 u93 93) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1429,Z6895,Z1429,Z1429⟩,(R u49 Z2505 49),Z3585⟩,⟨⟨(R Z508 u78 78),(R Z5759 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1647 u24 24),Z7152,(R Z1647 u24 24),(R Z1647 u24 24)⟩,(R Z2755 u56 56),Z3858⟩,⟨⟨Z958,Z6366,Z958,Z958⟩,⟨Z1982,Z7487,Z1982,Z1982⟩,Z2999,Z4624⟩,⟨⟨Z1312,Z6724,Z1312,Z1312⟩,⟨(R u107 Z2233 107),(R Z7762 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3241,(R (R (R (R Z5105 u14 14) u78 78) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5129 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,Z6788,Z1341,Z1341⟩,⟨(R u107 Z2276 107),Z7795,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u120 Z3292 120)⟩,⟨⟨Z244,(R Z5382 u84 84),Z244,Z244⟩,⟨(R u22 Z1528 22),Z6966,(R u22 Z1528 22),(R u22 Z1528 22)⟩,(R u113 Z2549 113),Z3674⟩,⟨⟨Z589,Z6026,Z589,Z589⟩,⟨(R u107 Z1818 107),Z7405,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 (R u88 Z2875 88) 120),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z6442,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2048,Z7553,Z2048,Z2048⟩,Z3074,(R Z4940 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5150 u14 14) u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,Z6833,Z1381,Z1381⟩,⟨(R u109 Z2320 109),Z7847,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3412⟩,⟨⟨(R Z352 u87 87),(R (R Z5550 u87 87) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1579,Z7016,Z1579,Z1579⟩,(R u113 Z2614 113),Z3719⟩,⟨⟨(R Z772 u80 80),Z6086,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1873,(R Z7447 u92 92),Z1873,Z1873⟩,Z2958,(R (R (R Z4146 u14 14) u78 78) u93 93)⟩,⟨⟨Z1160,Z6586,Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7608,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3121 45),Z5026⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5180 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1417,Z6863,Z1417,Z1417⟩,(R u109 Z2363 109),Z3503⟩,⟨⟨Z475,Z5672,Z475,Z475⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z7078,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,(R Z2678 u84 84),Z3811⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6310 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,Z7464,Z1943,Z1943⟩,Z2985,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z1283,Z6670,Z1283,Z1283⟩,⟨(R u43 Z2212 43),Z7701,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3205,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5300,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1433,(R Z6936 u92 92),Z1433,Z1433⟩,(R u113 Z2511 113),Z3595⟩,⟨⟨(R u43 Z522 43),(R Z5786 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7191,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2772 120),Z3863⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6406,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1988,Z7495,Z1988,Z1988⟩,(R u107 Z3028 107),(R (R (R Z4907 u14 14) u78 78) u87 87)⟩,⟨⟨Z1316,Z6739,Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z7775,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3260,(R (R (R Z5109 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5135 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1352,Z6797,Z1352,Z1352⟩,⟨(R u45 Z2300 45),Z7803,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3317⟩,⟨⟨(R u72 Z277 72),(R Z5405 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u22 Z1537 22),(R Z6992 u92 92),(R u22 Z1537 22),(R u22 Z1537 22)⟩,(R u113 Z2554 113),Z3684⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6046,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1833,Z7414,Z1833,Z1833⟩,(R u120 (R u88 Z2882 88) 120),Z4116⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6518,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u48 Z2054 48),(R Z7590 u92 92),(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z3078,(R Z4946 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5156 u14 14) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1386,(R Z6844 u92 92),Z1386,Z1386⟩,(R u109 Z2324 109),Z3434⟩,⟨⟨(R u72 Z386 72),(R Z5585 u87 87),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1583,Z7023,Z1583,Z1583⟩,Z2628,Z3758⟩,⟨⟨Z776,Z6098,Z776,Z776⟩,⟨Z1879,(R Z7451 u92 92),Z1879,Z1879⟩,Z2965,(R (R (R Z4151 u14 14) u78 78) u96 96)⟩,⟨⟨Z1164,Z6598,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7617,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109),(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5192 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1421,Z6872,Z1421,Z1421⟩,(R u109 (R u107 Z2421 107) 109),Z3540⟩,⟨⟨Z488,(R (R Z5711 u93 93) u96 96),Z488,Z488⟩,⟨Z1626,Z7103,Z1626,Z1626⟩,(R u113 Z2712 113),Z3823⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6320,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1959,Z7475,Z1959,Z1959⟩,Z2989,(R Z4302 u84 84)⟩,⟨⟨Z1304,Z6686,Z1304,Z1304⟩,⟨(R u43 Z2224 43),(R Z7734 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3209,(R (R (R Z5081 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5333 u84 84) u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1471,Z6942,Z1471,Z1471⟩,(R u113 Z2521 113),Z3618⟩,⟨⟨(R u107 Z547 107),Z5872,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R Z7217 u92 92),Z1756,Z1756⟩,Z2807,Z3873⟩,⟨⟨Z991,Z6414,Z991,Z991⟩,⟨Z1993,(R Z7525 u92 92),Z1993,Z1993⟩,(R u107 Z3037 107),(R (R (R Z4911 u14 14) u78 78) u96 96)⟩,⟨⟨Z1320,Z6745,Z1320,Z1320⟩,⟨(R u107 Z2241 107),Z7779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3264,(R (R Z5115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5140 u14 14) u78 78) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1356 u92 92),(R Z6808 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2311 45),Z7823,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3351⟩,⟨⟨Z320,(R (R Z5521 u87 87) u93 93),Z320,Z320⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z7001,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,(R u113 Z2558 113),Z3694⟩,⟨⟨Z618,(R Z6064 u92 92),Z618,Z618⟩,⟨Z1850,Z7419,Z1850,Z1850⟩,(R u120 Z2887 120),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨(R u22 Z1103 22),(R Z6554 u92 92),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u72 Z2079 72),(R Z7596 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R Z3102 u92 92),Z4988⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5162 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1408 u92 92),Z6851,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2328 109),Z3488⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5614 u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1587,Z7030,Z1587,Z1587⟩,(R Z2651 u56 56),Z3762⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z6182,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1887,Z7455,Z1887,Z1887⟩,Z2972,(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R Z1169 u24 24),Z6628,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2176,Z7622,Z2176,Z2176⟩,Z3176,(R (R Z5065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5234 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1425,Z6882,Z1425,Z1425⟩,(R u49 Z2490 49),Z3574⟩,⟨⟨Z501,(R Z5750 u93 93),Z501,Z501⟩,⟨(R u16 Z1637 16),Z7140,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u113 Z2726 113),Z3842⟩,⟨⟨(R Z934 u86 86),Z6340,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1965,Z7480,Z1965,Z1965⟩,Z2994,Z4512⟩,⟨⟨Z1308,Z6700,Z1308,Z1308⟩,⟨(R u107 Z2228 107),(R Z7738 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3234 u47 47),(R (R (R Z5087 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5349 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1489,Z6950,Z1489,Z1489⟩,(R u49 Z2525 49),Z3633⟩,⟨⟨(R u107 Z556 107),Z5976,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1778,(R Z7248 u92 92),Z1778,Z1778⟩,(R u120 Z2816 120),Z3878⟩,⟨⟨Z998,Z6422,Z998,Z998⟩,⟨Z2006,Z7532,Z2006,Z2006⟩,Z3052,(R (R Z4915 u14 14) u78 78)⟩,⟨⟨Z1324,Z6760,Z1324,Z1324⟩,⟨(R u43 Z2246 43),Z7784,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u48 Z3270 48),(R (R Z5119 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5126 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1338,Z6785,Z1338,Z1338⟩,⟨(R u107 Z2270 107),Z7791,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u48 Z3280 48)⟩,⟨⟨(R u65 Z232 65),(R (R Z5379 u84 84) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1523,Z6962,Z1523,Z1523⟩,(R u49 Z2530 49),Z3654⟩,⟨⟨(R u16 Z577 16),Z6006,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1784,Z7398,Z1784,Z1784⟩,(R u120 Z2867 120),Z3884⟩,⟨⟨Z1009,Z6436,Z1009,Z1009⟩,⟨Z2044,Z7538,Z2044,Z2044⟩,Z3068,Z4929⟩⟩,⟨⟨⟨Z35,(R (R (R Z5147 u14 14) u78 78) u93 93),Z35,Z35⟩,⟨Z1362,Z6813,Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z7837,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨(R u72 Z333 72),(R (R Z5542 u87 87) u96 96),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1576,Z7006,Z1576,Z1576⟩,(R u49 Z2590 49),Z3713⟩,⟨⟨(R u16 Z729 16),Z6074,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1862,Z7442,Z1862,Z1862⟩,Z2942,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u22 Z1114 22),Z6574,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u120 (R u72 Z2091 72) 120),Z7601,(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,(R u45 Z3115 45),(R Z5013 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5171 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1414,Z6857,Z1414,Z1414⟩,(R u45 Z2335 45),Z3498⟩,⟨⟨(R u65 Z440 65),(R Z5662 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1592,(R Z7072 u92 92),Z1592,Z1592⟩,(R u120 Z2665 120),Z3794⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),Z7460,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2979,(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z1275,Z6654,Z1275,Z1275⟩,⟨Z2203,(R Z7688 u92 92),Z2203,Z2203⟩,Z3199,(R (R (R (R Z5074 u14 14) u78 78) u84 84) u87 87)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5267 u93 93),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1430,Z6897,Z1430,Z1430⟩,(R u113 Z2506 113),Z3589⟩,⟨⟨Z509,(R Z5760 u96 96),Z509,Z509⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7158,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2762 120),Z3859⟩,⟨⟨Z959,Z6368,Z959,Z959⟩,⟨Z1985,(R Z7491 u92 92),Z1985,Z1985⟩,(R u43 Z3005 43),Z4732⟩,⟨⟨Z1313,Z6725,Z1313,Z1313⟩,⟨(R u107 Z2234 107),(R Z7765 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3246,(R (R (R Z5106 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5130 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,Z6789,Z1342,Z1342⟩,⟨(R u107 Z2277 107),Z7796,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u120 Z3295 120)⟩,⟨⟨Z247,(R Z5383 u84 84),Z247,Z247⟩,⟨(R u22 Z1530 22),Z6967,(R u22 Z1530 22),(R u22 Z1530 22)⟩,(R u113 Z2551 113),Z3675⟩,⟨⟨Z606,Z6034,Z606,Z606⟩,⟨(R u107 Z1819 107),Z7406,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z6446,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2049,Z7557,Z2049,Z2049⟩,Z3075,(R (R Z4942 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5151 u14 14) u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,(R Z6839 u92 92),Z1382,Z1382⟩,⟨(R u109 Z2321 109),Z7850,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3413⟩,⟨⟨(R u72 Z380 72),(R Z5552 u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1580,Z7017,Z1580,Z1580⟩,(R u113 Z2616 113),Z3722⟩,⟨⟨(R Z773 u80 80),Z6088,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1875,(R Z7448 u92 92),Z1875,Z1875⟩,Z2959,(R (R (R Z4148 u14 14) u78 78) u93 93)⟩,⟨⟨Z1161,Z6588,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7611,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3134 109),(R (R (R Z5057 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5181 u14 14) u78 78),Z88,Z88⟩,⟨Z1418,Z6865,Z1418,Z1418⟩,(R (R Z2381 u78 78) u112 112),Z3506⟩,⟨⟨(R Z480 u14 14),Z5678,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1621 u93 93) u96 96),Z7086,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,(R u49 Z2682 49),Z3816⟩,⟨⟨Z883,(R Z6312 u92 92),Z883,Z883⟩,⟨Z1950,Z7468,Z1950,Z1950⟩,Z2986,(R (R Z4186 u14 14) u78 78)⟩,⟨⟨Z1284,Z6674,Z1284,Z1284⟩,⟨(R u43 Z2213 43),Z7703,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3206,(R (R (R (R Z5078 u14 14) u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5301,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1434,Z6937,Z1434,Z1434⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨(R u43 Z531 43),(R Z5787 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,(R Z7192 u92 92),Z1731,Z1731⟩,(R u120 Z2774 120),Z3864⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6409 u92 92),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1990,Z7497,Z1990,Z1990⟩,(R u107 Z3031 107),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z1317,Z6740,Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z7776,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3261,(R (R (R Z5112 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5136 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1353,Z6800,Z1353,Z1353⟩,⟨(R u45 Z2301 45),Z7816,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3318⟩,⟨⟨(R u72 Z286 72),(R Z5415 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96),(R Z6996 u92 92),(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96)⟩,(R u113 Z2555 113),Z3689⟩,⟨⟨(R Z615 u92 92),Z6050,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1837,Z7415,Z1837,Z1837⟩,(R u120 (R u88 Z2884 88) 120),Z4120⟩,⟨⟨(R u22 Z1100 22),(R Z6534 u92 92),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u48 Z2060 48),(R Z7591 u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z3099,(R Z4949 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5157 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1397,(R Z6847 u92 92),Z1397,Z1397⟩,(R u109 Z2325 109),Z3460⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5586 u87 87),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1584,Z7024,Z1584,Z1584⟩,Z2637,Z3759⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z6100,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1884,(R Z7452 u92 92),Z1884,Z1884⟩,Z2968,(R (R (R Z4152 u14 14) u78 78) u96 96)⟩,⟨⟨Z1165,Z6600,Z1165,Z1165⟩,⟨Z2155,Z7618,Z2155,Z2155⟩,(R u109 Z3145 109),(R (R (R Z5062 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5223 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1422,Z6873,Z1422,Z1422⟩,(R u48 (R u16 Z2450 16) 48),Z3553⟩,⟨⟨Z489,(R (R Z5714 u93 93) u96 96),Z489,Z489⟩,⟨(R u16 Z1628 16),(R Z7128 u92 92),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2714 113),Z3824⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6326,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1961,Z7476,Z1961,Z1961⟩,Z2990,(R (R Z4382 u87 87) u96 96)⟩,⟨⟨(R Z1305 u93 93),Z6692,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7735 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3210,(R (R (R Z5082 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5338 u84 84) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1477,Z6943,Z1477,Z1477⟩,Z2522,Z3619⟩,⟨⟨(R u107 Z548 107),Z5954,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1768,(R Z7238 u92 92),Z1768,Z1768⟩,(R Z2808 u56 56),Z3874⟩,⟨⟨Z992,Z6416,Z992,Z992⟩,⟨Z1994,(R Z7526 u92 92),Z1994,Z1994⟩,(R u107 Z3041 107),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨Z1321,Z6751,Z1321,Z1321⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7781,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z3265,(R (R (R Z5116 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1357 u92 92),Z6809,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7829,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3352⟩,⟨⟨(R Z323 u8 8),(R (R Z5522 u87 87) u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1572,Z7002,Z1572,Z1572⟩,Z2575,Z3707⟩,⟨⟨(R u45 Z634 45),Z6066,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1853,Z7420,Z1853,Z1853⟩,Z2893,(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨(R u22 Z1104 22),(R Z6556 u92 92),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u120 Z2081 120),Z7597,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3103 u92 92),(R Z4991 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5163 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1409 u92 92),Z6852,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u48 (R u45 Z2330 45) 48),Z3489⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5616 u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1588,Z7031,Z1588,Z1588⟩,(R Z2653 u56 56),Z3763⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,Z7456,Z1888,Z1888⟩,Z2973,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R Z1170 u24 24),Z6630,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2177,Z7623,Z2177,Z2177⟩,Z3180,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5247 u93 93),Z139,Z139⟩,⟨Z1426,Z6886,Z1426,Z1426⟩,(R u49 Z2493 49),Z3575⟩,⟨⟨Z505,(R Z5753 u96 96),Z505,Z505⟩,⟨Z1638,Z7141,Z1638,Z1638⟩,Z2731,Z3843⟩,⟨⟨Z936,Z6346,Z936,Z936⟩,⟨Z1975,Z7482,Z1975,Z1975⟩,Z2995,Z4592⟩,⟨⟨Z1309,Z6710,Z1309,Z1309⟩,⟨(R u107 Z2229 107),(R Z7739 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3235 u47 47),(R (R (R Z5102 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5353 u84 84) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1490,Z6953,Z1490,Z1490⟩,(R u49 Z2526 49),Z3635⟩,⟨⟨(R u107 Z557 107),Z5978,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1779,(R Z7253 u92 92),Z1779,Z1779⟩,(R u120 Z2818 120),Z3880⟩,⟨⟨Z999,Z6426,Z999,Z999⟩,⟨(R Z2017 u47 47),Z7533,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z3056,(R (R Z4918 u14 14) u78 78)⟩,⟨⟨Z1325,Z6779,Z1325,Z1325⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7786,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z3271,(R (R Z5120 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5127 u14 14) u78 78) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1339,Z6786,Z1339,Z1339⟩,⟨(R u107 Z2271 107),Z7792,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u48 Z3283 48)⟩,⟨⟨(R u65 Z237 65),(R (R Z5380 u84 84) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1524 22),Z6963,(R u22 Z1524 22),(R u22 Z1524 22)⟩,(R u49 Z2531 49),Z3671⟩,⟨⟨Z579,Z6010,Z579,Z579⟩,⟨(R u43 Z1789 43),(R Z7401 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 (R u88 Z2870 88) 120),Z3885⟩,⟨⟨Z1042,Z6438,Z1042,Z1042⟩,⟨Z2046,Z7545,Z2046,Z2046⟩,Z3070,Z4936⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5148 u14 14) u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1365,Z6814,Z1365,Z1365⟩,⟨(R u109 Z2317 109),Z7839,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3380⟩,⟨⟨(R u72 Z335 72),(R (R Z5548 u87 87) u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1577,Z7008,Z1577,Z1577⟩,(R u49 Z2591 49),Z3716⟩,⟨⟨(R u16 Z732 16),Z6078,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1863,(R Z7444 u92 92),Z1863,Z1863⟩,Z2946,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u22 Z1115 22),Z6580,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u120 (R u72 Z2094 72) 120),Z7602,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,(R u45 Z3117 45),(R Z5018 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5175 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1415,Z6858,Z1415,Z1415⟩,(R u109 Z2360 109),Z3500⟩,⟨⟨Z455,(R Z5669 u96 96),Z455,Z455⟩,⟨Z1617,Z7073,Z1617,Z1617⟩,(R u120 Z2666 120),Z3799⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),Z7461,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2983,(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1276,Z6658,Z1276,Z1276⟩,⟨Z2204,(R Z7695 u92 92),Z2204,Z2204⟩,Z3200,(R (R (R Z5075 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5269 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1431,Z6932,Z1431,Z1431⟩,(R u113 Z2507 113),Z3591⟩,⟨⟨(R Z510 u78 78),(R Z5765 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7159,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2763 120),Z3860⟩,⟨⟨Z960,Z6386,Z960,Z960⟩,⟨Z1986,Z7492,Z1986,Z1986⟩,(R u43 Z3009 43),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨Z1314,Z6726,Z1314,Z1314⟩,⟨(R u107 Z2235 107),Z7770,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3252,(R (R (R Z5107 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5131 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1350,Z6792,Z1350,Z1350⟩,⟨(R u107 Z2278 107),Z7797,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u22 Z266 22),(R Z5387 u84 84),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1532,Z6968,Z1532,Z1532⟩,(R u113 Z2552 113),Z3680⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6042,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u107 Z1827 107),Z7407,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 (R u88 Z2879 88) 120),(R Z4068 u87 87)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6448,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2050,Z7561,Z2050,Z2050⟩,Z3076,(R Z4943 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5154 u14 14) u78 78) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1383,(R Z6842 u92 92),Z1383,Z1383⟩,(R u109 Z2322 109),Z3415⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5559 u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1581,Z7021,Z1581,Z1581⟩,(R u113 Z2617 113),Z3737⟩,⟨⟨(R Z774 u80 80),Z6092,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1876,(R Z7449 u92 92),Z1876,Z1876⟩,Z2961,(R (R (R Z4149 u14 14) u78 78) u96 96)⟩,⟨⟨Z1162,Z6592,Z1162,Z1162⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7612,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3137 109),(R (R (R Z5059 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5190 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1419,Z6869,Z1419,Z1419⟩,(R u109 (R u107 Z2419 107) 109),Z3531⟩,⟨⟨Z483,Z5685,Z483,Z483⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z7091,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,(R u49 Z2694 49),Z3818⟩,⟨⟨(R u22 Z894 22),Z6314,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1955,Z7469,Z1955,Z1955⟩,Z2987,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨(R Z1301 u93 93),Z6676,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2214 43),Z7704,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3207,(R (R (R Z5079 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5310,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1436,Z6940,Z1436,Z1436⟩,(R u113 Z2516 113),Z3614⟩,⟨⟨(R u107 Z542 107),Z5794,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1742,Z7193,Z1742,Z1742⟩,(R Z2785 u86 86),Z3866⟩,⟨⟨(R Z986 u84 84),(R Z6410 u92 92),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1991,Z7521,Z1991,Z1991⟩,(R u107 Z3033 107),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z1318,Z6741,Z1318,Z1318⟩,⟨(R u107 Z2239 107),Z7777,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3262,(R (R (R Z5113 u14 14) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5138 u14 14) u78 78) u93 93) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1354 u92 92),Z6801,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2307 45),Z7819,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3320⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5416 u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z6997 u92 92),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,(R u113 Z2556 113),Z3690⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6058,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1838,Z7417,Z1838,Z1838⟩,(R u120 (R u88 Z2885 88) 120),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R u22 Z1101 22),(R Z6536 u92 92),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z7592 u92 92),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(R Z3100 u92 92),(R (R Z4968 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5158 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1404,Z6849,Z1404,Z1404⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5590,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1585,Z7026,Z1585,Z1585⟩,Z2648,Z3760⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z6118,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1885,Z7453,Z1885,Z1885⟩,Z2970,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z1167,Z6616,Z1167,Z1167⟩,⟨Z2169,Z7619,Z2169,Z2169⟩,Z3158,(R (R (R Z5063 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5224 u87 87) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1423,Z6874,Z1423,Z1423⟩,(R u48 (R u16 Z2455 16) 48),Z3566⟩,⟨⟨Z499,(R (R Z5715 u93 93) u96 96),Z499,Z499⟩,⟨(R u16 Z1631 16),Z7138,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2720 113),Z3825⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6334,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1962,Z7478,Z1962,Z1962⟩,Z2991,(R Z4410 u87 87)⟩,⟨⟨(R Z1306 u93 93),Z6694,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2226 107),(R Z7736 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3211,(R (R (R Z5085 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5339 u84 84) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1487,Z6945,Z1487,Z1487⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨(R u107 Z551 107),Z5956,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1770,Z7239,Z1770,Z1770⟩,(R Z2810 u56 56),Z3875⟩,⟨⟨Z993,Z6418,Z993,Z993⟩,⟨Z1995,(R Z7527 u92 92),Z1995,Z1995⟩,(R u107 Z3042 107),(R (R Z4913 u14 14) u78 78)⟩,⟨⟨Z1322,Z6755,Z1322,Z1322⟩,⟨(R u43 Z2244 43),Z7782,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u48 Z3267 48),(R (R (R Z5117 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1359 u92 92),Z6810,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2313 109),Z7831,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5532 u87 87) u93 93) u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1573,Z7003,Z1573,Z1573⟩,(R u49 Z2576 49),Z3708⟩,⟨⟨(R u109 Z657 109),Z6068,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,Z7422,Z1856,Z1856⟩,(R u49 Z2902 49),(R (R (R Z4134 u14 14) u78 78) u87 87)⟩,⟨⟨(R u22 Z1105 22),(R Z6566 u92 92),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u72 Z2082 72),Z7598,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z3104 u92 92),(R Z4992 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5164 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1410 u92 92),Z6853,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u48 (R u45 Z2331 45) 48),Z3493⟩,⟨⟨(R u1 Z414 1),Z5622,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1589,Z7033,Z1589,Z1589⟩,(R Z2654 u56 56),Z3764⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6204,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,Z7457,Z1889,Z1889⟩,Z2975,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),Z6634,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2178,Z7626,Z2178,Z2178⟩,Z3181,(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5248 u96 96),Z141,Z141⟩,⟨Z1427,Z6888,Z1427,Z1427⟩,(R u49 Z2496 49),Z3578⟩,⟨⟨(R Z506 u78 78),(R Z5754 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u16 Z1641 16),Z7142,(R u16 Z1641 16),(R u16 Z1641 16)⟩,Z2734,Z3847⟩,⟨⟨Z941,Z6348,Z941,Z941⟩,⟨Z1976,Z7483,Z1976,Z1976⟩,Z2997,Z4596⟩,⟨⟨Z1310,Z6716,Z1310,Z1310⟩,⟨(R u107 Z2230 107),(R Z7740 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3236 u47 47),(R (R (R Z5103 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5360 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1519,Z6954,Z1519,Z1519⟩,(R u49 Z2527 49),Z3639⟩,⟨⟨(R u107 Z558 107),Z5994,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1780,(R Z7255 u92 92),Z1780,Z1780⟩,(R u120 Z2819 120),Z3881⟩,⟨⟨Z1003,Z6428,Z1003,Z1003⟩,⟨(R Z2018 u47 47),Z7534,(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z3063,(R (R Z4919 u14 14) u78 78)⟩,⟨⟨Z1326,Z6780,Z1326,Z1326⟩,⟨(R u48 (R u43 Z2248 43) 48),Z7787,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,(R u48 Z3274 48),(R (R Z5121 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19639 ok19639)
