import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 1153052362060709992) (lf 57349)) (node (lf 10551960965571011592206) (lf 14228676692) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55530505183301) (lf 1080973869248479284) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321749) (lf 6789068428839538032652) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205143287027277830) (lf 3195179) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 10200776728) (lf 12416491657) (lf 12416491657)) (node (lf 15772262603) (lf 12885884992) (lf 15772262603) (lf 15772262603)) (node (lf 6778560549) (lf 936826793187737614) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 3490145) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 105557411659804) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 950352989393338382) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 828760198708920370) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 116558434312338) (lf 100066497314844) (lf 116558434312338) (lf 116558434312338)) (node (lf 11511308769138242404404) (lf 9371765731446508404766) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778311) (lf 97862105415730) (lf 778311) (lf 778311)) (node (lf 1990771) (lf 6789203553321033809962) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 123705863954577) (lf 1008885487810871312) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670170696942895236) (lf 1080980466318344244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 6789140486433576091660) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3178813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550758539) (lf 83570937200664) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 8855365009061525962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 6272631656766815633428) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3342701) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639475) (lf 12482723868) (lf 3825639475) (lf 3825639475)) (node (lf 123709085573321) (lf 10738098224) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 1044942876427747396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159251) (lf 94562496708652) (lf 12282159251) (lf 12282159251)) (node (lf 137451504287898) (lf 123155906297886) (lf 137451504287898) (lf 137451504287898)) (node (lf 2023623) (lf 6272523563778688778248) (lf 2023623) (lf 2023623)) (node (lf 16443654372) (lf 114354578505776) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 864770297587728400) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9371783759039157452854) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397715736690848) (lf 76969975087116) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 15944059559941) (lf 3408201) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416781) (lf 105563317338136) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282196226605860044872) (lf 1098959680723877908) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 114909770817673) (lf 3506553) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171285) (lf 13825064988) (lf 7852171285) (lf 7852171285)) (node (lf 8265082710607389065360) (lf 1062972118612672548) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773452495) (lf 1153014974101405732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954929289) (lf 10939727924) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423169371576303644) (lf 113261241024556) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 14564368585) (lf 7674584199774221926408) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393785) (lf 140753863868464) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9597689991) (lf 9597689991)) (node (lf 1324114368157466630) (lf 113259361976336) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455598217) (lf 9371810782835944980538) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 1071933684510605324) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3391829) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419471) (lf 86864908501020) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 1004417075240370184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 765702107344224292) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277846) (lf 837756396002246686) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 102762089264516544363790356) (lf 1098994318964588586) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 8707800041680603316260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946378259) (lf 1008911880586788928) (lf 1946378259) (lf 1946378259)) (node (lf 4362543153) (lf 1080963973643681844) (lf 4362543153) (lf 4362543153)) (node (lf 104576584825608356753915930) (lf 1153029265873731592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 1153055657374416952) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 155659) (lf 141303419248833) (lf 155659) (lf 155659)) (node (lf 86441664369572064459407374) (lf 983107) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 927853678659469364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820701) (lf 738678309214519308) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778631) (lf 3211569) (lf 10268778631) (lf 10268778631)) (node (lf 101166211170440) (lf 711652312061558808) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634004080183119200394) (lf 8855355999663247949896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241445) (lf 9002947934765865107470) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706443) (lf 3195235) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319406406334308386) (lf 116553870114844) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395921) (lf 1098994317085540366) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 882806692772347960) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 109955994902556) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 7379562407478526738462) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038938879508502) (lf 1098994319904112696) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 1153022671085568042) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 6346391609265000529936) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912811079) (lf 123153356161076) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457348696) (lf 8781388846397831544844) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885804043) (lf 3375425) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131685) (lf 7379517368183718068248) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927463) (lf 8707601874500905631764) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389073414974177288) (lf 3441009) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557187621) (lf 105561169854492) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573265) (lf 10738098238) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 1098992669026058320) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6715326495144419672198) (lf 918828892922937388) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362559541) (lf 819749693805723692) (lf 4362559541) (lf 4362559541)) (node (lf 1777753) (lf 6051171642093026263048) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 17180377136) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1080943082922737680) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 109963377180726) (lf 57729259986953) (lf 57729259986953)) (node (lf 942183) (lf 1062926485121531916) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 113259898847256) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 1144030862041350228) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638257865) (lf 1153019371074240532) (lf 15638257865) (lf 15638257865))) (node (node (lf 936836693155233932) (lf 3416479) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772796967) (lf 1144030862041055260) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609772716176) (lf 116009617195046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372026984762366017742) (lf 1044925280483147812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094446217) (lf 548916) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 1080958476622889004) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 7674611221371986198536) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164280) (lf 1153022671622438962) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 13355835527) (lf 13355835527)) (node (lf 1892519) (lf 131951059927056) (lf 1892519) (lf 1892519)) (node (lf 7969930299079227113608) (lf 116560715481146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990819) (lf 1153035863212032012) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130853293572238) (lf 954849988058529820) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092016033906830) (lf 87970326142988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 1044925284241702948) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496389) (lf 878296495538143256) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515577) (lf 954849988058710046) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 116011630624816) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 1153055656032239652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595979) (lf 12885450816) (lf 2080595979) (lf 2080595979)) (node (lf 17181450424) (lf 918836583665713204) (lf 17181450424) (lf 17181450424)) (node (lf 1810587) (lf 9002947931467330224136) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 1044949469739221054) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 1204357) (lf 1204357)) (node (lf 999887088878043286) (lf 6715299469142098378768) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 112713432342661) (lf 13690830900) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832804045) (lf 936836692819181580) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731907717) (lf 3227955) (lf 9731907717) (lf 9731907717)) (node (lf 127555698196616) (lf 837753097467363352) (lf 127555698196616) (lf 127555698196616)) (node (lf 44535388872717) (lf 113263120072776) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 87970862841876) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600770206283894702214) (lf 3342691) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 426012) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843385361) (lf 950360686377500692) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218402152620) (lf 1071957877122252856) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080563219) (lf 123156241842204) (lf 2080563219) (lf 2080563219)) (node (lf 4228341803) (lf 105563719991326) (lf 4228341803) (lf 4228341803)) (node (lf 2023641) (lf 140751649931332) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 1153051258388316202) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079192) (lf 774698304234946576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 1144046255204073524) (lf 13893181639) (lf 13893181639)) (node (lf 141302345474209) (lf 765688905688498188) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 819738703118647320) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 954876378753957966) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 765693303735009300) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417992845) (lf 3195253) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825639461) (lf 1008916274136809500) (lf 3825639461) (lf 3825639461)) (node (lf 114912724066449) (lf 134154579869812) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 1099008062188847212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330428896601853558792) (lf 13087637548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959857181) (lf 11543150636) (lf 3959857181) (lf 3959857181)) (node (lf 5973385241) (lf 7674512142180183867400) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 1098992666072973360) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7231862348606289805445) (lf 3473689) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 7527091316375616405520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 9371900852629469298742) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 6789203536828359393292) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3359055) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119165653132) (lf 116558433779736) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644900102929432590) (lf 139653010145376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145161) (lf 1153022669609173012) (lf 16175145161) (lf 16175145161))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 131949449314332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679955) (lf 950357389318963242) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 140748494602276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6789122479188201341064) (lf 864791194952532022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705591) (lf 139649520484396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 7674647250169005228040) (lf 1007709) (lf 1007709)) (node (lf 13872496542763149099064) (lf 936849882932035640) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13745036271623) (lf 3260709) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503646887) (lf 83566373601304) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443753096) (lf 139650460008506) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852597349) (lf 666610813397794830) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3359067) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446957) (lf 1144001175226662940) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 950352989259120652) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 828755800662409258) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 900827138058944536) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558553) (lf 10603626526) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 129756532932656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 93462649503786) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550660251) (lf 927851487487967304) (lf 12550660251) (lf 12550660251)) (node (lf 140750441873568) (lf 12482723892) (lf 140750441873568) (lf 140750441873568)) (node (lf 1728715) (lf 6789041407241773760524) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 8707908145663846449220) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 819734300642738192) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 113257751363636) (lf 117111747289221) (lf 117111747289221)) (node (lf 778271) (lf 1098966279404814348) (lf 778271) (lf 778271))) (node (node (lf 10268844169) (lf 3506487) (lf 10268844169) (lf 10268844169)) (node (lf 12550774955) (lf 927825091356950552) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 131954818023496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 1062937482922655764) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3178861) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089973376620322978) (lf 100063611633692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 140751649538068) (lf 114912858317001) (lf 114912858317001)) (node (lf 1080994217999302828) (lf 127554087092286) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671562903) (lf 107212987334686) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 113260301500446) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 140753327775852) (lf 1728663) (lf 1728663)) (node (lf 66528306045013) (lf 1044936275599491120) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 94567664025616) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 7084387493895012302902) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397716005191888) (lf 8707628891700623392780) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 7527109335172172431384) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 131955220676686) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908841) (lf 801722100888240148) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817679) (lf 3408249) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864357) (lf 13690830876) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 116009482977316) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 7674611236765148987428) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560988168) (lf 102265520603188) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362444829) (lf 109962706092076) (lf 4362444829) (lf 4362444829)) (node (lf 8120901705) (lf 140748226887688) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 140753058463792) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 4764803079) (lf 4764803079)) (node (lf 1026915284114751620) (lf 105562780467216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 12214796342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3490127) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 131951596797976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 116009215262728) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 1153035863748902932) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 107212047613968) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 17046683676) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 950373881993625642) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 8707691955289546227748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822190145161576584) (lf 12483584058) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 918834384642424884) (lf 1581121) (lf 1581121)) (node (lf 679963) (lf 936823494652968968) (lf 679963) (lf 679963)) (node (lf 8523833403) (lf 8707800052675719594040) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9739988966106397196292) (lf 3211559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 954846689523630104) (lf 15637733541) (lf 15637733541)) (node (lf 5167996939) (lf 8265096213702441074752) (lf 5167996939) (lf 5167996939)) (node (lf 7315693637) (lf 738668407435853838) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 1369155863667154988) (lf 94566053412892) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 44535523123217) (lf 1062965519932293132) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148749317144620) (lf 114359947362352) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117108257235091) (lf 10201096216) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023605) (lf 7822239229252087496734) (lf 66524816023605) (lf 66524816023605)) (node (lf 974937) (lf 17180549168) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 1062942977795948586) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15944730714125) (lf 13691805772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 918844280247222324) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 6051198665889813790732) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 9003074071839315427408) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 90119) (lf 141304358904033) (lf 1153055660595642472) (lf 90119)) (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 42336097181701) (lf 109959216431156) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510321741) (lf 7231790286609372577804) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143287027277828) (lf 3244331) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637880997) (lf 1143997876691763224) (lf 15637880997) (lf 15637880997)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 15906709733) (lf 1062927584633159694) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 109955995041820) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843418185) (lf 950360685974847502) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 1098976176351641650) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954846693886673028) (lf 107214597963804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526455) (lf 7084387480700872769566) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 950373882933149752) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 9002812842170206535722) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 79172890492944) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 116556286296116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3244349) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 10200973336) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 113263388508236) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927719) (lf 738671705970737172) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3162479) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 900825483422728220) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595529) (lf 14161281072) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438324303) (lf 1098986071956291652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 107213926858796) (lf 10671546503) (lf 10671546503)) (node (lf 137451504222362) (lf 131951999451166) (lf 137451504222362) (lf 137451504222362)) (node (lf 1630359) (lf 630578717843881992) (lf 1630359) (lf 1630359)) (node (lf 16443654356) (lf 127550328651824) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 918813493921480720) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 864791192066850870) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 882782497342357516) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3424585) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020201997) (lf 7822320290746845429784) (lf 3020201997) (lf 3020201997)) (node (lf 8707854107422429315212) (lf 1080980466855444564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196226605860028488) (lf 140747420860436) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 720655664502898824) (lf 3539321) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987297813) (lf 1080980466318344220) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 140751649669156) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 828752495148138532) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715631349911) (lf 13087211572) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244535) (lf 954857687056285740) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 8707601867903835865096) (lf 14564368537) (lf 14564368537)) (node (lf 66528440295481) (lf 828760192132251698) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 116557896908816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 140746884104204) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040386703) (lf 819741997224149020) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 1098994316682887176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 90170691289124) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496403) (lf 900827137522073616) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076626847213796245654) (lf 900806791724957726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 140751649718314) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 9002947946860493013028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946378251) (lf 105564055994432) (lf 1946378251) (lf 1946378251)) (node (lf 1441187619047669808) (lf 100063611633716) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810643) (lf 8560226073697495678984) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 936856480001851454) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304291786976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 1597560) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943859833552900) (lf 1008918473160097844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241755165) (lf 765699906978791436) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370119) (lf 3244337) (lf 110511187370119) (lf 110511187370119)) (node (lf 127555698213028) (lf 86871619387416) (lf 127555698213028) (lf 127555698213028)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 16443613413) (lf 738678309751390228) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3228003) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 123151745187868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 116009215361044) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 936849888300892216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080579607) (lf 109964249595932) (lf 2080579607) (lf 2080579607)) (node (lf 105565532897432) (lf 7527136360068471586846) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777875) (lf 140751649833016) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 1062942977796063274) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 711647909451644944) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528711) (lf 15033172020) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457348688) (lf 9002749775282748817420) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3408193) (lf 9597722763) (lf 9597722763)) (node (lf 3288703019) (lf 7822239225953552613400) (lf 3288703019) (lf 3288703019)) (node (lf 114912724033677) (lf 131955086458956) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 9002749779680795328532) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 3457393) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3557187605) (lf 12885426204) (lf 3557187605) (lf 3557187605)) (node (lf 132505178595473) (lf 116011631378500) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 140751448309840) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253401) (lf 11543085091) (lf 1253401) (lf 1253401)) (node (lf 4362559533) (lf 837764092583641132) (lf 4362559533) (lf 4362559533)) (node (lf 6510288981) (lf 639585917098639368) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 936856480001851440) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 79172890689552) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874309) (lf 112162400469046) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 1071933684510490636) (lf 942187) (lf 942187))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 8265096191712208519192) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 139652204838996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388489) (lf 7674674278363839266836) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 936836693155233928) (lf 3359103) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 34638441930791) (lf 1080987063388209180) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 950360687585460262) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1062939679261065252) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 1597492) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 131952938975276) (lf 69823350956087) (lf 69823350956087)) (node (lf 778333) (lf 882780298319101960) (lf 778333) (lf 778333)) (node (lf 13872496543863466033208) (lf 1153035865762168882) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 9664659472) (lf 12282290311) (lf 12282290311)) (node (lf 8560226109437932765320) (lf 123157785346106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1597603) (lf 9003074034455920082956) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 15973302414) (lf 1008893184392282140) (lf 15973302414) (lf 15973302414)) (node (lf 1712209) (lf 116009215295500) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 1062939682751217700) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004497941) (lf 107212584681496) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 1008893184392462366) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 116012436029488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 882796790993633318) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3959676955) (lf 13087801408) (lf 3959676955) (lf 3959676955)) (node (lf 140750441873568) (lf 927843783054671924) (lf 140750441873568) (lf 140750441873568)) (node (lf 1827019) (lf 1153035862943596552) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 1071971067906097214) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335429) (lf 1157564758318907584) (lf 1335429) (lf 1335429)) (node (lf 999887088878043278) (lf 83572547584016) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 125908377215173) (lf 1144026463994478644) (lf 125908377215173) (lf 125908377215173)) (node (lf 794719) (lf 1044923083876270092) (lf 794719) (lf 794719))) (node (node (lf 10268778629) (lf 3277107) (lf 10268778629) (lf 10268778629)) (node (lf 10994520700901422022666) (lf 864774695634239512) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547813) (lf 882793497827508244) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 139646432870428) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192721) (lf 1044951121959649300) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 1098979474886524984) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080563207) (lf 1335324) (lf 2080563207) (lf 2080563207)) (node (lf 8254906427) (lf 9371810767442782191646) (lf 8254906427) (lf 8254906427)) (node (lf 1777815) (lf 1099005866588143720) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 828760191729549360) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079184) (lf 7527046280379342618640) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 983092) (lf 15503794375) (lf 15503794375)) (node (lf 123709622460577) (lf 6789167508031340363788) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 3020251149) (lf 100065759117336) (lf 3020251149) (lf 3020251149)) (node (lf 130306960629957) (lf 116562057658446) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 6567806583544469602324) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 3277173) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639445) (lf 109959216431132) (lf 3825639445) (lf 3825639445)) (node (lf 132506252353741) (lf 17181179987) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 140753327358060) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573011789929414664) (lf 100066497314868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959791645) (lf 100067101294636) (lf 3959791645) (lf 3959791645)) (node (lf 6510288969) (lf 1153002877594271752) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 140751447654448) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 100065222246416) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877828) (lf 123157516910646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 9002812825677532119052) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3408207) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983303844) (lf 9371900836136794882072) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644899552838074382) (lf 16107110512) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080992019110461640) (lf 140747420975124) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 16107044892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 950360687853895722) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 6789203550022498926628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969714099905612644488) (lf 900827140072210486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705567) (lf 837769590141796404) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 828737102388068360) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 140749836894264) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13745036271621) (lf 3309861) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875298439) (lf 819738698689249304) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 828750301896310798) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3391835) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695672337) (lf 94561490010140) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 116007872364556) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722712141) (lf 1062942981286101034) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46732801187861) (lf 918841536568459288) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 1144001175226843166) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 129757338239024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 882798990016774186) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550627475) (lf 13423370312) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 918839882200645684) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 7674485122781442850828) (lf 2056403) (lf 2056403)) (node (lf 141304358985975) (lf 1153049061109858372) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 837748699420655632) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172896167502018) (lf 13825065012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 140748226920460) (lf 1843423) (lf 1843423))) (node (node (lf 110511187435657) (lf 3522871) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 954846689523826712) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 13422755912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944167) (lf 1071944682177413140) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3195245) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 12214255644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 116009483894820) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 134151156957246) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 864780749256523806) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 8855392005370522796062) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 140753864646772) (lf 1827015) (lf 1827015)) (node (lf 66528305913909) (lf 1062950674377408560) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630814725) (lf 3326221) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 9371720687753653223440) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 7822257256844736544822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8302034753247350751392) (lf 9002776796880513089548) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416805) (lf 102264782405656) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 13825409102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 828743699055116308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 88520417976457) (lf 3424633) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 1144026463994478620) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 122606552743972) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773485263) (lf 8560054952304818077732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330573028832560971784) (lf 105564055535668) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3557138461) (lf 8855355984270085161004) (lf 3557138461) (lf 3557138461)) (node (lf 5973286937) (lf 6272631650169745866760) (lf 5973286937) (lf 5973286937)) (node (lf 17114783927) (lf 1099008059235991600) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 139650191573046) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 9002839847275296391180) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3539279) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983254668) (lf 10201530392) (lf 129753983254668) (lf 129753983254668)) (node (lf 113813078204559) (lf 950352988990685192) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960491) (lf 8707908119275567382548) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 878296495001272336) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 8855211861385427648542) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1044951123436044330) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 9002839860469435924516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969822190145161560200) (lf 13087752250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592313) (lf 927841584031383604) (lf 4362592313) (lf 4362592313)) (node (lf 1007691) (lf 1044909887320473608) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 1153035866164822072) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 1008889885857382424) (lf 12416508041) (lf 12416508041)) (node (lf 7181295691) (lf 116561118134336) (lf 7181295691) (lf 7181295691)) (node (lf 7315693605) (lf 7674584203072756809742) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3408225) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369155862660481040) (lf 11543085084) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 62128917192783) (lf 1098994316951322636) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 129753110380592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279119897) (lf 8264961087021922041886) (lf 66524279119897) (lf 66524279119897)) (node (lf 729111) (lf 17181597744) (lf 729111) (lf 729111)) (node (lf 1153054011731837136) (lf 1071950177184907306) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1946329101) (lf 13825761358) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 927851479636181044) (lf 1663171) (lf 1663171)) (node (lf 2056347) (lf 6272559594774731063308) (lf 2056347) (lf 2056347)) (node (lf 1153061709118619870) (lf 1153052360450097232) (lf 1153061709118619870) (lf 1153061709118619870)))))) (node (node (node (node (node (lf 155655) (lf 141304358904001) (lf 1153055660864077932) (lf 155655)) (node (lf 10551960982613777399822) (lf 16107724912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 13422362676) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510321693) (lf 8707529812508821061644) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637717129) (lf 711652307498156056) (lf 15637717129) (lf 15637717129)) (node (lf 15772278987) (lf 7600977402648716738632) (lf 15772278987) (lf 15772278987)) (node (lf 16443580645) (lf 7674674275065304383502) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892722831) (lf 3539297) (lf 13892722831) (lf 13892722831)) (node (lf 63225610018867) (lf 112155286732828) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535388905489) (lf 1004403881503293454) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 140749435043890) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558232961156) (lf 105564055535644) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719513) (lf 102265185058846) (lf 106115288719513) (lf 106115288719513)) (node (lf 581655) (lf 1044951124375568440) (lf 581655) (lf 581655)) (node (lf 7986896947) (lf 8707691958588081111082) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 9663905808) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 14227767348) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 8560027917512914272268) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3211583) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 1143997876691959832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798631) (lf 6567779561946705330196) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398541) (lf 3285391) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 918839882200645660) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858284177) (lf 14966587440) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438291535) (lf 140750643003460) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 878301994438541356) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 10604183582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 630578718783406088) (lf 2023575) (lf 2023575)) (node (lf 134706416615636) (lf 129749620342832) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 927820693310439440) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 105565330604086) (lf 57729796874311) (lf 57729796874311)) (node (lf 876645) (lf 936825693676109836) (lf 876645) (lf 876645))) (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315234853) (lf 109961363914776) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898083468) (lf 131955623329876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404873) (lf 6789203541226405904404) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 116556286296092) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 140752454975524) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 882795691481890852) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520954912905) (lf 426019) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244511) (lf 116559775957036) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 7674593206973476683784) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 8707691962986127622194) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 13355786375) (lf 13355786375)) (node (lf 1499303) (lf 1008885489422041104) (lf 1499303) (lf 1499303)) (node (lf 128106595131529) (lf 112162668904506) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925283) (lf 8707745985290935238668) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3473749) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11409866894) (lf 864777994168942620) (lf 11409866894) (lf 11409866894)) (node (lf 8781650092566125297806) (lf 140751649439752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 801730904363253796) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 918841536031588368) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986675685179542) (lf 918821190502875166) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 102762974708232082422267924) (lf 116010422517808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488242360368) (lf 1153035864822644772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3959660571) (lf 12885426211) (lf 3959660571) (lf 3959660571)) (node (lf 141300197695649) (lf 12214255668) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810635) (lf 8707800026287440527368) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 1044942872669356094) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1106053) (lf 141304291786944) (lf 1106053) (lf 1106053)) (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747322053) (lf 1080976068271767604) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 87970325856268) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004103) (lf 3162419) (lf 13490004103) (lf 13490004103)) (node (lf 127554490237064) (lf 94568200896536) (lf 127554490237064) (lf 127554490237064)) (node (lf 42336231399437) (lf 8265069196502723313736) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 87970862727188) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3260771) (lf 13892706439) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 131948911951900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192777) (lf 950352989795991572) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 1044936279357980728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910023) (lf 112163272884252) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 7822284265248361283614) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 1044951125180874820) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 8707908131370195288106) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 6715326490739862650896) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6912860231) (lf 1144037459110920244) (lf 6912860231) (lf 6912860231)) (node (lf 1585320401457315920) (lf 1153011673955860492) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10403029131) (lf 3440961) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 8264961083723387158552) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 13691191372) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 1153011674492731412) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 3482023) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852171315) (lf 1144019866924613660) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556937) (lf 127557510103144) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 1099005863165591656) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759301641) (lf 11544059948) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362559517) (lf 1080958476085526572) (lf 4362559517) (lf 4362559517)) (node (lf 5973385289) (lf 639585918038163464) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 1062957271447273520) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 9664102416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 113261912113206) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 1098955282677366796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136196747268) (lf 3457357) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 8855392002071987912728) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 131956428636256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145189) (lf 8707691946493453205524) (lf 16175145189) (lf 16175145189))) (node (node (lf 936836693155217544) (lf 3383707) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 34638307680295) (lf 123153356161052) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 116009885630506) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 1071946878650023972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307817394313) (lf 139648916504628) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 11543707692) (lf 69823350956063) (lf 69823350956063)) (node (lf 761939) (lf 936823494652854280) (lf 761939) (lf 761939)) (node (lf 113643491687329514818043960) (lf 1153055656971763762) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 139647641436176) (lf 15503646887) (lf 15503646887)) (node (lf 8560262138234951729288) (lf 131953878499386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 1153051256375050252) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3424599) (lf 17043571204107) (lf 17043571204107)) (node (lf 15973269646) (lf 86869471903772) (lf 15973269646) (lf 15973269646)) (node (lf 44535523156041) (lf 950349690724188172) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 1098968479770247204) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 1080950779504132126) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 122609505796144) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 936839987327385638) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579283) (lf 1144019869408149568) (lf 10671579283) (lf 10671579283)) (node (lf 17181450400) (lf 1080966172666970164) (lf 17181450400) (lf 17181450400)) (node (lf 2056415) (lf 1153055654153191432) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 140751447654462) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597573) (lf 141303352131776) (lf 1597573) (lf 1597573)) (node (lf 999887088878010510) (lf 711647907975233552) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 117111478853765) (lf 1008919572671742004) (lf 117111478853765) (lf 117111478853765)) (node (lf 778319) (lf 1062937482385784844) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3359031) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736881380184383522) (lf 900803493190074392) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 8855446071655795523656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15369543845) (lf 936836693356052500) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3211625) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213598867) (lf 864791188308672540) (lf 133603213598867) (lf 133603213598867)) (node (lf 101553901350691461298454544) (lf 1062965520469164052) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080994218401956012) (lf 140749837697080) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3691241495) (lf 1597468) (lf 3691241495) (lf 3691241495)) (node (lf 3959840811) (lf 109961766567966) (lf 3959840811) (lf 3959840811)) (node (lf 1728711) (lf 140753059340392) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 1098976173398310960) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453030032) (lf 8855211853688846254096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 139646433427508) (lf 13490512007) (lf 13490512007)) (node (lf 141302345441441) (lf 7231889365801174908940) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 9371765728147973521432) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 6789167512429386874900) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992841) (lf 3252619) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852204085) (lf 13422362652) (lf 7852204085) (lf 7852204085)) (node (lf 123709085556881) (lf 950352990869733412) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735759) (lf 140753864228980) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573028832560988180) (lf 100060054863924) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362510381) (lf 102266124582956) (lf 4362510381) (lf 4362510381)) (node (lf 8120967257) (lf 936836692550746120) (lf 8120967257) (lf 8120967257)) (node (lf 17114783987) (lf 1062977062656868400) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 1006706695) (lf 1006706695)) (node (lf 15369347237) (lf 7084387473004291375120) (lf 15369347237) (lf 15369347237)) (node (lf 99135164195684672269221896) (lf 9371954895824997842998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 828739301411323916) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3440975) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 1008889887468552216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967755) (lf 17046683768) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 8781587009179482718228) (lf 1925227) (lf 1925227))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 983068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728707) (lf 116009885745194) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 9002812838871671652388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7969822190145161576596) (lf 12215148598) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672799) (lf 864791188308672564) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 7674674271766769500168) (lf 680011) (lf 680011)) (node (lf 8523833459) (lf 7674728341350577111096) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40133852209157) (lf 3326245) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508069) (lf 864774695634042904) (lf 12416508069) (lf 12416508069)) (node (lf 5302231115) (lf 112163071557696) (lf 5302231115) (lf 5302231115)) (node (lf 7047258149) (lf 1044923084010487822) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3490139) (lf 43432789794823) (lf 43432789794823)) (node (lf 62126769446929) (lf 864785690750451740) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 122604942131212) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 101165807632432) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 83417800140907063963435012) (lf 954870333587488792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 6863008537417445982238) (lf 66524279136281) (lf 66524279136281)) (node (lf 778329) (lf 130856044576816) (lf 778329) (lf 778329)) (node (lf 141303419314385) (lf 936842186350526506) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550627467) (lf 927853686511222860) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 105561169854516) (lf 581699) (lf 581699)) (node (lf 1728667) (lf 9002650696090946486284) (lf 1728667) (lf 1728667)) (node (lf 141304358985967) (lf 9003056057440805912656) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 123705863954585) (lf 864770297587531792) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 1144027563506122804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 6272631652368769122316) (lf 1827023) (lf 1827023))) (node (node (lf 13490069641) (lf 3211577) (lf 13490069641) (lf 13490069641)) (node (lf 102815948431499) (lf 1008889885857579032) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114897932) (lf 139651399532616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986815079) (lf 1098966279941685268) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376418857106) (lf 1144014369366392860) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595533) (lf 122606553661476) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856929871) (lf 17181179966) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282175639) (lf 10940039198) (lf 12282175639) (lf 12282175639)) (node (lf 102816283967642) (lf 116558836432926) (lf 102816283967642) (lf 102816283967642)) (node (lf 2023647) (lf 5239505895649074839560) (lf 2023647) (lf 2023647)) (node (lf 13724904574675183108148) (lf 1098979471933243440) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 819734300642934800) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 8264979114614571089974) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191840) (lf 1153014972490792972) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702989) (lf 7822284261949826400280) (lf 3288702989) (lf 3288702989)) (node (lf 8117504253868195217548) (lf 139651802185806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860044900) (lf 936830091722620948) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 114908697043081) (lf 3449251) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557072917) (lf 954876376337989660) (lf 3557072917) (lf 3557072917)) (node (lf 132505178546321) (lf 1004417077119418404) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718443) (lf 8707628904894762926116) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520954929301) (lf 112163272884276) (lf 88520954929301) (lf 88520954929301)) (node (lf 11658630516849915559964) (lf 112161729380396) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 8120901657) (lf 738665108900970504) (lf 8120901657) (lf 8120901657)) (node (lf 16577781943) (lf 140753326932016) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 4764852231) (lf 4764852231)) (node (lf 1324087979878400006) (lf 109960827043856) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912455614601) (lf 7379562422871689527354) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 936825693676224524) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3293521) (lf 112711552835717) (lf 112711552835717)) (node (lf 11476983951) (lf 1143997876692516888) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 74772361232392) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 1153052356423565332) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 107212047810576) (lf 12013756563) (lf 12013756563)) (node (lf 828762948696850582) (lf 94568603549726) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327135043605) (lf 1062965521945559082) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 1153022670682914852) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 954863182198259764) (lf 4362592305) (lf 4362592305)) (node (lf 614427) (lf 1098953083654225928) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 8707908139066776682552) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205138888510980100) (lf 3326247) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 1080947480969052184) (lf 15637880999) (lf 15637880999)) (node (lf 5302214667) (lf 123158187999296) (lf 5302214667) (lf 5302214667)) (node (lf 7852564549) (lf 828740400520232974) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956871) (lf 3440993) (lf 9731956871) (lf 9731956871)) (node (lf 1369155863667154960) (lf 100059182432284) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750412305) (lf 140751649472524) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429720636300764741676) (lf 134151156957232) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83572884127876) (lf 10939170844) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 819742001653530654) (lf 66524816023577) (lf 66524816023577)) (node (lf 680007) (lf 17181696048) (lf 680007) (lf 680007)) (node (lf 1153054011731804368) (lf 1098971775351783466) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 954873077803057204) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 666609713886167052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153061709118554334) (lf 1153055658985029712) (lf 1153061709118554334) (lf 1153061709118554334)))))) (node (node (node (node (node (lf 548871) (lf 141304358772929) (lf 1153055660998295662) (lf 548871)) (node (lf 10551960982613777367054) (lf 983075) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 1144024264971190324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820749) (lf 9002677717688710758412) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907719) (lf 3178801) (lf 9731907719) (lf 9731907719)) (node (lf 15637880969) (lf 6715326495137909162008) (lf 15637880969) (lf 15637880969)) (node (lf 13893197963) (lf 8265060189303468556360) (lf 13893197963) (lf 13893197963)) (node (lf 15638241477) (lf 1153022669206519822) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3162467) (lf 10671480971) (lf 10671480971)) (node (lf 92484965266054652776169490) (lf 113254932578332) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192781) (lf 936826793389326350) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 101165807681592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 116558434312324) (lf 107215269134364) (lf 116558434312324) (lf 116558434312324)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 1062965522885083192) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 9002839863767970807850) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 1143993478645252112) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 1144030862041055284) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 8707601870102859120652) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 7084369463003828371480) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 8855446073854818779212) (lf 130305886871693) (lf 130305886871693)) (node (lf 6912794663) (lf 6789140490831622602772) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398537) (lf 3375473) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864371) (lf 954868679756480540) (lf 64325255864371) (lf 64325255864371)) (node (lf 132506252353743) (lf 101165807853624) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573222) (lf 1044949473497514064) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12282159239) (lf 900827139401121836) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 139648580960286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 7674476113383164837896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443539668) (lf 134148203724848) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1008885487811067920) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9371810780636921724982) (lf 44535120453641) (lf 44535120453641)) (node (lf 876647) (lf 1044912086343614476) (lf 876647) (lf 876647))) (node (node (lf 42334217707533) (lf 3375437) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234829) (lf 112160387203096) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 14228062292) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 9002812830075578630164) (lf 16175145191) (lf 16175145191))) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638441930803) (lf 14227767324) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906933904) (lf 950352991003951142) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 936838887815643172) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715631349909) (lf 1335348) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956091) (lf 123156845821996) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272217) (lf 765686706665242632) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164312) (lf 9002839868166017318962) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 11208351879) (lf 11208351879)) (node (lf 1368199) (lf 123154966773776) (lf 1368199) (lf 1368199)) (node (lf 8560262142083443769540) (lf 113262180548666) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 8707800028486463782924) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3539285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15973302438) (lf 918821190502694940) (lf 15973302438) (lf 15973302438)) (node (lf 8781650092566125265038) (lf 950340894631034892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 882795697656070180) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 13087408144) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 927828389891833886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206549) (lf 116010825220144) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107241) (lf 1153051257985663012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595987) (lf 12886237248) (lf 2080595987) (lf 2080595987)) (node (lf 12953518240) (lf 900822184887795764) (lf 12953518240) (lf 12953518240)) (node (lf 2056413) (lf 8781587002582412951560) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1071964470836232254) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 141304291655872) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 684626311687372816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 112158239719476) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 87970325970956) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432581) (lf 3195187) (lf 84122371432581) (lf 84122371432581)) (node (lf 127555698213000) (lf 819738698689445912) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928820162629) (lf 8855365006862502707272) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 801728704534691860) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892837519) (lf 3309923) (lf 13892837519) (lf 13892837519)) (node (lf 102816619585683) (lf 8053489692) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 116008409235476) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218402152652) (lf 1062950677867495480) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691192343) (lf 116561319460892) (lf 3691192343) (lf 3691192343)) (node (lf 4228341811) (lf 864777997927317534) (lf 4228341811) (lf 4228341811)) (node (lf 1777863) (lf 1098994320709419076) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 9003074050948594499626) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821472912) (lf 86871082516496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 16107044916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 747674508118507532) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 3506497) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416811) (lf 8855256894083166552088) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 139651667968076) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 7674593213570546450452) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3506545) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 954873077803057180) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579145) (lf 129756533358700) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 140753058922600) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 3959857197) (lf 94566053478444) (lf 3959857197) (lf 3959857197)) (node (lf 8120901717) (lf 7674485120582419595272) (lf 8120901717) (lf 8120901717)) (node (lf 8523800691) (lf 1062963868517138480) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 1143993478645448720) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 140746883989516) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136398098436) (lf 3539277) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 954846691940007960) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 15033368672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241481) (lf 9002839851673342902292) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 15033171996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 122606955397162) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 1098968476816900132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428072601) (lf 139651063988276) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576148511) (lf 1144008871808794668) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 1062924286098276360) (lf 761931) (lf 761931)) (node (lf 13872496543862660726840) (lf 882806686598283320) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 12282290311) (lf 711652306021744664) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769480) (lf 12483231802) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315726437) (lf 1153055654421626892) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3490135) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605713) (lf 10603446300) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 1004392886252634124) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 93469226172458) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136309) (lf 86869472083998) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406036) (lf 127557509644336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 828755793683021866) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671579275) (lf 918844288233209928) (lf 10671579275) (lf 10671579275)) (node (lf 140750441873568) (lf 102262634922036) (lf 140750441873568) (lf 140750441873568)) (node (lf 1826971) (lf 639588116121894924) (lf 1826971) (lf 1826971)) (node (lf 14093884494345342271550) (lf 1153035866970128452) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 79168327090192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 1080977167783411764) (lf 125908377247941) (lf 125908377247941)) (node (lf 1040479) (lf 1071944681640542220) (lf 1040479) (lf 1040479))) (node (node (lf 13490004101) (lf 3424567) (lf 13490004101) (lf 13490004101)) (node (lf 10994736873683535806474) (lf 918817891967991832) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 123158724870216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041038983332) (lf 1044923084413141012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854093) (lf 3342697) (lf 26939175854093) (lf 26939175854093)) (node (lf 837769598262853778) (lf 1008906378532012060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 101553901350691461164236816) (lf 1098994317488193556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1067481769849749676) (lf 114359947362366) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 89620801290270) (lf 10268893331) (lf 10268893331)) (node (lf 67624193450035) (lf 112160789856286) (lf 67624193450035) (lf 67624193450035)) (node (lf 2023635) (lf 1099008065611399276) (lf 2023635) (lf 2023635)) (node (lf 66528306159669) (lf 936849882931986480) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 774698308798349328) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 17046683700) (lf 15503843527) (lf 15503843527)) (node (lf 141302345375905) (lf 8560054939110678544396) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 3288703013) (lf 7379535382582227583000) (lf 3288703013) (lf 3288703013)) (node (lf 130305886822541) (lf 8855446074954330406990) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 9002776801278559600660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 3375481) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638464533) (lf 1144024264971190300) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579089) (lf 1004396186398179364) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 765702099828031524) (lf 17114734831) (lf 17114734831))) (node (node (lf 84628054252196339615170568) (lf 107214597963828) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362510365) (lf 105564659515436) (lf 4362510365) (lf 4362510365)) (node (lf 6510288921) (lf 1098966279136378888) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 1099005860212703280) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 102264245534736) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877768) (lf 131953610063926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 7674674273965792755724) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3457359) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983303820) (lf 123155503644696) (lf 129753983303820) (lf 129753983303820)) (node (lf 131405666967751) (lf 116009886015530) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 9002947938064399990804) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 139646433427484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 950367284923760682) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 1153019372147982372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719620923932726) (lf 900819985864507444) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007699) (lf 882780298319216648) (lf 1007699) (lf 1007699)) (node (lf 8523833451) (lf 8560226100085774745656) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 918817891967795224) (lf 11208532105) (lf 11208532105)) (node (lf 7181279307) (lf 113262583201856) (lf 7181279307) (lf 7181279307)) (node (lf 7852630117) (lf 1071944681774759950) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3318163) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474381414416) (lf 1080958476085461020) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 62127843434569) (lf 950360685840629772) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 10737926192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840616371454885892) (lf 10200834072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 7084369466302363254814) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 134154579509296) (lf 729159) (lf 729159)) (node (lf 1153054011731837160) (lf 1044928579018031146) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 837756402512576650) (lf 954875284275494988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1614019) (lf 12885426228) (lf 1614019) (lf 1614019)) (node (lf 2056395) (lf 720657313635139596) (lf 2056395) (lf 2056395)) (node (lf 140204578889967) (lf 1153049061915164752) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1335435) (lf 3227907) (lf 1335435) (lf 1335435)) (node (lf 106113677910161) (lf 927820693310242832) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412634141899923931268) (lf 1008922871206674484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 738667307924226060) (lf 2089183) (lf 2089183))) (node (node (lf 13490135177) (lf 3326265) (lf 13490135177) (lf 13490135177)) (node (lf 129205167038635) (lf 1080947480969248792) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 8265069198701746569292) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274567) (lf 140748226986004) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3309933) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 864793387331960860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858316945) (lf 116009886548010) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856897103) (lf 936856485370658884) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671546515) (lf 13087522846) (lf 10671546515) (lf 10671546515)) (node (lf 137451504287914) (lf 9371900839435329765406) (lf 137451504287914) (lf 137451504287914)) (node (lf 1826967) (lf 720652915320127496) (lf 1826967) (lf 1826967)) (node (lf 134706416615636) (lf 107756703432752) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 837748699420852240) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 102266795671606) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005126304) (lf 828739301008605196) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 7315267629) (lf 864774699392434200) (lf 7315267629) (lf 7315267629)) (node (lf 8707800064226900869260) (lf 1008922872817385556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 1062930883168043028) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114909770817677) (lf 3473785) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852171301) (lf 1008919572671741980) (lf 7852171301) (lf 7852171301)) (node (lf 132506252353681) (lf 1062965521542905892) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 8781415881189735350308) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094462613) (lf 116561319460916) (lf 101715094462613) (lf 101715094462613)) (node (lf 1423172670513905708) (lf 9371864818334892130348) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 15101272277) (lf 7231862342004387381256) (lf 15101272277) (lf 15101272277)) (node (lf 1144050111280365750) (lf 140753461166128) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 1324114369164140578) (lf 112159850332176) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128107132035269) (lf 105565599039546) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 1062926485121646604) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 3375445) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419495) (lf 139648178307096) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 950373879711924232) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 1153055654958497812) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 878301992559493136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277862) (lf 819741997224329246) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 102762974726248130400632900) (lf 1071972721200316458) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 8707745998485074772004) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080612379) (lf 918841539252813888) (lf 2080612379) (lf 2080612379)) (node (lf 35738356228145) (lf 1008906378532012084) (lf 35738356228145) (lf 35738356228145)) (node (lf 1007643) (lf 7674728314962298044424) (lf 1007643) (lf 1007643)) (node (lf 17114816699) (lf 9003083065844430651448) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205143286557491204) (lf 3162411) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733513) (lf 83570937004056) (lf 15637733513) (lf 15637733513)) (node (lf 13893214411) (lf 131954281152576) (lf 13893214411) (lf 13893214411)) (node (lf 7852564517) (lf 882783596853985294) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431687) (lf 3473761) (lf 113809185431687) (lf 113809185431687)) (node (lf 11216124835161333661712) (lf 102258474123292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843434513) (lf 116009215311886) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429734148748914294828) (lf 17181179952) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 954846693886673028) (lf 13086654492) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511056563710617616408) (lf 100066161770526) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 679959) (lf 950360688390766642) (lf 679959) (lf 679959)) (node (lf 1153054011597586640) (lf 140748897255466) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1008916274136809524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 6567707499954620760076) (lf 1810525) (lf 1810525)) (node (lf 1153061708850118878) (lf 9003074085033454960744) (lf 1153061708850118878) (lf 1153061708850118878)))))))
set_option maxRecDepth 524288 in
private def p35945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be417c891b0dff251c44440079216001c1c6823f0dfe40446ea90c11ba241746f4833b1775417611f9094a0231bfc4858007071a08fc808869304b20044025909b1b620cac6e850118506378c37f890b000e37a449083411b9236c4808804b1216001c1c6823f054a02bc86189a8977736c4025815904b2194c18e46ff9216001c37f8dc912430e446ec46ff84a60a9c48580071b9a0b2c1648de51b4e2eec6e8832b06420cb41818db11baa37a413a828320ba37146f186a104be19bc3ad887d0dfe20a641489209777242c00383a9071a373411f909102b236c41a083331bd237543c5827505060c646e28de3068a2eea848c90b000e0ea41c68dcd047e426c18b8de9068a0cd46ea8275050637146f18bbb8d421d6c84882f895eb251443b490b847e08e411d823d1b8a37246e882751baa2bd419983351b6237a40ac890a95eb08e46e282751baa08f46e8823f15ea36c402582590d262eea485c2992135001e84b8dd1000e0c846ea4007a12e374485d90cd000e0b2c6e682831bc637943ad82751b8a1a84485825f10ee206444382f921970f746ec490b84ea3714182c34d1bb1001e86690bb0506378c13a8dc50d42425c6e88dc9216642c41828881103a21e413080071216379433790ca921709d46e282831bc61a848668dc92162220440e887904c2001c00088831042242c43f8819212e3744859830504a60954195832d1b6237a48688ddf0ad21e9a868c8b30ce6193436a86db1bce433c868840b0ab636d40e38186a1a3122c38750cf8ed237aa866d0971ba24334025832b1b61433684b8dd1047e0964349832d1bd14246445825f10f7208443d49a9847e096434a8ddf0d1e37946e68da7097e124c4d49090a197431436c8885122319344148910a1770a9c6e6823f2176096434782bf1bc9430e1538dcd047e003c05782591b4e1a3c1608de4a18308fc19283271b6243046f4505d8916124c82e8ddea183012c349825889bf0fe403484df0d5e10ea84bc23f212e36c402590c304b2194c349900d1bd2056486050c58db20a52861d0971b620564025823f2186372486290cb1baa09d414190b31b8a378c1a290b10d42403444086670fc2207443c826100a6009c0fa83a2a197425c6d8823f219640343c58bbaa197431412a8311066a1e846f450c98e1e431e36f86e10bf942c615390b11b99431686190971b62056411f909b062e37a41a290b3066a3752859cdc9054e42cc6e650c3a12e36c40ac804b047e0a6484d83171bd2430619a8dd5070e05f285fc2f9217b21dc4a2888684e719b401382730cda009c3de90b7834e0d9284bcaf504aa42da57ad097047e096485d80471b4e0ccc6ea8dcd1bb207ec1a083dd1bd242e41c18af4a177011c6d382bd1b9942e611f86930f160964008831aa16f0d046f490b58f161e82859c275050637146f186a104be21e440e8881216342bc14a8da70db20b3c6f250af814e0ab4149489382a20c1a411c823112542b60fd80a705660ef414990a3114142ae1fb804f0d2a107a854c6610e21429e1fb804f0d2a1082852c23904bd428e4a2887ea14321e484fc947111d0c2e002830a898b164c1b244bf898a179425f483991ee20e284ec837116f24d445b509b8f160c7284cc1fb019902ee37680bb0549425e34983411bd14256349878b063a004412c4bbb866a37a24d4c6b9135209643478de505c21d6c3bc8bbaa1271a6c35e50919b4e36bc0a3811714651c6630685bf0c751c5638a86510e31423e11d805b04c142364a6885ea1171aa436950898d0e1b4a843c58910c624f447650858f161e92841cdc1067a36c2802cfdb07b63fb2801d005200542065258aa100ee300a803c0570d420982802d0050e9a401a83fc28f05121a24369507d817617f283dc6850f3d41e63d590778f9e41d61f19073927624f445650718c3618d431987f90bee1382837c93f20db24b4462506b8c36171429d863aa0d32d8c5b786bb16d9419e30d851b08fe138a7eec61d2085118e7a5848f1e8d116e231845b0b4d3e667cc875f0eba3f727cccf990eb23e6a832c6e70e91418e1d290618fc61f84336505fa05a085c238c1ef004d11ae238858f08d541761fb85690d22108a373c6e70dca17f282dc5c903ad41662e481d8a0af23ec361c94911c11b0636186430d814156304856103fa414e471893d10b5414630281fd0c4e413e42c894911f5413623a849691b3121c274482b90562362825c61d086211fc28c84e2a0930a64175504785320e8a822c61b0a42410e21884e6a08310c430d852109c540fe3ef87fca07b186c296860f0c7140ee23f84baa073187c3dd87df100240de17083a2a06b06e4819c85f129a212a818c61903d61f64102902f8fd60e7e433890312a9076e37685fc83a3076c2c981d0873b0e7c2fd839ca05b067c0f68216a0570954367828aa0531a1436950278c32077c621502583e20842811c303069d408604f846ca03f16f41ba87ca98870f2480e45cb8132074a2bac54d0aea172c2b14bf58c2616ac3008628957f2afc80f8c4306da2fd255fcabf15620dac550501f86ee0dc45f1501d832a080a80dcde71bca1d446e650198c26144c2db862ca02f180c3098509202b16dc3125013815a02c42fe50118cca19440258258a01f08ec1c88294a01b056418d500b846e0932804c04501c1) (ReplayFast.packedGroup 6 0x37040ac8db1006e21fc43b8dc51b9a08dc322864704c2000c02d8daf0daa0e346ec9083056e0f74127886f126a228c1df488f846e0aa414946d582b236c400e8dcd048a0c64329878b1bd2223c6f280071b820d0c0038dc1006e08dc322824f10de24d441b886d128e222436a890b1b920aa4452490b800e370401b82a5059a37641538da703f60f7406682f909161d2c387488f8db21b5c6e482e11bcd0d660038dc1046e0d141ab825f1b89056e1ac815b0635221e2e085a6910315a40c24819846e0922029c00706523702003cdcd2176242c6e4823b00a609d413c8dd51bc6001c1f08dd9072242c443f8819110e0be417b87550eb6379c6f282cf1b4e045c40ec2e31b5d001e4858dc9000e1b646f2868f0db6379c36a90cf0e210f5e3ad82f886171b74388430583ea07cc01340079216372485d8007060a37441ca839d17550c166e6805304ea37541f082791bc6242c6e4823b217637641c8829504ca21fc85c88191bd2221c489867105f21d543ad8de71bca1a3c5d740539b9a432c85d890b1b9237141eb82831bc61a8418290d31032221c6e682f90eb6379402983d70506378c6e690bb121637246e286a1060a434c40c888705f21d546f3875b1bca1b743479092860b242c6e480071b9a08fc36c8de50d1e0c1412c80470096369c6d88dd904760e441ee90ac860b242c6e486d91bca014e1678da71bb2094c1eb83051b8a0a0c6f186a10616242c6e4823b000e373411f839107ba42c485990ad11020d146d8881d02b2403443c866704c2014c01343059b8a0f5c1418de30d42242c6e4823b1ba2223c440881d10f20c12447cdc507ae0a0c6f186a11216372485d8007072a08ec14a82930c96000c004826121420c321ebc90b1b8a372411d90bb000e37541eb89a11ba20d2412f8879103a2204447839521aa192c14a49a187ae37544858dc51b9208ec6ec834b04be21e440e888113420e4485849a19baa37146ec834b000e37341ef890b1b9208ec1eb825f10ee206485d888705f21d2c43c881d110222cc1478689047e268412c82e70052011c027804b0d52369c6ef8db120fe029c857843d052e0e34322905d081215746f450d3847621dc43f82611bd7000c14b473f8e7e19b2410c92105290f5e6ea8647121637244908dcd07c2242c6e4823b2176001c14a887f103222841df430b9bd620841858dd107ae0074007890b1b8a372411d823f0506378c12c86a10ca6097c1a2831a9bd70f5c007823f051e1a2412c4baf8dba37aa452c921052520861eb80a3001e242c6e4823b217608fc43c881d11020a5c36c8de50d1e0962185c0a31216372411d90bb061621e440e8881072a0a4a185c0a30616242c5d7430b921637146e4823b2176001c32386490d420a5c6f1888111060a0c40e88211baa21e4448830a87af242c6e28dc90476001c1eb8dd1114a2204441881d104221e444890d30c921a846f182831baa0c2e1a4830b04b9434e48583d71ba22294440881d10f22ebe6e28dc904760c125d4c94d126d22964858dc904760e5485843d787ae00744858dc51b9208ec11f88a504be423c1a28daf062e0c6c05987e1074522964858dc9047621e440e8881124242c21ebc0a3121637146e4823b2176373432386990d461a8414b8de71bc621fc4408283103220746ea8887114a0f8417c82f70e962ea46f282cf0dba369c08b8daf02121d246ec87e707220d2c1eb4ba99216372411d90bb0146191c14b887f103237346e286a11bc60a0c6ea83e11102207443c88a1003a001c11f86f105ae02ac6d7805b04ba0d1418b838d077d205e40b800a935343446e2490b935208fc5d4868904b2011c5d782e11bb2242c3a5901b0dc61c425d7cda72176001c6e68daf028e045c518490b975209e46e2890b1baa42ec6e683df21a52ea64d4890b1baa42ec0038de3051e09946ec8ba9068e374485c8de90f8a2eba86bc1f30741435611c8349061126a66e6890b1baa0f8416590bb13520b8416e901b1b8a3764869c2f9217a43424d4cdcd121637541f082c91b4e0b2c85d80071b5e051c08b82f7110e206443b90d31b8a09e416f901b0ef22922485d0bb1b9a09d41418dc51bc608e4350890b13520b246d382e11bb236bc1ee805b022e09845d6c877128a221c17b49a992161ba486a838d0506378c85d823f054a003c05789a89037206c005490b8506378c6e68de70eaa43541c690bb000e08fc4858bad0ef21a3c3718259001e0a92485cde7059637941418de31b9a1d5436b90cb0506378c33790bb1216373286ad0d70506378c6e68de70eaa001c86a82cb05321de45f650d58506378c6e690d71bce1d5485d8007047e2eb43bc868f04b2011c02590d51b4d435e1418de304ea371435082392176373437482e11b5e016c13088771032221c6ec90d707ba0be43a5875b1bca43663478710a1af36bc0038dcd05920a646d38147022e28fa86acdb103f62bca182c30504bd434e6ec90d184720d2c12f825d0d46016c6f382e11b5d424e3a587109bd71c446f5874b0ed21dc46f38de30f8a424a866c931128e2452861c3f7218312dc211440b87e619f42ae840aa12f12cc25185fca12b2514446482d905a2152848c5f7098140463ce848b2021241e36b869b0df2193448c8945120d40462ad855d0846377a5ddc3f70845246e03585a69217)) (q (ReplayFast.packedGroup 6 0x225a858c6050b6e2384857c1b5215b23f4427c93d109d424e2c4884b129a23a2480c8a9115e2534481885f1202080c2e986288d671acc4a550838c424092838c6210c95417639a84e0a037187c10885fb0ff5367e6cf885ea0231f743ed866ca01f01140be801d01cd37ae2ab87db0f2137a630f87df100115be2a9856e9bcf10942d3456f8c2215ba6f2c5530add15ae206856a9bc71a0c3884dd59e0e0f8477b4dd18aa615aa6e6c9031201372638c884c9b8b40cc0da4db18c3e1cdc3ff4daf8e7a1d0c336472f8e6e1fe2394c7290e5e19b26d3c36d069d1e1630b87849b3f253447c4ce18c42069410847858c5223e44a6885f12961e12429c5b10a9a214a44dc8b11135337e4808903115d2ebe47c8bab929a252a4d4c11503f9268630b87b307961faa43bc17310ed24ce0dc83330365248e30b87b307aa1faa490c2a30cd924760d2902491c709c41b348e18b6e18a2460c43108dd227606280771b3d224e22c888f91c222364a488c090ff24f447148778c1221be2a685ab0ac6219e82b8bf490a7158c0da881d91c2252442647858406161c3f547279206219a38cc94910b11bfe3e586d59202240c4a046b590be1ace4a688a88c970664812445b8c361c62126c03b0499108e308840d0ad90dfe1be85bd03710ae6243904084bf015c803811b00fa21dc4a2882e82ef1ad435985a682a71f7c0a7c7bb0ff5014e330866502ba0c72002c0071b82373415b800480130114073400584be37346ec814f1ba2001c6e0823700a600146e281531bc605dc435886d128a251c43f888d11120ae41868009111e372416f8de70eaa0f7417c42b980a637340038dc102a6378c0bb886f126a24744368947111221ac4a28923111a21fc0028dc504be37640a78dd1046e192c32482951b920b7c6f387550e4e0be41e588931b62014c0028dc50572044c12f8dcd000e370411b82951b920b746d781171b4e011405780df01c20b342458de50cf61bea0a9c053000a37140a9827d1ba90c1e14d866c82a737646e683dd0d72014c12f814f1ba2001c6e08237068e05dc435886d128a251c446889d0612224c183837f07021e143c181530b7a1f1c0d983df92820ef64818852869b02bc06f42b99b9a37641ee82b8800b001c6e0814f1ba237641a6825f046e05dc435894510ee223412e8005060d0aee44482f68573014c15c888b126a21bc0bb42b985ee3732029c14f00a6374212fcdd9029e0e3c6e8414f9bb20ae46e282bb124221ac4a2887f10ee053c6ea80071b8208dc1a590d104be09746e486471bd50ae615c8dd88577373400382b71b810ae60a78dd51b9a0f7c1de86d5000e3704122823708b6372416e82df1b5e0ae46d386db1bca406c33d82bb05f2108c12542b9800e370415c8dcc8db71b8c05782cd0549116e6e680071b820aa4490886b128a21fc36d82e308b51b6e6e680071b820aa43c08de685730ae408b892105ee108e37f886c877b001c6e08dcd077a372415b892110d6251443b814f1baa37644d483bd1b920b7c0038dc11b9a0ef46e482b7124221b44a38889029e37546ec83df05f21d2c6f3901b0eaa1b8c6f1868308450ef66e6838d000e370411b82a90db62484435894510fe0ef41498dc50152207236dcdcd000e3704154838d046e379c36d8295110624d44378921829e37540038dc1066205da074c0b90bf90396072800f01d11b560a78dd5000e370419b83391b6237a4122892084931a443d04177800e370411b824b02ee092433d8de90daa3792492c58f0b2241c2490c1592135244e306856e894b17f480984a501cd242e122878b063522e647b88b8920f039c452c4a7097217f2440c68b0f4121c60ac8849808a05f237ec6d90df919163a6864490431d3448346d7886a009a0adc3f30aba10220a7cdcd029e056c6e6814f000e370416f8de71bb20adc36b875504fa378a22dcdaf0152116a0adcdc9000e3704154815b10d6251443f845b015236bc1718de71bb21e0636d900e8daf056c1ee886d0dfe0be222dc0071b822484447414f9b9a053c4a2886b02b7001c6e08237056e05dc6f4815b1bca19ec125824d210600a401d81591102377a0adc2450f16056c0038dc1046e337c670868b0daa092412690830d0219d48068ddf1bc60d6c1fb804d0ad2116c21046d58d16001c6e08029007600dc0198ddf1b62369c1fb8569218105de11b867f067e092a0a7cdc51b9a05dc0a746458dae1be21acc683051905de43f8877000e370411b834506b2097432386a30006016c6f38daf0c8a0a5c0bb4645800e3704154817785c237220a7cdcd048a001c6e0814f062e0c6c3c58de9056e001c6e0867f046e0cfc125886f126a228c0bb442385321c421dec87f10ee0a541498647000609820bbc38d1bb20f741df414f90fe373412280071b8208dc00e8011004a053c0ae81591b6200dc32283bd0632194c33087810f1e1e2c6f4867f0686093c4378871126a249448e884912661b5441082a5000e37041a1867f02ee379480886fc82ef001c6e08343006e337c67082cd1b4e07ec0bb855b0aba377c84b84229043001c6e0823710fe20846e446d5800e370415382a9054a37221dec0071b820adc1c680071b8236c401b8237052a37246ec908307ba0924436886f128e24d444488a305ee0ef408981fb1b4e0a6406f4645800e) (q (ReplayFast.packedGroup 6 0xc22186c23d0619098611c8260852f08ec14b429384760a4a14ac23b0529101e1f9840688130fcc20445658a9a1592125c2370495094611b8250899b185426645638a9a158a2afc54d0abd18ae309862a8fd7185c3f542098c320822100c6190401081e30c82068fdb185c3f647e98c2e1fa23f8c6170fe1134e30a84d289a3185426844cb8c2a132a267c615099d093e11b824e8bc3240c2f048bd920622f240fc935103d23b64a388ec9037251c40d48f3928e24c245ac9471169211e4a3884690db251c43648cd925a233241fc92d107d162649e858891e324f449d48bf929222fa413c949104d23264a488c891d725344754155929a0552453c8a7122d22ee45388ba91bb23dc46e483391ee20ca217c945085d205e4a288168c9b243432648ef921e1932476c9090c99178647a85e091d723c42f048bf91e617822c4c8ed0b1122f64778588908b23ac2c4442f917a10ba421c8bf085d05564218154904f21140aa400b904e002a40fc81f001546be3d5912f8fb207ac89751ad8d42098e11c82628c4b184c31251ab832a080e30c8202a35316dc313c6130c4d469e00e831c8ad71704308856aa34b066410847ef8c2e1fba80fc7ad203d310e30c8c42a197186c86550438a46410a887c22b221d102e01c840aa10b1a4c842509b848a426a81fc61f207d236630e88d884b308fc12c441b87ee106a210c3f708411e462ab879082bf15640af463f8c3618fa31ec61b0c7918ee30d863a8c73186c31c45738aa615ca2b6c5530ad915c62a9857089130fec244441d87ee107220fc3f7083d138e30e84e28c83186c320443b87f210ea152c2430549139630e84e489c3187427044e78c3a139a274c61d09d1200630f88008ff3187c3fc47fd8c3e1ff26e0c0071b810c76122831c863f091418f431b848a0c6a18bc245062d0c661228318a01b091480642158c420852107c621041d084631082108427188410947ff8c3e1ffa8c6c5c5231937ae3da8dea8db7090c36d40bb848602ea81ec5c5207940b6310902ca347065c0e951a1834a085e3108216886710cc2d3519f84021774266519d8862149423741838032060a80ac5b70c2606e48569014a33711fc2605199831e0d4a8adc16f22b5465e30e84310b4d1fee30f87fa810b07540ec8179010946561fe8468a32706941b05191831e214a8c7c55d1aed463630d860f0a5a18ea86dc61b21b52236213904d08aa2234464518b8e361d828c4c61f0fbe1fea470c88f08a5231630988e081f724b42c188c508ad03de07b80fb004d18a63098628a30f06e48c2c3df0f9d460e23f91818c1e146c25d517f8bf21bba8bec21d123945ee30c818b040545e627a91508d671acc1f14ba982c23792468cba911a1230e49e88c2916342b40d8485d91622172821c739208545de3e789371297253430b894b0fd545d630f87370ff91cbe30f872e912324d44485173909625344a591718fb2185c1e887b30fd545be30287d903ca0f4c3c2c7850af615e4817516d818a38428b5c1990c4217a4080820ea1d7186c11090eaa2d304fc25d51678b6a1f641e98784a2cb1eb43e7414f8c42053a8b1c0bf0935458631085e90421410e3109042a2bf03640135043821e410a2b0c54d0ac145760b5860922b71e6c42951598c3618f431c91578a7e08b28aac60902da214a889c6192225454e2c387cea2a3109c22b514fa28620f2893c60b224d217e42f894d126e1f3a412c00b11ee20928a6c60503be433e30c90cea297062c0da5149813614f40a5501d8c320f5480e41538c3e054a82ec43120b9451e2e4809b029a052c05580e70092011423485a303a545168368850908322c44205143929a23420ddc03d01bd06c60dd857b0361215642a8615099e22c446d464b8c36087432551418a9a16bc0b9879b0c12158a2b5c5530ad544fe06284f30255108e2a98422925724b4495513d834a40960f88621204a434410b513b91520f8a87ac5b121e944e616e8364a26f148c7ee51358e8e4112899c1f1207244aa898c7d9225f0f4c817c617205d446e2de911aa25b44343e5512b8c4206940f88216a2531aec22b5127818a07f2891c7bb0c3e448a892c47f0bf9448e0a987df1002448639b8814a23f1f2c1a081b4a23b16d45fa879b0dfd446e0da83df0f95216630d880702a50d7e42c894912710d761ae85a506bd4466304816d0316214a88bd0dd0f8d40be8178202a22b179c2f483a0923b188448e511384061ad635a83e2a223026c82c510f8c362024875510d8d8624e2042c08f010a009a885c37922131e6c3e55105a20a0d3a44ac94d11291cf639e9100a20f1f2c882cba91129440e5d5893691d325344748588a2031ed43dc866ca1ff177c49150fd8f261f2a87dc61b0a72171431c50f992a6235e49688d6a1ef01dc0dc50f582da06d2879c0e521e3031470d50238f5a0dbc81150ef8b6a181431450ed8c261eb43ec83d10fd62ebc31450eb8a7e18fa81bd0371bd143a631081f10202084a873c5b921cb1aec3e750e1a0c24382312c5b30a1a1892871c5570bf943861d083a30622248286fc52b09cd43762c18456a1b7183c2998638a1ab01dc0d950d38b66143c31348e18c0a2382868c1010469244e2a98912a19f23840c58905040621a64588868a197183c29a863aa1830cfc7ab50bb90c642ce1a78897927a) (ReplayFast.packedGroup 6 0x1b443bf532584b60a3a991c36d03694c8690e88f8a63f0d3c44a884aa63b1474272531b80862eea98cc3fb0bf94c5e402931587060fa2989c4410f994c46402930f8e6e40fa986c6010c4d4c2e39a84e0a6130e7c3f753078e8e1ffa982c5a5042d4c0e03b86bb24294c0613290b706ba0c3c01352ff879e07ac47c908d23554bf644c88970e4e43fe4a890fe8f0b07ac1e987d90f094bee0238258a5f31eac3e552f784ca0a2a367c6c90d9e19b297ac26705114bce34592f18dba19b2977c74717814bb63a382ec91df23bc45c8406a5d71eec3a092e0a5d31f7c1d0527981e249e426752e78bba126a972c2a307454b8e0788200a5c340443fd526383d6498a96fc8bb10e94b763a0873b0cd94b6e346841ea5b31aec2dc87ab0c2e11d421387210996235446b92a912a6175c3f452d783be407296ac5b9084e18540ef80f109a2235446d92a910d215fc10052d383be080a968d06f0f8d4b3e21d85a6a3a706548e9522b88d248ac23752cd81e24802965c55f259344343e352a991e2230c2c487cf08ae06241b492a8a58f236c4348204a58b22f44a052c38f6616244a852c1a11a450c93fd27f04014afe21c810d20cd4af689f875109354aee34290292573196c3d052b78da214e42374e6f818a39ba95ac8691285413e8278628a56725046e68628a5631e243d052af8156037a956c36f0f954aae47887caa55301bc0ec52a7833a0762952c43109c14a8e044819b03a54a862ed849aa53f012420e529d8b4a075294dc5f909814a663488420a52f109c8d851e18c0216ac28083ff23c1478e8f18562a52b108434684c0a527085c920c1070216009a8f7c51d08fe47ba23cc427248111de23c8477104940ee28e903aa5231ce44844d9f9b3e189a947c09903a14a3604c81d8a5170c443c852898b1e168c0eb52878d2a2eea942c7ad22394a0e46b88fea50306640ec527f8b0a133293ec3cf03d646aa93dc72109a2133c2c292798bba080293bc4310a8949d6031828aa4e70ff43c98dd0a4e31c640fe526f8b4213a2916c0c5245949b60c7837521e949ae1fe8496a4d3235c4a987ee90ab062c07888550369224e1ff860711261582933c0f1121d49968968562a4c70f4c8bd52618092107a92fc78f2019497630b818f0f6622f44aa87e8a4b71ce42705259899643e43f45257a0aa0a4292ac18b01e206cc929c84f23e949462d28210a49f109c078924f23e9471e8e38562a49f230c22b524d87fa492e0b0856ca41b16ec3c9857307fa11649068454a3b316140dc426d84da1ef435b489fa3b2227a924c7bb1001491e0c585bd08ea03c4100886310ca23c442788d7036a13340b0858321fb43f46f2524591be239c5d5885d0fd2177c0fe51d383d6474a921c061014148ce3d59232a48303c44a2523f814248f600c817ca477235c432523982de214a91bc37b036a48d62c387caa4671c843f45231808600f425f522d8c161c64464922ca45f182c2de818f06ea446c0da8793109a374438c88c907fa48b60fe85dd092d48ae3678bbaa453011406f5227903a06c2912d1410f3644b2911c5db0fd148862ef87eaa43f0a841d1521da11a2eac87fd0ff2039486e1bd879b02de446a4a6c5bf12994866242872b09c1485e3d587e8908b1534237846b084a0ff442286c30abd485690183df22c9484e0f88216a42300fc050520f803a05f28fac86311aa25128cad1950abd248e1ea91f5124548362c287c50371482e00b80a0a4131f64903c7ab0fd52ea63c98ba889bb1b9c26e8488a2cb0dd48b25205890612f2901c18f06ea06e2900c427099947fe021841ca22f1aec88b51fd8b26085a8fdc68b0e2147e605580e6928f069c4a351f78de21de28fac9550e4e081a8f9c10509c947c60c581df040147be39c84e4a3db415c2af51eb8c0a18a40ef91e991f2479e8468200a3cb2ebc31451e38d8623ec31451cd8c021e6c8e651e18ac21b0c47d862691c3181c1ff88e10ac117862f08954a3bf132c3b0882b905624ba894c427225147760cf8026a3b717e427440bd817a009a8ecc8a70d79475e348841ea3ab44342af47a788fe13823d1c7a70ca61e8a8e9c7d9079e40ba8e8c4750999473e2ee84cca39b189c82b8562911f223c22a50df8c1605b487a83ff21bd209641288eea3971eec3fd51c98d0e107a8a9c84f11e216f48a990f4a38f20740d951c584ca0bb28e1c26506c942de13590b6a37302bc07351b7a3721f1a8d9c8f1236646dc1fe87930ae54706132828ea36b46d40dc51bf809e46f634a8258a36b213c8da51bb8daa18b28dcc58308a546de35d87d0a36b23f431651b3918623c435d84530b061f3a8d8c4750995467e30291a8a2cf013420f481b9036032a877c101225543b623f84e2a1bf20742b050d384ca0d72862c49f0bf942c639084caa0bf1a1c20d481b903e20da0b2c02d02ca01f440d8830a0bb10c42335055807e010c2b65051834e01942d350318f2605842b8494d8c1a18e24a4c04b0ae1251e0d08026928b18548cf40858b86021249ec6132161240630989009277188482f49358a9a4152498c61320a124b60f5916690df180443749178b6a43b2487c3d320612436291905c9213187486f49038c26434a126c681049923de30990ee8c8b19bc32248f584764312102c6190409097611c825c8c5b184c3164309847a)))) (q (q (ReplayFast.packedGroup 6 0x7cc18d4ebd831e062c5af4e9f82da18241b4838307124ebc04b83e51d1a16f411181b510962134846871916e24ebc04b83e50456077c10081fd149a045c7614e8d8456088c7468aa118462c3c9ae8b6f14963a44304816d109621340ef908d0e3208040fe80f10232031408b8c19181e146c75e4e8d8456088c7464e91831e4dea746cacf1d1a2d5456d8cc718b24e7487a884b174a29ac84681df24fa080463780f1207e1d1c65d4acf959e2d140b78a7e959f05ac0b98ace9d1b4e4c7694097a75e0e241c18369012e2b6c74f880710122d546638c5902da1e8c9dd8c3326c2334c7468a6b21d24e449bf8ba49d1b3a3474882f327260cb45e6908303e23a3c823819f279f1e3c18d53bb82da3a728eec1a323b93a7e04b8e9f16a942c62818475084e42c274fc389275e025c56d93bb1d3e308a9e0c10104254eee1c493af012e4eec56d53b98c1e4ee26fbc0c51bed4dfe0b685b103be37129afc5af0c1205cc9bf4097a6be0e2404b8ad0a77f14a431f4097a782025c0b9838926be4d8c9df4ac38b5e16e456153cd90120fb280dc80720354f061c48a8126bf4d7c9e053cb831e062c57153c58f463b7a9c2c7ad0f562c729afc097270a4f2c9e2880707064e1c0b593af07120da49af8c4f13fe28040f89083031e084c0d1819f22360cfc1dd8e8b178a041c1298026a4a3040410a501ba4a218f42c8859320354b1696287cea7974e145ce9385012e05ac2de838306d2077c8a5884b211a45ec9e2880727294f169e28096a70b025c9d783831d3e450436189390c121e6c0b58369100e407c9c253c98b8a14ec23752518bd2179c92887faa78f0ec461f53c5a75e3a7e0b58e9ea7834f045a353c3909e480a9e0c09702de1e6c9dfd3af0f463a729b2c60f26c9025e6128097275e0e2458893bb15454ef62e2853b0c814eee0b68e9ea3171bc48c553b98a6a18fa8b9c5c50a721902220c5bd00ee480a04bd3af184a0e0c5f2880707120e0c8b9836907121eb461b86170b5e15345f88aa31396271c588818f0c1205b49368e911096213441683d511d21b0c4a18b71084a15843e781f121060ff422086b90426164c0d1819f180a041c04b8026a2e745cc58853b787fe44b6896855ea047065481153b5891217f29d9c727113140d65b78aa1273a420481a927ca7630ca474553af87120602811c3cf204537160ca8dc5235549562139254a75b1b4429e846aa7571eb43d58c5aa7534ea415b82b1058638c29d4d3a91c3e0acc79b53a985560af470e53a79c9a0acc7be4183801a060a9d2c04b27471a4c12c4acb8b6a2b2a2bac54d0aea237c47386c311d220b449c81b708921f329d0c18b1b8a45ea80ac07720294c4e3d98ab08aeb15342ba8565274206dc425882d11d2250c98953a18886113c47489370f99495603b9254a73f1744314539d832a063c5444acb8b5e16f4565539b8c0e158a65fcacf0b6e32fa9bbc6930f49430615882b71efd3f367e6832d21813f367e68f68a6eb4dd49bb5057a0ae189a9bac32d26e94e6634782cf04b142be8579016a72f063c0da5377a6ee3c0a9cacc4f173a0f54665539398b24e4666a83d517494e3e0da90ad0c514e363cd860724c94e2e1ff8560a7131e6c52653878f561eb462853858b5e2f9462d879b0f5649929c1c7cb27031b54313537fa4ca1e6c5514ab58f561eb455a4c558f561eb462a537d8b7a23c442787cf0b0e06d28c8ccc115ae314c3cd9190a6f7062c5be537981520a4a9bbc3291dd94dd619f8ee4a6e7149c31f53718ba617448174fcd86523f329b7c29905a14db614c83a4a6d70a7c336489b9136255a9b0cc3326c22b6a9afd35f18494da642781b4a6cf063c88d53658a6618fa9b1c79b15a14d8662c8cd518de45c41e8818f06061ecc859535f95a2313c6658cc718d2063c3d6917107a20c0c859d0b312a145ce5f28aa3186630dc8b9926ca6bb2a845f1818f21e94d6e218852308dd4d66289862aa0b3027c1c3819d20b141168228bc4a6374c6c233535782d624f29aac3d522994c8e0b59322a08b411454653538b8a14e43688466a08b2edc99a822315f641149a98bcaa2631eac0c581df22614d4e5ae8bb7101205b4304818b26a64ce44295353979a1e6c5d8535190124c5282bc94b11f1061e82b91408303061c0088180a69f14240628930a69b05b449e534b881e1c1c25d533986d20fa299ad33515f541168228bc4a38f003c0505045951a2edc57d9339208a088c115934b16ba062c5e687ab24362ec24d4c18b03be16c40b68609238e158c46f88e7211a21744d48200a6972d745db93490316077c30c85b102da18245e68a3917a21eec3fd87ff0bce1f4c38d934b1772144403b86bb0366212c4268851211a1c64495820103fa045c3b2534b8c1215342e2903d0c722ef429080c5178207f423a88eb10ad4d264038bd0a08b2a34111822b179a28e45ae904517664d1e9369345a0664b5a822c5b103be062c5d98bd106ea49b43d6884b077a42344a082010f9e03ac07886bb17821d1c8228bb8a68705ac1bd893c812f025c23653419176002a99fc04701bd4cf605a8026a6770234013533995f64cd45e25337821e13a299acbc717ea23ec3618bcd22822ec286cc6e321b14cce1d88bb4a663149c39c877ca65f48ec268532d90120fa2995c5e50c714ca61bd911ca64f) (ReplayFast.packedGroup 6 0x2d846048b730f9e1fa483487210a422d9a583c22b07ca0da40ca8b0703ba07ac0ef8a1715e62bfc5898c098fbe50341d04b0787ca25341158369149a06543d6937b203a06543d6937b040203c493e8b071826504c426882d0e32250c89394151811304e9ae8aa4960f2c4c57f941b160d30266098be928363022a0ad03d0a36439c5fd537b90c6213ca09886511ae218438c88630c3213ac5389127152e40f428d8a95153216e4917c0f1084e16242ea84cc986325342df860d282a48bca0b8c31154a2a7c5078a7121b6077c54b927126b930c60ca85bd036a212c846927d17da077c5868b13142e2bfc9bd903e97db49f40ca820117da03c45248a4f261e28fa5f6d41917da30c460b941b8e8e40faa0cc527183a4c3c5f554178f5a2db45158ae1150a43ec86d8527031e16f45b18b6516ce06d4062860b0c2a109c425884d11d21c642ec81fca4e32184062860b24e150562758a8f17c22d7c51e85bd1d7a43ec29381b517ae2f6c427842701e247d2917c7ab245e2a8c1ea81950b7a37140ef8b0d142e4d869bd9360a45f253427585bf0c1a2db45158ae1150a436c5b280c5245d504e2de81b491a3234458853038b7a4c0a5d4c5bd1752407aa08c5db099523461c18be5012e16fc306863d1012201c22d838306d2504461993ab186e30bc526906b219614a46028c11183642c446890e697532ea40da54119866025c2df860d0c7a202422d84eb07121eb45518c2f0b7a4c0c602918d0a42304460d80c50c1611d491781610ada37941fe8793281f125c80f88f1119550362df860d28021e2c8069402a6cf1eb49b3540b8f162202a04c5bf0c1a4ffe6e893ff1bc9501e18c878f0f1a1feaa02c7df0ff61ed418d83a103e208baa01c7a10d2215b2a00cde51ba205649ffc04d02f94ff62f385e9074543f63d685bd24fa07ac4318dc511e2058487e53fb85320b4a9fac21f27e94c261ea930925ad4fe613486b6a2071f2c88187e8a7ef1cdc3ff87fd0b221ee42f3856d1bca1a4480853f583de03da9f9c0c50a0a04a266ec615031e1eb42de842700ee110466e9092a7e3121c01353ef89ce13949f6c5a30bf2085a9f5c5c108454fa622288e883df0404928821303de164c2f493e7808a01242b640f783da03da92fc3a324be0e72238c26705c903de07b81ed042a084c0d1847083df07b492881010346084c0a181ef0122009a9f2d1010ffd03e607c93d781fa009a9ccc091010e009a37fc0472731025e37f809727ae30aa9f1c7fb0e7a1ff280ac50f20294f7639a8c1a9dcb3b9460253d78dfe0da49eb93e307064f729f1c6ff18494f86186900706a14f7e2db8628a7bb2f940c7934d16214f6e3ef88050ff54f6635f88a710e94f5e37f93d587122a8a9e8c21f24a14f162fb84baa76307c41d053af83e2084a9d6c5930b4611b29c7d01f0daa2312567c18b269903fe21c80ff09c52aae04e846891cf2d942778b668dff2b3c5558389012e2b2c9c786ff0f3618040b785630d8624e4473882d246d1bfe555938f159e0e2437f838306d24a145394ee5813a4eb2747ce8f06564ec2747ce8f067a3b929cec2e1042d4e3e37f8b46a23f18a447e88f1109e447a567c6ff168a2aac37f8389159e4e3a0f6c1ed033e08429c7c38914fe0e0c58c86010b560da49c751e38c02478a9c7c18f271d4b7e3d9834ea3234b7c2034aaf833e420a555c6ff012e2d3a37fc6ff0712025c557838306d22b5c0b591910c12330237fd39d155618141c48097155e2b2c1c1836927a24d8c3d686ff0c514e7655583691877062c9ab4b7985320b5a557caab07120e0c1b48acf155e2de4558818b12792de65558aaf07122b3c0ff8369273a24f456d4aaf812e333a555cb79012e2aac1c48acf155e333c0c7836912792de61c18aab18b12abe555838915b52ab610f83ec9557025c1c4838306d22b2c55583e516f20da41c18389275e025c5688acb0f3618248a0817324ca1b0c3d68ab5127223ec55688050fa2189c55787a30ebe3b025bcc16b16f21e6c304914124ca1b0c3d688fb118a314a5bcc16b0762330449e8189031e2de48418c3aa6bf23ec4624aab87122aac5688097155633041b48383155605ac9af53bb89b215129afcc4f1d3f063c49e4e8d88ea133a555d3af0f3605cc9e24097a75e0e241c18369012e0f941118e8d1d3e4eec5558a8b16fe16f40c79323109a1b0c8a08b9c95573a3411581df15564f440ca93b326be16f4991884b109a423436182012282298c63480f1207e1d1c659535f95a21eb49af53d1a7aa2aca555ce8d27a22aac9eac5bd031605ac0da884d0d86450462753d38f26446a555cab5155648962d79224a7a33a349e88adf25ae2184361914115a14f460ca81df0b7a4c8c0b58dc5109a0f54361914119954f0e9558862a767408c9d9927ca7773a7c1b4838307124ebc04b83e51d1a088c5778a81168e2c6c30c85bd27961e6c0b787ad10a615d43038b35207a2ce274fce9f16212bce3d683d523a64bf47d48aff069e0bcc1808af327230a641ce537b8e361eb439b8b1307aa4c2410380f10e722c1a95bc5c5256d4d861ea85bd0f5a474c97e8aff06a60d3c12d830105da445407590fb040e2c0c431807727853a7e1c48e9f15454d760ca927d04022a44078903f0e8e2a62769c5f70ff93a7e04b838304463af474f8c249d87)) (q (ReplayFast.packedGroup 6 0x10be15c8c2b0b6e0da435c838307ca501c0c781ef012e283c47e884f2406272ca09806f085e1cf6120823f051910be58893f70b6e0da43d687cb0f2637ac0c78605118a23ec4648c2f149a43942898c0503f617042b588a10ae230442f383fd082641343fe92dd183507be12f81ef043e2dc20f7c38303de06249288ebc85fb012c2b941ef84be025c1c181ef05fa10bc4e189c127e910be0f783830f5a2f9217ecb6f0f5a2d7a0f7c2fd057230ac2db825f0c26025c1b4842f03de2dbc5708605271e231449e879311f623f40b088c911e2213c3e792030d7201bc39e85c1233a15ac2b88b6711ce2d941fe81fb20991cf65b1906908922014699858883df10bc15c8c2b012e0e240f692510b26222c41881ef0e792246025804f0ad9222e2f493c083df00540f748318cae004c334817d0f42379239ec1ed01ee05f41fb897f138615cc3c9938e885f097c04b8383136e26cc9fa8b5e85fb0e0c5f2825f012e0bf44e189c127ea2dba17ec2b9185616dc12f809706d21cf4418842f2406213c47e88c505f920c60c79413127a213c17ec2fd15c110be089855b00b22c4217ec21f12a245c48748afe80b300b43d6818f0b6e184c1b48605271e23140b1891711f223ec47e8895175623c411e87cf0ce20bf42c483f50d3e0164224807d105e20c4217881711e6078c23e88bf0faa1e7217ec369047a0f642eb854f0fd2234417e888b112221ec9f048d19a420f946bc42fd8eaa0bf239ec25f012e2dcc4e789cd27e9097e15c8c2b18660a541c48aa30f9a30dc12f809706d21cf461788d1141f231458848d1938e272c0ca88fd109e504c0b093f68e7b1f3461b89c7139606543d685b50f0230142e08423141e18a447c88fd211a23c442788a124fa407ca0985e717e21e4c0b0903f0ae21fec209873c8f9b06543d685b507aa4dc4265d3210c510a561c18be484bf0e0c5f284cb07ca0ae46158c330b6a025c1b487ad032a4f543c082950f9a23442e08423141e18a447c88fb11fa225446488f1109e228480f9165282606e43c9875f0eb60584016806f0ae20ff412f849d092a02fc09085dd040203ac0a18a4c84bf065411e927d17d22c1488a81df0602080412f8350941f180c60848d18f5a1e0460242959dee0f3c14a48a191e2213c5d442958f5a1e045f88c0508460a523c0c5b50a1a46ec87244238b8215ac211879302c24d9a14acef70b6a0f6414a8780847b08e411e83508f0323441538c11077e0a64301850711423bbc31490a311fe1e044958762852b23441538c11077e0a6437988a11dde428c14a48d18e961c5477d8c110dee2ec23e6c5b510c6423447888f90f9e1d7c31644cb857230ac1c4838317ca2a8c6178805186e4d5458844798baa132a15cc09707120e0c1b4860d0b7e23441f282230456253427582b915422f8c5878b6f1d22292c0ef8479207a14843e68c0f18320ff4078856d04020584938447994962dbc5508c03210216ec0dc903510962fbc8469143203a11e461a941b18311f360ef84eb207a14846078c19018a182c23a849701e2479c46342b9812e23441f2894d09d608ac111860d0b7e0e241c18369160e05842b68de507fa1e4c15c8b5f14562b84542818f0b7a1f345b6845916c640f42908b6516ce03143058475281d1f3627590fb21b6149c5b18b6518622d9a15cc09711a208ac11183e507120e0c1b482b903ba07ac0ef8afd14e2285c9e58aff18122c4c579936116190ae604b860d0b7e2c1c0b08de50f2615b434883fd11a20f944a6822b0446186c2a9838907060da45b087ad1462283c15c8a71148a304c4308863119223c45248a950b721aec3e64a4989d640f42908a9717b22a62522c1950f5a0f5481781fb0fa6398c02484ab2026038215cc36907ca088c115860d0b7e05842b683fd16c237943c982b9203a4ad480f42b986d20f9430685bf02c215b41fe822b1bca088c5b08793203e0da41f2894d09d618342df856d07fa08ac6f2869104462d84507819508b216f449b8941211a0ef493e8201037203ac078811b022a0ae460e8521180d290e1228243073a26e215cc22b07ca393c30685bf1bca15b4348894d009212ac070841f057202b46048bea941f1e4c1f28a0f203e24dc846927d203a28fc52787df0ff61ed43d04a3186d20e0c1c4809711a20f94111822b0c1a16fc58381610ada0ff45b08de50d2225342758bd710c2232454f8a17149243ec86d8527148642ac20f8a450c1611d424b84950092032437882db14612a7e431884f10c223240ca87ad09d62f845ed85b917da43dc54f852715312fb643288d710c618649174be189d640f487d8521181a2c345ec8c1697b713ac6008b0321b6149c5fc8bfb17b30314305904c97af40745f64b61929a13ac2df860d151e2bf451e85bd1d7a2d845f090fb21b6149c5eb8bd917b630c603b80c50c1622325b0c94d09d616fc306845917ae40f42908bd9248e2f6a22cc5bd0d7601dc0dc914508b12c1e04b88d107ca2534115822307120e0c1b48c31160e2a3c57e8b5f147a3af4a0981df1096213484687190402449c0788bd90a362f6a583c74b07ca2534275822b04460da43d68b0714562b84542818f0b7a504c425884d10a220b45d5871920da250c5b0912716ca40f428d8b6320d22d9c03b915096c32a142de8ae10e9625340ee85df03ca) (q (ReplayFast.packedGroup 6 0x4c8e6f28fd90f260ff43e8906f08a54c8630b8bab11d2175c90353138a5218ec2c7859309c617e4107530d8c0e4e2a5c0c3c3078e2e027ccc60509952ea67cc8ba8a42b063c99152038b7a4852491c195124547362da91cc912716b444948e18b5a23825c1c3cb17052fae5f78bea97f313ec5fc4c1d8dc6307265fcacb197d45962de916496e716f490148278aa2209a0aac55102a9210e1fa8842948b183c5224a4983322922561c0af16e524362de8ac2849b187c4864237846e09328ddc19923753f662df8fd8a037088c80d52478fb20f1c9034c0d870a0674606522f8e4250443f651e789ce139421c93f0a3a720141f451bb8436420a443c7b90f6a404439487fc89bb154c44340b78bfa02dc26e519d83e2083a8c3c475181d37566ea83db07ba3bd28c0c9b113f21bdc502516193961e6c5004e8981e23a228a2c3f707f64602881c5bf0c1a374287ec3fb07f214a408284e2a1cb0fdc1fd860f0a6a12ea555c3f707f2171429d8aaaa19f0fdc33386550b861e846e850c387a61fac834c5870405408612382c5154127d62e483f707f21b4481049f18f7641a24f7c9ef09de14044f849ef93ea13d44f750ad8b9211a2840c3fb07f24c2a834c19d0b4d3b160b78ec4a06b06941b2501d86fa504a803c7ab26513f66306856c8dcb1aa4372866c9ae70f3c1ba90fc9a9f23145d791709a7717442ef90ce9a6f34ec15582b71a6d34ee69d82b11a9d35066a082b7058a35ca6a0cd3b057e35026b6c0490d1a430a043c08725e934f66b68d3c9a4b1ccc396866c86ab1ecc1aa4d1d9a4a0adc68e4d7d8472401a6b6c2b71ad935166be82b71a893f5e09e80de9e93004c0734cf59e92093a677cfd719ea0adc6774fd785860af469d4fc583d645ea7a4c83310e5289e2f785ed208d28665aa8aef169e2d643e68b1a942b285450c8a23144e1f345104c6198c22e4a79dc3d318713af60c591869d231ecc8e94b75879a0f2c1e38b7497070f541e88b829af3015c6bc4c61879e318214bc0a9052d398e12d82ec9ca319d43aa869b27b2092a712c7550d361afa707c05b04c137ae43d82609af31a8c1304d338e0a19b2690c05b0d420982650c1df0c0a07f2647c62b0c5a173c2bb84cc991316ac9864c87914e21f2642c061022130d601988189863171c31e4355832a0f5497e8354983b1a3c165871698331a6c33a93d90066402a37dc4612155191e32186470df5305e60b8ec5067a3d4a60bc32b06523a9a609c5c7044e432a607c42709ea1332606c5c704520752603c21f2781300e087912a980308941f348e7807a04bc4734beb97d6322427a8ca097df141c5f74bf989e213dc6434bef89f614346424beb89de14046474be989c213a409b854897c71cc421b84e097c3184423f851d0e0e2f6e20b84ba88cb1194343804308412f662b19053224d02ce0ab80b3004d20862d9862c8cdf19bc4104bd78e4242c43d99268811f170c047817b03a52ea67ec8f970eb63f5a389c6e30d1e0b2c3894b738592011c0734b6d8276050425e4b678f56440a5b1cb631ea20b0c7274b659e9e0b0c7264b63856e0af47164b6180220382583cb0705560adc79d4b079e920ac47bb4b05960a391c15b8e24960b0b0c15e8f489607063c9a64af395e63d041618e3c95e70acc1588e2c95432a8415982c31e792a8671c82b11c4d2a7e10b822e9533008400a80e694a301641f44a4b90822412524c21b0421291628d8638948703240618a509463025c1f44a17822e0494507cd9f04010aa615482af055a3d4c7e286ff1ca12736809922893874e043e749c1803a06124d1d01327ce037a4aec9a312fe030c4ae49b7808a06124d9c60d0b7e18f2479c7e7156a4c4a15cc467050e11a2048c091029501661c4805915450a562da86288527133c12fc5cf0c4d08f63fe87ff0f7240420f7c6d126b5016602c8b1080e3180c283862680b307bc5268c33057230ac2db8369118a23f44278295031e06e403b893d02c2097c04b938f0f262dc402c88d10ae1016615c8c2b052a0da40c7893d03f60ae46158295271e1e4c04b8369031e24f40b088f30b2637942f4856f033e068c02c85b7118a23f442781b900ee0fdc47891650d7223e444a87ad047a01c4037816902c607bc30982130e7a245c7078e0d19d223a41fa8c05082a009c05180b5103e382c441839105560a4a48bc04911cd23ce1b48097057230ac02c82950b6e231447e884f031e06e403b938f0f2624f40b088d122c23792473c0ab01c123462e08c0480b30e0c5f280591865222e05780e080b30164588442f8b6e143c03b862d215a480a02cc18f07ca0ae461585b7012e156c1c4838306d24e3c462893d03de10bc3c988fd02c208bc1c681f111e2213c521916503721ae4037888b12ba016452787df207e50148c483a30dd240b42c8910105c615c434a828c91170ae46158369118a23f44278441085e025c60288fd11e216dc8b286b9203e1e4c3d6818f109e06e403781b502c223e444a85c1114215c488a93fd082a104c180835104b60a3414c8258885f2fc461981ef057230ac04b8369085e222c47c8bab22e230da445c5b7118a18a43168a170c06143c5828423160510be3d682b9185616dc1b4842f11a21f3a217c18f057230ac4458161085e23464a08dcd141d222e15c8c2b06d2504c42788fd141d) (ReplayFast.packedGroup 6 0x24e48db5075a0ea1f2aa7bc7df20fa53d61d186ed09114136279904ca9e741842fe457f8afe22faa78c4f309994b362828475259953be3d5890ea9db1aec8b254eb8dee28e2a74c803261d539e2df8912a96b52d461754e58b8a10c429084688daf0fe436b54e382a243faa70c68d05a52f561bd837517a94e2e915804908d1238630386bb2716238436185831272439aa6fc5bf27ce5242a6ec80302a54c6e49b90e6a4e7148421885c5263623023e8c8f111861f449398452a9b7297417a8c98a9b301dc078842724a60dfaa6bc7bb1b6148861be85bd0f560f3491048438862210aa10c8031b614dce39c8778a26b142c06386f70935417e78f905f1e4d3af6075913481f73af407d8850924b200c39a852726e6249431c44598c3211d407884f3284208042be88bf10c103fe29480fe87bf11641ef83fd0f26440a1efc5bd00ee1aec0dc83df0f91535629c94d38da21de2a68c52908b5533e4d9845b299b14fc40654cb8f5a0dcc3e554c985ea444aa63c6830da54c7e23a882282a30df4478884f112e459480f901d06fe0d3c1a9878302a20c348508d7ca13f21e484f830ca2431fec8908800a20b0f243d6818b220a0d04196931f282544163d6818b203e4414a3b46f5a11a2eac37a4dc5831637148d5832b217553163d685bd115222b444a88f1109e0d3c80f832f0369530e35d85030ec9530604e846ea97f11d48a188eb0afa46c2a5ec6570cd21e82a5dc7090d260b5295cc64f257152e619e8f5aa96f195433387a0a96b1e6c66254b38cba199c3df94048cbf195c32f86d2a963195432e86d2a95f0e141f354ad84ce41faa55c5af24c952a6274876f09c544161959104a94f0d941ae87b70639529604b83f0a9472eac3f75287809e4a1aa50c41d083642ac02186870521527e1bd837517c9527697e83d5069d48863e58937211a2eac910917aa937012ca28549982b20c72a4bd3a5292b42ac8815493a3924aec88154918b7e244c8eb8fd8a91f46bc61b4435886a1372a46c6e30549522611f824305a1127614886cf2911126624c85cf0939522e1958f92a9130a4414486ab2051521e40394350c79472622f91c8a897512c4a0548582b20e82a41c09707cd52063a38de8a8ff1b8c387547d90120fc2a3dc5910b260d82a3cc7890fc951de0c5911aa8eb194433087a0a8e703c42665471a8aa2202a37c6510cc21e7aa36c7bb28d70994a34c35d06ca068418e546784de0d92a32c18b25c5518e3dd87fea8c316342fe545f8c3e02ec05785fd0fba0a92a2ec26505c9516e3c59432a8b31a2c3468572a8af164440054558ca619843875453886a11baa28c68f04b1513e05780e2a89b0a741d1544b877a452aa24c68b0f3d12561a78353061a1a9c24a50ff90c643faa23cf7f056e3d02a22c25b28494e6e3d58c40a3e714ac39c91f2a6e3187421884dc91b30dec9b8484785320b9a421c8d909ce1016086802682eb15349cd855f11d20544202805f0d4e05d442388429f1b3e341485443a6c62a8aa20c0eb1fbb148c7ee543f8da24702a1ec06f0d724702a1dc80502a550e64438db0a4eb1c0c33644c58b2213127c6d27501413e167c28f8ca7eb148c9fa50af831e42baa1bc5b50c5223f4478884f246d49de236927708d550d62c89188a55b1eb495651ed8a020ffc8f68626a8671a4c3d05431873a50be1ab82e6a85b139427484310a9141f630f87df20fa0e8a8adc37b22b550ae1ba914aa8534ac43d0831107414bb613292eca20f0dbc88354278f36158a8e0c383238150962de81b90f9e01bc35c828e84e70a8c1508272a7bf180c9ef51c38b22164c8e1489386d20de40ec81d5184a01bc0b08892a3ab41540e94c41831644ba5c3c79b23a92e061e483c518812dd65ba8b81170d456e9b8858722b523062e2852111811ad635a8206a8473c1c31b8fd0a0f30f344a5857b20f1508623a80f1040248ec266541d83161eaca0e88eda11a2eac4764fc19f823bf431b8fb0a83f07ac1e29112a5431744950515b8c0e456aa0ec37d0b7a24dc42587cb068240724a5c7ab079a0f8c88988a90bbe252a99dc6cf0b8a1484218846708de010c99d48ed879a1bd690385df22f51bce37a86f311d950668468bab040a177c90354178b7a0df43e74ebd8b7a3af2a0ac475084e4e02a07cf4b05623de2a03cbf70f3631ea7c2cf850f8a3e3aa02c3f90aaa169a068c0d101ae009a8d1c5c302f2468a884c26f2211172e2c885a50b953936726855d1bf94fde0cb815e9e8b3d141628faca53b164494e538d833601b28cac5970aae0c741b15109886a01b25c0c3c5170134168c491211bd1340e2d791089307341468185a6930318f431d85391019208e2a68607117d19364c18981004d1256411864c810716bc3cd938d0f96058449c81d30d86168c8ca40818102000404144018a061bd420084948f931f242bc87d09127140c35d8892a7eb1ce495253f18e421fbc87c8e8ca7c332649f08c56a3ab181c2d786bb07fe47543e851078f5a441c81153e18f5a44b29ecc19d01320e1c0ec53d58f764f2e0ce83872385236608488d8a78326744cf8026a25b16e430383ff0f3644b27eec7391fb94e063d587d90e4249629bdc5c50a4218ea9b8c5bd02de4e329b3c2150426164c2f4863aa6c3069410a535d8a524ca49adc58f0c754ca6082874709cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c42992c10d76183c31d85930b161d2c30f865f09ee24a43cd935d196524a63a58f2d0d52531c77e875d1e61197e3d183791e523c9c78591610cbe0a1c13e8367029a052c18780d920264f5a429c90d06f213ac29a851b10a61aec42a82f50eca24bc49483bd11e21f241a0914b26c521565318cab1425214e4868ac514ba3244649818b0f3605bc42985cf10a90f7e307918d06f2116c27585350a364b1c1ef910514262b1480e8ac887bf31245298ab303160f7a963c45b09d616fc1bc87bb1bd21c6c96086bb0fa224a43b282f5076e2892960c3b7166939ce04183b7167132ae3cd816f28961f222b2c379010615942e38cab231a304c3078c310c76200c275851b193229a465c80f1203a315c73985530f4652d4698501d81e216e43d683c9032a2fb41034e738c3e1eec0ce8de90b4e137c1c38e72995753a4655456586f2020c80e918d0c1e4b0422d863f0f4624344018cc515b232640b7914b109a20b43618943296a3ca42b2844b0f914b0627585350a66146c5348ad9193232e491ac18b29b140761bc8cab158e53748828c4a9e4715ec91a44d78c3e1eec0ce8de909ae169a78cc7472491020e78c808327c109262b682491bc93c6604191b69dd30ea4590491385320b52101c3d91a09020e1ec80830c4616d4301862911f24234101901d204e2c42101c3b70106188c1ec8203101e3cd45ac42038106180c2da862911f2225447e88f104063c8c58d420386f216d43d6950e8107020c1ec820318562c4422d89b30b7e18340ef8913101a533c61b89810a4e29341e68c05258e306a489c083040630ac22d84eb162218342df89b3100630bc7748c051e32244c5f24f1986e6409c3e88862922726cc4018c2f180a1eec6f4871b12260da46ea49138d76116c275860d0b7e122c3e8951f1252244c6e894c3009a0f74a498f189dd313ac0ef906b0a42293460d80c505ea11d4078812b258220f2101d51b076e080a3e8c6bb0b7223c43e8858321cd080e041860d0b7e26cc22d855309160f647748b1b07920654101880d299e26042938a25166a54345a0420390062d4c3ef819507921eb41bc83b515f6532459a90e7126e423444a8203069e0774180936ca9931f7c30d906b0a422894a6481dd29ed3ba61bc8ee916b250741e68a812a3b0e1c7834ee9a9ba1eec6f4871b16a6020c30685bf08b60de424583b515f6547459a86bb2a3e244c6e890ab009a524c796833f1dd1547e35d879325721f24814893f1e3224ac1ee94c2aa3b13ac8358521144a2d0417a80f11d1a236c8a18841124e04ac3b180bf0de22de2a8dc3b7169d54661d68b108107020ca88d1b727c32c44932c3ad17e146de1d483b71641020e04193c2970f169468240838106180c2da862911f2423431183d9170e0edc813901d97ca3c8c80e505f87b240764078c371e6b0f3478e4f238c463c225c3cb8716213c261ec9122970f020c3d183790f3644743d695111635020e04193c2892b0e1c789408381061e8c24a85af170e54646028aa306fa062c86f48e18a7e200c32048938a0646da24ac0830f46122c5c381df076e30ac60285c707fe125461785030d7646dc82f889317ca4f841b983c9032a5322449c5030b5e067444988e102c20e1c0ea4495876e30141ff89c51392077c30385af0a9a0e3430c8f230f2a1e64a748c370f560f347848be506e6065487f92fd205e21fc2c487d70ac2059c24a4f09876e30141ff85c703be16bc0ce8f0906d207640ea809902c2293406289349e130edc60283ff09160e1c7844f23980a0ffc2e387a309163cd479192651006107446f8c370086013484683cd03a606241014b87966a2c445a783790f3644b45c38f350f562d4c4018b5881074f0c04186072a322c446158aa302da077c0c5901d1096213484687190402449c0fe80eb149a02fc29d809d028954668ad9517876e2a02041c083278730941db8b46810716bc2a685c909161864041879b162241645f287ad06e60f240ca902710c623c444b85890f9e0d4c21286b904b6027c146928708d905d614c93fc810716bc82c808316222f9481387ad06e64f0a041c6070b9206ac1bc83b7169e2c6c3d68175013e289429d8082aa2b0dcc1be8ab2aa230f6431195111e69474627791d0aa271da46f4550f87920654a87834eaa23448c407550f865a1f2a83bcc93189e16e435d87ad20ed1ad61e4819501e21ad2a86c42729f5542e1c394229e770f5479d5075879a41d29f0c79b0b5e153430c8be527c229343d68373032a14ec2948c0518361aec21392c4a7c3315c5348c2f06e614ec9f051b78c0e0ffc35d91b6a9e32fdc1b78c44a76f11d4a784fab87c23eaa0bac3c906e61eb42d78607276e05d2932c5af0c0e157a0bac1950f5a18642d7860724ca1f2c49b8939211a2254361820706a60d3c078832b02e910d60cd843483df027c0f750758f56252c2bd9074aa1353fc6155507832a252a219c7bd086553ee078847529f5513e164944eaa0b1eec6f455038d1a106a8dbc5b9236d54060ce838703ad52861c3928e9e13528478454ff8f36330283bc3c920ed499e3d59266a59716bc96554fd866a1f1aa7bd4f70bf9538637b8e14a59b17142908638a58f03c496392cca2c70b4c16886f122c5107e85594e1083d53ee103923b29e153e63dd9420a36f157c47286c320da) (ReplayFast.packedGroup 6 0x53c4956843f092a4fa449b471f820a4a4238ec06b0b9631140798c7b10a22b04595819503be2fd447c908d229208022e5c06b10a22b04991855180d603cc63d8c7d1656153e5fa88fb08071b0c8a08bf6880341b447f40f390a201ac56089e513d218642e58c1308b631d4275853b0a7e14a46398c7f18ee2cac2dc86bb084e11d430592cb188a06543d6906f0f261f1c49b8939127e450c47488c920da24a4266854f0aa21004229871f0e3a03cc07a8402a0df31143d686bb0b72440c1fe94f108a641bc87345cb90a201ac5608c7d0b6a2cac0ef86050c5223e447d908d0e32468c40a9155188a06547cc927d0402320c62f80eb231202642e5814302c202fc65051a380d631f44288ac1165618142da862911f242340ef89e713d64b2c62281951f3249f41008c8318be03ac682873705da0bac2d282a1011e021413d826723454b2e035885122aa2b02962c3b118bd10fe2d7854d0f8e4b2c49b894111d2373421f8626908b026c29d85af0a9a171c30c81950f5a21149ad86b925894d6e04d87cb0f8e0da435c91110b464f228a4c0eb22914c8e2e393d8a58b4b2c49b83fd11d2109423451a3a346009a935c68d0d1637428aac5c327b12146035926b18fa21449628b2b219616fc2c9932318f6062ca039154a6470da41ba808318894b160358c830f5601ac9358c7d10a2432c2df8c7b0316486c5fb485180d631d442892c4a46b01140bf485180d648d442852c791b621a4100485180d649ac63e845b0a7631cc2948c77084e4b1c63f86bb09d618342df8c751656182c0ef85bd03161f44991885b23ea05840fe80eb229602fc428906d028601bc8a852c780d649ac63e8c750a7e116c962cc7b22b62fda960c68d0e21100e2018824a52f16f41ba87ad25894a5662f83b117ed49ae935818b00d648d49ab8bf6a1db147c876526b80d62caa91ac37b17ed487e06d945ea40711d493551218cb21c42889c6650e21441620c84bca19b018401350a1818a0ffc49a5077968e2cd41ff8b38a0bf200c8b95041a52a12f280ec4ab253d3cd61e4819522253cc629a845a9e5b17948204f2786024e423ced21f004d0c363ce90cd0d7d079e0f3805b0d420c3485082609e371eec8904f0990960dfa20bc4170ae5052629b81489d3b1f7c1ef4db782c24df2645c60f0a6618ea4c0c29d074924960a88862882b4f9c0704051882a41549f3889100a11fe649287350a4e17942f384e10b421fe2494c4ed252d111e6d79248810709943dd836480d7111c035808320bd1ad62da83cd0f56062c4768d3b11f21ad481740838106111c608806b07b2183c4948f09154524a6223808318220f640358f2d184a30dc1be818b11da212c87a8b10888f01ac1ec8447101e3cd40358928888f01ac1ec89810c1e3c241ec806b13023cb43d1918d088e3c9ca0e8ccb193a29b43cd816f00ee3a746db8183830648424c0c44706f201ac0418a5f195e0f34a0e8ac713021e8c652879b1e3526062e3808300d632bc1e683d908b626cc30684eb101a26042938c8b19464074a8e8c4a9e13171c6188f090c753cb622d89b31e1314cc406444780d6111c6098f089e4f1e8c0358adf26c60f3478d4f09aa2e5074494c3b716b1111e1ec806b299e0de40418ca5195e1eac68189390d86450459c406b80d624a45f28373088e30ac1e485b510560c04a8c8bf11ce70e74588829907722ec2223c06b12522f940ca83730f5a020c60883d90c3246343078c050b7239cc22d863f0c76309440185c70a9a30bc551838b0d76480c7858447258939ce27585350a36293480e8c1a925301ac4948f0927c1053606d814c925301ac9f0806b010630448c68c050c1e1eeca6e8de9185e1c6c35d89290c76171c5518e731e271d1c60d4e7386fa301461786bb09ee48d47938f0b149a0a1c77c814d05e2036c5d8492989d614d428d8a4d1252306a694c60f0a364d6c3d34cab8a3618ea530c53b08b521562e3863a9063008c4184203882e440a035d1b700d60de404182030f261e6c78488550b72546c53083b7065a2c6c415c7ad032a20aa530c7df07b20f2462589d513ae313c68286110b221ea43da87b91ba21e0420b8c570e5229763368701125f120415186ee90ab1e6c3c9837910aa16d449787ad07920654196882b869e22646e68727105524be6258c4f0ad6312242ac7931952325c2b59508840701ac1bc82030f521eec1db8b4f0b6a1f2c49b8941211a373431485d318862c6a101c06b0405214ea658937128242346e6882b98861ad62e986288acb1e8c2fb85e72562105c34584ba892b16d49c143df8e6e4922035d1b70aca0f7c2e38e73231a304c307863b09d6146c03587a3092a0de43a586b50d76214c41588ad05ea23c483b879b0f9112561bc87bb1bd21c6c42a86bb092a1e6c5318cb312530bd4213865f81e2197a42ac37919261e6c24a406b8e960de403586b50fa222b4429c6bb06f220ac17a83e307920edc58d482b8b7218645298a610f5a0f240ca84271a524b1235ad4db14ba324435a8c4880d7154c30f87bb033a37a42d386af087601ac1c383648cbf1d9441584d087bf15941bc83d91ce60f7c3d1865f07163c4c3cd9363220a313a32fce73231a15941ef890d06f21eec6f4871b10a64b0435d865f10aa0bd42888ef88cbf15943ef8e73231a0f7c3d187bb1bd2)) (q (ReplayFast.packedGroup 6 0x55545d79246aaab16d43165553a2862eac91155518b7a0df43e554038b861844a01856eaa9f201c4d9554d8dc61b7c1d1554b814a032a773c2b7058a0b0c7244e1f9dce0afc1638e1e9dcf3d2c15e8e269d173bb4745855d1dcd4b3e0bb92cea4ff0f64a8a8abe86a71ecc1a9514fa286423493f505d8a32417289fc6030a1218aa7f0d14f227d0cde76f8fe1066e3da2aa4c15702f9551e04f88c0aa8b0f64079554380b20e2a2bec52f082212ec25e8771007a11aa264c57d099222fa911c4d1099e160c9114357861e0d5c013825305194c4e0819313044217942f484e30b46083a186c7390619550640493b8a2230e14888552b900a54aaa98d5310fd625444aa85890e4e54ce2ec8208aa63177c2eb908704114b1e47c8bab248e23f43d5818f0796054295ec4fd2a6a23e4a9895328fe3081c10285850b0e17742ef84d321f21fc241fc47509e603c430580c503be0804963886110ca232441f92bc9d4f3b3c19f8ea6aa7f05b49d053d9844a4f62a9ec18b268554ee3028628aa7305840d7920ca55317549544e778e4239daa9bc1eb078a0812a9ad143211a543a149c8650526235c2bb84d0aa6718ac31685cf2a6553f6078908d22861ffc38d94fc96eb025c1c5485190a22dd2989c2212625147e0f9851e8abf16ac2af528b8f6e4a2a986c5ad26194b5627c92d4a55316e4954511f8b6e447a450c375114115d62dd8574a5b313c496c51b38b7246ca5ecc60917b1268e2a989a2a46f16f491b442386ea108a5f6c4f917d9437e2d890dea5c31eec970488d89da2232960d2c1097954ae8ba87371b621f743bd8707220151ce93787fea18707ac5d5908d0fb2430aa0fc195283d48ee07884fd2a5618b42e985cf0aee081491d9472aa6715ec96355318ba618aa963c0f1258e133a48ac0f109fa18ac47c8801211a450c38d8914aa5f4874a93552d8a1e2082a95c4fd0c56473c47c55298eea1dc425f49458e1614bc260425f89fa03c42d98903084e23e412f9143128941a68468bab0fda1fbc2ef9068aa4f23e431555258096096220bd3a3082e0962a91c3fb07ee130a6f9cdf302423a02a6dccd51a763162a51c5590aae0c6aa27c0412745509e3a3830ca45f1fbc2c1922ea2eb20148ba4d3b8b6e062c1ea87b3099634ec2e9902ea83f1ecc81751cfa28642340788207040a16148e74bd58316081a553c5b5284d172e04f85ca8aa32f54549836f154d14962928550888f1a3c22346c58d961b129d6c047289d172e2e493ad03ad09ce2da94da83cf099407c828906ba0a3c17283110d1209ca02dc5cb00b6079a362c6c50cd94fde1b983c907c54c662aa93189bd7062c1be941e92031c2c260485f85de04aa429c1c5051d20ae289862c8f07528c47c45cd8112540228fc30f27ed1116045905a861b041428f847f09c9016e1b985b5032a0f2448083e30f5a0bc402d86290c5a174c3af885f1885016e3d6819511f223f4846889511e249f410383530f9e0f0402d86a11bd6228a0f3c5b510a60dcc1e4882b0f0606543d6861903ce18a45fa862d0ba61734621886311e216243e784450ce21a7c18641e786e60f243d6819511f223f4846889511e249f4621820706a6079c3e754278c02509aa90c79b17c9157e300855eaa3f23c44279424a63b11fc98e4be18aa6187423f851d17c62f82892c61d2249106620c856caa3b11fc9fa551b8c3a11fc28e8be320761c1c38090e2aa3301648e951b58a1e01dc8da551781e249eaa7bd3eb0ad64f4e0b093d29b6f16d435d91a30a1a23f46db91b2880b012c14441098212101293cc71b0ec52456a7b9278916b1afc20388b5122949e627e9278aa1f03c4a7e5445a88a0d4288bc077222d53f693c94f78b0a1342a79c74729e311fc28c92a4a9b70dec8a5425f90ca423446b88f904be1332a6cc61d17c6438aa67c4fd0c06189c47c908d228653225f0cbe129e5486628e847f17c61874218921921c61c1c207903aa1c719b483090e2a99311d493fc0f124fd0a4e432908d11ae23e414954c388fe0932985c52b2615512e218871ea21b1e6c8a0910d0f91473628691cca09f18148278ca0a5934b242b148938f36224a934c4370b4d061e0c38bf48f3b1c8493491b08de70c143ce42bb8eca1bdc37982baa7d353f43e753d782da158a8aec18b06f645729c1c375114243fa9bed01301cd053604e814ca6db140c858872108ea109c46a92590bae16229aecde50ae61704855535b81d64712991c60102de1e6ca1b52cb84ca0a225ddc68d17754ace0ac9291809606128ebc12f05a1468e286862ca2ef0a3c14486cd04b129ce3e68a72a2ab15b48eb8de4a2931eac8a487cf0ba24aca8a4c7ab22ed2c761e483cd1639441e14c82e4a0df06541e4820680a317240bd80509ca309141208366970316bc3cd910690a30f345c04845856e394238ec38b1e29172e1bc85b50792214c196882a8aa310c4994443f9e3a0f7477f4403848a090c1ce414d8a620532079c06b10a22b040798c7b080631fc21f8c730aa2304c63a9407112510fe03585cb188a03cc63d885115821c742a8440380d6172c622819501e631ec4288ac1087e31f42e3853f11c2320c1ea8b2b03be02640a580eb0412100c430471d982631d43039407108910fe03585cb188a1eb40ca80f318f616bc2a686190c021c746398bf7280e) (q (ReplayFast.packedGroup 6 0x2f026fbcdf716ba2f3451c8a61178a45745d84f33a9d63cca6fbcb5d022646340ef8bbd1bee05840c091270c1a116c42b937b09d653245e05627a24e2ef2b12c5e9180d588e0c5883e911f18242dd888f2ba108260788208a65f109c39080f1265e4b8a2eccbed0b12176497156218bb21622913c377244d587e1bb816f229558762908bc0ab7b077cade9126a1ab16ec86a537fa6fe2bea929c0f109f2109c0c5925321ed586e307956eac3314a47aa561791224e8ab0ac5bb249f01dc927561386fa54fa967c5b9032a2fb248dc91b259d076e0ed83a692432484175523f807e48fab08c0ab201137266e490f4a51b0894946560f840223e42bd8626ac1b14c4260560b87fe223220ec04d0839489e0b792269bef03945de8afb151a2ec451c816b1bed58268b990fb0c1a4112a9fc1df0b6254fab03c5b724292f863088be0a54b148c95254c3a9862f029dfc22b277d5816111891cac07087c6704f55844e3d52b00c1df27414dfe5468bb316ba4dfc5e251579366455c4a655ff976e57f65d8908f876e2bea3b3c6830ece1c42643c4ab2391129602484a480f71a8435f8c87211d00c602a80310cf21134247811d00f557ee2e18dd0abef0ad4afb415b8072056aafcc61105f957de15f8eeeabe757cc70582b51c2957d602192da94b712440918a5aabe70b1c1598ef2abe33cbc3e28f14abdf198438b55ed854e039207dc18b0b7a0df435d851100ee03ec87b54c58f5a53140a855eb844e03caaf4c7932801579e11095da88af115c87b54c5831e5312af2c37726ad578e110891cabc3063c450522390d2255c43288d701e21c8491155df8b8a148499592a4a8e751cc98642fd809e0bf2aeecce10bf64922aedc10126c1576611a95c504654dfe1e4837126fd575e03b84f90251050e04c8142841306543d983d50411180621384f909a1176e3008c248b9f16d427a85cf181e450c46b88f912a6189c2e892068b9f16d43d585db0b9e415a6a4cd671aca0d246a455d585322de4ae9c13105d51b5630280c305de1b52ae8c16d0ac1573e11880f2ab9b0f348a655cb843e43a23c1c7831189562e02a818d036551ce46f914312514f5e08080f727ce41540a15341a1061f7c2d2958b042548b610f83e69da703ac109493183e217f233bc60927ad1026769947283c718240b681fc83c3232438c8605126248b48938677081207840f19340ab93182c062904ca41b48340b081b103661f14aac55c7a11a4b4aae2c1992425570e037905a9e3f10f41ff85051c224a7c78f55c182c202fc82755bf83e6242a36ac6d50c5556f6a648856ab7756ec9f5949d2a9156ee2fc85e90a62104406c84bca6734ce48a555b9848a09041ae55b783e21f7c1d14fe188ea3f8426655b58f561fbaad9c611081a12ea973c10f100217dc2fd84e90b46085a498c0c525ce24c2ad8d4a3201a1e3c2fe48b1916218a2a55c79b06f652aa074c0bb0dc603a415255af822a06caad6c16129cd56ae0ef8f34ab5302b40704bc9906a2dc251bc557063908265f68208945328a451b4a2d80d628b25adcbc900d62d6aad3d161141520d65d2879b173901ee45d883500f5569684e80cc93e3187c4f851218c9e4482ad1d46f23f54e26535938914c51176a038c8080cb1174032843aa973090412182e8a96b52d466944d58dce13542444d038f56340a514c06b14513a9e753834129713d4e19f8f52ab430cb47ad559f804e0c14a26559d89fe54d20e7c21920e1070e0e781c30b4d566e1118212a33b066410e919cab3316e427c88c3109e45443e190f6a71b0224133938d05da1abc83f4cab8c1e32aaacbc5070c5556564049172ab270dd4873559190124d92ac7c10f2389563610d83e6a89f099497b944f051d54ce119806a91b7186446a88db0b1221a4a99558b816e2002ac4c2e32255561e0c7837503694c169828800ab0b1c1c3365583a0aa4552a48c60d20aa5242ac0c0d501ba009aabfc1a521a30844868821691df0fcc4775459a8b215cc6f284b70b824982abec68708410a5e36c8296891f123c22684069eab171c32043299eaa0cf419f83291d8d3d56abe832b06823d52abecea5065a3aaa70ec3ad17692a8655082c7056a3872abdc675049d245e48b88e708d155e63a3810f27dd4e5e1b89396aaef08849de55758a76171431c50f78b7643daab9c5c90dae009c045846897af0f545eb55718a7e2024320556f845230c2913d227261953268a1908d03be5322989c5292625527604d85c90c2210349f5853100a211a40bc86d701a648129f8c7b329393d5e27893f09d933b24756832b1ead3b2619e83291d91038e010801501c555b634287a0aad71214274479d89e21e72ab4c15703ed559e1129482aacb1c84aa951e983be47a43155563871230024e1c5b51385558659c84ef1681557e3028ca10e3223ec3154a0f83be16d43028a0ea73b16d48f54a4b844241aa36aca4b025507560f89189207e16949ce40b38b6a1aec31286d50f8d01860ec81d500c200fc0594ff78ab2154c0c24fb99fee3ee43a98fb29fef1d5c3aa8ff6aabb12f426182e30ee6200440551d58b8605ec8ea555b83324f42773c0550056045403e4e1f9dce387a22bc57b0b0a115a81bc1f10fbe40daaacc5bb0b0a06b60d684569f8f1bac1524f5b9eb63d541988fc69eb70c841948f5aaaaf) (ReplayFast.packedGroup 6 0x2a340c793b324362ed45e286b50b7e183451ac8ed17a1226e5d88bbf02862a3444d8bc7031e2f343d68bb124362f142df860d11422354111901b016e26cc5e8880917962d6c9818a389137050c5468bb106da063c51d462b913618aa514c1f1170e43424d6c3fd2b911fe640187f88c5f14fc22d462b831e0c0c6d345198f6e104e18883608287050c31793348287050c51c862f178e39bc5ae8519177a142489f88f908262f04a648afa882718bc5e38143147239bc5ae8519177a44fc47d871911f214243018bc5146a2ee42e1855308262f4490e8bb3033a465c3d48bcd0c562bec8938bb106820ccc24a462b9cde18ac5ae44139cde2d74209862b83be2bea209c143147239bc5ae862f178e14645de913f11f242345e285c3146a2ee4218855313e22ecc3a381950c0628a48cb88fb0e3226c44d6820101d613a4ab58afb0bca440489384132495146657d8bb1266639bc5ae8bc5146a2ee457d81df0c5e2f1c30293eb02f205ec0b08611081a050c51c89b1135a3be4315955f11f202fc84691431d1a14bc28c8bcb17824af407892e324f61c6c0ca8bd12a0a2eca77cc143147218bc5e389b1135a13ac28984fd2ae62f2c5e081f52a3539be7378afa9d1b4814ab94a35828628e43178bc72a5a2bec51a8b5d1cdf57fc8dd8df717692efe8478bb6946b18bc0a18afb03fe2efc1198bcd146a0e145df862f178e23f447885b30b862ec473793e90d724704a2792f7038a024c8de85709cdf1ea49e54a3591f242343178bc7028628e45d992d717a22f3451a8bb0977f18bc0a18a3917620edc5db8bbf1799384e2e193d89bef0ec45d84143abfa2edc0a18bb319d30e14600414395f637dc5ae81950c5e2f1c7098bb90b6657f45db8ce923d603ac1c4928f2b82050a709cdf716ba33a4afe8bb70b92026c7318bb3032a18bc5e38e1302c22bec5e685b5273a413c07580bf0285398e1c292a69c27026cafe8bb719d20e240e84df7abfa556c5db4ce9844a57fa317c62f15f52f3e1b995aa8c5f18bc57b8bb68c5f08a45d88bcd1bee28e4317959110122ef44d98bc50f462bec072879b1cdd18be6fb85c719d2201c5e88bcb1bee171c57d8e63178218bc31d860f01ca2f3a317cafb179a02dc5e586bb147210f4317851b177a039406288931c262f1495d8dd129ce01348e44e6395f62f343d58df7147202dc35d85c70e424b545ae91bb266537de2e38df72ae22f2a6fbcc13177a2f342e380b711262f1422d954f0a522f4496c8bc0977f2f1c5df8bd10f9a52bc5d94bbf95f62ec451a93d5176528d62da953b11fa23c447c8895211a077c0ca87ad06de4ab48f592e3065a03ac5e083510e8e398a519cbc7151a3a345ae48ed83164e0a35acbb10d6a2a345ae818b11da3ccc5e348ed976e28e40c58807231216443d4921b15f62f140b58bbf129a37dc51a8bb88d6b28e45468b5d07b21ad4476822d016d23b61be818b1df243dc5e888ed10951ad65db818b14720df42de8bc70d6a46d45e887df14663c6c1e48bb29fc301641f34ef981f653a45e5457587b22a347f081531df22f445e387ab129a41142ba8bb09fc30f645468bb106f63f845e3885917a21eac2ba8631208a0f9431a8afb02d651dc132879328020d722bac37b0316186405b845b178a05bc3cd85749fc32a340c58f33a6862bea77cca8d1d1b062c57d9343176138760ca92fd06a5385e1e5921d06e244ea708c4ff277937de27581df0b76435492a884d17821c6428d962699d32bec5dfca390c7a183c8798bbc96b7088498990cb016e2f048588bbc95f32eac8a1872109fe48ba57bc3b7176128ee9ab8afa9467062c519908d25a62bea519ca39177223e45198bc720324f7c91d8bcb29862ef2519ca39177206ac0ff80b7146628d60c581ab176e41144039609129a2bec81e8bcb0a4253ac5de4a3387b208b2514c5a5033a06645d98b5d24fa2ed43ef8de9122a4bba05bc0b7177228a457d918d228e0394aca8af7146628d45df880707d928d606293491c3528ce38a8a33147628d44038f3295ef451c51c918d228e0394aca8af716ba46ec57c8bbd0c1603142798ce917962f345da87d91d192be68c69595178214845e74af7a31a451c07290592b2a46345d98bbd17962f3c0ca883f2c3928a65dc80b7176e28a457b8af916b6171c8c680e5147237dc708937b0c762f042758539277a2f2a708ca39231a2ef406285e50c5e2f3c70884f327ea2f025adcb5b15ed2be657b8af9176d2f3e5e58a391c2e2ef2514cbb9016e28a457bcafb176e2d748388e1c945346345de81ff176e2bdc5148b5b81e62f3257bcbb7179e07fc8c6811301ca3f842908af70a162d6a57bce111df2031417a8af69fc32f2c7f08bc0979f45cc401806b179d3f862798fe115f301ac57c4fe181e20bd441f85851fc14ef61e687f0a28f463429d9146a2db040410747f18e42488c07887f0a1e307c484185a5206f40dc1094ed3821e4eba05bc0b72bfd385e285916c9bef46345de93bd01ca43c451c40b7977258245e58afb1bee58a4b12901b17a2182c8c6861b01ca28e4062850b22da386c6758ce90a4218bc5e08bcd0e42385c74687d30fb22ed40f880b72b353a3639084750c2e485c4a78953117e235c0ee8ed31d195896b128a4aac5346345de560987b22024b044df795f637dc54654eb907e)))) (q (q (ReplayFast.packedGroup 6 0x173e2e78a0292c7267c32685cf0c96280a4acc8d512a2226a2e7c99f0b9e25644afc21b21e525664ac864c92b71eb40c788e892b32564505916112c525664bf821f03e225cc31183f7002a00940108959034a44aca5b896502fa16442b985e70c22411c4f7854101c2256c1f2913927f9256e32a801504b239a47fe8ed91eca0d0c4ae495983e2256c4ac92130b2625924adc29912b525660f8895912b70fdc00a8667004a52dc18d817d074e179c2b9495992fe005433380250caa0b744ac83e500b252dc18d82591f9925664bf80eb043e25cc31183e912e22ed43ef880b002a008406f801b01420fdc14782892a521dd44ac824713de25a44d3895b00ee37024acca0b0b6a27f41fb86b92a5227bc31688f911fa24148a188f11082257c4ac4971802a006c0508a0b0b6a27f42ff86110c5223e447e8905228623c44208959051e1ae44c5895f92e245944e9895f1486575a4c5c96922ca26924bfd0830b262594a41497392fe282c4b9916092ff258c4b9c5c112cb0fdc00a802502fa52dc2b84963941625ec4b1898f0c0a26fc0b5943692c7282c2da86d5264625fa36ac16d23c5173e4cf85cf0c9b40844ed45cf93d61b5450690310daa282c31186210b9e170432681991d1a52cc48e821913ea423a326c3f707f2258c326891d228e44aa326c6210c99258e3118621046a2474326d4b3031226544bd89d711ee4d0c96345cf8c461b545059031101e27f400a801b0c9a173c4b1823501422f1c6dc4963941616d44fe84fd0c5a23e48a186230c42005401081990b863a34a5980e10a8244ac73480eb12b203144fc49599316461c4c6464da0621b54310864d0332170c10c891d296519364f989fd141613d441088f9084e16d43118bab0f5607c430a8015004a008400d810121de43440c488e92642175c1e587e9237a19322e7c1f10c4625644b188f711f2450c4b980eb0b9e461c1e5896512be3a34abf50319416265450088f711f61b0c80fd14113951b564ca86d50c4606ac51449b1a03e40c4ac346d593d625ec0f889fd0332073c10b80eb227626c44b384fd0da949c617095b6a28f04e409a8468a11f15148478234a1cb0e2494648238c1e443c5e641f99252234c464860b08ea18541ff9473104607e424b5057a1ca415c8a3522389fe488a928d5f71df5492e0638e669dbb063c1b887b30c2a15342d890f5109623a421389f29dab3b5476e523b93ae25ec1b8893ea37b1c6c17583b9237946c6aa9952689df13bc30185790b06189c94191b0a47316dc0b59338a45f2414420812892e757649d7497192e6461c4b852278bd2411a8f6c7210f661fa28e4c16d1db146f614c89a4a32f45340c583db269945e60b69396a28f0fdc1fd85350c1e12f2149c60503be13f407882932a6a583a89dc7df02ea2ed287bc22b136543ce1c483e6a11f17241fb83f9013e11a2839c3f7002a00940be8fd8a0db27f4331865d0e9228343908edd1d363b5631b8ed4a0af036c3885021932a0ec44e54e9382da3a4a80cc59128413d6e4048c309e7f3dec15b8f3e9e733dd415b8f389ea7179c4004f3385ea0f8a791c21903324942782c18f252d2f361fb801507f600845e64ef982020baa746c611219d39be297870b2b6537de1108f309b4f14fc110845a9b3f3f649d29102979b183c29984bb179a12f25e8c3f707f24d4a5e6c70b01bd2f2e2d591ec978f25ec03b89f2978b07aca324aa1a0422a825e0cf5b1ea60cd47ad4bbf9b3e4b4a22cc18b08b12ef60c792c322e12ee63ec87210fd92ede2e1856c976b18840f8931897670054012818518192ec630690ce975f087caed4b8783be49c496945ed8be617b42d34b5d8b6645e25adc37b24712bee307863895f3062cb0a4af7827e0392546c70924e928ee8638de2919b233424b493583ca16ec1ff80c502da24d214ac6050fb2481c5d7829494730c0c782423984721a8c4884a358b56415a519c24304820404172462b87a21ecc3159170935f088487449ab8796063c87b9321109525063d683c9032a2502456c8ad06e653124a0d41d1d22538a49fc2f507962be489d48a18f5a0dcc17a90e720e64fda44dc42709ee1c84a0892168d6b043c8f7445780ee1aec28890e7127e250483683bd08ad15d60b586092955050e3e888d4816f01dc913404d809a2ec2039c22307cd01360268bb507622bea026c073178e2f3435a8bd10f56050c54680b7176657f45db960516ba062c5d8921b178a18342df837b113651dc3c98dd11bca01348de940126ea3f3431b85749137050c5468bb102d62bea35acafb00e62f1c5d880b717662bdc5db885926650d162fc84ba83c3201c1f44073828601cc3118b5a80e7050c31180b717660d145da81f12afe2f3405b8bb3068a2ed448e8143151a2bec46288fd11e223ec30285b7135e26ac1ec821f208a2ec451c855b268605ac1bd818d1e4622c43c9807700e62ee42b58bbd0a1207821a2cdf715f502de5e68143016e226c51940b7868a226c5ae8143151a1ad405b8bcd01e61eb41ba88a1012e3c54403880917a22f2c90e931a91432f341a2889b16ba1ad40798143151a16fc306954f14690d1644d8b5d02862a340c7834514762e1c1158bcd176e2bec9bf90270b7e18344508862970f226c0a18b5b94662f3251dc89b028608bc35acbb1179a1eb444d8b5d0286) (ReplayFast.packedGroup 6 0xadc1f083311ab619d4125886d111200ec1eb8d5c807700cc0518d1e8067154c01d80331aae35b467840a38002351c61a8cdb00c6353419882b71ab619d41258875114e20a44398839048215542a9855908ca010c3238461177635b40138d59091633c40518125019511960008d47186a336c0318d4d06620adc6ad8675049621cc41c83e104820da412385550aa615646ab846519e20b448228d63012607142e580271a1a1924051909888cb00046a382411ef200f409d8f651a1a211421e844b1ab212c42328d62908b353419882b70cea092c43988b90002351c12085570aaa21140ad8d5f1ac21ac49794c3586d2091c037829090f310f422784511aae40746ac46bd80aa046c03e4649891612442498d591aba050431b87730a91191e0218553253247fc2108d6109161a343e28d5d0eb6191c35e464385c6357a232c5f10b2a18dc2a094a90a910d2e2a980492afa321c21e8d59024e0202191c0451fed000612d83690aa6165c2cc83650646000443c886d06961a0433d8d571aba35b467882c318690d2e000887910da165c1b4859904b60d94191824f005200bc01b8cdb1a1a098e7b28d1e8003165c1b4859904b60d941918d550696154c324909510d600048d682631ab6190c127803b005e355c2328cda8003154c0008057049e55ec66d86811ab611946ab43238646528c6a846499aaa0d2c2cb83690b32096c1b285f50be6155c2ac833107460c7c6a890a5071e19241844f79807a15542ac80ab21993d962a98559038a05fa724c58b28c138e6ae388f89c6338c472482bf055638e2724c2bd1c63392416382b51c61392672482b31ef1296e2268a5a89b718742ca84db0bf93cee63983ff18f52f06ad08bc09d5730941ff8c049d4f3a9c1998331066a3aaa781c15902fd39367268e428b0307c497444c98b0213226e2cdc52a553b7630291e89db316f4a154e938b6a452273bc5bb236908de01d82368dab16ac36a4e078b7a561a700c5b12ba12f2e2df9490891f19e424749f58c062f2a157c55913e90a5e15782969bfb0b2c86c47678dba1d9a33bc5b10ced056e33e815a9bf31e1cab649dd834e27726fad0fd0b9d371684085ce9b8345142e74cdd8b72445a5e8c36d1b892f361bd911e978f185c9b64bbf8a1a46ca5dac4ff2a2d2ece2d792c895731854a5f4aab8b6e42ba53bc4f12829290e9759462882f184420b49fd832a4fc24fbc1f520f927d62cc919493df16cc8d149df8b6e452a471c7bd11c52776046910893a71834a6f49bf879a3cea4dec7e921f21802145c28b03960a324d3c605177d269613780d0931f09c41b2408f8332023c07b498d807a4aba4c5c7e12515261e01e80af1fad08de3409191046d106630884188e9f1d3c62b497f8c4217f42cc821092eb380470383271bfd25c653b83b1157125be0d294a692d30be485e90a492bb1d1c97348e18e8e043c20492e70fe64c1240dc5a123b503d605280f51035223e11385c711c102160c280270336021232ec21b27662e820b8c3b118d5030630480c102e207f22e7c9950b9e19364f583b71395173e2e789951416197444789690c9a089450185b5141a3e64a5789d68c9b282c447865d132a19342e781ff13fa008400d81111406259c0ef85b501e20a4ca67871b12ba061c4fc8e8d14012576a5b8015004226f417582991d1a037c4ae91611be925a6447896f044a282c4ca896911ee23f447888f9211a16d432685cf03be199c01294b727aa0c6c4eb91ab12e2458488a90ce92e31eb478183470f9525be505899512d219343ef85cf13fa259c47b88f9211a18140ef891525c61eec0ca89d692d31974501488f9416173c4ca865d12f6062c50193431395208e0b1881e8cbb199c32a87a107ee440c4ca864d0b9e07fc4fe86630042197400d882317a22aac0888a0512ce03c44478971141a1d241148e76911f2f44502880710b240f44eb89f9032a20fa411c3f7220628041fb9103132a27f450585cf10462ecc30a854d0b5e27cc21389d70f5a065447488df203d208e4f983f72206223c4b4882313f125a64868015004a05fc50294b10d7613dc4b489f712ea062c4b7924f14c525be331865520ad25a64bd816d12d23a5c1158966911f0fdc881848b002a00940bf83f714020ffc447897b04563a4a4b4c4f924a9258e6fe82b71bf125862e3822c913b0e0c1f345cf8c9a173c4cf8963113a2474110896920e625824b4c1a5123a18843ef87bb029e18d4a02496193fa25c45e68bd1111f25ec4b38995140227e44f98bc709e6109c1ff888e913b22744cf896312d2164c4b0896f203625944b8c015004a05fc4fe897b12ce26545028a0109fe05b4836496f92fe27aa4b0c9fd1416267c4b1896912e243a244ec97f13fa282c4cf896312d225c42c9889d0a7e190440489ea913b27f4505899f12c625a42c9897112fe322c5e893cd002a006c050802101c225bc4ef898712c222744ee497f9416267c4c589fd12c625a44b890e912fd262e4fe8a0b133e258c4b489710b4a07c481b49718b4a08844b8897f0fbe46243188bb492ff25ec00a801b12ce275c506923b079628145e880a119ba27ca4b9cfd927a6440a4b4c99f12d21f7c8419213176a18c4938903e92d3267c4b4908312e3088c4f54969933e1884a5985bf0b8a258c4fe897b1402275c5068edd1329)) (q (ReplayFast.packedGroup 6 0x301455185bb149a01dc0c587df17e20d2460d84f9084e03c45e291f517da56646194349869230445228591260d0d2652682fb180a2a8c03b8b110fbe2fc43ed85e7126a309498387bb186609f45f29543293e48fc1e78dd285f71f7c5f88b1103ca056c5fb87d30bce0bec403903d0b8a55d4ab78c110c722934551860b08b2148460d42fb82b62fdc58887df17e230ac17d87f5100a30bc61988f711f2423493e8be506b22934289834927aa2a8a1acc7df17e230cc47b88f9211a49f45f2834b1546149460d84fb06910d2e112819d22210d26619818b26b6283a17dcb11185618143ef8bf103ca271c4e587db0bee1f4c2f382fb079e2f943dd946329ae4c1c38d8daf185e30cc60d85b5052613ec3148a4d11f22ae46088531081e3cac25e84bb16da036c3b3846a85f71f7c5f88b1102b62fdc6158349211a23e417d43499f8a49f45518be5070a0fa21a3d4f318350cae0b08c2505ff170412442fb91ee30ca17cc60512050bde60294f11821056e3ef815b27c10ae61be8aa284ff0874618427d8b7e0922131c19d2932071c1b0425d8b860922128c2d104974ea402642478d1e0d6211bc25505a20b4c38680e0831b4b0438a415b8fbe46da09cc559146d04ce19a833310dd032e406880b07ca463205ec5f10aa6178c94390a708be1302051c2430aae1554371868f0cd9020616d804c80f3165c2cc806385be0d9202bc6dd23f5010e16b804c806f2eb46bc40018be617d41d18d4d0aae15642cb8599063a35446aa83dd071e010c01b80011aa60d84190834717a5000666d80011a6a154c1418d5b007609fc04b8c5c808715640008d350aa64a4467885570ab20c746a88d55071e34340fd832b15fd00ee2a985950b1611b423784ab250d00de6a680011a6a1bfc6ae82bf050a356c3ad80371aa60f8413b8d470d420d244b4403780020a0469a40338aba3092017c5530ab24a42000c00100663432001c7730e1d00060008d53000600ec6808037005e356c051886b15ea348413d8d46807700dc0178d5b0cea000c01d80011aa6091c2ca858b23ae010c68f81cb1a9a028c43a88a705a200f47bc9243048210f415c8d471c4a063403c8d5f0e96032c9dd40438006015c6b080370aa6010c94c843d005e356c33a8d4d014621d404088a71a8e389432140578006015c03181351a3d01f60218bba80c7015c01d82a7006e00bc6ad86750686094443988b90006018c6ab815b089635640a08d1e80c7000c01d85f50be215542ac80430102351c120806301a202f202bc03b054e00dc0178d5b0cea0d0c12880571aae01f46a38081805e356c3508003008621d4453886b15ea00ec12385531a9a383c6808081084210f423080790ebe3562040c6570d1a3de416a407d8006000413d8d5280f319d435086be80af00ec1538037005e356c33a834304a221cc45c886b15ea000c0008d53048e056c21e827b1a8e1a847078d0100ae490c01e82d080af00046a9800304f600bc123828b1a3d00ce001803f04c500be0018001050e354a001cd4d19b600bc01d82a7014621b444480331ab2049c0018d5f0eae0bea001ccdb0066356401780a310ea229c43988330006356c33a875f08a21afc35e86a11a020b8c6a3400399b600cc6ac8127005e028c43988330aa61aa4001824b0482004c6a3805700fa10f4226957d1aad000e66d80331ab2049c01780a310da222443988331172000c01d82a7048e154c2ca858b1aba0b54247875d1aae0bfc343804906960f64210922b0356036c11a8d1e8067336c01780a310da2224439883310d62bd42758133046e356c04081391a02015408d80790b7609740198d4684bb00ec153824719ae152c70786a70d4a097417d818f11d2249c8c582d28273336c09982371ab602043b6843d0006136409c85468103336c09982370102356a099ccdb005e028c43988330002354c35e8d01026633c4090807d00ae351c17b827d1ab504ce66d802f014621cc41986bd1a02000c09982f91ab606341eb876d27750f5e6ad8cdb010300bc051886b15ea00046a980811abd063601d82a703190be601780a310e620cc35e8d0110ea229c4358af50cea38946af82e31afa351a17bcd4d00760a9c67882e31abe1d5460c42378076091c13f82f905a904e609c8d1e8007000c66d418d891612ac11b8d56819718dc6b140039a9a0bdc00140819af20632001c02f014621d4453887311ba20cc41c886b15ea188c01d82a719ae17c42a585530bc6162c6ac8639024e02046ad83d7087a11346ab86872afa106c024848b098233c43b894c701961a64355800304c2351a1ebc0011aa6049c01780a310e620cc03e8057031b09f46a34081824e00bc33a875f08a21af435f86c10a2a01f404085170d361a7c34e85bd08ea06342c488d509a50bde17b8d6285f3154c21e844f1aae12a4a8140a380760a9c805867f0cea35840518d5a85ef18dc68f427f8aa621e2051c5570aa641ea01dcd4d056e0132019c00104fa354a000c0011a8e35341f082b7007600cc436888901460bda125c5570aaa1a0c97840a39a3e35341258d010146358a125c11b04fe336a051c6ab1a9a0f8412085f30aae15542cb82f90e96028c341866d0dba357c40087571ab218dc40540a39a9a0f8417c8d5d0ea2190a019cd4d056e0cc440c824b006619ec6ae403b9a9a) (q (ReplayFast.packedGroup 6 0x1f6c18c8b1b03f20c0c0da8b5507d64ecc5778c0708b2264c4ca85e711c20bfc39b8db10882221a22cca8116360db40c08b751d8a2d1a220d26b04be1dda20dc5bd264618b45a395e111f90bfe5a78a25168213f458d8b550f5a2a041b68b5305fe1e047e58b75166a108c2a243eb82e22c6c3ef8b2102b62cac0fc901b04c74ecc57741b582b605c459581b50bf6292457781f90fbe0fac131845887d72d5459093b31635098e0b8815b1656089451285e7036a55bc5a785fb14922bbca31871b04031d1c95e8b40836b05c42fd815b1656292457787df03f21f6c2f985e70c3e1fd43f98805100e2d4c5aa8b4f0b6a06d41c294af044a098c512825d10561e8c5a388fd0f3604cc4788fdf1f3a1d543e441b596aa18645908319163606541e7830317021eb41b790231b022d1c7e188990b8609740df8de7117905c62fd820102e2292420d4171840206d40ad81f907d61f7c220880702e111063ef85e72ade05c21ebc8072add0bfe1b78fc8836b07e43ef81b505f5097e34386851ba106d610081b503f21f6c3ef85e70836097c3dd819d070a0d84a4c825d085a54ec47d86c3076231bc8a08c6885f30f3c62c425f8c0a1f7c1d88c6f187e16d41b781950f5a097c3138a0f11f203ac44a82ed04b60d44196849484bf1f7c17c88052ac6097a17cc4eb0fbe17dc3ff83ed0b4208942708a5709fa0be2100c20105fe0f5c0fc87db0fbe11041b4837b06da51b462c44418fbe05ac49e818b05f508060fc87df083605c417f81f907ae05ac0da87df100e518c232822b07622e1461f8a5703be062c2208ed91096423410092e301d6102417c4465836a201c2f3863d0b221ffa210c16b2c0220d476742ff83f2056c3ef92c507ae406c0ad81f9036a0bfc3ef817085ff05ac3ed87df0bf6179c9af86c30762317c637837b154e31a446288fd109e581c12681b1187e06243dd8ce12c06518c1f28a5706c201dca4c82ff18c50f5e0fc87df065506d60fc87df036a0cac20d83d70fea07e43ef842108b24f1c3ef81f907ae106c3fa842108ca31bc1b783891e2911963ef81f907ae106c3fa842108b21f6c18c8a3888b30e141f744218fbe10846358ccf27aa19746294421844a17ec524842088830ec4637442d8b6a16ac66344218fbe10841d88a5688431c6c3ef84210e8e0be2210c29305f5106e0fc815b07d71f7c96243d783f2056c3ef92c5036a1fd40fc87df0bce55bc195c3b1157506d63fb87f50e3607e40ad87df02d606d41958c5f18d6406c5c2818b260e50846338c6d18de45741268c69109643dcace8a5686570ec40fc424d86f6504a0dac15b03f2093439b87470b6e05ac3fb87db0fbe0cac1d88c6718da13ec8cf88fd109e581c0da8c3f06d251aa195c7df0bf606240c5821705f70ec45c2425f94ae144c636424d81d61c6c3ef85fb049a097c17d919f076223e447e8c5f18ce295c8469143109e134426796070b0a177461f82012c062e1217dc2fb0e6e1f7c1d88c6c85f71f7c27d82f98762319a12fc24d0fbe0ec407585b714ae040c5c2818b23d5093607587470e361f6c2fb85e70b9e0934275850f09fa14242898cb9192227ec651934b0e5109362db816b0fbe467c1d888f911fa319c8a1884f09a216140da837b18dd07e60ad87df0bf61f4c30f8bf1138a2c445fb81e503f22dc4524901b154630ac302825f149a0bec3dd81a5042e03ac195871b05f23014619824d183613f48cf88f911f6450c55c87190d8613442678425085a11ec26e8c25018219dc70087950f3223ba126cb1102b62fdc0fc8b7104be0bec2fd8a491546406c6158a4d034a085c19582f9180a1fd43dd85f7049a13649b88c2f0302309428991c885f31fd438d80eb138e272c3ef8bf10bce01dc17c850f11f224141d991431082013430093f30252306c60880bf14861364386919a865717ec17d81a519c2518c1f2808285f729342fd8a491546406c61586050fb6179c5f2818f05f630cca4f832b202a213c60288fd202e46a460884fd29e2306a195cc330882381c936832b18090bee3fa8a5084bf056c5fb85fb03f2301c5b841f982b62fdc58887df17e217dc17d8c0504be0f5c551818b0b76106c0fc8be5079e0fac61589a70a1a13d46178c1b26161cd42d087fe87d743dc1158b7507d507e620d87d30bce518c38d8421185643dc11593bf277218fc6128c1b182213ac0fc44218836518c210850d09ea4f7461744218c0a106ca31871b0f76062c3ef8bf103ca1f4c8cf88f911fa23fc9838db1211a230c4958c1b185e08042138ab901d6304461985bb0fbe17ec2fb85f30bce1aec3b084530de20ff4261921f28b9106e0c587df17e21fd44038c33185645349ce83cf01d647145f243d784be0bec602815b17ee2c443ef8bf10fb608941eb87f3100a201c6178c2b0c0a189447c908d24fa2f940ce838506c25264a5043d784be056c5fb822506b301641f5425f85f630140ad8bf716221f7c5f885e7149a097c1ac956f18560be428788f9211a49f45f287bb260e53f460d4359980a1f7c5f88805100e30bc61589ef11f2423493e8349a7aa2f9212fcb11149a0bec602815b17ee2a8c0c58349100a201c6178c331856143450793030c0a097c0758be525da306a1a4caa30316293417d8c0503fe056c5fb8b11069230ac1178605202a0da41f7434985f6) (ReplayFast.packedGroup 6 0x1e0c0dc835302c60d3c3ea909f1af10a762db89a106e20a740c7895112aa213c6e681b9024e18b2492c82b19be3cca320c22121d614fc2f486410b2645b23d7c7392bbd1ace9a28b728c930eb4492405b8792065402d8e3911ed17561b99506853b26841b886b2837f0b6c168926b28fd021611580851fc105de48d81770f7d06b630685bf2576097c312408fa4b2175492e40858456116c294860d221e553c3248a61010a326c66a8cd3195a32ec0478adb0b7606b462c87b3177506b60d68baf174906b6115845b14c2326c306910f19a614a465d954f19aa192465690b10706235c4a98b6d035a1ae415d8c6f037e0a74148804d175a2f2a15dc3d3177106b6115954f19aa116c2948cbb14c2326c56d85bb0c9232b4306910f19a6062c5e387b10f5e13ac8589143124e11d439084271412281c1ec81130576477a047c22b0c1a443c0428cd32a9e33543248cad08b614a465d8a6119362e046fa85bf011e2e945eb93d918b10216115860d221e29842df86492a9e116c275852914ee06b45b68085037e4fec042804d045619240df860d221e29845b68bad13a6387a5ddc18f178d2eb68078e1e853b08ac32481bf0c1a443c5308b6d27f506fe22d85290c1a16fc53085530c3642ac44883371fb2440c33087890d610216115860d221e29842df86492a9e116c275852914ee06b45c08df50aa6186c8728a39010a16940bd81f5292606fc8558337292e57ec329865b0f160a748314085a1ca0e2451c819702f6021253bc6490c1a443c115838d08b614a4aa78a6114ee08ac887906b0b7e116caa7864909d614a41d881ac9703195ca5e8624835b31c46318c6d18ce31943d585b90d76256496c8427178e230c3e881ad15752db62df947124d6189253bcb5916a62cd45908b3914ee2d025b2c5c7043a06640e94b618c1e4492011c0230026071c0be4af593b2264c1d689e695ab3f64255894c95974f845fb49318c420c6c18b94a30f1e24c2295c739020614ac9f74459a97a091411f832882e311640b88a74904314044104abd8bd20e92553caa7056e2d92553cf4f057a38aa521c55327ce4df24e0cf390562270251cc22507124a3a356c2b11b8d17b635685ec946f163c2c886b6941f390c1598f72908b283c4228f7e941f0aac15e8e3c93f7221c17349c19e720aac7a349a785620adc777496fa88e43041558f5092d30fe41fd84e10b9d241e483896905560afc79e49699e960ad479b4907856e0b14a0748ef91de38fc15f8e5891df0b1c15e8f9a8fef02bc3fb48dd815e0a9245ec2c31d45229e443877a9113090c443c7390b9e349243cc1df031637240f14875803e3d22439c615263d21b69d382bd055638ea435c86d10d63aea436d48b10d70ccc1908eb8908b0acc7274839803a004407346698cd21edc01383130f2120ce00980230309006600c800d03092066132896e8fff06748698265294e0d940ac929c8fef00f407347f5abee3bca193c2ad1d723b041938eba8fe71fcc75a8f87065e3e023f9c7f31d6e0c947c147f386760c9c75947ddac2e37423b6c26505121db409d803d06991db614482e5027626323b0c01102ba241a3abc01d0022037a3a6c00f13811d0e0e28735807e05f21a1c2c11acd0ce61a1833906763ab21a1ced106863d72394c6510ca6469c152470f8d264bea360c0492af91afe02c82908d7b049c08d8df28d63106caa493b48d4b1d0c3dc8de88d433a6474d874d1d2d1a7e0ca8edc8d3b00745b04445873a4f3c1d1419b8336111234cc3412559158e0b985628cff17445b345b391fa23c447d86c30b66157c22787c68cf748bc644467591f644fa32ec18b0f5645ec37a902f10d2231c95089570ea21fba324c22b1e61191e35d85110ec9190e80980088c4f06949494625a206459ca7346018b76230c42791d908a9172e33c8035080d155622d83e51299152e308919a8a8b32fc56585ab0b622b52292c5f70bce2f6a28bc7db0fba36bc9f245158a1a54e46db44d99d4e52645e044d38b7e4ffa268c24104860b9a267cbed25c5123e006923c88f71c2c232c0db098111660b9816b1579106e007920e837f02641468291037e246a19bd43329290bfe5e081c7065107e61c192f6836b0e0ca35417182de2c9a0adc383010501c60b882ff02b62cac1c181f902e206d45408b5506f616f417f87bb02b62cac3ed87df0bce0cdc402880716a62d3c9918b471b6e2cd42e0841b04922ce40b0949900e20d8447e818926d1106e9f5856b29321e84a19868508350cde17f87bb0fb61f7ca3481f902e206d45408b5506f6264c4ca85e728c61ac497083370f4650cc342841b2932092413e85c1169e2cd46db873716a5106e1b085930342092492b817c866f05c45aa82ff0f7606d454081f90bce0cdc1b0859303424ffc0c083eb168d0cde0b8899305fe26543dd87db0fbe51a4a3186b125c207e40da8a8116aa0dec2f3949907d62d1c2b986951eba0cdc1a18ed087d70dec0b7879b1d9d0bfe0fc87df02e22c8458d8303036a2a041b687db0632056c59585fb0bce2d543d683eb169e116417f880516a611949d98aef180e106c2898a2488cb17043c08b3485ff07e40b881b50fbe1f6c18c8b2116360c0c22c8a8116aa0fac5a793b315de056c59585fb180e289417f85c1085e2cd217fc5fb02e2056c59587df1642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x432a34cc3b90cbb2eb4adb45858a521d1c99485a11bd111e630a87ad06ea1aec27b90e7084e24dc782914308f10d4e288895911860d4a2c1c1ff045a01aa242cbc7085b032c63d43538b7a01dc89440cb81962d1a0dcc4850ddd032e06581b91912160a065c0cb194a06e42c186cb06a610b432e8a63227e23e484693110fd910b6a1d8ce914c60314284913f2abe23f44788c2506820ccc665842d25f2331a1a9c6cb0372160c8dd80cb194a1974531913f11f242345ce85850fda160c0dc83850d96188c8dd8b9d06a616162c180cb194a1b2c32e8a630b0a1a643ef9047053207cc1ce831b28aa0b4c16b80472b511a6689f80c50a12557c47e88f1178616d46278699184916162c281b88fdb332c96b8c4e8d97025c365473f91160b4a365c1b907ce08a466046758e3219d232ed563037116161c2819d010506e60dc8b46899f1c24365877e8373133c0dc88091461133e26781b90446520a267cad1198a16143f6892514c6032c65280c50b0606e45ce8c93099e062c14c883f27fa4dec65945858fda249453180cb194a03142c181b9140227fc6628b9d1926142c0ef818b107e32cc29088591996161414c93fd073a4b341f28cc70cba4e54188873e8cbb19747d04585819632941ec871501ca41142c28e6690b3201ca0d473f84ca211c81587450e7d1fb63f6892514c6332c6628cc70f56115c1bd8c248fdb10f44928a630b0606e442c87ec924b06e43f8c22b2905161637b8cc48b0732c463444cf8e2a0394a70804c899b201c98a41b9968e2b4426681b91981133656880cb099e1fc4652891d043e298c89580eb0c16300c6608509227e23e48a18c25196611d426685850b062f3466347f18fe22b42486c1611279208e2fb85f907411fc64118cc08d8301c48e544cf98d232c45a343d7821e4d82065c3d7099e322466384cf124a032cac8918d07ae1b045ce90830b26432c5318cc515362b42360c4cf124a0f5cb028b9c899f24940659591231a0f5c30794870d82304c2e3863b09d6146c5a38a63121a324c66381df03fe133c66293950fe232ca267c5b9270e314465a8195099d24362e38c0d070a398c01f8185061e434a360cb47198e2b4449280cb2b2246341eb860f290e2434649818b198a332c61286bb0f5605ac1bd9185049910860b590d481972d1c49280cb10120f5c299903d0452183c1ec86c108424112360c70b0d8229e62fb85f9208d10861dd8c248197331c5a3892504520604065822916ea1e8c1118a7915a2527c9ca8c250b7a108253cc22b14c608a4403903d0fdb2cf466240cb968e24941eb88590456298c111822903022e746628ccb15a230943d5818b02d60dec12684571096324c846852d207a032c8f88ecb023e3aea1ebcc6907ae24943f685c70452322c5a183b118411fb649283d70fda564466247ed924a088c5698a79124a0f5c1118ad3159a202429983d907664114385877b0e362e743ec83d30fda2554393926315a12b365668b9b031646bc6614ad3924a088c5b48ad3173e062c68f4b6987ae249466288072032436a360c77f09761b042604b3d95a2331c54dcc932606313a4dec72113790f5e54d89250c1e171c11483d70c764634275851b19622cf25a2c22907cd2cf65a48b45165e2cf430b87ab0d76256421392a927012a6e04b8a9b03c224962458925198129e653c8ae927362d1254dcd211a8e122c4928c1f17ba309c54d91710f660f444a8895511e21c9c7e28b69044646345fe95931845348669a8d47184e2a6c5d78d2116d134d65318d351a8f0ec45a34d358916249460f8c27153634845b48223231a2ff461187ab08ae0da41f34d21831646bc6114d1f999646bc663492580c62d1a415c5b5124915ee97f882a8af3430c47c882b0af615e48974d0d902a053a680c60526b133c60388f1a99bf01c48ba4cdb870a563266bc1a502b533263118352997f08bc1f3406380c632c61d88c2480c7018c5a34ca38eda387a031c06318d110161c3826513f6095436692f683cf09948e190d301320c3c0f384052a0132461dc804c986b1c04ac2427381260a22031c063178e31ea031c063194a09cc61a8c89a3762e7261acc35190f0e140ce862302b60d4a61ad43b198e332c61a8c2518bb0eec0264c3591ee23f447885b505321c2c16b80bf209e30646124c318e36211a60cc33306824be25edc4e90b9d2f0e61183bb178509ce8dd8273173a313c0ca8bdb2ace298c60c939d01d603c43d68cc5184a32cc1b7904b0f02324a60cccc31992144c76e80eb01e232c45f6c47f0e8e49bc6f44bdba622332a139d1bb04e62e725e9c52f29a509ce3028273189d0d4e40583e884e710b42654063968e31a40318ad106a6188c89e8623046209cc63d8b6900d6308a5e3c3b718492ee627d955280c7018c63448b18e0a0a6c16b406395a20d4c6528bb9123a06940c088b119961eeca82815307ca018cadb48b1923a087c53187e7012e188c458880b184a331c0b58bc586f63b42458c5b70c0a3094663816b06f622c403b8c931d7614bc0938eca97771c2c3bb4bb995a2208e1398c2482d305a44114273918a2e740b588fd109e09cc6634bad853201325c0c0db16f1034e069915e94ef411c0264a098b46484a4a9c62310151e0e3d6837528490d4e5a38ad10373313c46288fd109e581c61241639342) (ReplayFast.packedGroup 6 0x26cc3b987750ede2474325838d18460f640bb838b1e1e3c3477a8f1105de01343228919214623d414c8ef083eb0dcc1be8a8681a7034c358862f17862e7c61184bf01a61ac43068d25076e0f340fa837307c22f947628fa883eb12fc69283b70d62034c30681f517ca0f341c38ec51fa507d664884bf1a4a0f341db81df18461eac06986b10c1a43fc90e81951de6507c4788857060217443e98299074a17e40fa81f30f921e4ca738161170e07f44808c108f93271c30685bf29961f242dc86b9180a014429c809f0dae11ba692cf1b01a5240605f890094bb1c2c49248e38f1609723f5c60d0b7e308caf08863204d14968308d2514b9134e0f9830501f2099c17640d3973e308c69a817701a627fc6608ad3184616f40ef9221079a1e4cad693a081a718342df80d30f26500474d44bf9a6a3302069c221184605dc0698d350d622d844ff85bd19824be449b89391756232415c83b719220f746658a4d1822306c14c87e10c1611d42798fc12866458a15ccc2303b71eac71287ea81a7034c5cf417786f20ae2069c3d901a608b43588b811921034e35885bf12ca183441885330442034c206856b2572159425f80d318460edc4ff842317c9034e0f882210d6216fc4b2860d106214cc30d80d30a4a076c026856511c5034e0f883d90d6216fc4b2860d1062034c2998d350c36154ca068ec309a6080c0cf83a10fc2221c0bb884719213b0e2b283a0935716f44d540d397c217ec0f880d3045912fe0f885330c1a16fc30d85251346438493584be9ce707d424190e283b7183426981f30342076a69ac6b110064c3c5cf48db91b6390a1efc07107bd1ac669a86b11e4e1ac410e8e7307b220341138f3715a6183476192cd198238441db8c1a9d871ac43068ec29e6f29b41c38a2f079a308c52683791fa53cb61b9837916bd39ce3588e731e4f308c1138bc305ea3c6c5e78b9c9e3708745694e73a7aa1ac25b3d013097928f61b9837914791ac65cf83d90d62044c1168e731a6a0f6440689ff184618342df837d0b7a33043d58457076e32446028299259a332c60d87d30e420e74af48b668d6339cc3588bc2967b25444d046b187b220344a6860d0b7e2cf4aba8529027e1ac25b6ce1f00991ac63068b6d0d623c560268e1f1df346fc6cf46b18c1a16fc30d85530532244c16a833722aa19843f086b09ce70f64739822d181344cc6044e7384423be47394f1387923bcc7938c909df327fc5e3c60d0b7e308caf08863178d39ce5ce860d0b7e0edc6488e7306225004a2d888127f5050e278860d0b7e050c4944ef3832a42ec8134edd8f6a1cba6abc7b30796332c9c887d30602355a604c64b03e2302276cc1f126813b46080824127ad18be113862e84bf097c36941db8c1a16fc2a9861b040650040ed48e38742268c188940128b6220470f45259806173c89581f1034a1c2c14c82d524820c3c47183a70a4a4182762d3cb070e09943db825d02f607148bb828f0ed6211a761d3cb070e09943de87b720fe071412e439f84ca4c0482a889105110aee1cf82ba96c3043c39c852727dd234e0bc851e81ff2184469950e81a714d4306855308fe2d8407f81f301a64414182472b8a5e3aecad941b98e560a7c0dc461d8c3a1ef493442d5a7ce224416a441988320c1275dc48327d6103429781792ae5390e23a8e429223195433389109d731cdc77c4eb795b645345d24eb5a022200228bc51727c53ace61887e88427040410985e927ad3a6e9c88c9083b7262c47181da834f069c135836283b741840ed866c9d334afc1828b609d2f089ca684e63922a3c4a490c887124111ee29b847a9cb309c45464e4389da480271ec17b083138ee1ce8ec3074538e6ae6818b2bca30da715d2492b722f720b1cacd071a2a2c5bf8163174d389668f8c909413043c50484e29c1f0dc49ab81629bcf0ec461b4dd582f205ec9204163918a23f442788f9175622542db87b307960dc40c781631b0137262a9926b219136be27185ce929346fc4a44d8186e23a7a120c24104860b926bed0c70e21358e29f8f549abf171c6af4d618c1e24026afc53f22d618ea6aec5cf01f1356e39c8d469ab301340618a6a83df17240f74c89846637525c0c70b1701244644383fb266e173a392cc8918b51c8e39187251221355e85989a09aab1ecc9844d538d5e4192515ca3d1d2228aa6a8c1b30246078a6a6cf2d2599351e28d87a69a6b0edc6174d33875a30fa690cccb0099347e3e98ccb83e2411a663c10f2b8933161d68c709987090411f82889303069c4a38305130133061db8c36996b1ecc30b92d7032a421a644ccaf15be322464e4cb38b6245e2658c9af174d32260c7837121bd31a640190da98a316b4850470d8e1a34ca621c13f05b5309e037867a98470edc6194c218c1e307e28d919a903b182487a881d1c0130363dd903497fb257408785a5042912be25084af0bf92f763a385cf1b5d2f1e8138ad297870edc5264b9f87b20edc5654b9d876e2f92107c5e9041d2e6e1d68c6a96d3040c8764b3d8a6a2bea569c3b716e12b461db8c2a959b0eb45c24a9b875a2aea4ffc3b71545256638486cd0efd24062998900924b1de431b8776911709a44fd4859902a518a04cc265070e0264147464983be1eb40c783b718860f24324483f84a64dba3f6c5e921a11b2e11090830b26)) (q (ReplayFast.packedGroup 6 0x355c66841cf87b208c40ed406b875a0edc5f884bf00ca0f6489184bf13fe0e1c1db85851846073c03283d9101e56e403583cd1396175c78e406b870e56e41ec89cf00d6175e0f382328b0b0edc0e78999132e12fc4ff806507b20e1c64481e7870e079a25fc4bf0f9223e484683b70b0a409c5f24585839e2b4a1dcc0f904ce441a0edc06b16f5073e4ff83b9097e2e7c0ed81cf1785076e0ed83cb198e173c0cc908303e21f2447e88f111f6232461185b50b0a0e1cadc82650bae434c0e281590512012c9494585998e173cae28c230f562f944ea8c4d06f2489497c8c4f0f26170c6ea85710ade0ff4ae48c4a83b7308c3e488f91756076a1dcc3b90b09175e1c395b92796164466385cf03e2066428f81d70126189a2c2cb9f0cba330225fc06515a1111e0728611134510760e38852880b071414843db8a221f421abc721177108e61b9882a83230f64a8a871c82a313dc35d876482873fbc94f8e6881f747fc20e8b6480cb0edc07d815118460f640c895eb079a01942428143154506461db8a4d173e03ec0a883cd113632440a18239076e019414c87a3138a27244e38aa31316064417a8405185d06461e68c230fce0f640c88265108e3ea47d3880d0f8a1dac7d1423984722e720c8c3cd03be308c4a5907520f20f8c0c881930f2a1e6445488ab175641a4a0c8719240e1a6c07680c10fae209211cc0fb02a2308c1e681df283e1f543eb85d71aaa0dcc4fb86a321fe23c43d583b700ca30944e485af0f9632d43cc805f047221f4130415182a22b4a15cca5d191505460a8864b173d07d610e85c7164d05461db8b71173e05440d281f12256300c08581070b9e324451e840305321f841ce830f252609941298847097e0b4401e828906ae091c3724177911641820a8cc2301f61eac1db8be5075a2a8c1e5815117e2254415c40fb81f62e7a0a1d613184503ee61183d9028605dcaf580fa82ef050c3258ad28287050c44d8c2301f605dc66087df0b0a173c4ff837d10f2446405f8793131632442018b79088e4dba0bbc143076e2f9461187ad06e63c4a07dc0fb1785050e0a180fb076e07d40bb89af16e107d60a1889b0a9a308c1ed89af0b0a2a2c5bf81f517321eb40c78cb30c2a2074425882d07fa08244a18425084e505c5ca86b90b8a14ec23343db82861f7c07d8a3d145d05de8998a2e8287050c07d83d914da2e9c40695e302ed050e07d814282ef03ec44d8a6d174e0884abb93b90e49050ea748cb114d903ee07d8cc1173e0bd41db94e9185d03ee34c81ff0226226c1ec8177170e050ca7c93d5045a3bdc1e28c6d07b60eb40ff811318460f641168a9b10f203ec0628c63231a31920a1c1431a652e1e66281778d32308c44d85af076e3304a748b872a0a1c6c3a393d502ee2a8c6178c1b02da452cace884a970f050c5ce469999822e7c34c8ad2964f183c645880d04fd2be60b0806f16c9226e0328484841f083c13f47658e421d9449391431756226a543d2031fb1294e9b583a2915b063c4564a3d99963242516d23f1795284627995bc93ef0f5470e44d38be2134a4d8c96923cd267610c8d5e925f1f8c497498d82624aba4adc4f3299124461fc8910923308a47ad45cb8926172a480c12f1319015e3b4805691eb1824700485784565502421c0cb164d1fae2e18e3c8f9323dc61143578e7a0d5a0a8c18f02a11dbe2dc920c8de716f44d8449d9986127236bc4ff265d197e2ad8f1e8a87100c37944d78c2e54c226ac51119b9134e2f284d4842725a442142098b7a256a0a1cbcf184504de0b794aa81a713e457c406580ca034c61183d9026e197c0798acc826f197c069845b0a52173c03285bf075a276410940658cbe034c032891d18460f640798ad280cb01940698c2307b2050c1b98137145a03cc796413786fa0dcc1b4845b0b7e0f64104919d250204dc51e42099366116c306861b0aa608245088ed92999050e06989b30c1a16fc61183d909ae150c5d8865f0c5e3cc45308e972bd620345ca8b99133a2e5c5d181430e3637a42d287b523aa455480684d325d1197e0328bc28a87135c0698c2307b2150c0798b7f178e2a2a2a1c06514a628bc3f58a1289af019406989b308b6183430d855307b2082476c880d0a7e2f0a104c9b308b614cc604880c80cb2e7c3b783d901a626cc104880d08b616fc2a9854306d2197c0ce89f12a0a076426b86af00c9197e611854306f20dcc5f2454387b2034c4d98209101a1dbc089845b0c1a16fc2a9865f0f92067446984d70f7627c48ea8e510a8627dc36b47c981a6308c104876f20e21f2417a83b715a62f3c5f247c99846315c5d187ad1e25197e1ec80d31366308c104880d0ede41c422d84eb0b7e154c8c68cab076e1f244f8950515a630bc6028c1b084a1c6c17a86bb0cbd1f261db80d3184608243b790710f922f9456988a118091f266118c571746326465c87ad259e409a3b7cb9f07b2034c4d98209101a183430d85530f923b641db8ad313fe1dbc6178c1126f6588c60d47c987b2034c4d98209101a4634604876f98460edc56989ff185e03ec60246458c1a16fc16d82d3015e105225fd3fb192108265cf811301a616fc64589b308b61dcc32288030ede149c29c84bf04121ac613288468c8b039478a420998462b4c0ef83b71982301460d8be50b72082225fc0d308b6) (q (ReplayFast.packedGroup 6 0x2952353c4b70d4d244633589109243090449040f581e203d24d5c37313552f0e00f8e728ec300743b04bbd8fd63aea3ffc3870ffd197e245865e8b070f642c146698cce19a213ec60d04f92ec646288fd109e230c47888fb0d8623e42db86130a1a1aec8739559088523a608785cf248103de3f192e48123268c04880f6888715340b688f511d2110c0d94b93a3de2ce25aed16f17610f4e8f29170852b2aec1e98a81052a2b6a030c19900c24692578caf100ca2e4a200c4f516ba10048d44bb9990601945ac4bb19f3230fa5d1ca8127362bba5cfcebf1f5a15747dd4b9d8bd2164c7684b6983fe573a28bd17509a2179c867410382062da42d1821489a31cdc2688441900a1cdc8ba8db10a2e179c220476f9b8a1cdc26844d58a2201dc47888c3109e135228ac515035e437405944d58ede13520b1c7ad02c52d6e3a3810f08112ba60d5855b0f4606045ba83ea91cb1e6c5ad48cd98e629645748ac08c0f253406545dd91ca177446645ad8b5a181a42fc0f1239e20f4063885e97371f6459041718ab601940b68170971b16f40b5837b2c01229e0e29582899f133c45345d9884e16e430c81950f5a17648fa4b8796aa01946404b839682019463b4b7b98fe01945a94b4397222cde0328aee964f12145a349bf980a1f0c60d485190a226fa574cc8118ee1f0c5c84a45948a163c6ad47c3884e13e430a85bd031603c492980d323ea1f0c2ec4745983e1da46a3467f8e8a4fe209bc5bd0f5604dc3cd867e849f46441274a55971a01945744a1b94aa019450d4ad3a93e2b4a586c61717792b8e2e392a695a72a8c1b78ab2957f154455f4ad196222b445aa4a9395262d52568c36f16352b3691192d6953704840938e5c937f26fc6308c468faf1f5c6414a7d97220f5462247d78fae2e424dfc9bf14f90f4e55d83d315152a4e5888a8387d62a0222fc2910512117c355908885770aec9314a7d97062dda497c6a509a237a43da870d125e1c3433682551225297e3d6919894bb06045868a7d07d62d0a4fbc06507b227dc53f4a5380ca0f341e58ae2948313fc8e74a3d89fe559237bc50b0dee492a06ac48301aa3582303c6072c1527fe08f81251b39048e0918dee93ef01942c18a6e93c3141459b49df89ce13942c785e50c7519663278658936b1a3c16787168883164422046598cb21c5a4c8c9b5132113b65f58c95194e13b465b49d58eae07da4e7c8810651140e5f78502936b01944f049a387f20fec6d74999802e471a4cbc78728650036006801701bd263e023875702fa105a4a5c0af05924cfa49ecc2906ea2a723a8c7511031245e15380de868b17a41a2490d8bce42420b8c171152524262f4929a8fdb199c1fd8bdd0fd9124e053849291c7183c81d48ab950601dc59b454ba156152c853489b862e1e42441d1dd042d21f620b809686cf0d9c3db888690a70e6c3c7831e8dcb1b94148482b928e0d8a412cd470b1e2912107c21d041d033e09080ce903b01dc64d4819a17e35e23f6c3f917b5172e12190611f8d124e01a95a5080d033e01a82c10926172c84e80ce8d4f1a3493042618b62587a02fc6a700be0982107c199041d140e5fc8c8d0a06327a3f3d1f3020a1ce448485e50b1e45623f2cb3b07fe2cda029c0530bf91f5e1e983cd18bd1f5606180c914bd1f2e88184a908b51f2632990a88dd71bac3f247a980ca182c63a4765990203cc5c8472b82fa5524a424725904602ea38ec03d2416037a372c03d1f191a8e32995ee8d33170c8df96172bf505460a88c1a8cbb4d8c56d46498fd61caa030c061042905262e181488c4f0c140139061289905264718de481b7036c0a445d787aa507a2c2d06114a512fe29084311a9a245c73443b7901243ea047c4f70b761ecc3908427011d0eb63db831123250dfe2e1819d04ba37943db878b06c108ee1c1881883b7096c61841cf8f3633520c8c0c51481058e1b7922481531ef44c7406b809212ea032cc9100d606ac03283d902c620540548231087d02a60c880a882c702a41ef8163015201ac71c8ad3032301ac0d5806507b20edc89e926482c702a40c8806507b220540b18153173d064605483df02c70eb41ec806500d606ac6118c6b18563344a0e913d174102a61d680a900d6308c0d5806502c6064461f87c911fa23c403581ab00ca308c1ec8a291a0a16443d495510f2605d40e78485232e2dfa0e7c7c911fa213c0358c2306fa37940b089df16fd06461ec8c3d1452073a0b1c0a900d6308c1be818f0c9206443e4934d11fa121411d8acd00d606ac611837d031e4d34242938f0f2636040b087c911fa01941ec81db0e6e20540b187fb0b2216943f695e082c701ac0d5806507b2179c2fd816321a108ee0358c2300ca0f64682859102ea57820c8c06b1846192403281911735076e0ed90d10b2616947a98de483b717a42fd94571bc9064603581ab00ca0f645148ba082c7308c035837d0b2606244868de48153058c61f81db02c60a9c14c87c911fa213c03283d9101e01ac611837d03560e2c0c88f89046a08c411d8101204a3a1c0c480a926f24d0c49e837f110626d402a816883b7058c0328c5282c701ac0c781db1c1e3314611806b031e076c9a187c911fa06ac1be934d090a192403283d902ea57842c9902502c5076e0358c230c9201945d08c6b00d6063c0328c2306fa) (ReplayFast.packedGroup 6 0x562c01a83f30cfa23ac246954b106e22dc40f840709ba281a184cbf511fa213c47d86c30e3223e484681df0b5605b436a818b23e2078c47a8e070611137635d86d517621f048a944438316110a184c7950366562c0528ee7006a20bc84a88170612209a24bc09117090d5e4a380a8837302440ccc3b116e103d60aa80f482532a340dc852a8123125c201856306ae02440cc862100ca153c2e1849703e2571466380eb0b9e37545c38c7711ee13f447c88fb120a450c46488410de631cc9f58c75018a4744ae48129084a0ff403784dd08da37e42b846f38aa6390c6078c7508e61844a0187e10bf9153e1ab8065170e153c63d46b182c6311224bc49706ae019462f452f8b9214bc308840d0ad61f8c25e85651cde111a2b1c56306ae17ae0328a588ac73c8c048449786ae0e341d88aca872f1cfc16d435792be02420c4c0cb02ef05cc1d8886f0f3631ba048c1770122140c1ab839702d6188c0328188812305dc3118091046a0d5c48e806525890e5e032817715810d5e556817786ae05dc038856303e20eec53b435782ee01c48ba85eb02ee0e5c462835711fa213c47888fb1192158c0f880910c462f946198497031e45949368b730f5a0dd435c80cb00de53dc2e0927718220ff4ae488e1183517ae0488a4c8ac705dc1cb856319ae25aa2b1c39706ae550c4628be5031e23f442788f111f222545f88c33293e1eb43c1825b0bd60e3c1a84497986610bc602441f8b221ed4124435799ae05da16ac3e5052105de048841f03e2158c1ab891107760134665829908061f8416a8445003a004411b817685ab107c2b1839706ae0eec0268299073a332c3f085e7080624440f881a522560c3c474840305320e0c05491c3092e2a3416a4357872e231447e884f0b6e158c90a841f03e223e41dd804d0532140462d8c57088a40b4075810f06ae31322b1c41f072e231447e884f11e223ec4648091149a30dc2b18be5031e1ecc3588c33293e10bc9368c050196410ca7b85c1183630444d686f28d6301646644563918a23e4302912b180603ac60d84fd147a46c4617871b0ac619be358804c8ac713f446289051082030caeb8129180a01bca1f45018c4613264059314883f0e5c46288fd109e16dc048841f0a0213240b583b1242a30fc637837b178e06c2264c5011222231447d871911f22eac2db860517e230dc4e381e507a60ecc3ec8be5009a069461987ab0fd213249a781fd182202fc02c823b01521c2c16d88b121a60c4c295c2550cd9132638d88c511f62fc40d281e511f2450c302816102da032c02c8265047647148698365062603ac0878591183609242648611276e3042280c8c511fa213c2db86230a0205ac1d89215187e099411d8383101631bc1ae81591789140646288f9175616dc3028c2f17e230dc1e987d917ca30cc90b92330e36563c60d44978806032c0c087a30daa3a9cad38496883f295c1e8c3b114990e5e1e88071072e07c48238c5d15450f4656f850115460e5c0f888f312ee25e456d83d115662b4c2da88f715b2058c47c88fd01962eac47892ad0f9e1e4c3cb86b9077630640268ccb0532179c3e9844524be15cc6f287e900222abc2e0871b0cde107c3858bbb07ca3b32280cadf072e44ac0758aa3012218145098c03159213f48d8871b0d62317224bc2550b090f460488a1315be0e5c68088f91756317455981f10532411c22287d3205a47b40878ac8872f2aec081c3b11545024604881030c4601941cb850307a205ac0c4c3b126ae3a7c0c4902518710f460818bce8123040c04886231452040c5654397812201c492487370c46040c04880711a19040e1e88baf0206087c874896a8207087c8748091043e2ff40818baf043e07b418b83d1118a23ec60d95430c0a184c6198bf118222b4c0f284751e023c1c6938397117d040e0488cdf185e087c08183d1118a23f44788baf2a862f946198c1b15a653b427d8f0b0a6230121e8c21f21d2024410f8bfd0b9e2ebc551821f03da0c5c5ce80cb03021e8c5ba81730cba3b3c1908ec681230f440488065092e14042db88c511fa213c55b450181222f3a24bc09115590f460d280910c4640940488065258a2b2c048c21f07a2024487488c511fa213c2db9215175e1402048c9f507a22ebc46288fd109e23ec36188f90b6e087c29585cf0c26040451993d121d22e7461b809103121404065853d0f66353c2218be687a327d410f852b0b9e0f440808a3321d22e7404880cb0a7a14dc0b9849723c225c22a2c6050c46032c2a2865d0ac50f4610f8605154a2ebc87483d1151d27d651a85b713ea019446288fd109e2a445568ab7a42a3112556c06517ed2a464fa90ef00ca4a5251acbcf13eb254c556496b918a23f442785b7242a4f1a280d3c717c90f463d9821f1466040404884eb12d62a445ce83d10fb228d40654497952a0ec455b447780ca31ca215c06518e910a630291e107fe14044fa84290856059c24b87950f3211da5e7c06515812f2e03283b318bd2f1e0378077287e318a5cec21f27a22e746034bbd84d20b7c75a4a5f85ba0a223c1c18f0f05229e2e188a690bf13cc42f47458c1e1d1209bc37b026d275605689d48cbb156c32e47e387f62ef214ec3cb053917ae1ba8a5e8a0749fc55f44ed8a0613b20dcc7e30371134e2f584d2963b019458e4a558196)))) (q (q (ReplayFast.packedGroup 6 0x2b6a0d9d53b11fa213c91c867c8333500486b93fe832710540df4189ab5237220c3d3fd04a64d74aa4925e82cf100c12a825328b6265c958898106c1040e14886cd01eb100c3ba876b0ee21b1c4b4866d0b0a418414f917e8183516c3c5849c814b1f7c0498089013e150c32a83f90cce0fec2e78e8d17ba2fa204ac4032b3d020e2e7810502ed00ae01581b9010500ae01580830016181404a80c1014a24b428b8c5b276630da060c02b0106181498b80a5125a379a04ac02b0106137498b848d11ee0252015c08301220664041802b014a123447b402b810606e46438083014a00ac060810311ee23e4302892d03ca062c9a1914d185e30dc283807124921c6c3a38c1b07262ae2060c3b1182102960528083801602445c289db13b231bc07a8083018103d65f88c6f0b6a02445c28c6d11ee54f447c88fd157622544788083187e1eb41b78195255a1e043e7832d18c61ae41c48351013e4c92041c00b01222e145f88c6f2a7a2aec2e188f711fa23c40158c650b6a077c1c2819d27b2295c9a78c19010631c2060cc3f0f9a1104638402b818231bc5f8816700e203d40ef802b0016181447b953d11f223f455d908d030e45d463641878b8631bc5f88611030e30fc0ca836f25c60f6c63394f318c5061e3dd891510021d1c6334167818203d4005861117e231bc63885b516ba54f455d8385033a0dfc0bc8265294d05560c584208183030466f8154818303040aa80f500560ec46178c330b6a15ec1a440c182aa03d4015800b076218445518c2f1866062c060939d180a03c41a3415589ba03d604881b91709030668084d511f90256048809480eb044c65f402b8016184406085b50056170c746807502aa54ec47e8a5713b252746318bf102ce061c63693d901e9061e28687d082cf0dbc9ec8c3e82ab125c03ac0c1005606e41e885b52a7623e4846927d0016170c9ec815480570304048802b00ea061c5c240f596ba1344638402b8056002c1d881b922de272c2688c3680eb00ac0058091052a25ec2688ade80570304015818901222e14015c167018216d4245800b03ca06e4a9d88f911f623f484687191186213c081914d03160ec48f88c2f149a27244e29427183601d460293eb02c232840d983b3071e00ac07a4075a11a47c40c581e50c22122c30286bb03261004650807507660e3c07a41938a1a1aec6db85b50a29059e060809102ce2e140c4cabb030f062c9a18bf082cf13740dc40c198de02961d88c32812b0be475b400b819602440058173012a059c0c99311014a05cc4378187039e3164099832d13f902960b380c1070a56e406585ab001605cc05280910326077c9a787a3022621bc82781872b4e02fc6ac8cad03122de2060c0910196002c0b980c103272f2443740958196002c0b980a50b561814314886f11fe1e4c3cd892b0776013404a81df209e4d3c05f94890182059c14c82d70de252d4ad38cad0a26062462c84cb032a073c50b9279125d06264c5819d070a02a438641678312002a060c0cb0b56029430286290886002c0b9865d10dd0256065800b02e621bc04888348017064c2b083f3014a032c2d580910c0a4c444e389cb16e230dc2658be5070a067405487a31316002c05f80c3009a2a345bc400b8ac2064c1f9809116e2181406585ab014a4c4461b84cb17ca30cc0ce83850c5223ec38c81df018227144e389c911fa230c464904f02c2059c28f800b18361ce417b847d182202546028eab0852114ca1e8454812b1ce4291905b012a084a23ec73923de14743d380eb184e4a2217bc5090a1e0bda005c7ab138a272427e80f1001619ecae18c04832715841f980a50226032c2d580910c0a188c31488f911f642344648b71185e077c0c993d517ca06548f592e301d6306c5f68747182250b48248473226a01320c9c09116e2032c2d586050c4630dc26584c917c9002e28788f922864234a87914f01e24b8c23e867b032616cc00587990f2a1c8a2b0c0a5019616ac04886050c5223e48468bf116e245bc93e8c3717ca01c43dd8e63249114ae0b6886110c61c644278d5087e70fcc05280cb0b562fd4551844391fa213c47d871911f242340ef816d031647c4ad781e287e702445b840a5814a032c9c48877014a2932184c2bd1179029629583f30612032c29580a5088615849888c368ac316ac7cc8be488870c24065852b014a50ec6198ce9186e2fd447e884f11f61b0c47c85ab0c261eac55188f508860ff477243098a560fcc18445459562132c56e43f3819604cc5678bf511f61b0cab185448613558c065852b17ea23f447d86c3014a0e342d586050ac621bc2b094b507e630cc55189c50611158e2b180ca8cfb2b7c7cc8ab28ac705b4551454f8ac62e92295c0cb0a56558c2d580910c0a153c0b9862910de23f43cd884f151248545be454f81222dbc542854f16bd14ae67480cb01222f2436a8a8a82ef19543f640a5814a05dc06540a58372029406584dd100a01c48e5852a8ac72dc40b18b7e8a9f0dd458144dda2de379a052c0cb014a05de0bb8bf08613137418440a5819602940dc83b1149a33a4295cbf5091b23e4846927d02ab0ec45f240a5814a0ec461740a5819606e41d88aa317ea23f442788fb0d861c6447c908d03ca16ac2a686050c2605b436a914d031647c40f188f507260e3c0aa83b3014a) (ReplayFast.packedGroup 6 0x13544ca8b5916aa2c4407a87ab0113032c099911c80d34f54030c4d501122014030852300c202244028069012a30ac6298ccf19a22b5c1b6816b18aa16f40d9818f242a446c5d0884b065a22545d58d1f03b50256034806100da024465f4069811201844028357144a2c6c5ac8b4f16aa2c445688a810f6610bc59a8423167214243018aab06821252030c089100a0d5c03680690842170c4c989951432086c030406981120d5c00f806d07ce170c2a98a7905324e4451393fd0292403486795b1037a05ec3c683050b4e099c03482e481130224405809500da098c1f38419014a07fc0158b21144a2d4c58d8b5515a2134c18185130f5a55540c788f911fa2254478884f2889098e03882d108f10226405808906ad02960528263174102260368089053e0f9a052c02b01490256588809518550a7e10d80a5012a2e841318c2a814b2c6c5aa8b1115de4ecc590408980e201b420186a505324e4482393fd1c760c540a490cf0ca6022405284dd02f60a7ca5643578196064c1ab8b1b169e2d5456892848a47106401583db87b62c8220cc3d1169d0d5e0058c5302c6333a0c9cb11001630aa0c4c18904aa094c1ab843482cf100c2df827d29ce194c3db8167285242dc20c81898c1a16fc0c4800f032506fe5388afd06ea2c3a0c4c60d0c3619140c481be8a3f366c6c8855d1a31145e85384bb059e410228ac08d28a510d68308305004e0e8418a858486ff01b45a2426b80160a6413293fd108e0dfc3b5841c81eb040c07a8167131503d62e188d3033a02a4081825509ba03d4135841d0b99104e038847919964f5411742d1999608ba044c66705a60b44a2a958101124bd204ac0710c3e01b4015800b012211e424b8553045e170c14c9391208e4ff471d814903e6433c32987b502f606f404a8de90b4e0a7c26f938c853f100c30f85e903e6433c04a84350f6a440414f8e3a8207067408187a311a6104c14880930112071404a85e706fd104e3668df9082603d2081c98b1d4e071408144dd88060954129862689ab01b41f444d395de086c54044c9899a2b7a250c06d03c1127e24f8c0c875b44ac0858107122201b40d280a92b720eb49c8830f094111f63c2890f0c0603ac078847c89430a64546802716f2011c169449fab12541224bc06d23a512362bc8b5288fb2e4c5a0447980da0f9a229c7df060a0e8a0ecc58f0b460762220cba100162bba200ca2b149d098e667826318d50b6e40489b284c74ecc629406d80da0b6c04b838300b202142108995173a2c845aa826316350b6e02c838305b6110403693c685b7100404b855507120164220806d06d20b6c1d88abb031e05ac63887b308a6088c0f694090f26446c637445398de110e0b585bd170a0f54b0044418882100404b8555071201640368b2115020b6c3158b5885b716fc306883112ca154c30d901b100e01c43fd87fd083e106cab485fd0dce134c24f91010942095416d444187062c6a200c06d08420e0c58d8b5500da10041b48059012e28945a7818f0f5a10bc59a8bcd29ee10a63018b3888031004210c02b07a110061c48a80803f007c009823f04865224070870b05a50fce5d18b5487b72d6458d8b110c562a021e8cc6b076230aa1c9d14b206647c21c7ccd5186e45745d343519bda37842ae8db2869303c42ec41db831e1ecc0ed434796b22bbc5408d3b1635076e1a881db0fd10be653f8d3b16310bde01f872a84eb333c0058b54802f008400b800f003a025212bc4fb0a26287a0a7c7df123a0f940a740f981fa03e40bac0d104ae4dba036c06d012e0e241c181ce80db05d40f8806d07120e0c04b836904ea29fc58c8b4d031e0a646658c0727fa497c3f08a23049239dc2e08b3284eb01b45a7806d07062c6c0ba81f100da0e241c1809715020a646658c0727fa497c3f082490b822cd42178a2482eb01b41c4838302ea09d214ad4db15b509d65778b4f15022c6c69d8b5882eb4c440ba806d16a905d63ef806d07120e0c04b83690532084c9fe839d1c7606643c685c11bd21c6c3a38175162e2d2c53d8b3108f22cfa0baca8116a636dc59a406d87120e0c04b81cf02ea01b41c4805907060da413a8ba119a22b5c6678c53275607c40b5818f1c0e446c425832d112a2eac1a8904704b61f4c75942758fbe05d40368ccb174105d604b838902ea4c4403680590706073c0d9c1df036505d60ef806d071201641c1809702ea06cc0e7d40d272106ce6688ccf18a62b5c1ea87b30b7a2f420bac7df244e1f7c036838304261f7c1c480590706025c1b481990b5216fc2e08ad702d6452c6678c9718a63334416894329d901b60ba838900b20e0c1b481b900da52dc3c984030122188c1c4805907060da40d982751876073c302953b0a8a23f455a92aa84eb2014a1c83ed12b21c2412a8c43045d06ce036838900b20e0c0d987df04270a6482395bf073901b61c4805907060da403681b981222a2c0b58e9f16fd01b61c4809700da06e41c4805907060da461d867d039f16d456d41b98fbe2014a1a819880db077c2018605071201641c1809706d206cc3ef81990b1e16442c985a90b8246241f2953b11f623f438c81b904ea0a04129872b0ae60fdc61d829907460c1403680eb23d6065462b8aa9177e2ac20dcc1b9017e4dba0dcc1fd067a0d0477641b38c46202c0d985b50b6e)) (q (ReplayFast.packedGroup 6 0x3a342e1819d2b72154c61a88810f7a18740ed8365123612dc67741b38c9222042b5414f829e127a07cc0f90b26056a07cc0712492017c1f386c10f7603e430887151946017c8df87bb02b606d486981a10ca6426ca92857081f301b41008057194501a68e1889d070656e402f806907d2202c0388ca3237e01b4052d11528b615c44a4872a81071a24845406da37e1f72034c7150c2225943e49121110249aca0093ff0cda41840f986e3074d017e0348249185601a4124805f044a2e8202fc05f00d209241318b4e80bf01a4124824d169e314c034824900be33441ea806d199e2e3405240698366020c036826716222a8c01591d3186e01a407c8be480d3024403442678366017c133802b164209345ac826b175e0fca135c267005609340d983da84cf06cc112826704d62a2c5d280f9037109ae036808323a6089412480f9052a54f40ba4267844a01b404191d301f20d1a131c3d101f301b4adc808300be13541f38a79272247cc18783110b9e098c443876901f22de44d2910684c74e4418888471cb25752126c49701050926041805f00da08aca3e422580be087c23c421394e629ba100d3ff280206841b041e1927a2f7a0edc6112bf5020e02f806d245a020a0e7c011004a05644154187820a35720bacad715662b7c54585b51f3102966008ad6810701b41f4805f00da020c11583e68107017c036880b014a56e4041880b014a061c0ba81bc830f202c0528175030e10845aa4187901602940ba842102ea2bbc5a7807124921c6c02f806d07ce08943dd85b515022d4c991837b0316032c0da90d30e8e056c132878b1682164ca0084fb0c2218b459c88fd09de547a0bac071002e01b4adc805f208e4e440f983111c5603e4883826f02ea009a052c80b014a017c3358082814b061c05281bd883200ac58840a5830e02920d9c05f044a11e20c3c80b00e2084c02f806d07ce08944058071030e30ac036805f037a100c7538253208e07cc1dc8304830f017c03683e7044a202c03880170806061c0c9904705321a942f481f31c7606649cc86530b8241fc369826709ba0b520c3c06d00be01c41f38225037a061c0d941bd8e56035c41f418780be08940388017080601b47538253208e0a6435285e903e60c140c385732732099c2b59089051d06e61bd953d037106ce06582750302002c541417b982e0cc419983211d49059e511800b14c9040e2008a3e818317442eb4095986e01ce5f280699a762dc2030c2951749017e04a805f00c201b403480c100e6040c5518c3317e22dc40c581670d8244c461b4167900e523a081c06d00c201cc04a805f05f601b403080c100d2025402f8103262a05ac40383b118e231bc3d5837b22ba51dc065879321a616fc306940082070254034805f06550306034809500be018403680c115462f946198bf1020601cc5b8410386ea0f3ca9f80cb0b7e18346b940c187d201cc40383b1187e31c455d8c6f06de110a04ac06100be2c841bf806d00e62bbc5aa8a8109424e6c5ac405f820601b4030807303c20e3415383d9012a13541f38809045218c431b863502ce2a8c61b8c33149a272c5b883bf0b7a185c3d581df0316228c43d826521a60a6406082e501960604075854d02da47c4431852b0b12017c757416780c2040c036809509aa0f9c31a86370c6208a4404807302ce282c5358ba515b6077c0c5816b04ca434c14c80c105ca032c0c080eb135216c48f883350a563b2a0b3c17b012a1354030806d07ce18d431882291012040c03987ab04ca434c14c82e501d6059c2ba81890196267c0604167812a01b4030810307ce1354404863702f6434c3d586350c6208a456c897b0182032c3d18181288618240b98bb31d821d7c76b40c1861e059ca00874328ea03020c4c16b0b7a0dec1c9417b812a1354030806d07ce18d431882292b722024081807303c2283453684c919aa2e9c1c7816b031609340ef80cb109621340b3908d0e32106c8f89465224e03ac65e8caf20ce16841cf4095820601b4030807303c201a40bd818915462f946198b71293e0f54a9f80948313018403681e100e6040c034817b27220c04a0680cb0a9e062462c8adb06da27f20c4c7ab15a648920bdcadf071e073c065410380da01840398aef162207845ac8a25132a264c5aa81030f5613541f3880904522d4c540837b0316486c22b80cb166a059ca7b841b091e0622081cb1b16aa2c44036806103c22d64577806915022ba404ac0cb0b7e1834476406980da2d14030c095083202540158a2500d22a045908b1102062d64030806d16aa03d43d5900706f6069406580a904ca434c11d8365003a00440ac8313205a16440878249168217fc30884fd1386125407086b90f2647042b8817b06721bec7ed417b932a264c4058a8d072e0b5c12a83068207025420c806100e2492404a8cd70056289438d820115dd01a604a806100da01a420c802b1642040c0bd80f596b22d543d580f482f7086c1f740f5944a2bbc07a848c820700ac5908b5910162d543d580f504361ffa07aca2508fa2bba04ac0f500c2025403683e7045e13541d6880a81eb104c030409580c201b40ce80a923760f9cadc84d500d2202c04a8b4f1856299c5018ccf174203d408181df01961e8ca84825502e616bc4c58bd90a4a32a204ac06d07ce1354135806d07ce) (q (ReplayFast.packedGroup 6 0x3d640d78a9d152e2a5428386bf0da230ba02ac05f009a053c24b82b71e8a3afc7418faf1b9e1a0402a844d00fe3e6c1f28fbc80ff06bc67a807e892f017c162804c886b1ba410941b99c4e403c754407380e606e200ac0150869042600a8108825300540944495802a5602247c0151779123600a84d0847b005411e447d802a172a23cc0151105079e00a81e688b300545e14453802a1492221c0151d3110be00a8dd488470054386441d802a30d220dc0152871106600a8a8c882700548ee4401802a150a1fdc0152ae50fe600a86c487ef0054a8d43f3802a48621f7c01521c50f6e00a94d887a300545f043cf802a1272068c01501a10ee600a933a876700544a34305802a0c121d7c0150d9d0eb600a92dc874f0054870439f802a44021cbc01520c10e4e00a893a872300548314213802a19b2013c015004d06e61bf805f009a05d65a783bb185501ce0399563012200ac10f90e907b501ce1bf956300e600ac0ba9563072201cc015821280e700ac0dc8073072106e6ab1802b03720d1a1c8c37f19a22d640488ba72ac62b7ca9e8c36871f32bc1bf839119522ce4048838e8723558c563438f99522ce45cb802b26aa312a1bfc0850fe102261dd808886df0eec5a6436d85563e121a6cfb5069a3e6a1b2c65722250d8e00a8452847708ec16282c71c450d861558dba86af017c5b1804c86970ed4595433186620cd47b1433997160194573432f902a40fa100c7f3040204e2193c5970b3a229217dcd69231e343a16ccc2905a7002c58742a98c2222042b9420186760cbc1004139864e25d2029c13900a509261248e2d058e3d9a124c2c5058639b211dcf610586399a112d4ff199d08061548f9281c73ddc15e8e368047038c001c23b13c6038c11d80031376008c4b6837b130a024461d899a8047038c11d8003044a08ec07180030b6a26ec11f8245130a23dc47e88f104921e4c95680230476038c4cd800313da1f344e8898511ee23f447885b525f20da4adc4023a7aa2742001c2d301c62644125823f048605dc1008023106616fc30680028403038c22c820085a7038c16982008007199432b863b0c7a12c400142d3848a08fca5e8bc08497090c11f9489049505de16989070099038e071805f009a0eec4c940e3880626e402f804d076625f206fc5e72789009600a8243267900865fb801b80ca2c4200ac361002a006c02f86630caa1c5c54c8a0301c60fdc6cf8b6c802b006c02f80e3002a008416c80df010a280a00dca0b002a00943358021003600ac4ca89d701224f043e68195141a05dc9ce42d981c6173c1fb83fb0cc6195430882fa81c70d5c19c85cf07ee198c32a89eb1402017c02682d90e2e27e41a58809140a46046fa896701c6031c37b8e650a420ffc4f942d98672198c32a8dc105b21c421a5c9eb00be013419c85cf002a198c32a834b0a524efc11589a312d2183c8fc82e10e2e57ca1a5c3390b9e0fec1fc834b0a4e496a1a5c9eb00be0ce433186550e2237048c080e306950d864f5835780ca265219cc995067219321a6c7c51f750d2e02f804d1cda0af47de4339932a002c501432b9e4218dc7f942d98b9e149c16c417781d605da183c44b1bb50c0e1628f5085f7548c25e851d0e21010e718804284d709ac7bf82b51f790b6639c896885af0b348dc42d185b22a84026429f8902431c25d42998f56442a14ad57917fa18dc5ad427587223bba137c8a9115e450c6e68c8e84d70aac15f8f9084cf099c7b382b51e81099e15882c51f21092617f9374847701944c9422581222612100c9bb00ca25f20dacfb91f7e40043af8ffa822f09c41b140f981f2045c08f8e5681f33a140928df081eb0aac6fd855d1c69029615e82b31d6215747b94089875e2c82015c383005501a692882ab0fe900ae01581a502b601a402f80890056140402681b504ca434c112823b098a46fc124402b811201a40158b2116aa2e8c5ac81b500be474c07c804c8113336c9ea806900562c8460080f480d30e0c052805f009a50ec044862300d20294a1d80890c46002c0658193036a2d545a9834b14722cd40b091cc80d3384c03441f987ca053e0a782b7058a3bea0a7cee3057e3baa052c05f03f20e0c0a780a5036907e61c183e90706053c4a981b5011207e444e41b3858e3ef20a7cce90113188c04481b30706053c65f41b58016032c0c087a3152506ce9ea8088826704cc47740898366017c0268b59162214041c1808915024c545aa932306f6032c10080e5036a23ba100c38304490226588889d16aa1eac133838300be02248e18265033a1464a1991bf0ae2080420e42678706017c112804c8367024431181b3045e22720d9c05f009a0e140ce85190016170c280809100be4c541f381b3237e50cc0ed85710faa05841dd8b71186616d482742639c1a0adc704424d94ba2d42112d315044a0f9a0fcce130706470c86981f92596259418886cd0d8e04d449040e5931e0392124c15928b615c2052d1c3237e01b42f380a4840346fc13c86cd098a549410041b580be06d2112c05f044a328a0dad4510ee201048e041b38706067405485c327b256e402f82491c3e03940d981b48493170c3b987690ee222044b48291186a027c0e295f50ae108963b892f6840315b42b885e90d0a50a20d9ce8d036506d63f581b503e7387c1a68906836b) (ReplayFast.packedGroup 6 0x1ce401b87231012277c27285f909ce168c10b822c824f0adc6d4411d824e0adc73d411b823a046c08ac2631f5d033608a80cc87ef03e47a182c31c7d0d761ae82bf058a36f21aecdcf056e370a131c2c51e8d043615b8dbe816b152c15e8262806f041401b835d07b61b8c39c810f05ba043405a83050e0e1a2c34686832bda2a9c88193312712202422e82ef0a9618c41fb822c8a97098c1618ee287ef149c2e3828b0c750f6e70f81f32bda0124471430587ee202418295ed09de387a182c2a50a4e090c3d3860f1a5211fc2d08437045a0f6c23e821307320c143c887eb0f450fde293882509de1dea1f9c5eb14390d765d6805f0673544414dcacb04db4b145954197886e065a0ecc41904261b343bc41978d8e09b201bc7390a4e1d2c3fc810d020a0b74087844303b202d41e8877b0ef220241f982c918420a6c075824329aa094c14186c7050a152c0128213006e0c4c1ae403790a20fdc28185c7032e075c2e8870902f20ce47cf8dd71ed63f9ca888a9b006d0ce64288339092232bc2158b9a87ef39546e983f71fa11c260038feb1eda3e84a8888188ba3397c7308da51c5e3904a88875086731e8c2488a5b195e329419c8ddd1246548462c43f794b63f3a1f9c5270e7202d40ec83d10ef6202438143d18ba20b2a0ecc5270e72110c082810d016a2eb415183d107e613bc086810507a22eb429387390886090c3bd877910120a141fb85e50bd218c45f184e1074e0a0c47781d90a050fde5d687390a4e1de4142877b101202d4086810507a20fcc151844304861c24411945b07ee012c02782fd01ea53945318ca5018e1ca42828c928e53399c15f8e448e13043c082810d0e72149c27083db0b1e168c18282830c76012c0eb822c88871a3c38443f784b2155438443f384861e9c3078c2108fe165421b868f097a11f4027844287a3090c02393ad060a183c1e883f3214e0fda391c4e709ca163c99546bd860a0e921a1ccf70686361a354c6bd13fd10d65788a5514a61c8a219c6a90869106e032837906ee29fa205c747065d0e7e1cf95130835048e3108432823f047c08c8da2822b047408a40cd9be6049c0914063806a017c205855d117620ec066806500c631e2256c4ad21890d9e17183668e4b0e7c6f4472396ee2b940b18b8e8e3b0194540415f82be009a1e0cbcf14e90efe1e08065077d045635e8df3022a391238bc68f09a90c5e18b8fa505563e2a18bc2bf062d1c5615281f108f11c467dd8fb10eb23eda387c68f06151bf633c86fc8e1b0ed4584462b962a2cb453a8b010c562c7a381cbcb0e051c2e0238041028d1c2634487788a6f01940488c7c88f714dc23d87058b6212ea381cb2b07570eac590469b8ce6112c34d88b48df749ac2774095812a2a8a2afc8670abd1bde2688b7a85a309f4187940102fa2204a2d93e705a10a9e1da8d2083a30a9c0e846a3854e2372185c2a70615119615386a286cb0a9c1b2404d88ca0132036c2a700d907ce15381f28de725140264015802a013228bc5170099007e00f804c825304a40264495892a013223dc47b0099005e00b804c80bf017c0264659854e1962374c2a70e391b56489804c899f133c02646d3854e44820ddc2a70375035606a804c8d9f0a9c3fb40e5854e0392006c2a700191b1615389d48d830a9c39246bf854e1f22352c2a72a491a66153887c8cfb0a9c34c467b854e48a223ec2a708f919b61538a42888f0a9c22340db81b60132335c2a71df10ae615c804c8847108c0264667854e35f2332cb810099198e6b0804c8caf0a9c8fc4655854e20e2326c2a710e9192615387288c870a9c3214645854e273231ec2a70e1d18b6153933e8c530a9c4804627854e1d5a30ec2a70ec103a615380e88c270a9c6f145ff854e1db22ebc2a7131908de11b804c80af0a9c02b418d854e06322e8c2a72919173e15389868b9b0a9c51d4419883201322e5c2a715ed16ce1538766894b0a9c25245b1854e46fa2d4c2a72b45167615392fa8b0b0a9c7e34417854e105a2bdc2a7274515e615391fa8aeb2de4026414d829a01322b1d39100991586a5d804c8aab0a9ca28454f854e526a2a2c2a728bd0346068804c8a870a9c957452b854e4e92292c2a7201d0026153800881770a9c05d4523854e42e228ec70500990b3e167804c84a7094c0264259854e0962164c2c900990b36166804c81bb037402642cb8596013214dc29b00991426381804c8a0f1c2c0264501854e1c52277c2a70e2d0a9615382a484ab095402644dd8e12013226ac2a70e21035e06b804c89a7185c3d9818f21264352219c1a5086513465a9805f009a0eec61741d18bea17bc2fd80ad139a06ec0e844c9a9964ad483744c587964b7a250d4670801127e02f804d0ae206e224ec00105560ac469c449781120162231ce0d057e38521a6c34d057a0aac6d0434d9b460acc6e34317856a3dc20dcc0cb01eb03d415e82bf1cca39ac2ae8e04814b029443640f5973e0b1c72640a5814a03d472641af869a0ad47be8f6f0f8a3dda073c15d07320c5a03fcb6b185a0f545ef405580be053c026403180be01344838e1f015e558c3fb800901ce00a4024814f026204fc02a807f057e3d1473c8ea31b7a3d1c2318031181606bc01595431e8501fe02f804d1c3e241c05780e700921fdc05f81b91ebe370c7b0844d00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4340fa81cf022648fc00980a101f200a4283801502323e340bd835b0d9a42d208cc54b021a07d430785330c360a1c1c5877f124a18d48d085f50bf2414425d87b702321a4444440f98052044c069801f01aa004c00a841308e20e4a014c013002a034c08681130a661c0c0f88217205a09042c981a30826436c20082a10fc20bac3b4888703e61a5406f4013802600a206ec6ad1b790336066834c8053141c06e4013802a034c2a5810d03ea14cc381912b2426164c86d8013023e48c43b482ed04f6140c07c40138a66152c069810d03ea00540e780290026044c24586e9008a011c024811b024e04747388e811cfe39e42268681067a093a093c1271b55046e069854b021a07d408981cf0dd2005438192130b26436c0f880f70c1e186c08d82e306b9046e069810d0a66005438192130b26436c0f880f70c1e186c08d82e38e0e1da425382ed04d20fba0e7c01501a6183c29985c5207a1b440e784110afa4fb423341cf839e40f400a80d3021a0b8c3b494b906260bac150c2a10e050c4e20992130e050b8e36881cf002a034c08681130a6624940f987330e5a08fc171871508950b8e307861b090612ec20784590e0508de00082ab056a35c20e7c0d50a0e00542e280d3022614cc3688515003e03748168026802b034c2a5810d03ea044c299820d0702141c06a801f01ba073c2e286d10a2a2f4c013873305c60b8411b89fb002a11dc189836688ef544456592c50c55073e1c080d30a9604340fa81130a0e0374921847681bb03740e7447781a61ad4299810d08ee145c00244778a96034c08681f508ee019459a8077150111de2a580d3021a07d41e0c3c100ee11dc5914517970613e422a44d780ca0ed458844d385722caa225c0430c5a05da1dbc65b0c9e222a1c0c0d3021a0a6614c82b980ca0a9214cc34b16210436111959081a70e04069951d02260a6401b82b90a6600dca8e847f0c1e043425e83b72751043623f85332a3a00dc269931d0b8e436c30785430c52012402384bb13821dc45838451089604346e544d38b8e436c3078769207605dc1dbc67d214d0e061c080d32a3a183c1db891915890ede069951d08a90ae6283801f02ee183c23f866301ba14cc28b85c71ab647bc39c8109057205e4142828325110e06069811303560a6652288090e7208b469440d38a96183c0698cbd173232ec5a08b8312324d441db8ac9189a01dc35940d381a60edc5a180d301e20edc089854b0c362e1c22a8bb9231a53bc11684d30532317c1c08c448533044c03283cd132650642978937168e16bc14c8b1089a706545c387ad08aa03c4089861b07aa487410388a910d2255c3f7871b09a6279c2978c7b0b5e135c212809f256d134e9fb82ef0a0e2f4a22ac47716690ede2a5860f0a6624641db83db26a2326c64e8b95166a2b149a38c4881a7152c299842701a62e945d385b908aa2a2c5a183db26a22bbc2a68b7f02da134a22ac60f12322d0a069c4f90a96183c29980f101a6171c48c90db170e176422a806516b22c6c1e683871f420f84a11445589f203c4069860f12322e1c2ec854b19063114a778c5f0703183c48c89e716564f2c3db87bd17ee114c20e83bb04aa2eb40bb40d38a66152c0698adb01e213e421e81130bb22acc9a889f71199034e078842709f210f430a81130e96062c3e185bb01a601dc92991f519aa0014461884f1332321422a8d071d0219cc499858907c21ec43d9889f0701152e80c8c6888e7183c8878b8688873a9c7ec87a287b72024303435b9d4e2f040c0815928110c161cd86ea858b0b1469c82bf1a7d0b1615b82c51ae1049670c8f29024a3bf208ccea706b60ca207cc0f91c7e39f408c8f9684c718e44b0863e83b3062c2de962122f5073e129808082070194a0e8b10806f149c3fc8739006e3f7427384e513be1c8c21285f91012073c03281032626468410e8a2515022e1c5ac8b3516364eac4d54103806e3f7439c931d02061fe429389df09ca17943918809039e07648ff806516722cd483b8263044e072c51285051f563f520ecc065114e2d0c0ec8b86839f149c39c80370e46202459587390a4e00dc27285f909ce168c10b87390a4e00dc391880916861fe439c8037263a149c27284730e4620245c387a90c32077c64182a5175a1f5c62f9209235e1f640e742a587762fda0e7c57f129d040e2938739006e1c8c40489df09ca17dc2f284e70b1e4c747ee87f90206051c1138221039e098e5c38b3700ca0766540806516b225048e28b1a839f2b0c0e78b8716862cac56080bf0c3616f443c84850cda274c5d681610fae58020e7c36925962afa0a4c1c70291040e2938739006e1c8c40489df09ca121c37685f70bca139c21b84390b42168c2c7931d0ff2090c131821d054a07640e78103175a0c140eb844307b613bc37d868b27122a9a221c443050613bc3bc43058ff2149c39c803713be1c8c4048263043a4c74273858f0b4210dc27285e50bee1bb424382a5048610e40e78103175a208c0ac900d004e194c0258304839f09941c39501039e4b2c02580268207286c0819511076228720ecc24301c257b420a900900222eb40ec87a32a02226a152c11f2bda40245d695010549047e0668005023e1aa46d542a584860a9442881d90a96038420a80110f46226a2a5c0cd000a047c6d642638a4e) (ReplayFast.packedGroup 6 0xd6402f817704a20d24010835b06fe51640c9435b897214021acc49d04a234dc292884902ae22941a5c07110150d26ab1825100be0b8c196c3e500d10b8e5e088711d4d095e171825709fe2cfa189cd2b1a1615746984305860a13dc2868c14860b2ffc27d8bfa85c7095c51042dbabda017a169c50100bd0a2e13d805f05160a9602f837f2bd90a2e2808080818f1f540638a2484f720240e683f1039a0b6c04b426988ca5122127ce29056e392a0e6c22b0026017caf6932d10122d8c04ac095012d033634784ee812b19ac02f40939c660aac71f407f8556391a03ac01b1601008601080751012294203ac021012609a403a807f04a24ff41ce82a504f6093c02f80950226008c11786272bda242c3838701096e0e7c145407f80ea09a4049824f0042017c04a85b10aaa1bfc02c80110082017c1ce93fd07d2111418d87710ee617e42fd878d08ca0a3caae80cc80eb09a4049827b049e008402f8177008616c431e805923a64ff403a8317039a01fa152c09300420a8602f806980d20a8415e82b705563b8437f8e0a85433bbc15982b11c1a1bfc771428b98560736afd81cc84d30084a8c82688127008402c8092850f02d402f4093812a044c049894b0042337c02f80930b6201d413d824f04d230ac0e685c30cfa184488a8c1d0a46127c13ac6a50ca64032049c07504f6008402f80950226024c04083e9100a30ac0f995ed0fd60732134c021084209ec1278aff15c22bf47488b12812701d401083e707d21dc43b980931855073612780210196002c2ed85ab04e9024e010805f012a044c145829104d20b740e081cd013e07140498287015e06ea143c02100be02540118cef160a0fdc150841d23de155c48d8787154e15bc14342a180be119496d8881154e15c4143c7c505a501d6010805904f601d404a41b38366393a13dcc2b01222c42127c02126a200840158c2a812b0084526824f19be0dfc10f9563012a30aa13acae11626132c57e424f949a0dfcab18359100a093c6159563012202560158094849f2c2c015954307cd09061e583e3115222bc5d58dcd273e268211dcaa3149a2dc44df8c32844b1ed4806841e825704ac3b180bf058e1bc42ba421184ea3bda104c6032b2d08163a9869a83eb156c11241ef88822d0a0f4c4f90691076634c805e81fb03f423841cf892e017a0dbc3bb0695021604295ea83471b0402f4197aac657aa0c1c78f060905960989610824f090c219411d88060e9a08dc2450f16084a08cc5590c390056293810f002902de0328b4700ca2a0402e810300ca0f640098455167202dc5884103800a14e402e806500262ce40818b4109e63fb41ee8fb2820700143d7405d800a01740698641166d0176069811900ba00146b1871c80bb06ac2c187ab079a1bd449b94170d720df40c5884b2826040c03783d9000a07fc0d591570c2e019429f877d0e3656d44a889550e4e07645ea917b084a0fd402e844903d24f244c48165165d04661ec8b86821b1cc40cb410383160f3437a8f088103387c04040f987b21c0a06ac6f1124900a62f38abc800b019458883d9170e0de43d580d5005201940028b47225a340c59a8937211a2eac9238b210c962d0c1e695eb240e28942ef80f9040a51045a0400587b22e1c1bc87ab01aa00a403280130c1a18bc51281031682149c39c845b043a2d0c1e68005243a50649ad8b1a800b1ce41ec88a9126e231c1f181ef08aa229c2dc8505000a1f3c090844f0d7247dc24c410380ca03543178a2507b22e1c0148ee901f313cc1bc806507b2192c5a183cd01f2542c58d40f986f20f34078819513fa53ec196857709910356014806507b2004c30d871d170e2c443d5837d283a236459b8b271b4e154c30685bf144a0ea459081f116c22d0407b84f301aa0f2c58d891d225618dc0838415091217f43f080f9076a158a07cd4012866502c11d86d481ab07c42df860d1b4e008c03283d90026508c1a5838b175a158c89583b72802041c1d384150ac100a603280131671005639c87228027004c06a8a6b01aa00a400a80130a66289452c83db021a28bc8ae8a4c81ab183c8878029002a035423980f916564e6c62f82a50cc903e6307910f005203e42168da7168503e606a8473002a16f4307910f0c2e00a42a68b2b172205b4525931308aa2e0c21395e7188a0dd40c782091e0a212c46f81b7089e23d206ac0130a96183c536910f177100a62a583d917720f645c38015005200542de80d500ca0f643078a4b1bee4c4c22a8b271706109c2a689af2bce2c845868b1a81ab01940098a2481a70194512402982062cda00ac029002a019400980d318262892069c0290e3a0052014c0130c1e215c48c8a12802b004c5608c1314b1004e2a580d3021a07d400a8ac10a66004c22d854b01a604340fa8015085a4634639807702262e1c5dc8b2b0f5605b41c085070052145c6da81831d2900a6304816d26ca322c2c7860f1a521d1481d871b017e0ff492288f4802b004c645859301a6420c00a80650026322c2c9853301a604341d58af50a0e08440f689090216125200ac0130a664d9c0694013839e034c2a5810d03ea14cc00986b51706115427c8005078201dc38e401381f200a4069810d00262eb408c8aca8027034c08980f90052007c06a85070026005429982c9121211e208cc54b01a6)) (q (ReplayFast.packedGroup 6 0xbc02f807b004a154c04f809d0502006c216808b00ea2fcc0b8819119cd006e045801a80f7023402f807a811b162c2ca846d0d1200bc01680250aae154c03186d100021e9438980f5090a1c34216407b8b16165423686890aae154c3d2802f011a01ec03a808b8116345c1998d8881170cd41a08d1080f700b4017808b011a10f42a98065019e117403d40cf80ca00bc2cc905b0b16165423685530596029c13c82af0a0611746c440a78bea17cc1d1408d8b161654141846c8117154c6878cf305f635dc1a081fb161101ee68b8ce31b1e33ec6cb81fb019d00e61a18d150676365a019c6f105820d0c687833b1aed00b619180250b2a162c016805f0b3a1a24236809d2bd900b637f823f0be617c42ab85950b1600b423686d10d120ebc2ce82c90dde154c2ab87a50066154c28f8b268067155c5ee880c805b1bfc012843d047e155c2a985950b160a147bc8467027a4eb400095ed04aa027c14082770f4a154c2ca85970b32162c0198039005a19c422e93890036106c17a898300f6352a016cd8f1b2e19e401640398aa6343c17d80388067154c6898d931b1a0d04019402d9b2e1d6c0168d08807335dc1a08c24805b1b6414b888510521be2012c02d02fa14b4298843d0be215642ca85e30b16022c26180a708da0104031809f011a0a040008025007217d42cc8a9f07cd029e03180010d92028a045c17d096200b4298894b046d018e15982ab19e500b601785f10bc600b426185530aae512404582cb000205f4296848b0aa633ac6958d311a16029c031408b82fa14c402f852d046617cc29b80751a4246dc595402d847e15642ca85990b161254016808b08da0c8c141905a805b0b2400082cf00be05f42968531091610f42a98559046a48d401c8d2f1a56342c66c8679005a101c45c891f0df900e611a8d2b091608fc2a9855900820a140bf8d2d1a1619cc01c84071166428c0718139059e252c7bc8d2f0002348c14b8cfe827334ac24585f10bc6130c67582cb000207ec24940e381c604e20bec5950b1611a41428466827333ac15e8d2281c7038c4a580010556348a071cd1b056e348a066c55300be03a424686ea806b1dcc3b8876905660af401a8f751eee08147bd40c98566038a049c05f012e0cd404940c784021fcc09c80c7055a3e541928f9c818f08040be8e5a807f032415082d7007e033402f8501018e08ac10f9563108a20141a3cb4f00560d1a169cb5516360dd454040c985ae00fc066805f0a02031c064805f108a20141c741cf857a283a063c0c700bd05f61008975064a394a066c05f05ae00fc0be80cd039e024c169846500421e8419a886c8517283c1558e3480ff01fc71b41cf86c2073c1c1835b0022242c1ce417d8d1e033601f82d704a100fe16b805f0dc600fc0be84ee807f1b8c02f803f0d1613ba01fc05f05ae0a8460e803f044614043b8838b199e02445aa40c7818e1f5459c403f807e0a2c13d8712807f00fc37180cd00bd00fe15082d700be0d5c16b805f05a600fc371839316c50e9e67982b719d90e4e02f82a1045e1dc4277868b080a0d721abc3e516c500fe371803f06ad0e2e02f8aa7160a1f145b183e506cf0d9c16182bd1e850d9e71f82b71c410d5e277805e849f093c15e83570ea60b0c7a6435785863d1a127c05f049e1d543a98e44807f0a8416b805f0a0200fc0bec68f06ad00fe345868f2ac60f943b9835d071605f4341868f007e0d9c0a3438b86ba05641c0cbc100410d9e09a8290840b124410242a185421b8c02f84ef0d1e0b5c05a436184b2017a1adc05f27fa155417ec25100be0bf4027804b0693029406542d785ae26d436e805f008e195c56182ea85af017c280805f0c9a0d2432c846506b61b8c16b8213008a1a2c1ae435b80be57b41a482f9245a01a21a4c05f08ca1bfcaf695630caa01641c185250636273a06ec0dd056e0d221a5cd43056e35ea194c32900410d261b08dbc865b3a8c1558ea085f325bc02f42db84ee0ba2134c5550e0901a6034817706922014404832d0d16017c24e82511a6e1e7c13487890f162294039839d0d8901ceab18073199e00ac0058aed05f22d5a034c05f02ee0cb424e82511a6e01a4345888125622294232406980be05dc1a48809093a094469b85e90bf60d2c32282db096e2edc117806885b70b6c128434b82ee0cb402f805704a2574c034434982ee0cb4345805f093a094469b83650a021b4c1c0834b069240a4add85a8869309440bb832d00be140425889c100ae2c1c1a486f68697017c1288177065a140425b85790dbe0d6c02b849d1a6e19142d48fd90ada515c40543498ebe1d4c1c5432d80be12741288d3702ee0d241b3835b065a02b41c9839f074e245c1a59012874f017c12895ed096212dc01e804525120b5485694c70d5609ca1cfc32d07cd0e4e19683e7069202b4117438186b6199a056c32d00be05dc128836706b60d2424e8d370a021b4c1c08b07298e17342d980ad29e2003408882ea8703017c128835b0a0212c41c084b713821b4c2688807093a34dc35c875f0ea60a4437285c520ba06ec056906507173cfc1588f4c870308a442a435984a2017c065923506b10cb6196805e86cf017c19681770692094402f95ed096e57b401082e31d4e076c3a6867a86bb3a9c0104359934e3a2a1a4c34906fe558c0bb805f0042) (q (ReplayFast.packedGroup 6 0x77c893816117ee05cc1d88c7b18be107ca40401998fa2dec2898b2b01222d0c0ef811313ca27a48cf88f911f6423438c91f101d603b4077904b18ea0314893816b02d2228c00c8747102a102200cc09104662d0c5dc881122de386caf683be80072fdc5958b87009a014463d87a308ba05cc0018b830762317c07f8a59010a3b5c0c0874d0032192c5a181111d1103fe5958bf70762317c5c3804d00a231ec0868b7b01fe31d460986cb158245745a1410d96562fdc1d88c5f170e01340288c7b111e53745748ac081ff2cac5fb83b118be2e1c026805118f6000c5c1817308ba1e8c2788ed70302192c1138764810b13fc2798b7b002631d2026cb87009a000c0428c7a809b2e1c0388bf716562e0c0868c7b01fe2b04574804d258903fe5c38b2b2282237c84686c309d6045c5a181df0242296407f92e30e3649240ca8c448243065c5c341178c964b12086c085170d01365fb804d021a2e0a042c05117ee2cac0db83b118be01345c1808515820434a068562821b2cac0a98637123a2d0c3b2818901e22962042c5bf0c1a154c595864b1686021452c80f1011a31d4009852d16f631cc0f486bb188a054c4f895050c6e137c357825f1ce90146038860d17ee2cac22d8121170606dc1d88c5f021a089c10e8a591686023463a80510fd631cc0f48c450ac61eec0ce88d302921282086cb2b17ee0ec462f81b700e216fc3068ac102d6043462281990ac60c44187940b04fa21242ba410d86f61eb40c7911b0f260662001c1210ab62cac5fb81730f36000c3d18b2b101a3b7c08b81812c322962001cbf70ab61e8c59583b118be06dc0018163188a262c0868129083200dc0bb412197ee2cac962804d97ee2cac5c3812118f61ac45c38bf71656048463d87a30ff22dec03880030c361eec924898b0e761d041d684d3002e095402684550b8a10c41dc85590342169a026c13911261aec63a910d0c1e11fc2118331009a144452c41398a36148463a889318e504860388f1917ee06dc3069481044a158a08bc6f700ca2fdc1d88c5f177231ec0b986090f463204406845d22821eac0b18bb31dbe237c62286b90d760604846914322fa11545a19547176a2e0a046c4f30119045609190648013060405780090c220114aa48ff700e21cac2a24109818a182c628930d07fe1772071c84915a9033e0ef867720a6078a05ed4f50bf9028e2588500813f57b425288a50d2d02762d28591037619ec0eb406b810207cc03595ec812b045415f82b71ec1014630680510aa6008c30d918d0a5a4fac206856b02f2071423583fb0d0a120c9588b66811b182c0628a1112b605844638a868117073c145407b821226c203cc17b0041018e39c810f09cd00ee53e8c828067090c1518724805f004caf6402d8dc62bca012c3e9012a00b401282a5010100b61f4802f00720dfc017802d006600940f9805e8073011456a80968067011c1b0402f804a0fa404a8080805b00b4012802f00be14d44a5826a805f00b429a8651004a0fa402f861f02ee1a8c1f687df0c66111c04b402d8c1e009402f8afb0b1616448c487fb0bf6037c48686950a8a05da012c3e9007e586c009802d004a13341018b74805b00fc009868b004b017c1b2830b0479006e1d382bd058634e2000c0010036154c34a85570f3d00060008283003616c400082810036154c94385f10bc600ec379801b009e1a541b08553250e16542c5846f0a5a14c4254803b102a36546cc8d7b19ca33f43ad812114d100062a9801b250e17c42ca85e30b160094000802d00be00bc01d846f00661bcc29688151b2a36646cd8d7b0f8a1d6c669402f80c6009400085e3005a154c00d9287047e17c42ac846109823de44ee8494805b006c2a99287005e08dc4a5802c80030094031855300364a1c2ca85970b1612a42378039000209dc05180790d6d00e600d8553250e018c11f85570b3202a421140258ab200942ab831d003616c401c80a680c7528c012403985920b2c05e40018aa6000411b8d6d00c500be2ca858b0a625302012c55300364a1c2fa85f3004a00e401784a90596141c00083a5011601ec6c28d7f1b060e543af8c6c80f716542c5801b0aa64a1c01784a9007201ec045846f00be027c281408b8aa6006c943823f0aae14741d7407b8aa6006c9438039005e08fc2ab84230b2e166408b402f811617cc01c805f0bea35fc01982c9005e00041d2806500f500ce02f855300364a1c2f885e309821bcc29680328117154c00d92870072017c01285f10bc6022cb0684c10de61184296881519ca33f41f0812114b1022e2f9803900be00942fa82c9074a0f8414d40398b62006a012c01b004a16c42fa85f31aee359c6b28d71066a0b2c00083a5072a2fc2012c0251acd00ce40a8d8a804b00cc00d86f1009e154c9438695047e155c2ac85970b1608dc0128cf3095602bc6b58027034e14543688279024e35243a78d7480671bc4019805f0be6006c2fa8d65007202f41648001074a01ee1ca8c5e807335dc6b787c5190100ce032805f0bc6154c00d92870be235946bd802f09821bcc2968814805f17d42f982c900020e941ca8b20805b009467c82bf19e5009615e82c71ae1006e2a9858b005a00bc03d8041003615ec2aa8281004a03d424f848500e900961a180390066339c19d8cfa8037155c2a99377005a) (ReplayFast.packedGroup 6 0x55c2ac88a50aca0162004c00f073e017c0a7809300be02bc316956306fe2b0c0c08871001218440d1847b1015024e007839f00be053c561804703b20f9a01ac39f001e017c01a814f07ce024c0e486db015a1a2c95882f6815b00d41f3801b00b34dd402c4093806a0f9c00d804f9d1e016201ac28107cd003e02f800f006a0af41598eee801f017c0498053016a1a3c01f81a3001e37f43b99115009e12f2007c05f012602d41e8800f0aa9013e02783608127024c77d82bd1c29024e163846280af16c407a80470c5a57b4058826880ab4a1c8c690a680a7006c37f8010806b382c1558e0c8023017c00d803f00a616c42a78555008257e404b80110cc21afc056880510121dcc010828f006a015416e811f07ce1c2c065816707d6284c10d83bb142900d602f886d012600d40e74011807e006c02f80530aaa57e4008854f0b620c6c1a4805580be155402080ed2381014e295878b26ee16c4154401b8036015412880810dc61a2c02940558036502c02a801b00be0f9402b803f2bda195409d80c302ee1e2c122805f05221b1c36680bb0425030e02f8057007e05dcaf6813b0caa0f9400d878b079e02ee15185ff063d015e1f2801b0f16017c02b81771a820b1405d839b0732030c0668685024e046c35582ed0c520a22066c05f02ee02bc06680d983760b52066c13b05a9030e24080c28177015c0bb80af00be0b146a083e500361e2c05d86a30b0a030c2ff80e6818719442fe86110f3d015e00d805f0d1612e425b84b101861b6c69b849d00ae2294333829f100a51e202bc6db00d2017c02b820b05d5030e02f80c3012a07c403440c380361a2caa68053a572046a018c6db0736229200dc031007e017c06185530c2203640298621043e006c12884b728b201143228dd10a8617ec8fe401b81b2014c10f83e5006200fc061856b0c22006c02f8095019a15cc6e88593042e0b7408592110511014e061803100d2014c066c05f012a1b8c01f86110aa612dc25184a919de17f41cd878f019a0632029c03100d200fc06186110ae637440ac859300a6060c0ad885280a7030c018803f0c2237442c6857300be01a404a8553095a22940ac801b00a60364117806907ca1cd452f814681b300c401f80c30036017c06c84b701690366308857302b2212405a40c3806200fc06c84b7094e12e406180cb0036017c08880690db60e6c04a8d1d023217f491a8312822300c401f80d9096e129c25c80c30036017c0f68359012a1b6c1cd897e81b30a1c061c01b00a600c41f280c301b2017c1b380cb03023a9c074802b16162a740b6830912c503a60f0800b037d036602f8095007e12e425384b709620b8c36d80af07360c9c72480e9045e036409d811129462294892859b1a7a11a418280508223091418783b3094103a601f805f012a1b6c1cd8327094e12e431085fd023216642ab821722720c6a061c3e50196006c0298031007e017c0348251043e12e425382e30c4e48d4498805100562c2c5238a9d02da0bcc19682b11d61006e0298031007e017c00d84b90966184412886e3015a0a1c04fc3e5013d02b6a948612813f0e2c14881c51d4e0b6200dc05f015a094400d839b0b0a060c00e93d510a5006e018803f013e02b402f8cef0036014c2569097224a076c143805f07ca0d9cab180cb00be2a9c061802b00162b42061c05f01d204440288b0b182a0bcc06184ff1c89044602f879b06dd03a6523879b14c902b6018809f007e129c05686db015e0e6c7248111114a167c07441118b3203a6ab1805f037619ec0e983e503ad02b604f8a4900d1027eab1805f0bd217e40ae809500d2094410d81d1070a24c204ac5fb0bde17d42f4839901d1014e018803f00a60f943e5809680a70f9c02f803110121b4c01f860f09a20dfc012861b044618dc05686e30306135430986490732014ca519125013e41941278b04810f02bc90240539012017c371861325ed00c602f81f902ee014c1cc839b010202bc02f824500620564022867b010e009a018c3e700be0b146a080811d4e00c42f284a50ae604441bf86372bda02548c18051149a13fc60d41119d4e064a018cea706ba017c1f382c51a8217f4318880b07ce18c40288c2b02222c4400580910c2200c4117411182ee0204057805f058a3504ab1809d03e657b440087eb095e1d1c00582570129014e0bb8081015e017c6a080bb0d461614330831909b20f9c01580530c6230aa086c0410aa903fe3ec8c5e81df05cc2424025900e0092060d52f0ba60302076c7711bf902ce023868904b102165948b231086224c5924051804230ba026c2bd057e39b200ccc7d16f6144c5958091168600645c180f100a200645c18b7b165631f40488b4305261c845dc871b10b1006663e8b7b0a262cac0488b430c0a044c00c8c73120623f4478884f010a31140268ac102aa2fda042cc7d1656181400c8c73120623e4846809116864b5c93e8bb90816317a026c04d0e8e2162026c19d18e62dec5958c7d012208cc3028bb910223cac2a48b870f56439c05983690f2657c4054908903b6117200ccc7d16f6144c59580911686044c119860500322b040268bb92a5e4164622404d80322b042188c7d16f6144c595809116861d1c02684e901d64f54028c69f18890136a798c7518fa19d42f294f318ea2cac63e80911686)))) (q (q (ReplayFast.packedGroup 6 0x9402f80890012558c0ba8aa30056550c1f4801b222a2c44028800b118a23f46198be511e253b446895e0804b0224012802d0012558c02f806b0036445441180c9178205ec04081810ad245a4292402580be25bc05a834b1a8a2d8c05d8031007d0026006805f004a0114035801b00660024044880b073a1f7c2c083a1045e02e401c8917013a200416f82728073011400480250036022402f806b0066202c2c0822f073a020401f86e300720124309809f0d1a076a022c045004a017c04a804a808b009402f8b63004a017c05a803f0962129c02286e300be0034044804d03aa282437b86d30c261d240da404d801a0fa41f68389045d012e01280b500bd011601282f8806701e41c08033010201140f9402580be0094006801107d2025c1c480e4804b017c0358009009a011c02580891012088c31885d7129618b43628089004a186c02f945d05ca0bac13c870f046e0c5c9c990130dce51e402c406d973e1d7c7ff8ff10aba3b6a025c04d00be00342ce86531296189c1ce804b0635014e3888ff50eb63fe2026c00d0021012e01581748023017c04180870106012c065805f011200ac008804d00d604ca008c05300be16c42a7806d012e1e8c01f805f018e0fa400880a280a7017c2d8908504ea025c07a805307d1020e025819280db16c42a78dfd0e2e51bc052404b80be038c026804b00be038c03588ef001216c403681750056148c041849f0042170c07340838112038c021804b07360024035805f0b62148c2b9849f0bca18442c785910b26170c2e0880b10020b7c04182e1051e484c1178141019a138c276406d80be1a940ac86530d121d0c8e0900c8097017c071806b11de010c04491150cfa01b4a3d80d900961cac3ef880b0042039e1dd82d281b301b42e085910b6208fc2b980d90af61a4c95c80210082202c247907e81c7017c2d88089007e153c2aa82a90c2215cc3f587e10f0e1afca2d802127b64ec402f83bb068d0366199832110d60af46ff40cd819a0b1c39440cd9f5e0af47334089811206f205ac0b5057e0c0a064c17b00662f02044c08900bd030e21b867e812b2d8c4b786e3012a030c16f84ef0d1a1a0c3be86db007e57b42e585cf0a7a43a45c380f31b723c9421f8f2f089e2e22061c0c30dc613ba061c6cf048d02562838b6312de35141a5803101760082018c095006102ee7e680331d9102be3ed8edc80d3034c13d83f2806700cc3d1401180224452019c52b00d2094437185790d1613bc01985690ace2d8c051c7730022068c25e40338a5601a412886e30af22d8c3b4868b09de004c3818033101d01a6061852b015e14042bc80a31a6e127425b84b90dbe0a7c32280c912de01a405d40c982ae304c42440c3815e14ac4b7852b015e34dc24e80c92572030a064c68b0cc21b7c38086430ace1e7a061c0230d1613bc25c852b015e127469b82130f121914061806980d2087c00440c3815e14ac34584ef094e127425c8d3704261e242fe864520261e1c009880f1a0a3ae4ab440af8d161b8c01c86a3015e4ae423e8021015e19ec022872b2ac606da05dc81512dd02d67b382b71f7902c61888b74810f0eec5a7406b87ca002202bc18b11c9013e170821480731a2c024400d801a00b600483ec801b073402f80390cd61834006804f00ae00b401c800d0c1a017c335804f0492015e01c822906fe017c31380e32bd9013e111837f00be18dc0274039807228c2016c02d09a900e611481810196088c006837f00be18dc40486310f4600e4027c06900361b0403580498dc6135201cc05f04b2167402b8dfd05f900361bf805f001a19ac34786930072002431b86310452032c0c080568073017c006866b0072012411481808093017c006866b294900e600686930d1e017c1bf8039009257b402740498072009413d84d1001a1a4c347868900be16c433586510c9e0dfc8c1903d2c361d24801938900be0bcc0658049186630140a88c36809319740b786a08073009413d84d1001a1a4c347868900be16c433586510c9e0dfc111822901960124af69183207a1d2437480388093017c006866b01961a4c34785b101e900e6801938906a208ec32e879b10390036006803f0d061a3401c83e9001a00fc34586830d1a080c01c961b01622dd201cc60f06fe017c00486370036088c03480870d82036425e400d86fe017c00680090c6e006c31881770d8201aa006c0b500be00941bf82492bda40f4006864f00921a1c8c1843b04ce189c3429103019626dc28f961b0c1e194c30d822300720c6c0d481a3097618cc3df85a680930dfc02f80bb0452012406186272bda212456a87a28093017c34b824906fe017c02481f281770dfc02f80bb0d2e030caf684b5095618fa061c24900bd02ee4d987a2816b00244d99482816302d498a4039816a0dfc02f80b103e6020401c95ec816b00241f280b1a62a006c86940ad8b7e18345d68563281a0c44168404d809a06ca049c3e11fa501fe64183d51721015602a807f1bb1001e02a800700ff3f8c2278fe880ab01546eb84511fc901562268306809f539c02a81b900bd00d6027803480b306bc15f836c806b00d47dd404f857e0aac7c74035856a3df2007c0c900fd0026007800900a61bfc1f3804f073e003c00483e700a61bfc01f84b100be34741218045015e19ec01a814b030e) (q (ReplayFast.packedGroup 6 0x1a6004826280cf0024197406380122e0a02ac00916d1012e0048b42808f002479d404180121d9201fc0090f5100f6004845c807700246824039801208ca019c009046100be004822c805b0024622402980122962013c00918f900960048bf6803f0024407401d8012204a00ac0150a4e001c9b94015806e1ce400a827905d100560098007006e010c39c8527047e011c03d801d020a0382003c009000e17a42f380370145001e0048527000e1dc431c858f002a1c7c1314007800e4cc2007c5050095001e009801f118200940078769005217942fb85f900761a3c27782cb004e00b42938437118200c400990ab0ff209c4004806307462144003402d886e196c29388c10ff228dc35b863b0f7a002400990ab00620a3c0108339066e0da45ba83a52566089c0348033005d009e004803b0026149c00f88c1004a003c34784ef059600a424385f90be2092c3b4861b083200e4129828f06720e44016898b0f1a0c543128b75030a009c2e392a30872070a01cc00906720e4418a8253004e019c4d8402980120094125852717c600e426e8029072e0ce2014c52717c6009412587690072106427084390b42163c01d82cb0012094c19c8029062a01ea014c7910d7a00a444887a28077009404c40398026149c00f88c1004a003c277868f0d1a00dc01c400f80621b8c2848251001e42ac1a6844f011500963b4801f1182149c00986a7004a00dc01c8047136a1b8432b84e4804b1da4293802509c21794167803d01560b34009803b007e18ec09881650d3a1054a24835d065250bc18d403f803e1cf401d84190b22030a01dc7690a4e009427085f90bee17c42f2801f059e1cf401e82cd09ba2304353803b0b2216fc2e38181001200843d18339088602c43c8403b8012004c30d863b0262059434e803b0b4e083411681c3033a01e4485835c8077002432d878d00f9009600487f9003e0b3c39e803d01560b3446086a70ed200c429380130b1e168c21b8419004a17a431d813102ca082c34e8415045a07dc0eb94310042015421a8b1d0075009646081050b46163c05580bf00621fe4293801300d240247ec803f09b618c40e9804100ca00140128b490fca22ac6ef4041885a197c04f403d8a4e007c46087690ff2139c27289df087210dc2f285f70bf2121c39e800908320b3c16684dd0a1200c4009803d01ae089c14880410c4a00b419c40418f4619a45ba403d8832163c16782cd09ba004c0348415201200f40208079216a0d72020c009008201f61c883388083002400980b100820294595404180120194242842b179e24d462f403d8012168c2c78b6503ae0da401087a306720bfc4c58301051a096c017806519062d0c1aa8c44805f0024010808700262cac9c28005195e44b49e1401f8a4e004c020803d26621da403e802f11ce1a7400f89b0805f149c017807d825e04ec4ef4041a662027404c82cb00821da426e80970a4e004c03e80b324e60284921843909cd02ce0098a2d0012149c22d822d226e4a9410585f701470e8c19c407d8132010412587690a4e004c03e845b0c1a072c0e081c5114e539c0cd92a528b617e4243815e80fb002404e84dd012e1fe4009807d24e6028c052c0051771028e293808700d2028c0e28009002600840198b2a81470024a0387a30249027e0048c74813b043401b93a8812f002429380132626025c3b480990d1e027427786e109ca04d404380f31685027604c80970ed20b2c08282da813300dc128409780124c4c6b187e6807300e4235803080a700240294095801233c2044ca11011a03ba041cbad0fbe158c07e83a302ba0d8c0688082810f00245c34085801203ca001c0090005017e004805f071a0ce2041c25304a101ce004803111261214042405f80be01ccadb84d7175901ce02f80651641017e02f806080db0024560405f801256dc02f806b80122caa030c00918bd017e15c8bac80af043c02b4059915a4fda02bc95d11c21d1c40d4053800a2032028c009046901360048550809705b4084404980122032022c0090a6e2caa01fc78f0f120ca201cc9c1160e114406e402d82360e42015c02d005500d60048338806700240328c751e7631ec06281731c0500c60048454805b0cfc19e8ede80573da41a08eac804b200c0328025000a2782012c0650026200c0028b3a8023002414c400d802200245dc800d003700240ff9532802301945a7400d80122da41e687cd00ca3ea41f08e930d72026458d400b902a0026004800d0022006a004c01b001a0224004805f005a04ec015859d0ca647040058ac30caa0c6c1ce400b80be006c2d8800b01961bfc004800d011200b409f80472ac6037c3958416801700c43c9855b005600240068089005a04ec01295632382025c01980510f36002c988806103e9002e00680092ac63334005824c806700ac004801b001a00b409d855b012e4704ab180310dfe04fc5d4833501d100c600d86ff00be18f4004800d011200b409f802b00620ff42ad80250036011cab1805f006a2b0c039834501be1dbc1d08f030066014c388875d00d900ce2ad800d199a002c5a940318abe0034018800901120094ab18033007229ec5758057161500e62ad8009001a022401280bf2ac62b5c06781ee8067003466740318c122d3a015c01b0166017a00dc00d00350096ae580088037) (ReplayFast.packedGroup 6 0x1e7401880eb084a14ec04d80990289001603d8721000200148748d55009500160328061011607948b8808f129e00c48c68a61013e21cc2164001800201ec00d801e8003006c025800b000201ac0068b4f0026040c00289b3016e03ec83b8f24801b01ac0068b1b003a2a041b885b70482006c025802b00520a7417787d31a422e6a015c01d150216dc035800d0016006c0258b1b000243a40808b2101f2036c21483d2803b01ac00d804b000241c4028401b801a2c6c00d807b003a00ac5a7401d801a2c6c00d807b0f6601ac1e481950016001c009805d0206018c59c80f129f600c42bb80968037003458d800b0002006c5a7800720be021c031803103d20214014400d801600740068e9d00f50036006804b0016000403583cd00662d3c0028f1c80670034025801b80d6021c00095450c46006a00ec00d0096002c0358b21015653e4051400d80022474a88806a8017002c014800100d60074035800b0052000487480508017002c03d800d00c61bdc0358033163624fc1b980868067003403186f700d6002c03d8e1100960bd4000891d16420f1c77b400b8dee0004035803300520bd4005804b007257740d2891d009e0844590403980d6002c02586f7006600a417a8001163643c459083c31ded002e006806300d61bdc019802905ea13fc01c8b1b0f76021c0298b4f00165554a7e88f880a7021c006806300d61bdc019802905ea13fc01c8b1b0002014c1e28b212a0a1c6ca9a884b124e191c01890590159014e078800100d6473c454883d07c604b41b4837d00de2b8c540403980d60f248e788a927ee021a019c06b0002021caa2801f80be012a006c00d0052007c000806b00ae007200fc00d00520004035801f2626007200fc01f163601ec00680290dee00040358b4f0066012c7698b2101f245c44aa8dcd041227bc59c814d006100ce58d807b00571f34043401f801a00a4000806b07ae00760259545010d0036035800d00f6000437b82f5003a0f5c02583cd00923c7200ec07b000201ac00e804b1da6014200ec06b16361754043400d801a2d3c37b808700d60bd400082950e8e012c6948b390a160074590950516360f244508f170a4200c200ec06b03d637ac54093d516360dcc79a400d80d6188c00e805f00961d1c006806b0dee0bd40008ef6803b1bdc311806b05ea000400e8efe801b0f140338b208003000458d805900f600cc011800d003e012c90e88f900562d3c01c80c117ea2d1c029803128965274ab04053904213d459c830d00c500ae0008b1b003e012c0ca800d00b201ec03583cb00ba040c00380130062018ca868b38803f01ac0288033043a2d3c10c802900022c6c02c807b00d6008c66395c500c603ac27e826f003e23e45fa913f2a5a2d1c59c8031085e4faa00fc3cb175626843e98d2105de020a006c6f7010e016403d806b00022c6c1e58033001a012c10c821d005208e45a7400d80022c6c02c807b006601ac3e685d5169e0bd41138028800300040188033033a016403d806b010e0034014802b009608745a7801f0a1e555c590912b01d60e1c0548519200a014c601806280a700a40188b4f0a1e54b447c805900f6008c26395530a8e150438d841d08a61b343bb402b801a016403d806b006607fc1e6803900a63ea41c38092801b021c02c806b0066089c10c801f001a012a000c03300b201ac000804b010e00ac0148227014900ae03580590002012c03d81130072040c02986f7207a384417a8b3900c6142c2908fb2800300cc10e85c9033a016400f805b00ea048c05492b90002071c015405b80b201ec04387ab006608745a7806b004601d41d4837916424474ae281f1023a2d1c329842f04ba179c1534059806601649ea8b1a80b301ac02c8b4f010e017c02d804a81070f8c1b5807480b300cc0358227043a00a40258087079206541b980590dee3ccc45088a90062423452082071d7a018a02cc033043a012c0358023000e004ca748063167202bc590403380d600cc028c0b3164100ce54080511636063c03583710066012c0088bad1a42158cadb87d3060201ec2628897167900ce1c6805116362a0403581ff079200cc017811301060284a7480870dee0bc402c40a180f6017437b82f11c2d020e2b1830103fe00cc0288b1b00d60f24540818f06e2021c3d6834f11320ef40564051950201ac011803500a2012c01780a1010601ea056c075150201ac1308b47002202b2050c06b00ea5074043405180a200d4540806b044244ac0f8802901d602c4601903900c601ec05086f70e4228f427f883d124e0bd409540a1950201ac0098103016e2ce401885bf0c1a13cc03b8e4301422352028c035006643bc02840b3875201d2058c3771621020e03a83b5010502be40183c51ac600a4078885f2a6e219446b8e43006243ec29c85e70e5e02bc3dc8419099d02ae0328087169e016c58d83df010e029600f800c8147001c031808700f6499c02e40a1909e180492681b0813b021c0d58011013e456c056842c812f109c46d408181021a2c04b4099a31a116c9c54097810251fc128402981a600a201bc2e104a1001e01b8006802b01ac04f800f00d9001e00a800702ed010e10e885480331de417080428013002400c407f801201fa045c00901fd01f6004826c80eb002403a407b80122ee203cc0090571))) (q (ReplayFast.packedGroup 5 0x232c43f803d0ced003e00080650012009c00286f70026027c003806309e603142d6801515f20422006c00100ca002401380050dee004c04f802904fe43ec0368031001e10b44d9800b8002019400480270006001437b8013013e00c4014806d001e10b401f80c5000e018c04385bd00ee22341fe91030f2613cc03d87ab00161ae400692f906f60082006c4f308ea24dc49c9143119224a424d871b01a9002e9689150800b00040328009004e000c03d80870f561d2c024800500520034031800b021e3534107803100da115c1bd8024801700040328009004e000c0068063000a1d2c024800b0c1e146c034400b8002012c0ef8065000a00a4004802700060034031874b009201ec04387ab013e142c062800b006216e435d8017136600bc00883fd1fb2440c0b08793224e0d7c3e3401180020194004802700061d2c024801713661834002800d00c600a404f850b018a002c4538011010e00c435d801b038e06b419590ab08bd006e7ec89d329ce42ac0404017810e00040328009004e000c3a58049000a00340318029013e142c062800b00e60092008c09f129a011c0a1400b8b8a12fa002c0030e96012400080650012009c03d8087000a018c08285292c322534391806d085a1c6c09b80248013000c03d8087000201940118623012218142da804b0f0a3e64030802d0022002400580288023021c00b800100ca000c03d8091009618142da8f99005a00a400d878500c20044337401b80020244025871b0e720a4c031401780020194001807b0c46024402580870c0a16d47cc802d0f0a0184011800b83ce0152001c00100ca000c01280450096005c0168071010e4ecc030803b0f6a002c71d4017812a000e000806500050036000806500f6001401484ff001a00b4566804b004a01f403c8bad00ca009401687210c361d2c263864b03e234849fe80a700da03dc92f84450fa605ac0f6819f011e3b5401887491aa617142f6400d806a0004032800d000a00a403d861b0e96131c03c8bad002e171400d806d04ca517417380eb003a012c91191f0803b07c40538114803700040328025000a00a43a5864b009601940248089207a027a00bc00100ca01e45d68005005201ec3a584c70062006c036819d0c96012c0ef80f10dae161c4de87d304ca0e1ca2e80170152321483f401b805201ec1a98086800b01ec390800100ca008c0028227044201b402582bb1aaa01840168079175a158c187826501fa517417380d1030e094c01b400d80164ff2002c00100ca001401695db0081002e03c8bac800b0004032800500da3c8c00080651826027c2e3807b0f66012c03f8bd71eae) (q (ReplayFast.packedGroup 4 0x1437b8013013e001c0318475007e01ec30b800d1b4e26bcaf3842d00c2022c016854d002900360008065000601ec04387ab0012009c00286f700160034036804b18820184009809d00490036113899d0081002e00080650012009c01480110016192c01a400b801e00a400080650012009c00180050dee004c04f800700c6031401f807b010e1eac036800d0016005c1fe904d119e21740fe816b0041005e0008087000601ec3d580650012009c00286f7000e018c009809f0052003c006800b00da3f6488181610f26449c42d88f1109e48dc010400d80ca01b430685bf005a01340c795e1119657241fe8972801700040328009004e001437b8013000e00a4008800d03ca01840ee80f7001e18342df85530c36008c8d0891d020e18dc0058415017a048c3f0839707f249ac00c400f8052004400080650012009c00180050dee004c04f800700c600fc03d8087085a153400780310a72005c036915b0041005e23a861700ca087402185e919c2192c0168061011600568b881e50bc1004600080650012009c00286f70026027c0038063010e012c4ad808d11be10b48a08020801b00040328009004e001437b8013013e001c031802909e6031423a803f001a1834216800f006245cc29c821d00da004424d86f1264d00460008065085a) (ReplayFast.packedGroup 0 0xb0002019400480270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35945 : (runProg 6 (evenMask 217) (s35945,get4 s35945 0) p35945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h87 h88 h90 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3263 u95 95),(R Z7847 u64 64),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z4688 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1743,(R Z5621 u90 90),Z1743,Z1743⟩,⟨(R u45 Z2330 45),Z6907,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3519,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1029 84),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1924 109),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2532 49),(R Z7112 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3762,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,(R (R Z5117 u78 78) u90 90),Z1254,Z1254⟩,⟨Z2060,Z6118,Z2060,Z2060⟩,⟨Z2763,(R Z7343 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4142 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1435 u20 20),Z5257,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u43 Z2219 43),(R Z6501 u95 95),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2893,Z7578,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z812,(R Z4763 u78 78),Z812,Z812⟩,⟨Z1781,(R Z5639 u90 90),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6936,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z189,Z3598,Z189,Z189⟩,⟨(R u87 Z1082 87),(R (R Z4988 u90 90) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1973,Z5819,Z1973,Z1973⟩,⟨(R u49 Z2579 49),Z7189,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3817,Z365,Z365⟩,⟨(R u30 Z1308 30),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2080,(R (R Z6245 u16 16) u88 88),Z2080,Z2080⟩,⟨Z2795,(R Z7378 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z554 107),(R Z4319 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5305 u62 62) u126 126),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u107 Z2238 107),Z6718,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7661 u88 88) u95 95),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4828 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,Z5662,Z1840,Z1840⟩,⟨Z2486,(R (R Z6974 u88 88) u95 95),Z2486,Z2486⟩⟩,⟨⟨Z258,Z3653,Z258,Z258⟩,⟨Z1111,(R (R Z5019 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1993,(R (R Z5855 u62 62) u126 126),Z1993,Z1993⟩,⟨(R Z2653 u20 20),(R Z7236 u88 88),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z397,Z3863,Z397,Z397⟩,⟨(R u30 Z1326 30),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2097,Z6336,Z2097,Z2097⟩,⟨Z2830,(R Z7422 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z596,(R (R Z4458 u90 90) u124 124),Z596,Z596⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5492 u62 62) u126 126),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u107 Z2270 107),Z6787,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3056,(R (R Z7687 u64 64) u88 88),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4887 u62 62) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1876,Z5716,Z1876,Z1876⟩,⟨(R u113 Z2515 113),(R Z7013 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3708,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1190 87),(R (R Z5060 u78 78) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,Z6008,Z2043,Z2043⟩,⟨(R u113 Z2713 113),(R Z7294 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨(R Z1409 u95 95),(R Z5236 u90 90),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2177,Z6442,Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z7475,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4570,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1636 30),(R Z5594 u90 90),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2312 45),(R Z6868 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),(R Z7768 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3310,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z750,(R (R (R Z4723 u62 62) u124 124) u126 126),Z750,Z750⟩,⟨Z1755,(R Z5625 u90 90),Z1755,Z1755⟩,⟨(R u45 Z2336 45),(R Z6917 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3546,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4934 u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1939,Z5792,Z1939,Z1939⟩,⟨(R u113 Z2552 113),Z7161,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3767,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1276,(R (R Z5121 u78 78) u90 90),Z1276,Z1276⟩,⟨Z2064,Z6162,Z2064,Z2064⟩,⟨Z2773,(R Z7355 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z512,(R Z4153 u78 78),Z512,Z512⟩,⟨(R u84 Z1456 84),Z5268,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2225 43),Z6562,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R Z7596 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z822,Z4769,Z822,Z822⟩,⟨(R u43 Z1792 43),(R (R Z5644 u90 90) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6943,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,Z4993,Z1096,Z1096⟩,⟨Z1981,(R (R Z5830 u62 62) u126 126),Z1981,Z1981⟩,⟨(R u113 Z2602 113),Z7198,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3828,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1312 30),(R (R Z5154 u78 78) u124 124),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2084,(R (R Z6261 u16 16) u95 95),Z2084,Z2084⟩,⟨Z2815,(R Z7386 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z559,Z4338,Z559,Z559⟩,⟨(R u30 Z1520 30),(R Z5431 u90 90),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨Z2999,(R (R (R Z7666 u64 64) u88 88) u95 95),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z904 u20 20),(R Z4834 u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1847,(R (R Z5678 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2496 49),(R Z6978 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,⟨Z1127,(R (R Z5040 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2008,(R Z5861 u124 124),Z2008,Z2008⟩,⟨(R u84 Z2664 84),(R Z7247 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z403 u88 88),Z3875,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1362,(R Z5182 u78 78),Z1362,Z1362⟩,⟨Z2101,(R Z6354 u88 88),Z2101,Z2101⟩,⟨Z2834,(R Z7429 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z605,(R (R (R Z4463 u62 62) u90 90) u126 126),Z605,Z605⟩,⟨Z1578,(R Z5503 u124 124),Z1578,Z1578⟩,⟨(R u107 Z2277 107),Z6812,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3074 u64 64),(R Z7696 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4899 u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1885,(R (R Z5741 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2519 113),(R Z7026 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3716,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5067 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2048,(R Z6037 u16 16),Z2048,Z2048⟩,⟨(R u113 Z2720 113),(R Z7302 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z470,Z4064,Z470,Z470⟩,⟨Z1413,(R Z5241 u90 90),Z1413,Z1413⟩,⟨Z2201,(R Z6466 u88 88),Z2201,Z2201⟩,⟨Z2868,(R Z7488 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4583 u62 62) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),(R Z5600 u90 90),(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2317 109),Z6872,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),(R Z7803 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3314 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u95 95),Z4739,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1770,(R (R (R Z5630 u62 62) u90 90) u126 126),Z1770,Z1770⟩,⟨(R u109 Z2360 109),(R Z6926 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3557,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4980 u90 90),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1956,(R (R Z5800 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2556 113),(R (R Z7180 u16 16) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z348,Z3774,Z348,Z348⟩,⟨Z1293,(R (R (R (R Z5125 u62 62) u78 78) u90 90) u126 126),Z1293,Z1293⟩,⟨Z2068,Z6194,Z2068,Z2068⟩,⟨(R Z2782 u126 126),(R Z7359 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4170 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1468 30),(R (R Z5275 u62 62) u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2229 107),(R Z6650 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z7629 u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z826 u78 78),(R Z4800 u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R Z5649 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2477,(R Z6959 u88 88),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1100 30),(R Z4999 u124 124),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1985,(R Z5840 u124 124),Z1985,Z1985⟩,⟨(R u113 Z2614 113),(R Z7215 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z381,Z3843,Z381,Z381⟩,⟨(R u30 Z1318 30),(R Z5160 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2088,(R Z6286 u16 16),Z2088,Z2088⟩,⟨Z2819,(R Z7393 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4364 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1525 30),(R (R (R Z5441 u62 62) u90 90) u126 126),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2246 43),Z6758,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3016 43),(R Z7676 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z87,Z3436,Z87,Z87⟩,⟨Z908,Z4841,Z908,Z908⟩,⟨Z1856,Z5697,Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z6982,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3680,Z276,Z276⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5045 u62 62) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2021,(R (R Z5868 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u84 Z2673 84),(R Z7256 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1384,(R (R Z5187 u78 78) u124 124),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6406,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R (R Z7433 u64 64) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z612,Z4474,Z612,Z612⟩,⟨Z1585,(R (R Z5508 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2300 45),Z6833,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3078 u64 64),(R Z7742 u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3493,Z146,Z146⟩,⟨(R u87 Z980 87),(R (R Z4908 u78 78) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1889,(R (R Z5752 u62 62) u126 126),Z1889,Z1889⟩,⟨(R u49 Z2524 49),(R Z7041 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3733,Z309,Z309⟩,⟨Z1216,(R Z5072 u78 78),Z1216,Z1216⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨Z2734,(R Z7322 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,⟨Z1419,(R (R (R Z5245 u62 62) u90 90) u126 126),Z1419,Z1419⟩,⟨Z2205,(R Z6478 u88 88),Z2205,Z2205⟩,⟨Z2877,(R (R Z7570 u88 88) u95 95),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z660 109),Z4596,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R (R Z5606 u62 62) u90 90) u126 126),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2322 109),Z6891,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7823,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z4756 u78 78),Z808,Z808⟩,⟨Z1775,(R (R Z5635 u90 90) u124 124),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6930 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3578,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1070 87),(R Z4984 u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1966,(R (R Z5812 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2575,(R Z7184 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z357,Z3810,Z357,Z357⟩,⟨(R Z1302 u90 90),(R (R Z5135 u78 78) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R Z6230 u64 64),Z2076,Z2076⟩,⟨(R Z2786 u126 126),(R (R Z7372 u16 16) u95 95),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4204 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,(R (R Z5296 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R Z6698 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2960,(R Z7647 u88 88),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4811 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5653,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2482,Z6967,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,Z5004,Z1107,Z1107⟩,⟨Z1989,(R (R Z5848 u62 62) u126 126),Z1989,Z1989⟩,⟨Z2628,(R Z7227 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z388,Z3859,Z388,Z388⟩,⟨Z1322,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1322,Z1322⟩,⟨Z2092,(R Z6302 u88 88),Z2092,Z2092⟩,⟨(R u87 Z2823 87),Z7417,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4426 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1533 30),(R (R Z5479 u62 62) u126 126),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u43 Z2250 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R (R Z7681 u64 64) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z934 u90 90),(R (R Z4866 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1863,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2511 113),Z6997,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3686,Z286,Z286⟩,⟨(R Z1146 u94 94),(R (R Z5052 u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2032,(R Z5966 u16 16),Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R Z7282 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3980 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6426,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z7449,Z2852,Z2852⟩⟩,⟨⟨Z616,(R (R Z4546 u62 62) u126 126),Z616,Z616⟩,⟨Z1625,(R Z5590 u90 90),Z1625,Z1625⟩,⟨(R u45 Z2308 45),(R Z6857 u95 95),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3121 45),Z7755,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3500,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),(R Z4915 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1899 45),Z5774,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2528 49),(R Z7070 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3758,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R Z5099 u78 78) u124 124),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2056,Z6086,Z2056,Z2056⟩,⟨(R Z2756 u62 62),(R (R Z7337 u16 16) u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z489,(R (R Z4115 u62 62) u126 126),Z489,Z489⟩,⟨Z1426,Z5252,Z1426,Z1426⟩,⟨(R u43 Z2213 43),(R (R Z6489 u64 64) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u88 88),(R Z7574 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z676,(R (R Z4644 u62 62) u126 126),Z676,Z676⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5617 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2326 109),Z6902,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,Z7838,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3298,(R Z7848 u64 64),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R (R Z4704 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1744,(R (R Z5622 u90 90) u124 124),Z1744,Z1744⟩,⟨(R u45 Z2331 45),Z6910,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3521,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1030 84),(R Z4920 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1925 109),(R (R Z5788 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2549 113),(R Z7114 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨Z1255,(R (R Z5118 u78 78) u90 90),Z1255,Z1255⟩,⟨Z2061,Z6130,Z2061,Z2061⟩,⟨Z2764,(R Z7351 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z509 u90 90),(R Z4144 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u84 Z1444 84),Z5258,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2222 43),Z6546,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),Z7586,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z813,(R (R Z4765 u78 78) u124 124),Z813,Z813⟩,⟨Z1782,(R (R Z5640 u90 90) u124 124),Z1782,Z1782⟩,⟨Z2435,Z6940,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3601,Z194,Z194⟩,⟨(R u87 Z1083 87),(R (R (R Z4989 u62 62) u90 90) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1975,(R (R Z5821 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u49 Z2588 49),(R Z7190 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3818,Z366,Z366⟩,⟨Z1309,(R Z5148 u78 78),Z1309,Z1309⟩,⟨Z2081,(R (R Z6246 u16 16) u88 88),Z2081,Z2081⟩,⟨Z2801,(R Z7381 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),(R Z4320 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5308 u62 62) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u107 Z2239 107),(R Z6719 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7662 u88 88) u95 95),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4830 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,(R Z5669 u124 124),Z1841,Z1841⟩,⟨(R u49 Z2490 49),(R Z6975 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z3654,Z261,Z261⟩,⟨(R u30 Z1112 30),Z5023,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1994,(R Z5857 u124 124),Z1994,Z1994⟩,⟨(R Z2654 u20 20),(R (R Z7237 u64 64) u88 88),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z400 u88 88),Z3864,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1327,(R Z5179 u78 78),Z1327,Z1327⟩,⟨Z2098,(R Z6346 u64 64),Z2098,Z2098⟩,⟨(R u87 Z2831 87),(R Z7424 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z597,(R (R Z4460 u90 90) u124 124),Z597,Z597⟩,⟨Z1573,(R Z5496 u124 124),Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z6789,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3061,(R Z7689 u95 95),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),(R (R Z4892 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1877,(R (R Z5723 u62 62) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2516 113),(R (R Z7015 u64 64) u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3710,Z296,Z296⟩,⟨(R u87 Z1193 87),(R Z5061 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z6022,Z2044,Z2044⟩,⟨(R u113 Z2714 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,⟨Z1410,(R Z5238 u90 90),Z1410,Z1410⟩,⟨Z2178,(R Z6446 u64 64),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z7477,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4578 u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5595 u90 90) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z7797 u95 95),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3311 u124 124) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,(R (R (R Z4724 u62 62) u124 124) u126 126),Z752,Z752⟩,⟨Z1756,(R Z5627 u90 90),Z1756,Z1756⟩,⟨(R u45 Z2338 45),(R Z6919 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z176,Z3547,Z176,Z176⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4935 u62 62) u126 126),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1943,(R (R Z5794 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2553 113),(R Z7173 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3769,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1278,(R (R Z5122 u78 78) u90 90),Z1278,Z1278⟩,⟨Z2065,(R Z6170 u16 16),Z2065,Z2065⟩,⟨Z2776,(R Z7356 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z519 43),(R Z4156 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5269,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R Z6566 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R Z7608 u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z823,(R Z4771 u90 90),Z823,Z823⟩,⟨(R u43 Z1793 43),(R (R (R Z5645 u62 62) u90 90) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6944,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1097 30),Z4996,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1982,(R (R Z5833 u62 62) u126 126),Z1982,Z1982⟩,⟨(R u113 Z2605 113),Z7200,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3829,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1313 30),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2085,(R Z6266 u16 16),Z2085,Z2085⟩,⟨Z2816,(R (R Z7387 u16 16) u64 64),Z2816,Z2816⟩⟩,⟨⟨Z565,(R (R Z4361 u62 62) u126 126),Z565,Z565⟩,⟨(R u30 Z1521 30),(R Z5432 u90 90),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2243 43),(R Z6736 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z7667 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z905 u20 20),(R (R Z4835 u90 90) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1849,(R (R Z5685 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2499 49),(R Z6979 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z270,Z3674,Z270,Z270⟩,⟨Z1128,Z5042,Z1128,Z1128⟩,⟨Z2017,(R (R Z5862 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2666,Z7251,Z2666,Z2666⟩⟩,⟨⟨(R Z404 u88 88),Z3880,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1365,(R Z5183 u78 78),Z1365,Z1365⟩,⟨Z2102,Z6362,Z2102,Z2102⟩,⟨Z2840,(R Z7430 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z608,(R (R (R Z4464 u62 62) u90 90) u126 126),Z608,Z608⟩,⟨Z1579,(R (R Z5504 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2297 45),(R Z6822 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3075 u64 64),(R Z7722 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z970 84),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1886,(R (R Z5745 u62 62) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2520 113),Z7032,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R Z5068 u78 78),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2049,(R Z6038 u16 16),Z2049,Z2049⟩,⟨(R u113 Z2725 113),(R Z7303 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z471,(R Z4072 u90 90),Z471,Z471⟩,⟨Z1414,(R Z5242 u90 90),Z1414,Z1414⟩,⟨Z2202,(R Z6470 u88 88),Z2202,Z2202⟩,⟨Z2871,(R Z7539 u95 95),Z2871,Z2871⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4584 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z5601 u90 90),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2319 109),(R Z6873 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),(R Z7805 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3315 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z774 u95 95),(R (R Z4749 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1771,(R Z5631 u90 90),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6927 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3559,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1063 u23 23),(R Z4981 u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1962,(R (R Z5805 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2557 113),(R Z7181 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3793,Z353,Z353⟩,⟨Z1296,(R (R Z5126 u78 78) u90 90),Z1296,Z1296⟩,⟨Z2069,Z6214,Z2069,Z2069⟩,⟨Z2783,(R Z7360 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1470 30),Z5276,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2230 107),Z6682,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R Z7633 u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),Z4805,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z5650 u62 62) u90 90) u124 124) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2479,Z6961,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1103 30),(R (R Z5000 u62 62) u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1986,(R (R Z5841 u62 62) u126 126),Z1986,Z1986⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z3847,Z383,Z383⟩,⟨(R u30 Z1319 30),(R (R Z5162 u78 78) u124 124),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2089,(R (R Z6289 u16 16) u64 64),Z2089,Z2089⟩,⟨(R u87 Z2820 87),(R (R Z7394 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4422 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1527 30),(R (R Z5452 u62 62) u126 126),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2247 43),(R Z6763 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R (R Z7677 u64 64) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨(R u84 Z921 84),(R (R Z4847 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1858,(R (R Z5700 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2508 113),Z6990,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3682,Z277,Z277⟩,⟨(R (R Z1143 u88 88) u94 94),Z5046,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2022,(R (R (R Z5869 u62 62) u124 124) u126 126),Z2022,Z2022⟩,⟨(R Z2675 u124 124),(R (R Z7271 u64 64) u95 95),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1385,(R (R (R Z5188 u62 62) u78 78) u126 126),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6410,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,Z7434,Z2846,Z2846⟩⟩,⟨⟨Z613,Z4480,Z613,Z613⟩,⟨Z1588,(R Z5587 u90 90),Z1588,Z1588⟩,⟨(R u45 Z2301 45),(R Z6840 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R (R Z7747 u64 64) u95 95),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z152,Z3495,Z152,Z152⟩,⟨Z982,(R Z4909 u78 78),Z982,Z982⟩,⟨Z1890,(R (R Z5759 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u49 Z2525 49),(R Z7058 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3735,Z315,Z315⟩,⟨Z1217,(R (R Z5089 u78 78) u90 90),Z1217,Z1217⟩,⟨Z2053,(R Z6054 u88 88),Z2053,Z2053⟩,⟨Z2737,(R Z7328 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,⟨Z1420,(R Z5246 u90 90),Z1420,Z1420⟩,⟨Z2206,(R Z6480 u88 88),Z2206,Z2206⟩,⟨Z2880,(R Z7571 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4616 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5609 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2323 109),Z6895,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3238,(R Z7826 u64 64),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,(R Z4757 u78 78),Z809,Z809⟩,⟨Z1778,(R (R (R Z5636 u62 62) u90 90) u126 126),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6931 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z185,Z3579,Z185,Z185⟩,⟨(R u87 Z1072 87),(R Z4985 u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1967,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1967,Z1967⟩,⟨(R u49 Z2576 49),(R Z7185 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3811,Z359,Z359⟩,⟨(R Z1304 u90 90),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R Z6234 u16 16),Z2077,Z2077⟩,⟨Z2787,(R (R Z7375 u16 16) u95 95),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),Z4214,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,Z5299,Z1510,Z1510⟩,⟨(R u107 Z2235 107),(R Z6710 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2962,(R Z7648 u88 88),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3380,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4812,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,Z5657,Z1833,Z1833⟩,⟨Z2483,Z6969,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,(R (R Z5010 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1990,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1990,Z1990⟩,⟨Z2645,(R Z7228 u88 88),Z2645,Z2645⟩⟩,⟨⟨Z390,Z3860,Z390,Z390⟩,⟨Z1323,(R Z5171 u78 78),Z1323,Z1323⟩,⟨Z2093,(R Z6304 u88 88),Z2093,Z2093⟩,⟨Z2827,Z7418,Z2827,Z2827⟩⟩,⟨⟨(R Z591 u16 16),(R Z4430 u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1536 30),Z5484,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u43 Z2251 43),Z6780,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3044 107),(R Z7683 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z4868,Z936,Z936⟩,⟨Z1866,(R (R Z5707 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2512 113),Z6999,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3688,Z289,Z289⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5054 u62 62) u124 124) u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨(R u49 Z2694 49),Z7283,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5218,Z1390,Z1390⟩,⟨Z2155,Z6430,Z2155,Z2155⟩,⟨Z2853,Z7451,Z2853,Z2853⟩⟩,⟨⟨Z617,(R (R Z4548 u62 62) u126 126),Z617,Z617⟩,⟨(R u30 Z1626 30),(R Z5591 u90 90),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2309 45),(R Z6858 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R Z7758 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨(R u84 Z1023 84),(R Z4916 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 Z1904 45),(R (R Z5777 u62 62) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2529 49),Z7076,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3759,Z331,Z331⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R (R Z5100 u62 62) u78 78) u126 126),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2057,Z6094,Z2057,Z2057⟩,⟨Z2757,(R (R Z7339 u16 16) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z500,(R (R Z4116 u62 62) u126 126),Z500,Z500⟩,⟨Z1429,Z5253,Z1429,Z1429⟩,⟨(R u43 Z2214 43),(R (R Z6490 u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u88 88),(R Z7575 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4666 u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5618 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2327 109),Z6904,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3260 u95 95),(R Z7841 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3299,(R Z7851 u64 64),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R (R Z4716 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1749,(R (R (R Z5623 u62 62) u90 90) u126 126),Z1749,Z1749⟩,⟨(R u45 Z2333 45),Z6913,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3525,Z172,Z172⟩,⟨(R u84 Z1031 84),(R Z4924 u90 90),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1930 109),Z5789,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2550 113),Z7131,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3764,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1258,(R (R Z5119 u78 78) u90 90),Z1258,Z1258⟩,⟨Z2062,Z6132,Z2062,Z2062⟩,⟨Z2770,(R (R Z7352 u16 16) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4150 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1445,(R (R Z5266 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2223 43),Z6550,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2908 49),Z7593,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,(R (R (R Z4766 u62 62) u78 78) u126 126),Z820,Z820⟩,⟨Z1784,(R (R (R Z5641 u62 62) u90 90) u126 126),Z1784,Z1784⟩,⟨(R Z2456 u64 64),Z6941,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,(R Z4990 u90 90),Z1093,Z1093⟩,⟨Z1976,(R (R Z5826 u62 62) u126 126),Z1976,Z1976⟩,⟨(R u49 Z2590 49),Z7191,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z369,Z3823,Z369,Z369⟩,⟨Z1310,(R Z5149 u78 78),Z1310,Z1310⟩,⟨Z2082,(R (R Z6248 u16 16) u88 88),Z2082,Z2082⟩,⟨Z2804,(R (R Z7382 u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z557 107),Z4324,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),(R (R (R Z5310 u62 62) u124 124) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6723 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7663 u88 88) u95 95),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4831 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1843,(R (R Z5670 u62 62) u126 126),Z1843,Z1843⟩,⟨(R u49 Z2491 49),(R Z6976 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z262,Z3656,Z262,Z262⟩,⟨(R u30 Z1113 30),(R (R Z5027 u62 62) u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1995,(R (R Z5858 u62 62) u126 126),Z1995,Z1995⟩,⟨Z2660,Z7238,Z2660,Z2660⟩⟩,⟨⟨Z401,Z3866,Z401,Z401⟩,⟨Z1360,(R (R Z5180 u78 78) u124 124),Z1360,Z1360⟩,⟨Z2099,(R Z6348 u64 64),Z2099,Z2099⟩,⟨(R u87 Z2832 87),(R Z7427 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z602,(R (R (R Z4461 u62 62) u90 90) u126 126),Z602,Z602⟩,⟨Z1575,(R (R Z5497 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z6800,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,Z7693,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z4895 u124 124),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1879,(R (R Z5730 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2517 113),Z7018,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3712,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z5063 u78 78),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2046,(R Z6026 u64 64),Z2046,Z2046⟩,⟨(R u113 Z2718 113),(R Z7296 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,Z4020,Z463,Z463⟩,⟨(R Z1411 u95 95),(R Z5239 u90 90),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2179,(R Z6450 u88 88),Z2179,Z2179⟩,⟨(R Z2865 u64 64),(R Z7478 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4581 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1670,(R (R (R Z5596 u62 62) u90 90) u126 126),Z1670,Z1670⟩,⟨(R u109 Z2315 109),Z6870,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),(R Z7798 u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3312 u124 124) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z755,(R (R Z4732 u62 62) u126 126),Z755,Z755⟩,⟨Z1768,(R Z5628 u90 90),Z1768,Z1768⟩,⟨(R u109 Z2356 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3553,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4964 u62 62) u126 126),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1950,Z5797,Z1950,Z1950⟩,⟨(R u113 Z2554 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3771,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1279,(R (R Z5123 u78 78) u90 90),Z1279,Z1279⟩,⟨Z2066,Z6182,Z2066,Z2066⟩,⟨Z2779,(R Z7357 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z521 43),(R Z4160 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1466,Z5271,Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z6634,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z7623,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4772,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1801 43),(R Z5646 u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6945 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3616,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1098,Z4997,Z1098,Z1098⟩,⟨Z1983,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1983,Z1983⟩,⟨(R u113 Z2612 113),(R Z7201 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3830,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1314 30),(R Z5156 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2086,(R Z6274 u16 16),Z2086,Z2086⟩,⟨(R u87 Z2817 87),(R Z7390 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z573,(R (R Z4362 u62 62) u126 126),Z573,Z573⟩,⟨(R u30 Z1522 30),(R Z5439 u90 90),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2244 43),(R Z6740 u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),(R Z7669 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u20 20),(R (R (R Z4836 u62 62) u90 90) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1850,(R (R Z5691 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2505 49),(R Z6980 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z272,Z3675,Z272,Z272⟩,⟨Z1131,Z5043,Z1131,Z1131⟩,⟨Z2018,(R (R Z5864 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u84 Z2667 84),Z7253,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z405 u88 88),Z3881,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R (R Z5184 u78 78) u124 124),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6402 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z7431 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z609,(R Z4466 u90 90),Z609,Z609⟩,⟨Z1582,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1582,Z1582⟩,⟨(R u45 Z2298 45),(R Z6823 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3076,(R Z7732 u64 64),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z139,Z3489,Z139,Z139⟩,⟨(R u84 Z971 84),(R (R Z4903 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1887,(R (R Z5748 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2521 113),(R Z7033 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3719,Z302,Z302⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R Z5070 u78 78) u124 124),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2050,Z6042,Z2050,Z2050⟩,⟨(R u113 Z2726 113),(R Z7305 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,⟨Z1416,(R Z5243 u90 90),Z1416,Z1416⟩,⟨Z2203,(R Z6472 u88 88),Z2203,Z2203⟩,⟨Z2872,(R Z7540 u95 95),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z657 109),Z4586,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),(R Z5604 u90 90),(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2320 109),(R Z6883 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R (R Z7807 u64 64) u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3316 u124 124) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z775 u95 95),(R Z4751 u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1772,(R Z5633 u90 90),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6928 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3572,Z182,Z182⟩,⟨(R Z1064 u23 23),(R Z4982 u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1964,Z5807,Z1964,Z1964⟩,⟨(R u113 Z2558 113),(R Z7182 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3794,Z354,Z354⟩,⟨Z1299,(R Z5128 u78 78),Z1299,Z1299⟩,⟨Z2074,Z6218,Z2074,Z2074⟩,⟨(R Z2784 u126 126),(R (R Z7361 u16 16) u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1471 30),(R (R Z5283 u62 62) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2232 107),(R Z6686 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,(R Z7641 u88 88),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4809,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5651 u90 90) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2480,Z6964,Z2480,Z2480⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1104 30),Z5001,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1987,Z5842,Z1987,Z1987⟩,⟨(R u113 Z2617 113),Z7217,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨(R u30 Z1320 30),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2090,Z6298,Z2090,Z2090⟩,⟨Z2821,(R (R Z7397 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z588 u16 16),(R Z4423 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1530 30),(R (R Z5462 u62 62) u126 126),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2248 43),(R Z6773 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3037 107),(R Z7678 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z922 84),Z4849,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1859,Z5701,Z1859,Z1859⟩,⟨(R u113 Z2509 113),(R Z6993 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3683,Z283,Z283⟩,⟨(R Z1144 u88 88),(R Z5048 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2025,(R (R (R Z5872 u62 62) u124 124) u126 126),Z2025,Z2025⟩,⟨Z2681,Z7280,Z2681,Z2681⟩⟩,⟨⟨Z429,Z3885,Z429,Z429⟩,⟨Z1386,(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6418 u95 95),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,Z7442,Z2847,Z2847⟩⟩,⟨⟨Z614,(R (R Z4506 u62 62) u126 126),Z614,Z614⟩,⟨Z1591,(R Z5588 u90 90),Z1591,Z1591⟩,⟨(R u45 Z2306 45),Z6842,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3117 45),Z7748,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z156,Z3496,Z156,Z156⟩,⟨(R u84 Z1017 84),(R Z4911 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1892 45),(R (R Z5766 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2526 49),(R Z7063 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3739,Z318,Z318⟩,⟨Z1221,(R Z5092 u78 78),Z1221,Z1221⟩,⟨Z2054,(R Z6056 u88 88),Z2054,Z2054⟩,⟨Z2746,(R (R Z7333 u16 16) u88 88),Z2746,Z2746⟩⟩,⟨⟨Z480,Z4100,Z480,Z480⟩,⟨Z1423,Z5247,Z1423,Z1423⟩,⟨(R u43 Z2211 43),(R Z6482 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2883,(R Z7572 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z664 109),Z4624,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5614 u90 90) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2324 109),Z6899,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3239,Z7835,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,(R Z4758 u78 78),Z810,Z810⟩,⟨Z1779,(R Z5637 u90 90),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6933,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3582,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,(R Z4986 u90 90),Z1076,Z1076⟩,⟨Z1969,(R (R Z5816 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u49 Z2577 49),(R Z7186 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨(R Z1305 u90 90),(R Z5137 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2078,(R Z6236 u16 16),Z2078,Z2078⟩,⟨Z2790,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4246 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5301 u62 62) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u107 Z2236 107),Z6713,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2971 u62 62),(R Z7650 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4826 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨Z2484,(R Z6970 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨(R u30 Z1109 30),Z5015,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1991,(R (R Z5852 u62 62) u126 126),Z1991,Z1991⟩,⟨(R Z2650 u20 20),(R Z7232 u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z392,Z3861,Z392,Z392⟩,⟨(R u30 Z1324 30),(R Z5172 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2094,Z6328,Z2094,Z2094⟩,⟨(R u87 Z2828 87),Z7419,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z592,(R Z4440 u90 90),Z592,Z592⟩,⟨(R u30 Z1540 30),(R (R Z5486 u62 62) u126 126),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u43 Z2252 43),(R Z6781 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3045 107),(R (R Z7684 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4874 u62 62) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1870,Z5708,Z1870,Z1870⟩,⟨(R u113 Z2513 113),(R Z7010 u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3694,Z292,Z292⟩,⟨(R u87 Z1186 87),(R Z5055 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,(R Z5997 u95 95),Z2038,Z2038⟩,⟨(R u113 Z2708 113),(R Z7291 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4000 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u95 95),(R (R Z5220 u62 62) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2175,Z6434,Z2175,Z2175⟩,⟨Z2856,(R Z7452 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z618,Z4556,Z618,Z618⟩,⟨(R u30 Z1627 30),(R Z5592 u90 90),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2310 45),(R Z6861 u95 95),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),Z7759,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3506,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1024 84),(R Z4917 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z1905 45),(R (R Z5781 u62 62) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2530 49),(R Z7108 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3760,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1226 u20 20) u23 23),(R (R Z5115 u78 78) u90 90),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2058,(R Z6098 u64 64),Z2058,Z2058⟩,⟨(R Z2759 u62 62),(R (R Z7341 u16 16) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4138 u78 78) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1432,(R Z5255 u124 124),Z1432,Z1432⟩,⟨(R u43 Z2216 43),(R (R Z6492 u64 64) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u88 88),(R Z7576 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4668 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R Z5619 u90 90),Z1731,Z1731⟩,⟨(R u109 Z2328 109),(R Z6905 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u95 95),(R Z7842 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3300,(R Z7852 u64 64),(R u1 Z11 1)⟩,⟨(R Z749 u16 16),(R (R (R Z4721 u62 62) u124 124) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,(R Z5624 u90 90),Z1754,Z1754⟩,⟨(R u45 Z2334 45),Z6915,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3545,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1035 84),Z4925,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1931 109),Z5791,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2551 113),(R Z7136 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3765,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1275,(R (R Z5120 u78 78) u90 90),Z1275,Z1275⟩,⟨Z2063,Z6145,Z2063,Z2063⟩,⟨Z2772,(R (R Z7354 u16 16) u95 95),Z2772,Z2772⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4152 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u84 Z1447 84),Z5267,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2224 43),Z6554,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z7595,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z821,(R Z4767 u78 78),Z821,Z821⟩,⟨(R u43 Z1789 43),(R Z5642 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2457 u16 16),Z6942,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z4992,Z1095,Z1095⟩,⟨Z1979,Z5828,Z1979,Z1979⟩,⟨(R u49 Z2591 49),Z7192,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z372,Z3826,Z372,Z372⟩,⟨Z1311,(R Z5151 u78 78),Z1311,Z1311⟩,⟨Z2083,(R Z6253 u16 16),Z2083,Z2083⟩,⟨(R Z2809 u23 23),(R Z7383 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),Z4336,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1518 u95 95),(R (R Z5312 u62 62) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u107 Z2241 107),Z6725,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7665 u88 88) u95 95),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R Z4833 u90 90),Z883,Z883⟩,⟨Z1844,Z5671,Z1844,Z1844⟩,⟨(R u49 Z2495 49),(R Z6977 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z263,Z3671,Z263,Z263⟩,⟨(R u30 Z1115 30),(R (R Z5034 u62 62) u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1996,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1996,Z1996⟩,⟨(R u84 Z2661 84),Z7246,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z402 u88 88),Z3868,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1361,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1361,Z1361⟩,⟨Z2100,Z6350,Z2100,Z2100⟩,⟨(R u87 Z2833 87),(R Z7428 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z603,(R (R (R Z4462 u62 62) u90 90) u126 126),Z603,Z603⟩,⟨Z1576,(R (R Z5501 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u107 Z2275 107),(R Z6806 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3073 u64 64),Z7695,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4896 u62 62) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1884,(R (R Z5736 u62 62) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2518 113),Z7023,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3715,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R Z5065 u78 78),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2047,Z6034,Z2047,Z2047⟩,⟨(R u113 Z2719 113),(R Z7300 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,(R (R Z4044 u62 62) u126 126),Z466,Z466⟩,⟨(R Z1412 u95 95),(R Z5240 u90 90),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2200,(R Z6454 u88 88),Z2200,Z2200⟩,⟨Z2867,(R Z7485 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4582 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),(R Z5599 u90 90),(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2316 109),Z6871,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R Z7800 u95 95),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3313 u124 124) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z772,(R Z4738 u90 90),Z772,Z772⟩,⟨Z1769,(R (R Z5629 u90 90) u124 124),Z1769,Z1769⟩,⟨(R u109 Z2357 109),(R (R Z6924 u16 16) u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z178,Z3555,Z178,Z178⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4979 u90 90),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨(R u113 Z2555 113),(R Z7177 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3773,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1292,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1292,Z1292⟩,⟨Z2067,(R Z6186 u88 88),Z2067,Z2067⟩,⟨(R Z2781 u126 126),(R Z7358 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1467 30),(R Z5274 u124 124),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2228 107),Z6646,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z7628,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),(R (R Z4782 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1807,(R (R (R Z5648 u62 62) u90 90) u126 126),Z1807,Z1807⟩,⟨Z2475,(R Z6951 u95 95),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1099,Z4998,Z1099,Z1099⟩,⟨Z1984,(R (R Z5837 u62 62) u126 126),Z1984,Z1984⟩,⟨(R u113 Z2613 113),Z7209,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z3831,Z380,Z380⟩,⟨Z1317,(R Z5159 u78 78),Z1317,Z1317⟩,⟨Z2087,(R Z6278 u16 16),Z2087,Z2087⟩,⟨Z2818,(R (R Z7391 u16 16) u64 64),Z2818,Z2818⟩⟩,⟨⟨Z579,(R (R Z4363 u62 62) u126 126),Z579,Z579⟩,⟨(R u30 Z1524 30),(R (R Z5440 u90 90) u124 124),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2245 43),Z6742,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3011 43),(R Z7674 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z907 u20 20),(R Z4837 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1853,(R (R Z5696 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z273,Z3679,Z273,Z273⟩,⟨Z1140,(R Z5044 u124 124),Z1140,Z1140⟩,⟨Z2020,(R (R (R Z5866 u62 62) u124 124) u126 126),Z2020,Z2020⟩,⟨(R u84 Z2670 84),Z7255,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1383,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6404 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R Z7432 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z610,(R Z4468 u90 90),Z610,Z610⟩,⟨Z1584,(R Z5507 u124 124),Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R Z6825 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3077 u64 64),(R Z7741 u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R u87 Z979 87),(R Z4904 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1888,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2523 49),(R Z7036 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3722,Z305,Z305⟩,⟨Z1215,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨Z2051,Z6044,Z2051,Z2051⟩,⟨Z2731,(R (R Z7320 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,⟨Z1417,(R (R Z5244 u90 90) u124 124),Z1417,Z1417⟩,⟨Z2204,(R Z6474 u88 88),Z2204,Z2204⟩,⟨Z2874,(R Z7568 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z659 109),Z4592,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1676 u88 88) u95 95),(R (R Z5605 u90 90) u124 124),(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,⟨(R u109 Z2321 109),(R Z6889 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3236 u64 64),(R Z7822 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z776 u95 95),(R (R Z4755 u78 78) u90 90),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1774,(R Z5634 u90 90),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6929 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3575,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1065 u23 23),(R Z4983 u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1965,(R (R Z5809 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2574,(R Z7183 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z356,Z3800,Z356,Z356⟩,⟨(R Z1301 u90 90),(R Z5133 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2075,Z6226,Z2075,Z2075⟩,⟨(R Z2785 u126 126),(R (R Z7371 u16 16) u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4202 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1479,(R (R Z5290 u62 62) u126 126),Z1479,Z1479⟩,⟨(R u107 Z2233 107),Z6694,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2950,(R Z7646 u88 88),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4810 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R (R (R Z5652 u62 62) u90 90) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2481,Z6966,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1106 30),Z5003,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1988,Z5843,Z1988,Z1988⟩,⟨Z2626,Z7225,Z2626,Z2626⟩⟩,⟨⟨Z386,Z3858,Z386,Z386⟩,⟨Z1321,(R Z5164 u78 78),Z1321,Z1321⟩,⟨Z2091,Z6300,Z2091,Z2091⟩,⟨(R u87 Z2822 87),(R Z7411 u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z589,(R Z4424 u90 90),Z589,Z589⟩,⟨(R u30 Z1531 30),(R (R Z5471 u62 62) u126 126),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2249 43),(R Z6777 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3041 107),(R Z7680 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R (R Z4857 u62 62) u126 126),Z928,Z928⟩,⟨Z1862,(R (R Z5703 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2510 113),Z6995,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3684,Z285,Z285⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5049 u62 62) u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2028,Z5903,Z2028,Z2028⟩,⟨(R u49 Z2682 49),Z7281,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5191 u78 78) u124 124),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6422,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,(R Z7443 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z615,(R (R Z4508 u62 62) u126 126),Z615,Z615⟩,⟨(R Z1594 u23 23),(R Z5589 u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2307 45),(R Z6856 u95 95),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3119 45),Z7754,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z159,Z3498,Z159,Z159⟩,⟨(R u84 Z1018 84),(R Z4913 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1898 45),(R (R Z5772 u62 62) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2527 49),(R Z7065 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5098 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2055,Z6062,Z2055,Z2055⟩,⟨Z2750,(R (R (R Z7335 u16 16) u88 88) u95 95),Z2750,Z2750⟩⟩,⟨⟨Z484,(R (R Z4113 u62 62) u126 126),Z484,Z484⟩,⟨Z1425,Z5248,Z1425,Z1425⟩,⟨(R u43 Z2212 43),(R Z6486 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u88 88),(R Z7573 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z665 u78 78),Z4628,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5615 u62 62) u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2325 109),(R Z6901 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3248,(R Z7836 u64 64),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3321,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z4761 u78 78),Z811,Z811⟩,⟨Z1780,(R Z5638 u90 90),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6934 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3587,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,(R Z4987 u90 90),Z1077,Z1077⟩,⟨Z1972,Z5818,Z1972,Z1972⟩,⟨(R u49 Z2578 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3816,Z363,Z363⟩,⟨Z1306,(R Z5138 u78 78),Z1306,Z1306⟩,⟨Z2079,(R Z6242 u16 16),Z2079,Z2079⟩,⟨Z2793,(R Z7377 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4248 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5302,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u107 Z2237 107),(R Z6715 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7660 u88 88) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4827 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,(R (R Z5661 u62 62) u126 126),Z1838,Z1838⟩,⟨Z2485,(R Z6972 u88 88),Z2485,Z2485⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R u30 Z1110 30),(R Z5018 u124 124),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1992,(R Z5854 u124 124),Z1992,Z1992⟩,⟨(R Z2651 u20 20),(R Z7234 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z394,Z3862,Z394,Z394⟩,⟨(R u30 Z1325 30),(R Z5173 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2095,Z6334,Z2095,Z2095⟩,⟨(R u87 Z2829 87),Z7420,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z594,(R Z4448 u90 90),Z594,Z594⟩,⟨(R (R u30 Z1541 30) u62 62),Z5487,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2269 107),Z6786,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3047 u124 124),(R (R Z7686 u64 64) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4881 u62 62) u126 126),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1875,(R (R Z5715 u62 62) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2514 113),(R Z7012 u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3707,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1187 87),(R (R Z5056 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨(R u113 Z2712 113),(R Z7292 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,⟨(R Z1408 u95 95),(R Z5235 u90 90),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2176,Z6438,Z2176,Z2176⟩,⟨Z2859,Z7470,Z2859,Z2859⟩⟩,⟨⟨(R u45 Z622 45),Z4560,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1630,(R Z5593 u90 90),Z1630,Z1630⟩,⟨(R u45 Z2311 45),Z6863,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3147 109),Z7766,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3517,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z4918 u78 78) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1918 109),(R (R Z5784 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2531 49),(R Z7111 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z333,Z3761,Z333,Z333⟩,⟨(R Z1227 u20 20),(R (R Z5116 u78 78) u90 90),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2059,(R Z6106 u16 16),Z2059,Z2059⟩,⟨(R Z2760 u62 62),(R (R (R Z7342 u16 16) u64 64) u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4140 u78 78) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1434 u20 20),(R (R Z5256 u62 62) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2218 43),Z6494,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u88 88),(R (R Z7577 u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z724,(R (R Z4686 u62 62) u126 126),Z724,Z724⟩,⟨Z1742,(R Z5620 u90 90),Z1742,Z1742⟩,⟨Z2329,Z6906,Z2329,Z2329⟩,⟨(R Z3262 u95 95),Z7844,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35945 ok35945)
