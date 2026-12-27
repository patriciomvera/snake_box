import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s40959 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3211529) (lf 1125993373518610454) (lf 1106053)) (node (lf 125906229502117) (lf 7600833263271384809500) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 141304022384673) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 6272640657369000624136) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217707533) (lf 3195205) (lf 6272640672762163413028) (lf 42334217707533)) (node (lf 3288703019) (lf 8043708244528061857822) (lf 3288703019) (lf 3288703019)) (node (lf 1663051) (lf 1157559254183215118) (lf 1663051) (lf 1663051)) (node (lf 860231) (lf 7453376395475658784780) (lf 860231) (lf 860231))) (node (node (lf 97316511015053) (lf 3506553) (lf 9224317886243199926314) (lf 97316511015053)) (node (lf 12483739828) (lf 8855364991469339918380) (lf 12483739828) (lf 12483739828)) (node (lf 7583965261) (lf 1157533966220705818) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 9076563774274997141518) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 120409073868939) (lf 9371720687753653223440) (lf 120409073868939) (lf 120409073868939)) (node (lf 138001528610987) (lf 9150666026733141884986) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804653068499) (lf 1044943972181000225) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 891806189405683732) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 1107996566926999574) (lf 13355786375)) (node (lf 100066833784966) (lf 8855274910680699322396) (lf 100066833784966) (lf 100066833784966)) (node (lf 117111747289221) (lf 1157540562082611208) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604059) (lf 8560235080896750436360) (lf 8523604059) (lf 8523604059))) (node (node (lf 95118293049477) (lf 3342667) (lf 9076689887159191650340) (lf 95118293049477)) (node (lf 792728653582860428) (lf 7379481348182792060968) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634004080183119200394) (lf 141300532297748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 882783596853755918) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 679957) (lf 3539327) (lf 8560199086184591867974) (lf 679957)) (node (lf 1098981675520925860) (lf 9372080991117006307372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5839167571) (lf 1157533966891794468) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 9224281842053018107918) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736230924) (lf 9298113855443775946768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 8855401035659521736776) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1157560358258262098) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 1044943972181000212) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 92919001325703) (lf 3309861) (lf 9076536759274302636058) (lf 92919001325703)) (node (lf 128104984289447) (lf 9372026939125384740892) (lf 128104984289447) (lf 128104984289447)) (node (lf 927851487757353094) (lf 1157532865769537548) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 778329) (lf 945832893064839180) (lf 778329) (lf 778329))) (node (node (lf 1216014783430656015) (lf 3408225) (lf 7305793449980110340134) (lf 1216014783430656015)) (node (lf 96218744414351) (lf 8855355982071061905448) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 141298250317846) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250187) (lf 1044913185855029262) (lf 16846250187) (lf 16846250187))) (node (node (lf 30238650343447) (lf 7526956208386795044880) (lf 9224416983027188301898) (lf 30238650343447)) (node (lf 3825639465) (lf 8855392017465150701620) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045589) (lf 1157540564095877158) (lf 64327672045589) (lf 64327672045589)) (node (lf 69826975031351) (lf 127550328324116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882882575) (lf 7527046284777389129752) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9298239989218691383372) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 7748272096877392019464) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606779068) (lf 882790193923571734) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 7379454317793767399558) (lf 3391797) (lf 9224254827052323602458) (lf 7379454317793767399558)) (node (lf 1400875) (lf 7600896314765679738910) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1157509776159227918) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 7305604284502109274124) (lf 1777825) (lf 1777825))) (node (node (lf 7600770206283894702214) (lf 3506545) (lf 7453367404769078444074) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 9150395803058917769260) (lf 7583703085) (lf 7583703085)) (node (lf 14027448463) (lf 141302814277654) (lf 14027448463) (lf 14027448463)) (node (lf 16174932143) (lf 9076536752677232869390) (lf 16174932143) (lf 16174932143))) (node (node (lf 1269787) (lf 7526983229984559317008) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716100) (lf 1157562554597195818) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950943288) (lf 882795691481792532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319071) (lf 9150666008041444212760) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 9372081013107238862932) (lf 1564857) (lf 1564857)) (node (lf 138003676356763) (lf 891787497707847688) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 765703198936973334) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1044942872669356054) (lf 1597575)) (node (lf 1026915284316102788) (lf 9371720694350722990108) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 1157503178686709768) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 7453250292487068925960) (lf 14832853197) (lf 14832853197))) (node (node (lf 1207006484530167821) (lf 3342661) (lf 8560036937906308562980) (lf 1207006484530167821)) (node (lf 3020251149) (lf 9150566932148176764958) (lf 3020251149) (lf 3020251149)) (node (lf 181425459003467) (lf 1157562552718147598) (lf 181425459003467) (lf 181425459003467)) (node (lf 581671) (lf 7748542315054057996300) (lf 581671) (lf 581671))) (node (node (lf 114910844559503) (lf 3244411) (lf 8560181070686570725444) (lf 114910844559503)) (node (lf 1523894) (lf 9298113870836938735660) (lf 1523894) (lf 1523894)) (node (lf 7583965201) (lf 945840592800858138) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 8560172033800502018062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983818403978) (lf 7896026197850478526480) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 138001260044443) (lf 9372062984415078187066) (lf 138001260044443) (lf 138001260044443)) (node (lf 999917878962176198) (lf 1157559257941311558) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702429936701104186) (lf 1098971775351734292) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 891803995215036551) (lf 3375389) (lf 1108000964973576214) (lf 891803995215036551)) (node (lf 57727112241189) (lf 7600977378459460927516) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 725157614727577612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 9076842994153359736840) (lf 6375989279) (lf 6375989279))) (node (node (lf 6346382602072256233604) (lf 3227987) (lf 9002956954059747770404) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8855256902879259574312) (lf 1433647) (lf 1433647)) (node (lf 5436448843) (lf 115459526115348) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803241) (lf 1044913185855012878) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1946361877) (lf 1144021519950659638) (lf 8560235114981610897478) (lf 1946361877)) (node (lf 11437512784544570728470) (lf 9298077843139431333934) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 120410953392339) (lf 1157552658589745188) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748852) (lf 9224317870850037137422) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 121508719730829) (lf 6346382606463792283672) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685058221) (lf 9298140907827865796680) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 1157562558757945448) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 945866977925742612) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110510650499205) (lf 3424553) (lf 8560036932408750424090) (lf 110510650499205)) (node (lf 97318121808009) (lf 7527046288075924013086) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 945844441829752844) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 747674506507763724) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96216999387271) (lf 3514795) (lf 9076680881059448520742) (lf 96216999387271)) (node (lf 11745452175) (lf 9150512894450206359592) (lf 11745452175) (lf 11745452175)) (node (lf 936861435992506508) (lf 141298384551958) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389533741) (lf 6051225688587089690638) (lf 8389533741) (lf 8389533741))) (node (node (lf 47832447049751) (lf 6420169578360718196752) (lf 9076843034835289964626) (lf 47832447049751)) (node (lf 8120639529) (lf 9298239976024551850036) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 1157560355305472038) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 738675003700232212) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 9297942723055982067736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9372081008709192351820) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357961242) (lf 738665108095533064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 1044919782924828694) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11476770955) (lf 3309881) (lf 9002902905366661087258) (lf 11476770955)) (node (lf 163831125229611) (lf 9150422816960100646942) (lf 163831125229611) (lf 163831125229611)) (node (lf 119310502125705) (lf 1157516373229092878) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574514024582) (lf 3277173) (lf 8560181056392919564330) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 8043618180232095678508) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 135250735710230) (lf 14966972619) (lf 14966972619)) (node (lf 17114456239) (lf 7453232281387094294542) (lf 17114456239) (lf 17114456239))) (node (node (lf 3959660571) (lf 9297870661063897497616) (lf 3959660571) (lf 3959660571)) (node (lf 67624193450027) (lf 8043681238323460374586) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232641470487) (lf 945863684692525124) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554793) (lf 1044925280483049492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 9372081014206750490710) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 1098953083653898248) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 945847186716147734) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 11074084997) (lf 3211535) (lf 909835981346619414) (lf 11074084997)) (node (lf 3154452519) (lf 7600842270470639566876) (lf 3154452519) (lf 3154452519)) (node (lf 178126521466949) (lf 141296371154952) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353237) (lf 8560172030501967134728) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479093899) (lf 3457353) (lf 8560054952304818077732) (lf 112710479093899)) (node (lf 97318390292645) (lf 9298239963929923944478) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455051) (lf 141297579147284) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161833) (lf 9224317869750525509644) (lf 7584161833) (lf 7584161833))) (node (node (lf 114910844559497) (lf 3375485) (lf 9076707919149887209540) (lf 114910844559497)) (node (lf 11363716799950966136868) (lf 9371909854331165917228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 1107970178647597082) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 8560181040999756775438) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 33537051025429) (lf 9150485859658302554128) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 9150503904843137646664) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553951430) (lf 1157552661139882058) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204713140443) (lf 909834881834975252) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 40134926016521) (lf 3490077) (lf 1108019656671526934) (lf 40134926016521)) (node (lf 89464347790445215167578120) (lf 8043708243428550230044) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1630279) (lf 88520081457164) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 6272532573176966791180) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 7231889380094826070054) (lf 7527046286980775231620)) (node (lf 11142112670088899641358) (lf 9297996775047603634216) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5167996941) (lf 141302814277652) (lf 5167996941) (lf 5167996941)) (node (lf 1117024664621449384) (lf 693632409685639182) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5704491029) (lf 1117024662070427760) (lf 9003056051943247773766) (lf 5704491029)) (node (lf 135802102669479) (lf 9372026949020989390894) (lf 135802102669479) (lf 135802102669479)) (node (lf 119861130453186) (lf 1125990077601628196) (lf 119861130453186) (lf 119861130453186)) (node (lf 9298276040562678857908) (lf 84664140349460) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 990895282853224588) (lf 7895909108658213191704) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 9298276015816687157320) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 5239505895649074839560) (lf 16711885001) (lf 16711885001)) (node (lf 8389615677) (lf 1098993765584617492) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 92919001391241) (lf 3162411) (lf 7748398207562563272730) (lf 92919001391241)) (node (lf 128104447385737) (lf 9297933719155262193694) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1157559254048997388) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 909804095509020684) (lf 2105567) (lf 2105567))) (node (node (lf 113811198713999) (lf 3309933) (lf 7748542329347709157414) (lf 113811198713999)) (node (lf 12819226767) (lf 9150566937645734903848) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 141300398063638) (lf 1695823) (lf 1695823)) (node (lf 200119438671916) (lf 7748326143371455447054) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 84628054252200188107210760) (lf 7600761199080276983824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 8855337975369133785142) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 891806195512819754) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371592886) (lf 891797393312530452) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 999903581619609754) (lf 7822338305145354944536) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819226783) (lf 9372026966613175435342) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 891787497707831304) (lf 138003542139083) (lf 138003542139083)) (node (lf 17114816735) (lf 765702099425329174) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13624270987) (lf 3375425) (lf 9002920919765170602010) (lf 13624270987)) (node (lf 129205167038635) (lf 7600977379558972555294) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 909815644944941070) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 7748380185467472363532) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3228023) (lf 7748542331546732412970) (lf 26939175837705)) (node (lf 11879686313) (lf 9298059827641410191404) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 1157515274522755098) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654084542638) (lf 9076545759876487626766) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 6107160603) (lf 6420241635954756255760) (lf 6107160603) (lf 6107160603)) (node (lf 11585104751533025091610) (lf 9371864826031473524794) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232641372183) (lf 1157559257807093828) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 891803990382395412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 160532187676709) (lf 7822131141761518780444) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 9298276025712291807322) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 7305604282303086018568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 1125991174495322134) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13221798021) (lf 3457297) (lf 1107994367903711254) (lf 13221798021)) (node (lf 100616656707719) (lf 9371765730346996776988) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 1157532865501102088) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353181) (lf 8560181037701221892104) (lf 16980353181) (lf 16980353181))) (node (node (lf 112709673787525) (lf 3195211) (lf 9076680879959936892964) (lf 112709673787525)) (node (lf 97318390243469) (lf 6715389554328785485864) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 141298653020180) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129453998121) (lf 693632409685622798) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 9076743947946906239044) (lf 7674638256168252850312)) (node (lf 16443187381) (lf 9298239971626505338924) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 1157516374705487908) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205973) (lf 7748542316153569624078) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51129237020685) (lf 8855355968876922372112) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107765) (lf 9150512912042392404040) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 1044950569250865185) (lf 8120901717) (lf 8120901717)) (node (lf 140204578791611) (lf 1107993268392067092) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 1188989886728962057) (lf 3178789) (lf 7305649328194964455450) (lf 1188989886728962057)) (node (lf 101716168335525) (lf 9150566931048665137180) (lf 101716168335525) (lf 101716168335525)) (node (lf 113812943986823) (lf 1157515273583230988) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 693631310173995020) (lf 14967038111) (lf 14967038111))) (node (node (lf 43432789811215) (lf 3539287) (lf 8560054953404329705510) (lf 43432789811215)) (node (lf 97318524477583) (lf 7896107275837910876200) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 141304022384660) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 882783596853772302) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801155093) (lf 5829855753602429288464) (lf 8560235117180634153034) (lf 46732801155093)) (node (lf 135802505322663) (lf 7527172400960118521908) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158293) (lf 1157532867514368038) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 107756703105044) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 7895918115857467949080) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 8855419052257054507084) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 9224002615577585745928) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 1126027458379579412) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 7453367395972985421850) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 7896026205547059920926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 141296773791758) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565))) (node (node (lf 113810124955783) (lf 3408241) (lf 9076743931454231822374) (lf 113810124955783)) (node (lf 3288719377) (lf 9372062974519473537064) (lf 3288719377) (lf 3288719377)) (node (lf 14027448523) (lf 141300800765974) (lf 14027448523) (lf 14027448523)) (node (lf 16175161551) (lf 7305649321597894688782) (lf 16175161551) (lf 16175161551))) (node (node (lf 118757994471560) (lf 9371648630159615164432) (lf 118757994471560) (lf 118757994471560)) (node (lf 12416622745) (lf 7896134305132256542774) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217476) (lf 1157540564364312618) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440393833) (lf 1107970178647539732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270367) (lf 9371864807339775852568) (lf 270367) (lf 270367)) (node (lf 516145) (lf 9298140914424935563348) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 738665108095549448) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 945846087204503574) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7453250302387237781643) (lf 3506497) (lf 9224317877447106904090) (lf 7453250302387237781643)) (node (lf 1053937981860438154) (lf 9150503881753393463326) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262142083443769540) (lf 945833995731091470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 7748398199865981878284) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 9224281857446180896810) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 8855355984270085161004) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 1157518573057687578) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161131920359472) (lf 7453250295785603809294) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 120407194837147) (lf 7895981161854204739600) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393259) (lf 8855419042361449857082) (lf 138001394393259) (lf 138001394393259)) (node (lf 119311441748167) (lf 1157536168196784198) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 1098969576328445972) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517145063557) (lf 9371657643955939688476) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 9372063014101892137072) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 6272631650169745866760) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 945849385739436054) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1138821) (lf 3326217) (lf 891820483057057814) (lf 1138821)) (node (lf 125906229436549) (lf 7822194192156302082076) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 137449759055994) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 7453232278088559411208) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217805837) (lf 3227973) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 24741897609229) (lf 9298086841542593069086) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 1107974028549603342) (lf 50033081294923) (lf 50033081294923)) (node (lf 860199) (lf 7748524300655548481548) (lf 860199) (lf 860199))) (node (node (lf 114908697059469) (lf 3539321) (lf 9076843012845057409066) (lf 114908697059469)) (node (lf 12483739828) (lf 9298086849239174463532) (lf 12483739828) (lf 12483739828)) (node (lf 5436448785) (lf 909815645750247450) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9224137726864941989902) (lf 2007157) (lf 2007157))) (node (node (lf 837756402579759242) (lf 7527055287578597376016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12550758555) (lf 9298239979323086733370) (lf 12550758555) (lf 12550758555)) (node (lf 135804116164807) (lf 1044943976006484038) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 909820588183601172) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 1126010965704917014) (lf 11208351879)) (node (lf 100067236438150) (lf 9150422815860589019164) (lf 100067236438150) (lf 100067236438150)) (node (lf 125907840311429) (lf 1157552656710696968) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087583) (lf 9002956938666584981512) (lf 6376087583) (lf 6376087583))) (node (node (lf 112710479093893) (lf 3391821) (lf 8560199067492894195748) (lf 112710479093893)) (node (lf 846773498580123788) (lf 8855220874082240544808) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8634058123378647646346) (lf 111061479538708) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835899561) (lf 891790796242714638) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 221207) (lf 981891931620196380) (lf 9002920943954426413126) (lf 221207)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1157536165915082788) (lf 6107603027) (lf 6107603027)) (node (lf 139104664330421) (lf 8560235084195285319694) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386186381) (lf 9372026932528314974224) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 9150548940839411433544) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1157562557281550418) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034554964132026) (lf 1098987168514752532) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 110511187370119) (lf 3326245) (lf 6272640667264605274138) (lf 110511187370119)) (node (lf 101716168335497) (lf 9372080982320913285148) (lf 101716168335497) (lf 101716168335497)) (node (lf 963880284776317062) (lf 891801246301208588) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 778321) (lf 1044912086343385100) (lf 778321) (lf 778321))) (node (node (lf 1216014783430770703) (lf 3440993) (lf 7453367402570055188518) (lf 1216014783430770703)) (node (lf 11745452199) (lf 9298077839840896450600) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 91262015512598) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 1098956382188781582) (lf 16846250155) (lf 16846250155))) (node (node (lf 47830836387863) (lf 7895891089861657165840) (lf 9076897073632771997770) (lf 47830836387863)) (node (lf 3825639449) (lf 9298113875234985246772) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 1044926383820439590) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086666477617206) (lf 134148203397140) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 52231030431767) (lf 7822194189957278826520) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325111) (lf 9372026965513663807564) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 9076437670186895654920) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204125884) (lf 891797393312530454) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 7379454317793767399556) (lf 3424565) (lf 7453376403172240179226) (lf 7379454317793767399556)) (node (lf 32438747504683) (lf 7896044219945569435678) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035271) (lf 738678859104550926) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 7748326142271943819276) (lf 2105553) (lf 2105553))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 7748515309948968140842) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 9297969755648862617644) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 134151224066070) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114685647) (lf 9224110705267177717774) (lf 17114685647) (lf 17114685647))) (node (node (lf 2080612379) (lf 7600770206279531741200) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1157533969039278148) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 891802890870751252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 9150666042126304673878) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 909801896485765128) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 882796790993436694) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1597579) (lf 3260685) (lf 1098986069003108374) (lf 1597579)) (node (lf 1026919682362613892) (lf 6715398554930970476572) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459212463857270853) (lf 88519813005320) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 7748398197666958622728) (lf 16980353243) (lf 16980353243))) (node (node (lf 95117487743115) (lf 3162439) (lf 7305676355290286866468) (lf 95117487743115)) (node (lf 3288703013) (lf 9298140884738121613342) (lf 3288703013) (lf 3288703013)) (node (lf 181425459019851) (lf 10804707348) (lf 181425459019851) (lf 181425459019851)) (node (lf 1908841) (lf 8560235083095773691916) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3277179) (lf 9076689904751377694788) (lf 97316510998665)) (node (lf 1482805) (lf 8043744281021662281772) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1157540563290570778) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9076680867865308987406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952621706) (lf 9150404794865009737744) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150619963546) (lf 9372080998813587701818) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108007568621101266) (lf 1157560357452955718) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702428837122097210) (lf 1107978974740693012) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 1122313) (lf 3391773) (lf 1126015363751493654) (lf 1122313)) (node (lf 57727112241161) (lf 7822338307344378200092) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1157503178955145228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523603999) (lf 9076897037348888281096) (lf 8523603999) (lf 8523603999))) (node (node (lf 7526974222789667537028) (lf 3277139) (lf 9076843009546522525732) (lf 7526974222789667537028)) (node (lf 26941189349391) (lf 9150404808059149271080) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996997) (lf 115457378631700) (lf 5167996997) (lf 5167996997)) (node (lf 132506789159081) (lf 1098956382188765198) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3556974613) (lf 981891933633462330) (lf 9002956972751445442630) (lf 3556974613)) (node (lf 11437512784544503480342) (lf 9371864819434403758126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 981902380739748034) (lf 1098968479837356068) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135043461982617780) (lf 9076842997451894620174) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990879889489084556) (lf 6862891440528599253016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12685058205) (lf 9371927884122838220872) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 1157560360539963508) (lf 14564368585) (lf 14564368585)) (node (lf 8389615733) (lf 1044946171204288532) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 92919001325701) (lf 3457321) (lf 9076545766473557393434) (lf 92919001325701)) (node (lf 128104984289445) (lf 7600833264370896437278) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166964805) (lf 1157540562351046668) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 765688905285681164) (lf 1827037) (lf 1827037))) (node (node (lf 113809185431687) (lf 3539297) (lf 7748524314949199642662) (lf 113809185431687)) (node (lf 105015105872015) (lf 9298113868637915480104) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 93469293232150) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7583932461) (lf 6125012664882062114830) (lf 7583932461) (lf 7583932461))) (node (node (lf 1253401) (lf 6715317483540607893520) (lf 9076897078030818508882) (lf 1253401)) (node (lf 8120639513) (lf 9372026952319524274228) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 1157562554328760358) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 747682203089190932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 105014032031887) (lf 7822230218754297856024) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 9150548944137946316878) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 747672307484491784) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577273406) (lf 1098962979258581014) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13624254603) (lf 3359035) (lf 9076689881661633511450) (lf 13624254603)) (node (lf 102816082665643) (lf 9297996769550045495326) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147913) (lf 765700456868823054) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876163) (lf 6272640659568023879692) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3309941) (lf 9002902914162754109482) (lf 1187857)) (node (lf 11879702697) (lf 7527172396562072010796) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 141303753916438) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084772046) (lf 7748380186566983991310) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 6107144219) (lf 6346436645261274316816) (lf 6107144219) (lf 6107144219)) (node (lf 67624193450011) (lf 8043699252721969889338) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 1157540566109143108) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456473) (lf 1107975676205760532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29140078370853) (lf 6862900449926877265948) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 9150666044325327929434) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 1107960283042856968) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 1044926379994693654) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 13221568645) (lf 3375377) (lf 945864778902454294) (lf 13221568645)) (node (lf 1324087980348211239) (lf 7822230220953321111580) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 1157515273314795528) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 9002893888271801679880) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 3490121) (lf 9076563786369625047076) (lf 112711552835723)) (node (lf 97318390292621) (lf 9372026940224896368670) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 91270269943828) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032777) (lf 9003056020057410568204) (lf 8121032777) (lf 8121032777))) (node (node (lf 6493974569610265067656) (lf 3391869) (lf 9224281871739832057924) (lf 6493974569610265067656)) (node (lf 11363716799950966136852) (lf 9298140892434703007788) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027432137) (lf 1107970179386490906) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 9002902898769591320590) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51129237069845) (lf 7600977371862391160848) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 9298077857433082495048) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 1157559258209747018) (lf 8120901719) (lf 8120901719)) (node (lf 139105067163835) (lf 945863679390810132) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 40134926082057) (lf 3522845) (lf 1126035154961088534) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 9298086840443081441308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302198343) (lf 141296639590412) (lf 5302198343) (lf 5302198343)) (node (lf 14967070879) (lf 7748272099076415275020) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980976582788) (lf 3539285) (lf 7305676356389798494246) (lf 7527046286980976582788)) (node (lf 97318524510375) (lf 9371783751342576058408) (lf 97318524510375) (lf 97318524510375)) (node (lf 5167947789) (lf 141303619682324) (lf 5167947789) (lf 5167947789)) (node (lf 1080992018976014504) (lf 738668406630432782) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5704687637) (lf 1144046259834699888) (lf 9076843028238220197958) (lf 5704687637)) (node (lf 12819292327) (lf 9372080992216517935150) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 1157562554194542628) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 90162369576980) (lf 2023543) (lf 2023543))) (node (node (lf 17044242358287) (lf 8043483061248158040088) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091037) (lf 9372062992111659581512) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 630578716099051528) (lf 14564270233) (lf 14564270233)) (node (lf 8389566525) (lf 1108000964973576212) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 110511187435657) (lf 3195179) (lf 8560054946807259938842) (lf 110511187435657)) (node (lf 128104984289417) (lf 8043564129339985739806) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 1157560353560641548) (lf 44535120437257) (lf 44535120437257)) (node (lf 1826977) (lf 945832893064855564) (lf 1826977) (lf 1826977))) (node (node (lf 113810124955787) (lf 3342701) (lf 8560199068592405823526) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 9298140890235679752232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 108862456250390) (lf 43435743043599) (lf 43435743043599)) (node (lf 200118633070636) (lf 9076491716680959082510) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 84628054252200188107194376) (lf 7822122127965194256400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 9150485880549023481910) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 1157533967294447658) (lf 134704738771141) (lf 134704738771141)) (node (lf 136356019486902) (lf 909811792090447892) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 8191210140627843104910) (lf 7896125281440327368728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9372062995410194464846) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 945830694041583624) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114816703) (lf 882795691481792534) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11476885643) (lf 3408193) (lf 8560235090792355086362) (lf 11476885643)) (node (lf 102816082649227) (lf 7822338308443889827870) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502109321) (lf 1157536164438687758) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3252619) (lf 8560199070791429079082) (lf 44531361882121)) (node (lf 11879686289) (lf 7600977387255553949740) (lf 11879686289) (lf 11879686289)) (node (lf 13893165199) (lf 747686059164614682) (lf 13893165199) (lf 13893165199)) (node (lf 139653681889454) (lf 9224119712466432475150) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 50031738740763) (lf 6715389541134645952528) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107371) (lf 8043708259921224646714) (lf 12685107371) (lf 12685107371)) (node (lf 65427317907479) (lf 1107993271278157892) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812360920) (lf 909818389160312852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9372063002007264231514) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 7748326140072920563720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 882798990016725014) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 882795696314450053) (lf 3490065) (lf 1126008766681628694) (lf 882795696314450053)) (node (lf 100617059360903) (lf 7600896313666168111132) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 1157533965012746248) (lf 117111478853765) (lf 117111478853765)) (node (lf 9298154428528259072156) (lf 7748542312855034740744) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 95118293082253) (lf 3244363) (lf 7453376408669798318116) (lf 95118293082253)) (node (lf 103915460010125) (lf 7527046293573482151976) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416439435) (lf 107762944606228) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500509225) (lf 738668406630416398) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 9224317900536851087428) (lf 7674638256168252833928)) (node (lf 12685058213) (lf 9372026947921477763116) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 1157518573728776228) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205941) (lf 8560199055398266290190) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51131384569877) (lf 9150503874056812068880) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094009373) (lf 7896161336625625464904) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 1044950573076250706) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 1126007667169984532) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 84122371432583) (lf 3195173) (lf 7453223280784909303834) (lf 84122371432583)) (node (lf 92919941079177) (lf 9298140883638609985564) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 1157516373094875148) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587343) (lf 738667307118788620) (lf 17114587343) (lf 17114587343))) (node (node (lf 43433863553039) (lf 3359067) (lf 9002776811174164250662) (lf 43433863553039)) (node (lf 11879702695) (lf 8043681228427855724584) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 88521021014038) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056427) (lf 891790796242731022) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 6346364587667236257808) (lf 9076743951245441122378) (lf 46732801187861)) (node (lf 1107989974287311014) (lf 7822338320538517733428) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610181) (lf 891803996489564198) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 108856348950548) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915343) (lf 8043492068447412797464) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 9150566957436944203852) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278219) (lf 639585915353808904) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 738675003700232214) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7379382255801213173892) (lf 3326251) (lf 7748515301152875118618) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 8043600158137004769310) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 88520215674894) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 6125012663782550487052) (lf 1810593) (lf 1810593))) (node (node (lf 113811198697607) (lf 3441009) (lf 9003056034351061729318) (lf 113811198697607)) (node (lf 7583703087) (lf 9372080988917983051816) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 115459526115350) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161519) (lf 7453223274187839537166) (lf 16175161519) (lf 16175161519))) (node (node (lf 118759605141657) (lf 6346391609265000529936) (lf 118759605141657) (lf 118759605141657)) (node (lf 16711622837) (lf 9150512902146787754038) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269854716114) (lf 1157552658992398378) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393785) (lf 1125984577425457172) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270365) (lf 7822347312344609701912) (lf 270365) (lf 270365)) (node (lf 1056831) (lf 9298239993616737894484) (lf 1056831) (lf 1056831)) (node (lf 122610245066907) (lf 747672307484508168) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 1044925280483049494) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155085) (lf 3522881) (lf 9076843004048964386842) (lf 1155085)) (node (lf 1053944578930204810) (lf 9298077834343338311710) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7969930299079227113608) (lf 1157540562485264398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 8560054939110678544396) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 8560235099588448108586) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 9150503889449974857772) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 882794047985975322) (lf 5436465225) (lf 5436465225)) (node (lf 16175145169) (lf 7748398200965493506062) (lf 16175145169) (lf 16175145169))) (node (node (lf 102814874558603) (lf 8855211853688846254096) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325099) (lf 9150566947541339553850) (lf 12819325099) (lf 12819325099)) (node (lf 135804250415315) (lf 945864778902454305) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 1107976775717404692) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125906229469349) (lf 6346436651858344083484) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105505) (lf 9372081028500401651824) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 7231862342004387381256) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 1044928579017981974) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1597573) (lf 3178765) (lf 909834881834975254) (lf 1597573)) (node (lf 810742502202318980) (lf 8855211860285916020764) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1728707) (lf 1157502079175065608) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 9076545756577952743432) (lf 8389369885) (lf 8389369885))) (node (node (lf 1206988891270283277) (lf 3260741) (lf 7453232293481722200100) (lf 1206988891270283277)) (node (lf 3020251173) (lf 8043744273325080887326) (lf 3020251173) (lf 3020251173)) (node (lf 1486237360290627659) (lf 1157560353694859278) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 974919) (lf 8560181039900245147660) (lf 974919) (lf 974919))) (node (node (lf 97316511015049) (lf 3187075) (lf 7453376426261984362564) (lf 97316511015049)) (node (lf 1491124) (lf 7896161321232462676012) (lf 1491124) (lf 1491124)) (node (lf 7583965257) (lf 1157536165243994138) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 7453367389375915655182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981871590655615114) (lf 7600842263873569800208) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16845856939) (lf 9372026955618059157562) (lf 16845856939) (lf 16845856939)) (node (lf 135804653068487) (lf 1044943973859000390) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 945849385739436052) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 1044950569250865174) (lf 13355835527)) (node (lf 1384489) (lf 9297996768450533867548) (lf 1384489) (lf 1384489)) (node (lf 125908377182341) (lf 1157559253780561928) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 9076743914961557405704) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 3359055) (lf 9076707901557701165092) (lf 112711552835717)) (node (lf 846771849111306380) (lf 9150368779262130241576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634058124478159274122) (lf 141300800765972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108474212521) (lf 909805195020632078) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 679959) (lf 981891931754414110) (lf 9076707920249398837318) (lf 679959)) (node (lf 65424633159703) (lf 8855337970971087274030) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107619411) (lf 945846092506480676) (lf 6107619411) (lf 6107619411)) (node (lf 134705544077493) (lf 9002956941965119864846) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 121506572230797) (lf 9372080975723843518480) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 8855419050058031251528) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 1157559260223012968) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 1107994367903711252) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 110512261111943) (lf 3211559) (lf 7231871359099246788634) (lf 110512261111943)) (node (lf 128105521160359) (lf 6346436652957855711262) (lf 128105521160359) (lf 128105521160359)) (node (lf 963883583311200390) (lf 1157533965281181708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 761937) (lf 1107962482066096140) (lf 761937) (lf 761937))) (node (node (lf 96216999387275) (lf 3473761) (lf 7748515307749944885286) (lf 96216999387275)) (node (lf 105015105904783) (lf 9371864816135868874792) (lf 105015105904783) (lf 105015105904783)) (node (lf 990906280989769924) (lf 91270269943830) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15772246187) (lf 1107963581577740302) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 5829873768000938803216) (lf 9224480033421971603530) (lf 47832447000599)) (node (lf 8120639541) (lf 8855401024664405458996) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 1157552658723962918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 135247849242644) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798358) (lf 9150359763266782461976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 9298276018015710412876) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 9224011622776840503304) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 909811792090447894) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597722763) (lf 3359031) (lf 7748524308352129875994) (lf 9597722763)) (node (lf 163830319906859) (lf 8043618172535514284062) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455614601) (lf 1157515273717448718) (lf 114912455614601) (lf 114912455614601)) (node (lf 1712289) (lf 7305649320498383061004) (lf 1712289) (lf 1712289))) (node (node (lf 7600842271574581174410) (lf 3178869) (lf 7453376411968333201450) (lf 7600842271574581174410)) (node (lf 7583703081) (lf 9371765739143089799212) (lf 7583703081) (lf 7583703081)) (node (lf 13893198023) (lf 141303619682326) (lf 13893198023) (lf 13893198023)) (node (lf 17114685615) (lf 6272640660667535507470) (lf 17114685615) (lf 17114685615))) (node (node (lf 32437673631771) (lf 7895918111459421437968) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232299) (lf 9372062982216054931510) (lf 67624059232299) (lf 67624059232299)) (node (lf 48934106587159) (lf 909834887673495620) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 909817289648668692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 9372026971011221946454) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 945830694041600008) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 891803990382395414) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 106661890015364) (lf 3293453) (lf 1107993268392067094) (lf 106661890015364)) (node (lf 1026919682631049348) (lf 6862972507520915324956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178125984563269) (lf 141296371138568) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853149) (lf 7453367386077380771848) (lf 14832853149) (lf 14832853149))) (node (node (lf 112709673787531) (lf 3211591) (lf 7453250307880231714852) (lf 112709673787531)) (node (lf 3020201997) (lf 9371927861033094037534) (lf 3020201997) (lf 3020201997)) (node (lf 120410416455883) (lf 17247158292) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098345) (lf 9002956940865608237068) (lf 8121098345) (lf 8121098345))) (node (node (lf 114908697043081) (lf 3309947) (lf 7748542345840383574084) (lf 114908697043081)) (node (lf 64325524299813) (lf 8855401020266358947884) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 1157552657918656538) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 7453376396575170412558) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1286173) (lf 9371765723749927010320) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 7600977402648716738632) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068102) (lf 1157562556476244038) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1702429936633724986) (lf 1125993373518610452) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 22541666230281) (lf 3440925) (lf 1108013059601661974) (lf 22541666230281)) (node (lf 26940786647049) (lf 9371864809538799108124) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 88520081440780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070935) (lf 639588114377064460) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 9076897052742051069988) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 9371765736944066543656) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 141301337702420) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 1107963581577723918) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5704458261) (lf 1144026468625399884) (lf 9076743949046417866822) (lf 5704458261)) (node (lf 12416639143) (lf 9298140893534214635566) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 1157559255659610148) (lf 117661972979906) (lf 117661972979906)) (node (lf 1117027413064843444) (lf 9076897040647423164430) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 990895282853224602) (lf 7526974227183351070744) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091061) (lf 9298239987019668127816) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 1157562559563251828) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084797) (lf 1107996566926999572) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110511187370117) (lf 3506473) (lf 7231889373497756303386) (lf 110511187370117)) (node (lf 101716168319113) (lf 7822194193255813709854) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 1044923633632083980) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 882782497342144524) (lf 1827033) (lf 1827033))) (node (node (lf 96217938927759) (lf 3178861) (lf 8560181054193896308774) (lf 96217938927759)) (node (lf 12819226791) (lf 8855401018067335692328) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 141298653020182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389238829) (lf 7231817309306648477710) (lf 8389238829) (lf 8389238829))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 13745439023113) (lf 13745439023113)) (node (lf 94300641405253634983526424) (lf 9372080995515052818484) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510330785989) (lf 882798996258062378) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654621749462) (lf 765696601867108372) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 122606218076303) (lf 9371765728147973521432) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9371909873022863589454) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 765686706262409224) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893308837950) (lf 1107970178647539734) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 10403045515) (lf 3473723) (lf 9224263834251578359834) (lf 10403045515)) (node (lf 96218878664843) (lf 9371783745845017919518) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107132035269) (lf 891801246435426318) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 7231871351402665394188) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 3342709) (lf 9076689890457726533674) (lf 9346855575561)) (node (lf 11879702673) (lf 8855337969871575646252) (lf 11879702673) (lf 11879702673)) (node (lf 13893197967) (lf 137449758998550) (lf 13893197967) (lf 13893197967)) (node (lf 139654084772014) (lf 8560036925811680657422) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 50031738724379) (lf 7527028265980833103888) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924883483) (lf 8855355991966666555450) (lf 67623924883483) (lf 67623924883483)) (node (lf 47834326425623) (lf 1044942876494856260) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 765703198936973332) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 160531650773029) (lf 7526983236581629083676) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548449) (lf 9298239996915272777818) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 1125974681820774408) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 1098969576328445974) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 11074117765) (lf 3408145) (lf 1044943972181000214) (lf 11074117765)) (node (lf 100617059377319) (lf 6863008536317934354460) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1157516372826439688) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353229) (lf 9076680864566774104072) (lf 16980353229) (lf 16980353229))) (node (node (lf 86321394720901) (lf 3539273) (lf 7748515306650433257508) (lf 86321394720901)) (node (lf 95119232770189) (lf 9372080983420424912926) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 141298384551956) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 9076842996352382992396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674566190327676371080) (lf 3416479) (lf 8560235113882099269700) (lf 7674566190327676371080)) (node (lf 93091568025198314593222676) (lf 9371927868729675431980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 1157560354500165658) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 9076689875064563744782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537051025421) (lf 7822338300747308433424) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 9371864833728054919240) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 1157560357721391178) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 1044942872669356052) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1188972293469110281) (lf 3359007) (lf 6272631660065350516762) (lf 1188972293469110281)) (node (lf 89464347826477860678565896) (lf 8043744272225569259548) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468220762757857351) (lf 1157509776025010188) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038159) (lf 9076437672385918910476) (lf 14967038159) (lf 14967038159))) (node (node (lf 1171471) (lf 3359063) (lf 7453250308979743342630) (lf 1171471)) (node (lf 97318524510351) (lf 7527172394363048755240) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 135250735710228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020815994978472) (lf 747675606019391502) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 29139004497941) (lf 1144052856904466556) (lf 9224416980828165046342) (lf 29139004497941)) (node (lf 16577454263) (lf 9371765743541136310324) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158341) (lf 765703206922960934) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523817079) (lf 91262015422484) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870935) (lf 6862900447727854010392) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 9372081006510169096264) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 7453115184498247565320) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 1126015363751493652) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261177481) (lf 3244331) (lf 9076563780872066908186) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 9297942726354516951070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 1157562552583929868) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 1044912086343401484) (lf 1810649) (lf 1810649))) (node (node (lf 113811198697611) (lf 3285391) (lf 9076707902657212792870) (lf 113811198697611)) (node (lf 3288719405) (lf 9371927866530652176424) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 141300532297750) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 200119438377004) (lf 6125057700878335901710) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 119309428007049) (lf 7895909104260166680592) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622839) (lf 9371846809433940754486) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 1157536166317735978) (lf 134705007206597) (lf 134705007206597)) (node (lf 139654554370230) (lf 945840589646282772) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 999903581619609742) (lf 8855355973274968883224) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325151) (lf 9372081009808703979598) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139035) (lf 1044909887320129544) (lf 138003542139035) (lf 138003542139035)) (node (lf 17114783967) (lf 891802890870751254) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13624369291) (lf 3440961) (lf 9002956948562189631514) (lf 13624369291)) (node (lf 837765199746654346) (lf 7896125284738862252062) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595131529) (lf 945833992576573454) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 9076545758776975998988) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3277175) (lf 9002920928561263624234) (lf 44533509398537)) (node (lf 16174686381) (lf 7896125292435443646508) (lf 16174686381) (lf 16174686381)) (node (lf 14966972559) (lf 1157516374034399258) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 7231889366900686536718) (lf 1974385) (lf 1974385))) (node (node (lf 6107389979) (lf 7527046280379342618640) (lf 6107389979) (lf 6107389979)) (node (lf 12685107355) (lf 8043735281518988918842) (lf 12685107355) (lf 12685107355)) (node (lf 65426780905495) (lf 1157560357318737988) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360888) (lf 945847186716147732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95119098552453) (lf 8043492070646436053020) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 9372081016405773746266) (lf 2105529) (lf 2105529)) (node (lf 9224371956382669815962) (lf 8559982879317617229832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 891806189405683734) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9597689991) (lf 3522833) (lf 945866977925742614) (lf 9597689991)) (node (lf 100067236446375) (lf 7896044218846057807900) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907571875973) (lf 909815644542287880) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087639) (lf 8560199052099731406856) (lf 6376087639) (lf 6376087639))) (node (node (lf 112710479126669) (lf 3260747) (lf 7748524313849688014884) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 8043555127638289121320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478226456770) (lf 141300398063636) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789388489) (lf 747675606019375118) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 188437) (lf 3383707) (lf 9076843027138708570180) (lf 188437)) (node (lf 16443220149) (lf 9298276000423524368428) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 882795697723179044) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 9002920913168100835342) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280084) (lf 9298077826646756917264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 8855392028460266979400) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1157552661676752978) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663447770) (lf 909835981346619412) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 92918464454791) (lf 3227941) (lf 7748371185964799000602) (lf 92918464454791)) (node (lf 128104447402149) (lf 9371927859933582409756) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393151111) (lf 1157518572118163468) (lf 118211393151111) (lf 118211393151111)) (node (lf 14966972575) (lf 747674506507747340) (lf 14966972575) (lf 14966972575))) (node (node (lf 43433863667727) (lf 3318163) (lf 9076563787469136674854) (lf 43433863667727)) (node (lf 11879702671) (lf 9298059825442386935848) (lf 11879702671) (lf 11879702671)) (node (lf 112713566560397) (lf 141297579147286) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925323) (lf 909805195020648462) (lf 1925323) (lf 1925323))) (node (node (lf 2080579607) (lf 6420151563962208682000) (lf 9003056054142271029322) (lf 2080579607)) (node (lf 3825655833) (lf 8855355988668131672116) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045637) (lf 1157533967026012198) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440148023) (lf 111055640641556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431771) (lf 6346436649659320827928) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 9298140910026889052236) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 6272532570977943535624) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153060609606975676) (lf 747682203089190934) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 7379454313395251101828) (lf 3391789) (lf 8560172040397571784730) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 9150404802561591132190) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125765) (lf 141296773808142) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 6272586616372495335436) (lf 1777873) (lf 1777873))) (node (node (lf 113811198828687) (lf 3457393) (lf 9076843010646034153510) (lf 113811198828687)) (node (lf 3288703017) (lf 7527055302971760164908) (lf 3288703017) (lf 3288703017)) (node (lf 14027448519) (lf 141301337702422) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 7748371179367729233934) (lf 17114734799) (lf 17114734799))) (node (node (lf 972878685320454280) (lf 6420178585559972954128) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9371900852629469298742) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 1157559256062263338) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528306077753) (lf 747687700647411732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270361) (lf 7896134288639582126104) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9372026969911710318676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 765686706262425608) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 1107975676205760534) (lf 1056895) (lf 1056895)))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 9076897047244492931098) (lf 24740957921293)) (node (lf 1053944579064422538) (lf 9371864810638310735902) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560262142083443769480) (lf 1157552657113350158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1099005867796758692) (lf 7748515293456293724172) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 9002956957358282653738) (lf 82209907429036952849055752)) (node (lf 8855234388183685070992) (lf 9298077842039919706156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965263) (lf 1157532866709061658) (lf 7583965263) (lf 7583965263)) (node (lf 16175145137) (lf 8560054940210190172174) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073885339) (lf 9150359758868735950864) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 9298140900131284402234) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415303) (lf 945864782056669254) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 1125991174495322132) (lf 2056315) (lf 2056315))) (node (node (lf 125905424130181) (lf 6641602571436743295004) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445588753034933305504) (lf 9372081032898448162936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 1098971775351734294) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1138823) (lf 3195149) (lf 945863679390810134) (lf 1138823)) (node (lf 1026919682631073957) (lf 9297933718055750565916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1613893) (lf 725157614459142152) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 7305676339897124077576) (lf 14832853205) (lf 14832853205))) (node (node (lf 1207006484530069517) (lf 3293509) (lf 7748380198661611896868) (lf 1207006484530069517)) (node (lf 4094009387) (lf 8855419026968287068190) (lf 4094009387) (lf 4094009387)) (node (lf 181424653697099) (lf 1125988427059118094) (lf 181424653697099) (lf 181424653697099)) (node (lf 974887) (lf 9076689873965052117004) (lf 974887) (lf 974887))) (node (node (lf 114908697059465) (lf 3219847) (lf 7748524331441874059332) (lf 114908697059465)) (node (lf 1523892) (lf 9150539918246993887276) (lf 1523892) (lf 1523892)) (node (lf 5436416017) (lf 945840589646340122) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 7748515294555805351950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983952629915) (lf 7527091316375616405520) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 9298276008120105762874) (lf 16845856923) (lf 16845856923)) (node (lf 9076798002144061571270) (lf 1157552660871446598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936701104218) (lf 1044928579017981972) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 1098993765584617494) (lf 13356032135)) (node (lf 22542605918217) (lf 9371783744745506291740) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 1157560353292206088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604047) (lf 9224317867551502254088) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552966797) (lf 3162451) (lf 8560235096289913225252) (lf 112711552966797)) (node (lf 846773498580074636) (lf 7379517376979811090472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 115454224113684) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 945833992576466958) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 679963) (lf 918841538044854318) (lf 9224281872839343685702) (lf 679963)) (node (lf 11437260579666835849238) (lf 9150485876150976970798) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1522266157846528083) (lf 1157540563961659428) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982748884) (lf 9076743918260092289038) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121508719730843) (lf 5829873772398985314328) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 9150566955237920948296) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1157560359734657128) (lf 16711885015) (lf 16711885015)) (node (lf 1144052309766652090) (lf 1126008766681628692) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 92918464454789) (lf 3309863) (lf 7305658335394219212826) (lf 92918464454789)) (node (lf 128104447402121) (lf 7379454321087469649950) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1157536164304470028) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 738667307118805004) (lf 729169) (lf 729169))) (node (node (lf 113809185431691) (lf 3490145) (lf 8560172046994641551398) (lf 113809185431691)) (node (lf 12819226795) (lf 8855364989270316662824) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 91268122460182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533773) (lf 1125977980355657742) (lf 8389533773) (lf 8389533773))) (node (node (lf 5838725143) (lf 6346382602065745772560) (lf 9003056058540317540434) (lf 5838725143)) (node (lf 3825541145) (lf 9298140896832749518900) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 1157559255793827878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672183) (lf 137447140933652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798350) (lf 9297933715856727310360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9372062994310682837068) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 74768267247624) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 945840589646282774) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 10403029131) (lf 3277113) (lf 8560181047596826542106) (lf 10403029131)) (node (lf 163831125213227) (lf 8855274911780210950174) (lf 163831125213227) (lf 163831125213227)) (node (lf 128107668906183) (lf 747686058359308302) (lf 128107668906183) (lf 128107668906183)) (node (lf 9445732885817342951584) (lf 7748371178268217606156) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7600842271574581174406) (lf 3228021) (lf 7748524317148222898218) (lf 7600842271574581174406)) (node (lf 7583703057) (lf 7527109346167288709164) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 135247849332758) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772278959) (lf 7305658328797149446158) (lf 15772278959) (lf 15772278959))) (node (node (lf 50029859676187) (lf 8043492064049366286352) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624059232283) (lf 9372080996614564446262) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232641470535) (lf 1157536168062566468) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955257345633878072) (lf 945846087204503572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 9298276023513268551766) (lf 2105535) (lf 2105535)) (node (lf 138003407855771) (lf 1044909887320145928) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 909818389160312854) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 9463472261) (lf 3326221) (lf 1126007667169984534) (lf 9463472261)) (node (lf 1368103) (lf 7527055294175667142684) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 88519813021704) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832804045) (lf 7748515291257270468616) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293049483) (lf 3342663) (lf 7748398213060121411620) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 9150666011339979096094) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129206509478091) (lf 88521021014036) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161865) (lf 9076743917160580661260) (lf 7584161865) (lf 7584161865))) (node (node (lf 114910844559501) (lf 3342715) (lf 8560199085085080240196) (lf 114910844559501)) (node (lf 64324987297813) (lf 9298122878036193493036) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948559) (lf 1157559254988521498) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 7748524301755060109326) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 15944730714125) (lf 8043618164838932889616) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 8855355999663247949896) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568621101254) (lf 1157540566511796298) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140459) (lf 891820483057057812) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 40133852274697) (lf 3473693) (lf 1126027458379579414) (lf 40133852274697)) (node (lf 57727112224777) (lf 7822347314543632957468) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 141296639574028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070927) (lf 6051171644292049518604) (lf 14967070927) (lf 14967070927))) (node (node (lf 7527046286980976582794) (lf 3424597) (lf 9224480012531250675748) (lf 7527046286980976582794)) (node (lf 34637770743823) (lf 8043618178033072422952) (lf 34637770743823) (lf 34637770743823)) (node (lf 6241755211) (lf 127554154201108) (lf 6241755211) (lf 6241755211)) (node (lf 1117024664621449416) (lf 1125977980355641358) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3557007381) (lf 981901280086278228) (lf 9224317901636362715206) (lf 3557007381)) (node (lf 16577405111) (lf 9150666020136072118318) (lf 16577405111) (lf 16577405111)) (node (lf 119860996235458) (lf 1157560355171254308) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135041811574325428) (lf 9224480000436622770190) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8117414157133615939724) (lf 7600761203478323494936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 9372026963314640552008) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 1157562559697469558) (lf 14564368537) (lf 14564368537)) (node (lf 8389615709) (lf 1044950569250865172) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 110512261111941) (lf 3522857) (lf 7305676349792728727578) (lf 110512261111941)) (node (lf 128105521160357) (lf 9150359766565317345310) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 1157552656979132428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 891789696731103244) (lf 1827025) (lf 1827025))) (node (node (lf 113810124972175) (lf 3244397) (lf 9076689888258703278118) (lf 113810124972175)) (node (lf 11745419407) (lf 9150548923247225389096) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989720716) (lf 107762944606230) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 200119438671948) (lf 7305604285601620901902) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 84628054252200188107210772) (lf 7526974222785304559632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 8043618185729653817398) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 1157532867782803498) (lf 134705007206611) (lf 134705007206611)) (node (lf 139654621749430) (lf 882790193923571732) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 999887088878043278) (lf 8043618169236979400728) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 17114325175) (lf 9150666037728258162766) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 882780298318872584) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114816759) (lf 747687700647411734) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 11476787339) (lf 3350935) (lf 7748542322750639390746) (lf 11476787339)) (node (lf 129204361732267) (lf 9150485867354883948574) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455598217) (lf 1157533965415399438) (lf 114912455598217) (lf 114912455598217)) (node (lf 15705342146) (lf 7305658327697637818380) (lf 15705342146) (lf 15705342146))) (node (node (lf 44531361898509) (lf 3211639) (lf 9224263843047671382058) (lf 44531361898509)) (node (lf 16174686383) (lf 9150485875051465343020) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 141304022384662) (lf 14966972615) (lf 14966972615)) (node (lf 131957100495022) (lf 9002758783581515202574) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 3959676955) (lf 9297915697060171284496) (lf 3959676955) (lf 3959676955)) (node (lf 11584834534455803985946) (lf 9298077849736501100602) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 65426781003799) (lf 1157552660737228868) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238745) (lf 882796790993436692) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 160532187643941) (lf 7600770212876601507868) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105533) (lf 9372026973210245202010) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675162) (lf 7231817306008113594376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 1107976775717404694) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 13221601413) (lf 3440913) (lf 1098987168514752534) (lf 13221601413)) (node (lf 96218610196615) (lf 8043600157037493141532) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 1157518571849728008) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832738461) (lf 7748524298456525225992) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743109) (lf 3162443) (lf 8560172045895129923620) (lf 95117487743109)) (node (lf 103915460059277) (lf 6420241649148895789096) (lf 103915460059277) (lf 103915460059277)) (node (lf 129206375243915) (lf 93469293232148) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642281) (lf 78066802130958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 9002956971651933814852) (lf 7674638256168252850316)) (node (lf 12416622757) (lf 9150666019036560490540) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 1157562553523453978) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 9224263827654508593166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51129237069837) (lf 7896125277042280857616) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074909) (lf 8855365006862502707272) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157562556744679498) (lf 5973385289) (lf 5973385289)) (node (lf 140204578791643) (lf 1098986069003108372) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 1188989886728896521) (lf 3490079) (lf 7231862351899992031258) (lf 1188989886728896521)) (node (lf 97318121824421) (lf 8855419025868775440412) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 738678858970333196) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 76967290503180) (lf 17114587351) (lf 17114587351))) (node (node (lf 25840603766799) (lf 3424599) (lf 7748398214159633039398) (lf 25840603766799)) (node (lf 11879702699) (lf 7600959370658021179432) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 141303753916436) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621220008) (lf 765690004797308942) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 46731190542357) (lf 5756068777307456864272) (lf 9224480031222948347974) (lf 46731190542357)) (node (lf 16577388711) (lf 8043618184630142189620) (lf 16577388711) (lf 16577388711)) (node (lf 46734814781461) (lf 1157518573862993958) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511255) (lf 93461307113492) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 7526983234382605828120) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 8855401037858544992332) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 7748263089678137262088) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067245789) (lf 1108013059601661972) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 110512261243017) (lf 3260715) (lf 7305793443383040573466) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 88520215658510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810641) (lf 1107962482066112524) (lf 1810641) (lf 1810641))) (node (node (lf 96217938911367) (lf 3375473) (lf 8560235097389424853030) (lf 96217938911367)) (node (lf 3288719401) (lf 9372026945722454507560) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 111061479538710) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734827) (lf 6272631653468280750094) (lf 17114734827) (lf 17114734827))) (node (node (lf 101165808427144) (lf 8043483056850111528976) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622761) (lf 9371864823832450269238) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 945849391041364010) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 1044919782924828692) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 9298077831044803428376) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 9298122900026426048596) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 1107960283042840584) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783935) (lf 909817289648668694) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13624500363) (lf 3473729) (lf 9076743924857162055706) (lf 13624500363)) (node (lf 1053944579064430763) (lf 8855355976573503766558) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107132035209) (lf 945844441963970574) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 7305676342096147333132) (lf 16443547845) (lf 16443547845))) (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 9076707904856236048426) (lf 82208726765350394861289480)) (node (lf 11879653521) (lf 8043699245025388494892) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 765700457674129434) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584161841) (lf 7305676343195658960910) (lf 7584161841) (lf 7584161841))) (node (node (lf 102815008792731) (lf 7600833256674315042832) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845873339) (lf 8043744288718243676218) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215151126) (lf 1157562556342026308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 1044926379994693652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125905692598437) (lf 9297870667660967264284) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 9298276037806919712880) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 9076491713382424199176) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 909820588183601174) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 11208302727) (lf 3408153) (lf 1044946171204288534) (lf 11208302727)) (node (lf 95668787273862) (lf 8043618171436002656284) (lf 95668787273862) (lf 95668787273862)) (node (lf 125908377247941) (lf 1157536164036034568) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087631) (lf 9076707886164538376200) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552868493) (lf 3293515) (lf 8560181053094384680996) (lf 112711552868493)) (node (lf 846773498580123812) (lf 9297933724652820332584) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8043708269824413548682) (lf 108862456250388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789388457) (lf 765690004797292558) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 221205) (lf 3506559) (lf 7748542346939895201862) (lf 221205)) (node (lf 16443154597) (lf 9372062976718496792620) (lf 16443154597) (lf 16443154597)) (node (lf 1728595) (lf 1157532867380150308) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 9076707889463073259534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280076) (lf 9371864802941729341456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 9298113886230101524552) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1157559258746617938) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663447738) (lf 945864778902454292) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 110510650499207) (lf 3260709) (lf 8560027925209495666714) (lf 110510650499207)) (node (lf 97318121824393) (lf 9150666010240467468316) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583378350274) (lf 882794047046451212) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 891789696731086860) (lf 17114587295) (lf 17114587295))) (node (node (lf 1216014782356914191) (lf 3375457) (lf 9224137740059081523238) (lf 1216014782356914191)) (node (lf 105015105904807) (lf 9371846801737359360040) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793849485) (lf 90170758299670) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925291) (lf 945833992576483342) (lf 1925291) (lf 1925291))) (node (node (lf 5838675991) (lf 6862873421732043227152) (lf 9076843030437243453514) (lf 5838675991)) (node (lf 8120639543) (lf 9371864822732938641460) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 1157536166049300518) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 115454224023572) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696838159) (lf 6641602569237720039448) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 9150666036628746534988) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195803) (lf 7453124191697502322696) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 765696601867108374) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7379454317793297612932) (lf 3359023) (lf 9076680874462378754074) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 9371765731446508404766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 725164211931660302) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 7231817308207136849932) (lf 2105561) (lf 2105561))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 7305793452179133595690) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 7822230229749414133804) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 127554154201110) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 9002749776382260445198) (lf 17114734767) (lf 17114734767))) (node (node (lf 972878685320454280) (lf 6862900443329807499280) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 9371909859828724056118) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269653364932) (lf 1157560355573907498) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943320) (lf 765702099425329172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270353) (lf 9298113859841822457880) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 9298276022413756923988) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 882780298318888968) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 1125990074983677974) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42333143965709) (lf 3178821) (lf 9224470999834437779482) (lf 42333143965709)) (node (lf 1417261) (lf 7896134291938117009438) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 1098966829294845966) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 974953) (lf 8560172032700990390284) (lf 974953) (lf 974953))) (node (node (lf 79724190736521) (lf 3473785) (lf 9076743933653255077930) (lf 79724190736521)) (node (lf 12550856885) (lf 9371864818334892130348) (lf 12550856885) (lf 12550856885)) (node (lf 5436465169) (lf 891801247240732698) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 9002776797980024717326) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073901723) (lf 9297933711458680799248) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 9371927876426256826426) (lf 16845889723) (lf 16845889723)) (node (lf 122609976631495) (lf 1157540566243360838) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 882798990016725012) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99517413499013) (lf 7527046286976412385308) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 141296371245064) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 8560027915313891016712) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 1107978974740693014) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p40959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198c32c83fb07de49a426784cb0826105493a925715ca01f450c81af00ea003292bc7e50fd62d8c3f48b650d2e2ab43f383f907de0a9c92b81f30e6149d63f387e516ce1fa45b28b5d0e0a1fac5b183f907de3144364873115ca07cc15352698fca1fac5b185090fd22d942d081dd125201ec07e8815102e20643fa87f70ff220ac4108877118a05440e18a19012200320e1c7e70fca2d9c3ed865107f60f9c302839f0c92067c1ee81c302c2074452f484b8fca1fa45b287eb16c61f9c5b386630cbe19641fd83f50d921b1c5728b572506212c93c84cf00f6027c053898d1432077c1738605073e49c440a87f51056067c0d0926924e94a0e3f287e916ca197c1fa834b24fa4a068ef89cca4ff024c006484b8fca1fa45b28b5d0fce2d9c382884b18463094338872690971f943f48b6516ba16643f38b670e0a1f6c3b388ff0ff2212c47d87f7102e1fac5b186c716ae1b2457286630cb20fe41f7927b24e2133c153841508ea07a46d282350e6207cc556527180f6027c4c681df24e1222e207887f111549f61a4834b155a015c4e6527b85ca0b9c5568055131949e63f287eb16c61f9c5b3841324ef1b1c5ab527582c21f943f48b650fd62d8c3f38b670fb6198c32f865907f60fbc2b081ad0e0628643b3818f11f61b2436387f715ca2d5c40b84cf013e2634939c2e724e3142407e526f8b8e363a936ca19014e06c2935c8f91227245448952698b42056c4e652678cc60fec1fc809f0235481e38285990bfe1d9c2a2920711f1499693184108fdb1fb441c81f088131024931c88924c346ac0f851b59082221e45e88869087210c8da8410a4af1f9c3f28b670fd22d945ae870524ad209e3fe8826a4bf104c393525d808a013c006525b8c0a0e7c0cf4cb7996e1d6465852598f06345a92bccb30fca0fbc32c83fb0362286492a81291399495632f83fb07ea056a929c3870611494633c918ca49f1fa43f2874ca49b019c0064a9b8d2e2a6a925c6630cbe005c007847ea4931f9c3f2879d0bce1fc2923c3f907ce009c01282d2a48b01b40065243861e07c2920c7eb0fca19a4375523f8fca18ec333523d8d521dea91dc2f103e60952222c401088948ae289922aa41f19443f2920ea4731434006921107fe11ea91bc3e70ca2074a0bdc17b001948d603380ac8f9319243e4891b117d48ce2028588a4034804313523183c60e941e183fca45f14b42f6522d85d20a8a915c41308f5484e1ff850d0c5e48849098667091a16ac21747018fd614643805229842e0952620cc3f18820ff2913c6510ca60ff2912c4130c1e131a911c7eb0e0148863038609085d487e24684f6a43b1afc376521b90e60f72909c50d2426199a90cc48d0995485e1ff842ca40348041ee521583e6097a909c45d09ed484620084390019483e27b86bd0dd9483603380a8a4171ff446552098fee23ea903c9151159231e3fd88c70c91481632684f6a40710e4014520190e2246e48e891aa3ff245443051fd84ba009c23e51fb8b621de28fcc65508fd47de339842c86070dfc1998302a3eb0dfc8f9c33306111ab6356877aa3e30bc41d481f323df30e461b83fc9a6334c469983fca3db07948ef865f07f9218e0d08315105a23f443151eb8d8619ba8f4c3a905e20ff28f3c67b0989055e0f281569927324c64a83fc9a6f18543e14d359a6a34dc1fe51e5804e003264ccc9719320ff28f1c487230f461c13351e18c1e15828efc1e502b9243645e890ca3bb1afc33751db8cf619ba2b4c4030d8a12922b2c5690aca19228ecc7cf0ea9475636191d4a3af247443551d5870a09f23e6c6bb0cdd10fe200843e8c4f1f7431387cca3a71f743e651d18fc61be41ee88dd11be21da8e7c7df0fc61b428dfd1bf112d24264798908a39b192445d891d117d472e1ff845f087d472603482950151471e33c866e916b247445a48a591ae247445251c58da2470e42888cd920a23328e0c851237f1fb446686d4a2df160c3a9485587f20fbc00c8017054d1fc610787eb0fce1f941fc83e70d761e743cf85b906c60e1437586ed09a20aa416984ed10aa45b413488590fe2227c245916e90ab33e48d98d048fdf1fbc42a51bd855a09a28ddc11f196d46e6032919ca35f1fac3f491ae8fe71fcc42d51b790b610348dac7f3111146ce24591b1a30e09a2408c90710212d863f587e90d321a6c5b051af8d321a6c5f151ad8026459244dc8f3113546ae3f98842a3530fe41f7806b002e12f414f80b0a34f0a148d2c1f12347465442848a790fe229a455c8d51155468622f86aea33f36ac29a8d74a33b005c006519b827232ca8ccc65f0cb200642b051978aa21c9a8cac905107120164828804a32700fc08c519181fe00748c7c06501c52f4e39e8bd2a31b1fa43f3831f0e51462e2558489231345dc206518790b2461645e889ea30701948c0c025001945fe4468898a2fb12ac8bdc48922f310448bbc89710ff241443f51758fd21f948b9c5830e9945c6682916f824633628b6c11f193145ae14684b122d3063c044516780ca459600e800ca2c701940065161895610428afc28503e12236483888c90ab2154133515d91e621528adc28909622bda8acc5890e9921164838844a2af1fac3f282c30dd9455667a81231991454e2a18410a2a30cdc3a7514f8a0a0b9434c86f8a29b198c32f843708f1) (ReplayFast.packedGroup 6 0x2dc41ca925513b216841a482610fb619441fd83e703aa29f493483b70ece0dbc8eb88f6a50b0c443f487e5178e1fac5e19281158a1a5c694865107f60f9c0b092871a8a089c611801d25094a1e3f487e5178e1fac5e19281158a1a5c686865107f60f9c011928599c2074463e81b314f94a0e0168c22a5030c449458ae507de0fe415387e5125a0fd412f8257003e47fe007800c90c706cc63e43118fca1f9c5e487eb178649f4928886304021fa43f28bc70fd62f0c1888ac50d2e24b43f38bc923fe4a043d587cd1b514a063f4886304021fac18886b0a3ff218c10087e90fca2f1c3f58bc306222b1434b86b11b49218e3f487e5178e1fac5e18311158a1a5c8ff80150fce2f2459f820b0e0e19e433a8da4862307a43f287e9178e1f9c5e487eb17861f6c4318b950b3a1a543648aff03e62cfc3838399068a1d9c18888f890e71fa43f3872890c71f943f38bc90fd62f0c94287e510c6015c4ec8055133e1fa45e387e717921c1c43948638fca1fa45e387e717921fac5e1928710c549de33183fb07f202cc05880650231218e8ff801500f607a43f487e5178e1f9c5e486630cbe0fec1fc83f524ee267c08c8065250228b40588605073e07cc59f834510c604d4941486383b6218a940d1ff0fca1f9c5e487eb1786026c93e52778fca1f9c5e487eb17864a043f2865f07f60fd459f928310e71fa43f28bc7068a1f9c5e4839923fe00540f4865907f60fbc2d08873026a28b40d6806724ee0c463fa8861062149de3f487e5178e0d1449687db11f21d9c34591fd001921ce3f487e5178e16841a287e717920e643f58bc30a120b9c0ef91ff00f607a43ed865107f60f9c18a88610fea205440f887301f2053c1ee80b5037e075453e51ff83d21fa43f28bc70fce2f243f58bc30cb20fec1fc83f507de49dc34586950d2e2e545629279133e4a240ef928b054607cc59f8399036228b494783450056015c4ec85a1026a054c18a91ff103d4a3e12e91578d7e455a8fec6630cbe0fe41fa804523f94a36013825ca5171f943f58bc30fce49f45e452898fca1fa45e387eb178649dc34b8ac50fce2f24943c707250b4a0459f52798cc60fec1fc8055023549de93b86750fd21fac93c86b0a507057c4ec52798fca49e459f87e717921fac5e1928183e649f63648afea4f719d43f587e9047a1ac293cc7e90fce0c2c93b86750e520fbc1fc87e50fd62f0c3f38bc90d922bfc15187e9178e1c1c93b8c510cea1fac3f487e50cc60fec1fc86b104a2046c612899f01da320435f82c90dd949de1f783f90fca1fac5e187e717921b2457f82a324a236943d58da90d861f9c3f29275870a1e7a938c023001949b620691b503d949a63f487e5178e1f9c5e483f507de1c0c3838321167d499e4158915103d2d963fc88dc96c7008c08c4b55802a0c8259ac3f907de2cd40ff800f054d2cd633183fb07f20fbc0068ae503e60174045811700de0a8a572c3f907de0a9c034829e955b1fac3f486b100ae1aba50cc7eb0fd2369469682510d6d273660d8c19089a308a4c6c76708b223fc46f889090970064009825e8d730fe41fa825704ba00448b241c38fd61f9c3f28b6716c62b943f287eb16c61f9c5b381c324ed105e3f587e9040207cc35c41c38fca1fa45b29255139a0d2c0ee841716aa16743f58b630a0a499c425807b014e027c50c898d05ce49c440a881710321fd43fb87f91056208443b88c503860542425d2670fca1fa45b287e716ce212c3838b3524aa27341a587eb16c6105c5aa86950b3a1414331865907f20fbc26782a7080e07a40f98459155a2254172823516af1ff4427484b8fca1fa45b29255139a0d2c3f58b63082e2d5434a859d0a0a1f9c5b387db0cc619643b386c711fe2d5c3fc889124ce11644258407099d499e3f29255139a105c5aa802b005e499c4c6525784a20822425c07b0fca1fac5b187e916ca105c5aa86950b3a14143ed834b0ece23ec3fb884b03ba205c50c809b131a0b9c07e484b80f61f943f58b630fd22d9420b8b550d2a16743f38b6710961b1c4c6809f16ad2b963648ae496bf01048ef44178fca1fac5b187e716ce105c93b4b5d8fd21f9c33b872694bf198c1fd83f9023224a606480cb0de11cc68dc8118882f1f943f58b63082e2ab4398802b0fce2d9c32f83f50d922b94933898d005a4a0220bc73100561f943f48b650fd62d8c3f38b671252198c32f865907ea1b249418ae524ce263420b84c5099e11fc23d806b00f60294053868b1432297c4258707166a479491d4a5f8fca1fa45b289290b262d7c21d800c90971f9c3f28b67073e18143f58b630a120b9c0ef87e916ca1f6c1fd876711f223ec3fa87f71056205c461819f01f219240b081bb016a48dc52f44178fca1fac5b187e716ce1b2457292830e6200ac3f48b650fb6197c32c83fb07ea0fbc203841316ba1c142cc85ff082e1a2c3b388f90fea22b42a3815f139a04dc93644178fce1f945b384170fd62d8c398802b0d922b9449486630cbe0fe41fa83ef08fa09740138223058649fc15147318fca1fa45b287eb16c61f9c5b386630cbe0fe41fa884b0d161a5c556925708fe097c36486c70cf62b945ab81f308262cd439887071849495e3f287eb16c61f9c5b392770fca1fac5b187e916ca212c34b8aad00aa263402b89cd009e011493e927b1252)) (q (ReplayFast.packedGroup 6 0x23ec0a892cb028605043998be503861d943b185890d161c14383847917ba2d2c209852905fe02ac0c581aca4d31f943f5925513c61fa4331865f0cb219441fa83ef0a0613fc1378bd109ee12f423c86b10ce219d43fdc3210ac22d2c09c8bdc862b1f943f589a3000e00043f48bf924aa278c1a585a103ba1f6c331865f0ca20c54934850309fe141c1378bd1175e484496a8ad7005a054c6068825003a007c3fd84f7191a240425e92cb25a611e296ac0010fd61f9400392110fce2fec3f48bf90cbe01148fe922b0d4a2f74382872719650c563f287e90fd62fe492a89e3069616840ee87db07f20fd41f382d905c60b7c5988ad71636085c18a8153181a209400e80210ff60b4c6468901052a4b2c12b92d38e661a2c3b252698fca1fac4d1800700021fa45fc925513c60d2c2d0807b0fce2fec32f865907f20fd4968802b005e00b45d78ad725aa095418a80ad24d21c0c3828bdd08261582934d25119650c5601583f507f21f943f5802d15ae4b5412a81e9005e2ebc8fe868b0fd22fe41a585a10fce2fec3ed92d324762d2c383926906294b563f587e50ca20fec1f38023042e31640ea8b31016e2a4a969c7e70fca1fac5fd865907f60fd41f7839f07320e545208b4b170a06b491d81770046085c5498c59016e2cc2968c1dd02a603f4967c82111fa205a966c6630cbe0fe41fa825d08fa2b12965c7eb0fca197c32883f507ce163c19d8be5028a070a964c5c717dd22c63fd88b0a58f1fac3f2866307f60fe421e802108762f4408c8baf134600bc05c8c08a58b343c64081b319c94b0e33a86aea5831f943f5866307f20fec08c89a30cbe194427f85070a062f445d7826f09ee12f423d49118fce1f943f58bfb073e18140ed87db0cb219441de8911033e20a441887ff0ff620d448c81c50f6a188c3be85f117dd24461de87e50fd21fac5fc833f0fce2fec1cf86050fb61964328816717de17c43be87f10f6a0c9c48892bf923a219295ec65f07f60fd4007815ea57729041dbc091011e0edc13752b98ada2f9295bc8c910494ad62268d750ad635aa959cc25089e35c2938c07124e100c634c8030a5631fac3f282cf0dd94abe3a78d8a95ff0e7c0d049cd868a1d9a228caff139a358c2288d6ea55b1fac3f482250d2e1adc6d2528f8d5e01143584abf8fd61f9455f8695251d2afe3f587e5157e2eba90ac3f907ea4852941c69725054aae41088fd11854aa632f865107f60fd41f391df003a07520e3c835038d4a9e48e8834a54b01dc00652a382a6499c0d048ef920e23ba950c067246d4a7e94889d8a53b022c0064b638cf21ca257fc9cd08aa2bfa4ecc7eb0fce1f944ec8b6317f54a6e1fc83ef054e27645e1529986161ca294bc06b00194a5608d89a2a5271fac3f387e517f62764948cae500194a3e34d8ad6a51719e41054a2d95b61a5451652899aea12ac6ca4abf8d2e2afa018c03118454a1e3f387e50fd22ff43f58bfb0cc6197c23f8bb50d2a00bc61152818b1e1cf63f487e70fca2ff439e8be8978f1f9c3f2865107ce0fec0ea8a950fd22ff43ed86630cbe11e463e8d6f1b0e33845da81c1089619243b392091185297e3f287eb14bd2f0e3f387e50fd62fec1fc83ef054e2d8e3658b2093b31fac3f289d895ff113c6c34ac58fd61fa435b87e517f2278c56b8baf0d3628b60198c2293b31b1c1dbc6cd16350c463f587e90cc6197c23d86ae84df2b145168703076e1a2c18887e90fca2f1c3f58bc30fb609bc92a89d90b421d9c47d87f711b62bfc5b1899f24fb0b9c8cdc5090df12bfe1db8a2d0ce224b63f587e90d6109be18887e50fd62f0c3f38bc90d922bfc572826f125a00325afc1410e7a33aa562c3110fca1fac5e187e717921b2457f8ae504de24b43f48bc706922b145af800c967f1c1c8cd4a2d86221f943f58bc30fce2f243648aff07de0fe414f83b70d161fa45e387db0cb20fec1fa92550642276459f83070b420d2c1c1927d035a04d45164b638cc60fec1fc83f5007a2d8c12a527d8e0e0e6418992698ece218448a88f896bf1fa43f28bc70cbe0fd41a58b5f13b12ffe23a842a972b10445b8d1b503dd2cae3f587e9048e1ac253ec529031509be18887e50fce2f243f58bc307f20fbc93e826f076e1a2c18887e90fca2f1c3f38bc90fd62f0c3ed865f07f60fd403d800f24d22ffc0af86c913b22bfc2d0834b012e1d9c4cf890305ce142407e87fd8ffa2072137c7e50fce2f243f58bc3250a29f43f487e5178e0fec1fa802b0cbe4a140af89d9069616840ee83b725022b143f38bc90fd62f0c173802f172a1a943648aff014228b41cf826f167e21cc3838135196509be1f783f906220a7c1db868b0fca24b43f48bc70fb60fd419087030ece19bc47d826f04e21fdc5958b7110ea0ed41ee528587f20c443f287e717921fac5e183ef24f94a0618887e50fce2f243f58bc307f20fbc940927d854e49f2940c7e500561f9c5e487eb1786197c1fd83f502be27640168a7d933e025c93e43b786221fa43f28bc70fd62f0c1fc83ef25160a9c9408ac50d2e0edc925800f012e2e546118031133d0ede3f487e5178e1fac5e19281158a1a5c658831125162b94496800d24aa276467083b7029a007461143b78fca1f9c5e483ef07f20c44945829f0fd22f1c3f58bc325022b1434b8ae5125a00349428d0d0706) (q (ReplayFast.packedGroup 6 0x278c59f8a930fce2fec3d08b4b05aa035c499800d00ca019c3fc92ba90cb1b3413747f9826a32440d98c588f430b543f287eb167e2a4c3fc80d70fd22fe492a89e30696168403d87e717f624cc32f86590ca20fec1f7886519b22d7c928800d00ca019c66881ad148218141cf87ff026e2f74488814302822f940e1858b0a520bfc5f787a1170a059c92c49118fca1fac1f7865907f60b5406b893316be003403381ad148201ac3818b3f152601ec48881c305fe32f40b28b8496bf0b543f287eb01ae24cc5af800d0fca1fac59f8a9300ca019c9624b5f8ff2336443282d50fca1fac59f8a9301ae49544f187e717f624cc3f48bf90cbe19641fd83ef0e0a2f742ad800d00ce06b4520919702ca059c5c28bef05fe14a40e18b5f17c9465e68687591a2932de65b8cb299b31fa43f2915099a31fac3f2866307f60fe41fa802b04be046456b802d134521963fc83f507de49ec19087f924f61fa43f587e70ce21c9c59586af10ca104c3f287eb05aa035c49986630cb20fec1fc83ef001a46e40348067023206b4644c29f016521963fc927b05aa035c3f287eb1266198c32c800d00d64a4c262826e8fff077495147fb8fd21f9c8cb43278cc60fec1fc80d102310b563f287e90fd62fe492a89e3002a005c3fd8703069616843ed83f9001e0fd4644825f0d161d9c47d87f710ea23dc3ff88650ce221cc59f8a930ff2083c16a81c302820ef419347fb8fce1f943f58bfb0fd22fe432f865907ea0fbc3fd4b3f902a035c3f287eb1266003400b801524aa278c3f38bfb0fd22fe432f865907ea0fbc3fd8b3f24a21c0c3f287e90fd62fe492a89e3069616843ed865107f60fe41fa83e7001e322412f868b0ece23e447d87f50fee20ac43a82d5061207443f287eb24aa278c0ee807b0fce2fec0b0817724b6290216ac7f90fca1fa43f58bf924aa278c1a581dd0fce2fec3ed82ff042a2e145988395076a0f7416c82d51346025c58d4c89801e49543f587e9158a492c33886b0967f494440a80d724aa1fac3f289330fd21f9c1fc83f50e5219c4006800f2496097c5624929a566362248aca410c0a04d457f9267029d21ae43a83dc902b0fec03292a08ff3035c3f587e51266205400687eb0fca0fec1fc83e700d2019403387f905a648dc5988a93016e268c046808b106b276413748158fca1fac92a89e30fce2fec3f48bf90cbe19641fc83f507de0054007801704aa2b1492586b10ce21fee2b0832117ba2cfc5a547f98fce1f943f58bfb0cb219441f783e700d20194033806b18d21fc41c585f119122e143c18bee87b319cc35743bb8fd61f9490e439d89e61bc21b7ccd90cc6196466884c5095609ba18ac7eb0fca0fe41f380b5055a0b4c59840d78fca1fac92a89e301ae24a43f287e90fd62fe41a585a10fb6198c32883fb07f20f9c08c8021003e00fc01e81d5157e1adc5498ce118fa351496581bf03661ccc686876511ee1ffc435831505a6356c1568b30862b1f9c3f287eb17f609841c18b85072a0dba06bc7e50fd649544f187e90cbe19641fa83ef062a49a406b8045073a094435786710ce61fea1cec7eb0fca035c00f83f907ce00744d1802b24d201145d7850707ea095c1ce82d3004203da1cec1e90fca1fac92a89e303ba01ec3f38bfb04c20a5458d839d05be0a3c07e885d122a205207bc7eb0fca198c90786f081af49a43f287eb134649544f1866307f20fd490880d701ee071c12e8217241e4b520e3c7eb0fd21f941fc83f50d5e19a433a92290dd903de00387eb0fca24cc3f483f907ea008c35c92c304a9035e93483150fca1fac4d187e917f249544f1834b0b4207743f38bfb0fb619641fd83f507de47f434592d7016a008c07b8bd109fe0eec59880d7152618a43fc83d905be2c6c91d8b4b0e0e04d43b38a4111ee06b43ff8161038d1fe63f287e90fd62fe492a89e3069616840ee807b0fb60fd41f380f9102e1fe43fb83bd10690eee3f287e90fd62fe492a89e3069616840ee807b0fb60fd41f382d901f2205c3fc87f7077620d647d81c30eca0726399833a81ef4b5c01180b524d247f434587e50fd649544f189a324220c543f48bf9069616840ee807b0fce2fec3ed865f01b2036c5498b31077e0b643fc80f901ee190c281814d04de0724915883517ba1ffc38288f70ecd1fe63f287e90fd62fe41a585a103ba1f9c5fd87db07ea205c40c87f70ff223ec43b876707ba1c1c1ce8b4b24762c6a96bc7e50fd649544f189a324d2484432f866308f6001c000865107f20fd41f392d509ee483c25e821705a602b414a8254a5ab49a43f287eb258f1bc4960c7eb0fca0fe41f3821705a61afc3755211800e00043f587e50fd219441fd83f907ea0f9c012802703aa097412a8a930cea4b1c3578be52422050c5e880b918b949a63f287eb1346001c000925513c6077403d8ad7005a0b8c9348ac525aa1fdc40b80fd01ee13fc05a8bd124224b0296ac2e3005a1f943f487eb17f20d2c2d081dd0fb6198c32f8821109223ec0a892d308fa1a2c1198765041e1ccc96552d3800e00043f587e50ca20fec1f39211004a2f4460481d501722a4a934c7e50fd6268c56b82e324aa278c0168315000e00043f48bf9069616840ee807b0fce2fec3ed86630cbe196432883fb07de0f9c00e8021003e018c0ea8a9324d203f440b87f71042) (ReplayFast.packedGroup 6 0x1e8a2a3c82b0fea23e43f287eb005603cc5ee925513c61f9c5fd8605073e0edc3f48bf90b420d2c18981351696036406b87db0cc619641fc83ef0ece132c13789d9054e07cc55f854724a231422a3c0d701b2196433184cb04de0fbc1fc89d9054e00443fc44b59a0a12c461a431383b60c4a1dbc7eb0fca197c32883fb07ea0f9c0b081d1152605940b38b8517de12d442e40f381b21f9c3f287eb17f60e7c30287e917f21f6c32f86590ca20fec1fa83e70e0a1664079816103a22a4c0b38bef0be217b43be851f0f6a245c3fb88af10ca1512079c7e50fd21fac5fc87e717f60e7c302865f07f60fd41db40d98fce1f943f58bfb073e18143f48bf90cbe0fec1fa88a302c203cc01580d917ba0ede42e859903b60d2c09b831382a6499c0ce40d981e6228c3f587e501b22fbc2f28075051e197c32c85590fd61f94499865f0ca20fec1fa83e70026003400e802103aa16245498be502862172079c7eb0fca228c0b0831301e62f72189c7e50fd21fac5fc83f907ce0fbc1fa91ed13c60d2c2d0866307f6035c08d89a30fce2fec1cf860503b61f6c32f8705026e0edc0ce87f5105a207c47c87f702a61d9c457802f0d16151c5d7840708fd03ce3f287eb07f20f9c1f783f5051e47b44f1866307f6035c08d89a3114603645f785e500ea24cc32f865101e60034189861d005a2b5c9088589115a2f940a18a928c3b1f943f5866307f20fec06b811b1346197c60292d300fe48ac94243138fca1fac1fc83e707de0fd48f689e30cc60fec06b811b1346197c3288baf158a00bc9088c210b124ae460d40f38fca1fac1fc83e707de0fd414791ed13c6198c1fd80d70236268c45180d917de179406e8baf005e049461040dd8cbe196420d855881b3228c03a87e70fca1fac5fd839f031a24cc3f48bf90fb6197c32883fb07f20fd41f783e70b7203cc32086430c3e188c30e8bd115262f940ea80b5019e037406c84e713462cc42c4858f05b21ccc0c4800d0a5e336448891ed13c64b341a5868b0eca1d3c47c82ff0fea2d2c4308707026a0c4a488c1db0fca1fa43f58bf90fb6197c32c83fb07ea00ac00980fb02b6158440b89e30e061fdc1a588fb0ec503ce2dc88a300ea06340c485b9114601d40b0828f031a035c3f587e51266197c32883fb07ea0f9c0c281d502b603cc4f18135026e2d2c5ee82ff038605145f287e90fca198c32f86590ca21d3c2c784e7004a127c220800d0836133a456c65107ce0fec0ea87eb0fd21f9432f92a9004a008c4f185890e9a4b2a079c0d70fd61f9432f83fb07ea056c61789e30fca1fa43f58bf9069616843f38bfb073e18140ed80d70fb6198c1fd83f9033a20ac3fa881f1182054c324802b01e64a52451c7e50fd6197c1fd83f510ba0a3c3f287eb07ce19441fd81d1027a2a4a25ac7e50fd60f9c328828f07f6074454987e717f61fa45fc87db0cbe19642d0834b028605045f281c30a52162c2f787330efa12d438382ff169512d61cf86050f6a49ac3b142d587de0fe414e8834851f035c61987e50fd6035c1f783f9051e0a9c58d828d19810a3e14782d50fea22b43f387e50fd62fec30280d70fd22fe4331865f0cb20fec1fa84b5099e101c2098bdd0e0a16642a38865826e21760ad89e2896b12d4147826f0022035c61987f981ae1fac3f289330cc60fec1fc83ef00fe020c4d18b1b022e00fc15187a180de0032216c67b08590d16331865907f20fbc0398075062b0a8c16fc4cb10690a3e3f287eb191a0b7c1478b4b026a0d1216fc7eb0fca1fa45fc8abf0d6e3382147c4b5002207a416a87f510ba1f943f580d7126607cc11d8b1b051e00744ec92850f420032147c7e70fca1fac5fd839f01ae198c1fd83f9022e268c03e82df18760a3c615826106291e8606b86630cb201c4265450380e2003225ac7eb0fca0b543fa83b717ba198c1fc83fb01ae046c4d1882b0cbe0fd4281815f13c604d45a587a1096a11fc209826f00fe276460281f3005a2b5a3d0c7e50fd60fec1fa865f02be278c09a8b4b0cc60fe406b811b13462ebc56287a103e601f458d45038fca1fac33183f907f6035c08d89a30fce2fec30281db0cb22bfc03f9285099e104c5d787e50fd6198c1fc83fb01ae046c4d1865f07ea057c606802f13c50ede3f287eb0cc60fe41fd80d70236268c456882b0fce2fec30281db0fd22fe432c87050b32140c57f854700fe101c1db45038fd61f9432f83fb07ea04dc28147a18fca1fac33183f907f6035c08d89a30cbe0fd4602802f0a07057c4f144b5a4f61f943f5866307f20fec06b811b13460b543fa88a310561f9c5fd839f0c0a076c32c86510f42101c209826f00fe140c0cf8c3b096a05843f8848118aa17c496447a18fca1fac33183f907f6035c08d89a30cb230cc03f83b7899e4a1216ac7e70fca1fac5fd81db01ae1fa45fc87db0cc6197c32c83fb07f2207c47c82d5169649544f185a1069605440a7802b026e046c5ee89a3005a00bc56b8baf0f4207cc58d87f908fe0edc2b047f9882621923d0c7db07f20fd41f7832104be0ede381868b0ecd0b563f287e90fd62fe440f82d5068b49544f142d5868a076c2d08135029d035e3f387e50fd62fec3f48bf900f649544f181dd0b420d2c3d08b4b0ff224543f287eb05aa035c499800d0fce1f943f583b717f51fe63f587e524aa)))) (q (q (ReplayFast.packedGroup 6 0x19c0328a9510c634320a5c14b0fce1f943f48bfd0f4616841a5802b1486076c38187db0ece2404464882502a223ec47e88c30c8635bc65889350cc6197c32881ff092e313c23c8d8703322ed42248649178e15c403686b917d245442c7414b8fce1f943d186431ade052c3318659115e313c25984cf179122be3f387e5126a003c02c808b801a022c0468861922e2c823d1c7e70fca1d861fd865f07ea1d82398c7e70fca197c32c8559115e2f82321c7e50fce1c0c3f48bfd01ae1f6c1fd865f07ea101c3218bb50e6200ac0f5834b0ec3056c4f2473181ae1f9c3f287e917fa1a5449a83fb0cc6197c1fc83f502be308c4f2802f134a1cc408d46438fca1f9c04d8b4d14861fa45fe893501ae0fec331865f07ea0dbc0af847d13ca07fc00b857324ee485456d9283253a26922b9c0510fd21f9c92f436f8fce1f943f48bfd06de15961a4834b15b6015c4f2436f88c200ac3fa87030fce1f943f48bfd01ae1f6c32f86510c8627942d085650d2e2b6c02a89a505ce14243b087630e66161c5f485731792104c5f08137195a0dbc650457383b6180c03f80fd103a206443e88df1196208c324857302a11d8606b850905ce1f9c3f287e917fa16840ed88fb120223f44648817104a03f40a9807f026e2f242098be08acb1f9c3f287e917fa190c4f285a108c200ac3fa81db0e06035c3ed865f0ca232c46ce8767026e23ec4808be111fa232420988c3104a2f240a885010c0615942c48be88c87118401587f503b6014438187e70fca1fa45fe80d70fb6014c02b89a515b60b9c28486971b3a361c1b7876111f61c9c47e8413102e2f2403f80fc86df1f9c3f2865f0ca21ccc2b5858717d107ae28286950b3a263204dc0510fd21f9c94c40518fce1f9449a86690cee19e433889110c8624541b78725169a01445908ae50136290c94887e70fca1fa45fe80d70cc6197c92a89e5026a32c434a8697176a2b6c022847e813724543f387e5126a0fec32c83ef0136029c0d689a5001a21842f284a280a31f943f3836f0e4a2d3433c86710c86245433b87e917fa24d41fd86630cbe19641fc83f507de1e8c02881ad00ce0034010801f08f2095c0f547a38fce1f943f48bfd0cc6197c1fc83f504be11fc0f5cadb157e24ca028c6430cf219c448a827f0cee198c32c8917098a01ac05487e70fca290c1b78725169a1fa45fe80d712b22ed434a8d29196207ac09a8adb00a227921b7c6790ce2190c48a87e70fca2f843d1836e92b319e43388643122a1f9c3f287e917fa035c01f805506de2b6c3928697169a24ce0f58d28922f1f9c3f280d7103f1b2c5e446438cee190c40f49158fce1f943f48bfd01ae0fe41fa924b257a003c5da89e504be28b23d1c6710cf21f9c3f2891500421e8c52f89a4922b1f9c3f287e917fa49544f2834b03ba19c433b870301ae198c32f8479176a11442828695003a32c46b7853f178d0dbe33c87e70fd219c433b87e517fa24d406b86630cbe4a440068b2106de11e45da86951a520a341428c4f00d2356a1b7c9110fce1f9449a83f50fd21cac29786770cd20fec32f86590ca207fc035881500ce056c1b78a950be227940a0879f05fe2d9a488c6710cee1f9c3f287e917fa035c331865f0cb215645f088af0d2a1a5c5da8adb08f211fc02b8055005627944d28045009e0b9c06b85090fce1f943f48bfd0696166449a83fb0cb20fbc0ff807b25a204dc52188f9a49a06b2457ccb11ade14dc6ce48ad9b0e3674670856d17d1228e338866e90cb1fac3f486630ca213dc21c86ae90c31f9c3f287e917fa035c1fd86630ca20fe41fa83e70f461fec00f801d04ae13dc0ea8adb17aa2a5434b80b918f92176464883191c21be23fdc0d70fce1f94331865f07f20fd412f847d15b600c60188bb48f471f9c3f287e917fa035c1fd865f07f20fd4013802104ae057456d928313c909b61428d2883ff07fc1368401106a1fec33b87e90fce1e8c393482d81ae1f9c3f286c900fa290a415c40100261184215481f906a1fee33187f98cb2133a3fac6770ff51cf63f387e50e7a1fd45f44547919220c20ffc64304da10042a381ff00191fde230805e83ff07fc43947f5828a33aa3d1c4210019188e3118a3d144e05cc4fc46238c4629b40b38b7e8c870fe41f78679054d125e6278d0d031e32c21dbc40109ca128216fc2a90de109b613682df106a124424b831285bf198c32c82de84db0edc13683ba8c83035c3f487e517121a5c559462382da0594546461d8cee19ba2a3c3f907de0a9a1dbc3f907de0a8a1a2c36d04cd0c4e3f587e50dd5036606c89590106260206cc07f0102282206bc7eb0fca19641fd83ef01ae03640d88a40851f0d1400640f380da460206cc0d70fca1fac33183fb07f20fd41f783e7051e036408d91ed1346278c30e826f00fe30140a68c2e81b3036406b86630cb2151c0ed87e70fca1fac5fd8605073e00ac0798bdd076e0c4c0cf80d71266198c1fd83f907de01fc04189a31636045c00e82a3054e01bc008800c8c3b196406c80d70cc6132a189c0d901ae198c32c83130a8f132c94243138a8e1f943f589330fce2fec302839f005603cc5ee83b724aa278c3f48bf90b420d2c189865f0cb21c0c2b083f5026a2d2c1f783210cf6004c253842b0ab6036406b83f90f56276425a87f90546315436183830bce) (q (ReplayFast.packedGroup 6 0xfc4d2850905ce077c3f48bfd0fb60fec32f865107ce00ac022804303aa2b6c4f28a950d2e0d242d086f911ba237c47f88230eca054439985fc8bf300fc3f587e90cc6197c1fc83f507ce11f423d86730d62085c12a82d30bf2190c35c8689182a03b461d46b9983603b462246438002001c14a84bd015917e6637868918d103263f387e517aa032401f89a50fd60fec32f865107ea0f9c0ae81d513ca2a5405c8c09005a1bc49608ada8193035c27e87e50fce00fc4d282e703be1fa45fe87db07f619441f3802b008a075456d8a950d2e02e437c80fb00a32384025c8c9103500fe1fd866307f2464a019c7e70fca1fa45fe80d70fb61c0c019868b009649544f2834b0b421d9c47d88fd11b6014401e927d134900f63f587e907f6198c1fc8119007e00f435b405180a201ec3f387e50fd22ff4381804b24aa27941a580330d161f6c2d0876711f623f446d881703ba035c05a80dd134a03240658b3317aa0b6c27e86f881bb0b9c28480f880a31f943f3804b00a203744d2457183aa070454a40dd81ae0b9c3ed87e70fca1fa45fe870324aa27941a580330d1616843b388fb11fa236c8cd405187f6198c1fc811b003a045a025c0330d16014438187e70fca1fa45fe87eb0fb60fec32c83ef01ba012c2b886430362290c35c89e5069616843b388fb11fa205c2fc92790d6117e60ed802b01ae1f9c3f283f907de269402c82e70a1209442fc46b98fce1f941f7865907f6190c0d88a4303b600cc06e857108ea012c015868b00a21fa45fe89350cc60fe40298057134a2b6c3938349001a1ae403e807f16422f249128077231a0a7235cc0d70a120b9c331865907f20fbc07e881b1192213411a81e9054e133c41a4643806603742b8802b0d161f9c3f280d70fb601ec32189e500a626940ef82e70a1203f442e881a8c8701ec06e802b00661a2c38187e70fca1fa45fe80d70fb607741a585a10ece23ec47e88170c8649cc4d246438fd20374019857100a21fac02a86b08bfb050c1b7c58f17d101363f4836e8097037401580330d16014438187e70fca1fa45fe893501ae1fac3ed83fb0cb20fbc00788730362290c0ed804d176a1adc282859d0096011c4f289a506960b9c3b388fb11fa205c07e807d166a2c82026c7e70fca0fbc32c83fb001e06c452181db002200ac019868b0e061fa45fe80d70fb60fe4026804913ca26941a585a105ce14243b388fb11fa205c2fcc0fd00fa0a9c59040dd8ae2198c32f864301ba11ec0ffc41b16b9037632185710fce1f943f48bfd0e060fec1fa865f02be27941a580330d161f6c2d0876711f623f443a88c303ba014406b83f903fe24b400a887304aa336439380dd0bf21cf45b382ff042a2e2c59982db076a0f741c983911486028459045f981ae1f9c3f287db086e14a45ea8bf509fa187c32485fd0bf2290c0518bc88c8715c43f387e50fd22ff438183fb07ea197c0af89e5069600cc34587db0b421d9c47d88fd11860774028893501ae19641f7864303fe117c35c843717aa13f439385590a522fd4006861f00ce19240d685fd14851ae601986430ae2117c0ff87e50fce197c02889350fd2196432887270cde1564006853100d6019c35d85f08c8715c43f387e50fd2197c02889350cc611ec8c6872708264a7c5e445718fd200cc028836f8fd61aba0ccc08d001900ce3f387e50fd22ff449a80d707f6197c32c83f507de00cc0d681b100ce06641b7815f13ca15c45da8695184600bc4d28095001915c63f387e507f606641f78659006606c40d68067126a492c006436f83320fbc32c83fb006606c40d680670fce1f9449a91fe83330fbc32c83fb006606c40d6806700a21c0c3f387e50fd22ff406b87db0ca20f9c92a89e503ba0d2c0cc802b004200740ea8a9506de2ed4282869503d632c46708407028605044398bc70e622fa45b3853f17c20bfc53e436f833200843f387e50fd22ff406b86630cbe194423c80450fea2b6c2c48697115906663f287e724aa27943f48bfd01ae0fec331865f07f206645da91fd08fa2b6c012928302322692019c7e70fca1fa45fe80d707f6198c1fc803324aa27941b781990ae22ed408d91fd134a15ce9418ada86df1f9c3f287e917fa00cc92a89e50696001c521870301ae1f6c1fd865107ce00ac010801d03aa2a541b78bb50d2a07ac6588ce118fa101c09b814303661cc45f08be91a1a14a40c2436f8cc6197c1b784788ae31f943f3803324aa2794000800707f6198c32f83f9013606645da847d0ae6009408c80aa83331f943f3925513ca026c20387e917fa0d2c38180d70fb61a540f58cb102970534670409b8fce1f941fd86630cbe0fe423f9287176a26942288025023100ce3f287e701362d343f48bfd126a035c1fd86630cbe0fe41fa86430296057c23f89e5176a4a1c34a8451134a308c0ff81190066019456d825f03f200320a5c6430fca1f9c52181db0e061fa45fe893501ae1f6c331865f07ea0f9c01587a3069616840a586950d2e2ed456d8479009e01540ff89a500f60b9c28480fd1026206c40c891d1192237c42f890110461d8c0a88733001a205454a814302822fa45b3914d067608545ea820f166602e41df82b082971f9c3f287e917fa1e8c2d0834b0056290c0ed8703126a1f6c3b38901119220940a8814b001e00343f387e5102a) (ReplayFast.packedGroup 6 0x15ca026c7e50fce0fec1fa865f02be279401987e917fa035c0178459184a07ac60640318fca1f9c1fd83f50cbe057c4f281e90066035c32c83ef036202445218137026a2f845a685610cf6013403e807f16422f240f9841315b624b4018404d880e1f9c3f287e917fa035c1fa83e7180a11640168bb515b6104c8f88834807b190c3f287e70cc60fe41fd803d023226943f587e9009a1fec33986af0fd61f943f3866307f20fec01e8119134a01343fd86430ce61fa432286b10d16023c06b850905ce2ff43ed865f0ca203dc8ab86f9042a23745b388df067e0b5447f922b17c216643b287332501191632187e50fce198c1fc83fb007a04644d287fb0ce61fac3f483f503370954358404d83361f943f3866307f200f401d89350fd6197c32883e7009a11f493d80f705a61afc37592a509ed013604787e50fce198c1fc83fb007a04644d287e917fa035c5da8695009a31f461180ed189d0136321867b0099190e04787e50fce198c01e87eb0fd2197c23d8643176a4b0c22846438cc61f9c3f28659099e2f0c5e4419b811e1f943f3866307f20fec01e8119134a197c32c83f507de057c0d889e51486066c00c8041012330bc60680ed18b1023e01e803b0fce1f9449a83fb0ca20f9c0478a9503a6024492645fd897a01ac055408f8fce1f940478a4300f6198c1fc83fb007a04644d287e917fa035c32f865107ea057c4f280910336101c22c8bb508fa17f40168adb0bf2316465080b917aa1a2427b8c9522ae49ec8d445fd807a1f943f3866307f20fec08c89a5011e290c0cd865f01ae1fa45fe807b07ea057c4f2840708b22ed423e867301221fac60685f90d6111662d0850905ce077c34a802f01fa116440e887d1129066e3f287e707f60fd432f815f13ca00cc331865908f615845da8be1005e04dc606409180661f9c3f286630cbe005c00a847b038e24a45da408f80761f9c3f28935011e003405180a110c1023e3f287e701ae023c048881f1641022e3f387e5126a0fec32c83ef11f100f601d87e70fca1fa45fe893501ae0fec331865f0cb20fbc015803d0d161a5434b8bb515b60dbc23c805700aa013c4f289a503ba0d2c2d08509011603f4968881b103a2064464887d11be21e4465882302a2066c47c85f980661f9c3f283f507de290c09b813517c22d34209832103e602ca0cdc7e70fca19441f383fb03aa2a543ed865907de30ac0d881bf0382290c1ee819b0c91022e3f287e701ae1fa45fe803d0d2a2ed434b8adb00aa269402b89e5009e198c32f868b08f200ec1fd865907de01ec04585f90362290c03e8135164207cc5a645f980f61f9c3f287e917fa00cc49a8565148620b403f8b21179207cc2098b4d17c21c24659456587f619641f7828f035d022e03d80d70fca1f9c3f48bfd007a1a545da869715b6015c4f2868b07f20fd412b804100a700cc3f387e50fd22ff466c8cb6808300cc3f387e507f619641fa83ef03620c845218135169900f63f387e50fd22ff4020856500820dbc01e847500a61f943f3808b134a077c01585f91192206c07e864311c621f442788dd11be23fc3f48bfd0fb617f456d805704a227942d081c70ecd190e06b87db0df117f603d87e70fca198c32c83f907de08d40f484cf054e2f240408b208bf3010401e847500a60dbc06b87db10610d261a482328117010401d87e70fca24d41fd866307f20124045811680a700ac01987e70fca1fa45fe80d707f6198c32f865907f2191c32285090a0226945e4811700aa014c04f809d00f62b6c4f28b2114860d241cd87ff026e17e201ec6630cbe010423c8013007915066588321061e2d321b7c0d70fce1f9417282e715b601544d241eb80661f9c3f2865f0cb2101c2a185f8838f00cc3f387e50fd22ff432f865907ea0fbc190856101932d343848be080831f9c3f28bb5005600cc1fd865107ce075454a925513ca03246d28c7d00823382064c7e50fce49544f28bb500561fac3f486b704a2071c3f387e50fd22ff41a5803301ae1f6c32f865907ea0fbc1908b4d019207ac6598407027217e20e3c7e50fce49544f2865107ce0fec0ea8a95176a00ac0198a191982010463240c98fce1f9432883e707f6075454a830f191a3164020c1c10a8100fe27b82d30de100f63f387e50ca20f9c1fd81d5152a00ec49a866318fa361c67081b31a1a003403a80c8807700cc3f387e50fd22ff406b87db07f6197c32883e7007e2ed428286950b3a071c015802103aa2a5401e8da518fa361c67081c10a82279401d8041134a2b6c17383490df2237446f88ff06de1d922a0c1d90fce1f943f48bfd0b3a035c34a850500661f6c32f86590ca20d2c0a18be90b1e1ccc3b288fb11fe240447e88df1192230c44888250c9211640a98541080e17e62b08be0807b1f9c3f2865107ce0fec0e381d5152a0764010802b01ae1fa45fe803f176a1a5428287eb0fb600f435b89a500820b9c4f286f90fce1f943f48bfd0696167406b86950a0a1f6c32f865111ba238446f88c911fe208c449876502a2115c1b7c7330aea0dba0e3c0d70fce1f943f48bfd007e2ed434a83fb0cc6197c1fc83f5023226940ae89e5005e010c61140c99b2213dc2698bd480871fac3f481c70d6d00fe3f587e70fca198c328803f134a032421c84f7008617e49074043819210e406b87e50fce))) (q (ReplayFast.packedGroup 6 0xfd40ae89e506961684943868b007623f447d88210ece01045da802f183207ac0a940418fca1f9c1fd83f50cbe05744f2803b11fa208433183f9009a046c4d2803d250e1fa45fe85a10696077c3f5805315b61ac401686750082054a029c7e50fce198c1fc83fb009a046c4d2803d07ea197c0ae89e5250e11ec01880250fd22ff43ed85a106961a2c01d88fd11f61d9c021806f126a026c029800c8137009433183f907f6046c037865107ea0fbc1f382550582037c0e88383054e09d2029c0330fce1f943f48bfd03f24664064403b8fca1f9c33183f907f6013408d89a5007a035c28482e703be00c405a865f0cb2205c07d80dd005e00b45da8adb099e11ec5e48835004a4a6c0fa803a808700f401887e70fca198c32f8053003a009423d8bb500861142029c053051e00c4032814a809b0a3c01880650fce1f9449a91650fce1f94019865f007a19642b08be1051e00c4032893507f6198c1fa815f13ca01345218137001a3274606802508f632842278bb4809b00cc1fa87e50fce197c01e86590ac22f843f48bfd062a1c245a683fb02be27940cc828f0062019403d89350cc60034012809b08f62ed420b804d1642269404e8916862b1f943f383fb07ea197c0af89e500663094659814d19c90a3e01e800f002a06620a5c7e70fca24d4006405387f20fbc02982a31069014e33187f9007b00c4029803d00ca01bc03880578cc619641fc83ef0629014e01987e70fca1fa45fe83fb0cc6197c32c83f907ea0fbc0098017003206c408d832102be290c4d28b4d13ca04d46598c0d0e1200bc5f0841b176900f63f387e5126a00343f287e707f60fd4018865f003a05744f28023007a0cfc02980570d1233240a68c1480af33540a68c1a80a732543448ca0807b1f9c3f287e917fa24d406b86630cbe00f402b80530d2a1a5c5da8adb24ba11f2029c7e50fce014c02b803d006224d4331865f051e0064216800d003a11f2029c05700621f9c3f2893502960a3c6588019001a007492a80531845052e02b803d0fce1f943f48bfd126a035c331865f0d2a1a5c5da8adb08fa106c022800c80af00f401880b50fce1f943f48bfd01ae0fec331865f0cb20fbc032806d035e290c0ed814b0d2a1a5c5da8adb08fa0154015836f00ae26944f285090696168407d881911be208c0a98137026a01045f08b4d082607cc41a414b8fce1f9432c803100ca0fbc1fd814a8117132c214403d80621f9c3f287e917fa24d406b83fb0cb20fbc012808b176a1a5401e91b9001a052e03681af092e290a01ec013003200f2048c2c104f9023e5f081371485022e23083f50fca1f9c3f48bfd01ae024434b8adb0062009401e8019126a0fec32f865907de46e4006806d035e290c0af808f13ca04dc09a8be101162d32048c46118461f9c3f283fb0cbe0fd4658815f00a7052c4f2403d8fce1f943f48bfd01ae0fe41fa825f15b61a5c14740318fce1f943f48bfd01ae0fe41fa803d0062014c048833f18fa1a5434b8bb515b6118412f433f8fd61fa416ac45f07b102460198053190200c40e34053807a0fec32f83f50122014c235815d0fce1f944f287e50fce198c1fc83fb007a0244029846b0232269432883f507ce075454a80b701722ccc5ea843717d2493c0a1873d18222d9c016833b042a2b6a0ccc0330fce1f941fd865f0cb20fd41f7832102be071c2b08b4d13ca06646594053812200c401e80330fce1f943f48bfd01ae197c32c83f907ea0fbc190828f169a1a5c56d825f04ae118402b80530ac227940ccc13917c1024601887e70fca1fa45fe80d7176a1a540488199051f00cc6d28d290fce1f941fa83ef0a81066606b87e70fca2ed428287e917fa167401e84310d2a115c44988c9120200c401987eb0fb60fd41f786af0ce60c840e389cd169902463f387e5176a0fec331865f07f20fd40158119134a00bc0ae89e48117104c90a8834807701ec3f387e5126a198c32c8565099e290c03f8bc8806307a401e803b00661f9c3f287e917fa24d406b87eb07f6198c1fc8031134a046408b801101162ed434a8a1903324b0c04841998cf60664215408b80661f9c3f287e917fa035c230846b00aa024456d86971b4900c601e80330fce1f943f48bfd01ae0fec32f865907de00c404581b114860a3c230846b0ac202445f08da51966314409d869700fa2d3456d81f316410a3e3f387e507de19641fd80310022022c0d88a4301ae03ac01d87e917fa24d45da805d0d2a09441478496811700ac06b850905ce077c01e84310fce1f943f48bfd00f603f440e881910fa237c46588951046022c5da86950b3a115a045c02b007a00cc3f387e50fd22ff406b87db07f6197c32c865107ce1184235856117c216640458091190236946b886970a7e2b6c324805713ca0d2c2b8815081231f9c3f287e917fa00cc32f86590ac22f84045853903d635ac6b7875922ea35d2045ccb3193a32dc29a9175195900c601e803b00661f9c3f2893507f6197c32c865107ea057c4f2803100f600540268bb501163034659802d15b6023c93d845f192a158464e8be10a6a32b4006852f00ce01ac3f885f0811f00cc3f387e50fd22ff41fc83f5196e336412e408b8fce1f9403d804d176a0fec1fa865f02be2794075803d007600cc3f48bfd01ae19640458a43026e2f842b0845f0bf2) (q (ReplayFast.packedGroup 6 0x3faa467c30b060d2326183830b03e123065b288c080af098402b408f8752023a045c3ff011500f60ee803c917b1f7c903489180ea224218ac59b06291fde00987f691271fa491e487d86ae47a2356c7e90d591d963f087648ebf1f843af419f83b6067a0cec1db033906860ed81a08f971f743e547638fc21d8a07ec1df01f903e60ef80f882a707740a9414f83ba053a0a8c1dd02a11ed63ef87b4906721f4419486f9192224a41bc8c9106d203e437880e900721bc401480d917a203245bc8fd116d22ee48e88ba869b23541a648cb91aa23a2462c8f3119d202647988089003241c40048c3920a2392324c8cb0c9123064628648917f230c32448799182192243bc8bf0c910f7643c83dc90cf21dc1ee434d90ce0d32434c869069927361ff91b8838b07640e240fb83be03ea0d8c62f0361052e3f3814a934b1fa48fd428f83ce0a3a0aec1e702b917f600b85fc8077079401d442d803210b204ec3a3013900ce008803281bb077c06e49a387fe48824c8c3572475263600a91c893170ffc8fb49898fce34da08dc1e7023504560f381148227079c089411983ce04620d6c1e3035910ae1ff842a822f079c08b41ab83c606aa0d7c1e3035d128620184a083ab07840ea41d183c20742214c3ff085110be1ff842e8a5b1014296452b880a14aa4c1c7e3229d109e1ff842688871004221444188021102297c4050a5d1276201849c894b100c252415983ca05620adc1e502b5127e201849e8947100c25147c38fce1f0a3bdc7e90ef51de63f487788eef1fa43bb47758fd21dd23b9c7e90ee5073e0f081ce83a707840e947d98fca1f623e0c7e70f811efe3f387be8f7b1f9c3de47bb8fce1eea0e3c1e7038d014e1ff8052809b0794026456980ee15a243ac8f91aa508ce11983dd10ea212647e884893031ea43d249598dea1344377487b87ba1924905887a90e30f741b891d710e124d643883dc92670f7443e887a925b13cc494c0250889245e03280ff01592456255840c921b14cc207431196560c4242fc8d7102b247442f409180de0242298c4050a611d063a087e90fca205244fc90d113d24461c487e70fca1e7a47dc00f249923e63f287eb0d7e1bb416486630dd6194427b88f911f601dc1fd83e70bca0e0c0f548fb91f6243e3f487e50cbe19448ac490b8a6a103a47dc8f9070615ce8ab857291f3455c8aa86891a02048c66a48f58cea0c8242ec85d0c8d213e0d9884e91bf296405c89888e831fa43f2874117a6070a3a0c7370e822d6a46ec5e70f3922be3f487e717621dfc5d348ad87f6198c1fc8119001e045a44ac69715791ae652e80b913151a6e53780b913211a663f586b90d321a6c34b8b968d331fac3f48bcf0d322e6242ec85d0c8922462f284a490e71f9c3f285e30f39218e46a88f490c32354485485d8e821c7a42dc5e90fe1213e2e28a84909b00840064839803e003240ac815179920c605d80bd12c91d863f487608d731fac3f486b88feb36343fa8dae905b361c6d3856b1b391e8e1f783e70fe20e2a3b0c7610f462a9434a8aa0904b2b4434a8aba90430e0c18446458fd219144104823850a099a3fac56b1b4519163f487f5235e1912410c7f517461a5c55c481f903e49bc685481f8b8a1704682481d8fd21f9406b8bf30d2e2b5240dc7eb0fce035c5f6878116f120662558d6e902f241441c81ec902746ec68a47ff8b8e122a3b0c7eb0fd21d823fcc7f91026362a3fcc7ff0ff120565ac87391795204e6bf856f19a91ffe2b5857519b91fd63f587f48ff7134416f47f99b4215b467547f5959a46bc5d046478fd21f9406b8abf0c8e1a645d947a38d2e1a645934767823a324a3b0cb2f15461a6c592473d90b61e34437890e8e630494664471f8fd61fa438f8b6116a21a5c5a9471f8fd61fa45548aab0d2a2a9a37cc7810efe46ca35ccac715921a5455b46478fd21f9455f8ad88c8b1a5456746439b5636843fa8d748bf31e143c180308ae70fd41f385728b330054104457386760c222b8c7e704de2dbc3bf8b6a8a7f12ac67e4497851230ea02bc4810cb20fbc02b866309961fac3f3865107ce0e2c2f885730a7e125c25a8b6d0d922dba25ac481096a171c20b44978fd61f9c24b453f8ae6198c240865909961f9c131857116521e0429f45738902196432885f10fce15cc25a84170b8e11622b9c4810cb219442f886630996150429f4571890212d41b684168acb1134206454195ce1e1457b453f8902196432885f10cc6132c62a8d1722b60a2457381731491125e5bc86c916f9116657487811625105e2588c5487b30194151436f9306264c05e896080c72ef45dc86c915ed0186031800100c10c560ed8137068e054a14ec71f0cdd0a3e179811683d710140c585310c7207520e3c51d05f604620d8c50b243d066628986090ccd057e3f186f882bb146c08b414b8e4618443df40c983c606c204ec26b2459026e17982a2811f0ff418b829c80a7004c3398bfe809b0d4c01d40438c96193c26540418b4a18d42868666807b0d2c2d086492556053a01dc5a902b500ce00e810504920172018c7e50fce1d84020803100760074021806f007a00cc3f387e5126a32cc0068011038d010601e80330fce1f941fd865f0cb20fbc2b0804d0362023a01dc7e50fce198c1fc83fb009a046c4d281df007a1fa45fe87db0cbe) (ReplayFast.packedGroup 6 0x88c3e28323122a104422387050886158c3a14aab8d760e645168d251a4e1ccc342867f213a429c0138bdd08be19cc22084d109ba13bc5d78e67051212c42438897119a1b4c37a86b30d5e09145d04287888e08949364233a2ca0a1c8c486850d161aec1078233004e2aaa119c2851afa35ec88384ab17122aa441e888303e207b420882330e164702555c6bb050a2aac88bd007123304747c94287a2ca462434282870d76002401388a322550a1e34586bb050a083c3be91171afa35ec89591070ce212ac5378aa914ba2e2441e88830912111c27d81f103da104430f8225046617dc2cb88c70d66214448c86f5119a0a1a88bc6bb050a10044518aab222d462634291650d7619fc1429129222a009c55551658d0a1aec5c591650cfe44a28b2c0270cfe45923f7c7ef1079459635d8b8b22ca46068398123204945961ff86bb156e2474745830b158d456e08f8f68a2b304747b451518b1e14c28a7c887229b12242dc914c871f1a1c1c7514d8a5e14cc20850cd88c6119c64485310a5e15fc84bc54f0ccd30262688437181137c67b4811d1fb5354e339845f08550e3e1c78bd2997b179c2974bd39f9e04747ae49838cee154421748bb888213bc21484410a9a152426e8666871f0e6465e867f117508ce2cb834109560a141338265071e0ed45e982d7112e08cc243848908a6187c2fb887a91771df414284ab1306210441e8887230a4574462840d0822121c244826704ca1b4c27d861f0bee0b6c0af88d7117605d42e44983850a12ac0f881ed16de21644288887230a2334206841109121b543698597026617dc38589830a8a22c44704d3784ce342e1b1830699fb2164672c887230a2d8266eceb5023a3a72668cfe5023a3dc265ec687197a2ec46224cbd8d0e32de33f8cb39fd604747bb4cad86be1dda64ac6852181324e20287cc99231a1434390ca991b16942c74c898b9a17643334c8187ee0fb40f181e7191131be2d2852c98b31a1433f90cc988b3f8c08e8f6e986718442974c2b8d0e19fc8634c1b8a9a14ba60cc6870cfe435a608d0c5055a3c1a606c5510a5930262458bff8b7214c25fec10101510e661cc8ad697c304947594b7f824a3f5255cc6bb145916ee0928eba87332dfc55c8be10d0a16ec1cc8009050a1aec4518bfb09562aa444184110a43049429a901687332dfc1428ab917c2148434285bb14ba1a2c1cc84ab17f704948014bf985762366120821e8b772dfc55c8be10a421a2c142802717f229741ccc4890b760b961428a5d090e134455383230efa1aec554883d03da07c4112821f0552099442888cd0da61b5437a82e509fa0e64431815f0e0e23625fcc4ab17c22fd60908bef824a3ce25f4c18503c62a4e0d2866694db1ddc35b45218ade15ac1428a9314da400c29086bb155129b65498563050a009c5368444952712ac2b7856b050a2a4c8014be58eee1ac2536c4d114d92f865bf8bb115712f760138bb2850f1b4c36782870f692f56407888897a70ed48ca887f119a07c40f6840d0da60e3c1a082d70a0a47425e8c7f304c92f3e0098461242d2f3622d84409797117c2204bc9844e07b25e3c1251fc92f0e009898a976b142c215485f90be0ac2290c8830a4210425d9c45f08852ec635d8b8a975f19cc00b898b0856168c307866697471acc357835f1743169c3bb4b99a346099246cc7b5122623625cbd0c117170ffc339866e971312ac2068b859552220a5bfc68714112dbe14288c896db148c2444abda12e41741428abc96d70ab4132498186c626025b3c4ab16c3121c268844116bf111c48a4b5d88fe193c2c54b5b8cfe2bfa5acc4551be12d4e11d820496a319ac9264b4d8eb21c425a5c377060d2cfe18f820c920f19ec4834aff95722c943428aff1b0e360c5668b35a4a62474196833306360ff2599c51702312cc628491d095ff2ae455f8401024a337c6708afe965f1f443754b2986c6099a593c70b0da92c9615d8b21846e087a58dc4c3085d2bfe35d9253123a0cb4199866f063607ec1fe82bb043d2b961e681d495b712c456cc0ed010d2b5e09081251e652b5628782f924452b4625585370821256624389590da52b3e11781ec95732ae433f868515912b3609390669593049480a4ac7850a12c4554883d03e12ae633f8ab9158b19fc55fc125024e3f2255ccab9157e049414280270d762aac8044ab995722afe0928fda9573049414286bb157212c4554883d157b07c4185891c9577203442c4ab9804e100472a8ab780ce4672559c2cf043d2aae2558a6f155213444418441088e1032554d15d1136231413284870da60aa44ac4aa784460884154822515452a96154826495470994550d1a303d91ede3db87a4952b099436982a90dea1bba431c6ef0dd60aa43e282650e86218c42b4a599082216452c4a938ac6009c22284d10a4a29742454a8d895629f68c4848694df0a142558a6d94ba121a52fc883118a1b5252ec897114246543f98a5983da290e13282250552087a520c067002e28f61ff800c945b0ffc30e4a278d7610048e346f78dee0a043694a19918e247a504c12113f3049479a49e58cf610ba4f1c67b003210ba4ecc28909621b5248ec387060d241e00c820c920b229c20848fd88c2008402d48f38962121a474c0152499232613383631191233e1b188ce91cb0d3c19d48d5824a))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc5944b8586ae097257fc31f06091d0e17c870084670aa405986850cfe08cc3a1821f047a2bfc894474384661a1c342874321952b465c28ad096bf12ac5cb48ef8a6e3dc23a1c6870d0a2f1a0c6c18d0111114e44b82af90fe4582147c517051d08ce33f82a901660abc119821f046e08f457f8f230d7613cc229438d802a458a157c67f055202cc15582af16be08cc10f8223046e08e411d823d06462bfc88a8d9b1b3a366471086bb144e12ac8a3838d090e1344229c4410e021bba1c6c4ab0d7619fc44c889711de21fc466891522c2111c2298441088613742b192230dda1f143e9874307fa1c143ad838d23a21b3a119c0b3181208ca640c54322c130de13f8289041200547384c098cea2af25e8c289010d2f0e33a825108d61aca5afc0b3168b19ec55ec4010f990e3e1448ad8846719fc3438a0921ad08b65e888a0834311d45e140b3834208cc1c780b3004e08b2059c0b30466068411648bd8d3e1bba116c4050d761ccc342822d114622f45a28fd50a62179c549c123207122f629785e7073340e4172c1231fa908b6342867f213d02ce1c78233080a1aec0d08abd114610740598533073212ac2088cfd1106226c11684870a6213442bc8313088235f4154826906c61e9430882e507da1f0a1ccc6bb17163d8408e8fd281671ccc1c78233157a101435d88a3152610745fc8b8b0cfe0684240852f0a5a16e42e685630af213145af84ab091233f444c889711de21fc466840d0822111c22084f302320e6413f8289117a078c61b80af8166000c05748bd8a5e179c54a8cc1024633c21ccc38f0d7606841cc826704ca1b541b182a90f521e7c11187c5247e0c8c3a18cbf1a5604743ad88bc96bf347468f8a94957b19fc0d08df0952b14bc2968579191128ce26e8bcc85cb3224333857f0a6106861198405071e1aec33782e50ce6228c0d08023004e1aec3998685146614cc5a28abd0a62179c2574a338d760a14240852d0a5e16e42f385d90b1e197427b84af0956122444b88a1119a1fcc54a48638246415a0d0c233071e0b940d084050d76228c3998a3310c62d1635d85290b46163c32587d1158f1e9c3ce83a70f85218e4318530957b0a142558b850821218e3428285080a1aec337867314ba218a555c2150d6d28ce342828514ba101435d866f0ce614bc431c5b90bce122425584afa0ae120e0919002884b003c02f41a18e660e3c11982e5080a1aec451828514ba109411681a10882110c2bc8aa71302120c11281ed107a457413383630f4a0c1c30884a9875a1f0a241c21f08d31b8435b41a184660e3c14282e5080a1aec33788a314ba1ccc5498425045a10745fc84470d4a11a410f822105520c8c1328851232a23341728233080a1aec451866f0ce60a140d08aaa845b16e4294848b09a211120d0c28503da08b40f88233080a1aec33782e50d3a119c45186730d16098429885630afe10dc1898863157a490c18687070daa1b444ec84af0952057c470854703422b1c30986111466120c51d4ac78cce0fb40f1829f0f86281a55ed00b023a3e5a555ce132486373a549c46b048e1104221821f044215e437086b713030d543bb4425850a29742128285080a1aec33786a50d3a087c154826510a246540f8830b0d7614bc29684370dd61e6c183442588821344418848a883b1374231844085cb0e3c17280270d0a19fc20cd015023a3e82172c41d071e08cc35d82850d0a19fc20c910914ba12ac55484891106104429985f70a5a158c17244198cfe1a1420e86bb071e0a141198a2d2262297420c8425154e260454985331f42490c187883d107e457455488cb04ce0994388871306c60aa439d87a90d8e087c3d2835104be14a41f582f906422d124c0c0171d0a3e841878ac6884b19fc34286bb050a004c2128a930a6614a47d09243061e20f441f915d1196099c4c08712952710a425388f1891220c62dc852e884b1a1433f8d831b0e1aec142852d0a6615247d09243061e20f441f8ac722ba232c742826704ca1c4438983630e761ea43d2879f0b72179c2ec8c890fa6122c4e6810d03a620c478844198d7610143378733083214bc2ec8c8d0a5910761c78233080a1aec33782850cfe107433e8a5d11e2111c212846900562a4c22290090af211fc28c86ef05520994428919502462af2549c4d109ba10dc245847f0b7216ac29548f1850a2974220844309a21374277857914de122c6b78d6d0b7223c2212c4050d7619bc20e867d088e109418984450af215fc2348d6d1c22119464488f18cce22ee2a7852e88d30a145c44425850a297426884dd09de10dc537848b1ade35b470885b908d2425c295441d880a1aec337828504c2297420e8441088613442bc84870916129c25885b90a5e109445d441d8d760984604841d08ba116c20a8419062614bc2dc8c89091232042588c4c9177153445d8c81189922ee26e86bb117648fc3f3879c84670e3c1cc823307322aac84a84ab0d76349469386850cfe42748538401004e228c85488f10512399c6bd8487091213442dc8441088a118c2338b5f110645746be82a904d20d8c0ba903d00ce062c0c48639152535f610f86ab0ddd35ee44b887f095610442a18f6696c340f40918fd891e31a1484e802709562aa444188f116c2009c2558897114223343f986d50da6099437a82a90dda) (q (ReplayFast.packedGroup 6 0x12ac6b8518d880247723fdd18d0fd61f9413287fb091548ee26886f0a46f07cc14f484b87f20fd4425522f9b1e0484652522b870e45c2914d165082148966d4867f1b5d48863f387e50f3a1e7c2dc836323653386670811d1961487e11d8208a43b00640065211861e07ba905c2832485481e43f8850a3ff49b468d51fd9b4e1a1c8ab8d44922323e48ba86590ca217ac48885eca2db047465c4b878cb2194429485ea970745b467c4ab18f3e1e741c385ec845b08b424347598eb23652320cab10c81207619083068c8319042fc881c95a700848ff4ab18fd61fa43f38ad30bf21dfc5c18b870d2e2ac2569c7e7103647ec34b8ad30f022aba8fdc7e90fce2fc43c08b7aa3ef19fc3418d5f22ae35225d5c4a714f92ea63f387e516d22eac3c08ba89b1719fc3408d8aa3e333648f6c7eb0fca0fe41f382d309da1baa8f4c67f0d061a046c58cd91a79473647c88750d02356a8e4c5610a594706931840ca3771fac3f284e50dd51cf639e826890af218442b51b999b235028d7c4370d5d46a629a8526a33b0084221519b80d209e2550caa104cd464e0f68841232620f28ccd185091121e64898878905f2d94417409580da060c04a80dea32f04946705193a30a4574245918d8bf2099a8c4c48d0bd545966ce85351b49458e1c1827ca2a7029493f514f804e095248dc8d71236474a8a6c06d03a1451e01189cca26311f421550db8476425a854c1810019429e8ae8268a12f007c10f4cc987f20fd41f783e70ecf1d9c6644c15a12e308c1148c14a12f089c1178d44a12b1004006500b84de1dfc2444ea986aa1de2749c6550c9a16bc2d4922e9d0b181c2f84e7f803210aa708c3af0545361601382229b030f440e94d0b8b56168c21f4cdf8cd60032626c6370b1530ae44d84869713338466f83fc966b203c4504aa9824e048474c48318a6620c24c4c52f0a62168c2b0864b0b1d17de244816d01110c0e55d8088846714cc29640798466101405986bb00f20abe33a866e80f308cc18180790cfe02cc008801513121aec20291c70cde080c2fb82ae92b3390c2a18e928bef12ac34285f710b233f4443913119023e822fbcd0b04d10abe73f8e11051212c4132895910b220345e88c2b01da0b3c78440798cfe01e20e4c5330a5503be2f3853080f31a1c03c84ab0d760c0c34281c9051209945c48aa919fa21644288959110631646c08d85101a46144668411059e2f4424384890da6165c2fb8f1101de0b9c30f88c102bd072603c84ab016608cc4c48303055e072442c9185229d072620286bb238e1204132826904fe0d8c709830706120c5c6fa83cb0fca072459283fd189a196c33281e303ce2cd26b6c11901592cd626280ae855f01e425586bb166a256413f82ae966b08cc20280b30d76471c33783030e6609a41b18307061207ec18b8df5043e1f4c19d4079846626248638685221201e41678b5b1d0901e611989890166431c5928d6f1ada101424082611d5201ec59a807900193aa605982331312431c5928d6f1ada3aa41668e1307fa08e419682209d5308cc4c480b3218e101435d866f043e07dc15743038cfe0c0a742c6bb09e61bcc37784410fa21f4c0e8870105f6039a738d0451b07048c7f143038d0e0c0a61bc4ab22992ffe5ff848886070aa435d8233080a02cc3378c3704fe0a24157801503fa087c73942af816608cc20286bb0cde1a141578c591b0e360c592821f047207ec18142af8166101435d866f1312098415781fb043e39cc64690490e87047c7bb42af8d76101424082050e8613cc26e8307070e384c182837f001a0d4403c82af164a08ec91181190dda1f9491883fd015e350e32d84c4855f0abc61547438dde1d0c22042af8956350c6a284d109ba121c54a88970a660aba61bc0b30d7608cc4c482a9186e10143378e7103f6087c61590db09562aa444191531eed39c6119898901660aa435d8d0b04ce256425590c71ada2c9410f82391ade0c0e1818e1307f9256642888cd10b246144ac4c8d880a493261bc6bb080a471a5adc4052489262605984050d76476a493c3a905d20ff2119c687124e08cc5ad8e71016619d435d8989047a373c6484989816619d435d848104c230dc5fc927b178e0b346be8988986f19d464890c5186e3232738cb5b124e08cc05986850cfe44a488a8401095633f413282891d1600540068067230137d63d3879f0c1612a26cdc28904c932362558cfd04c9312e6258c4907f92d6e059867b07fe1f32391c7230f49249e3428687124d2b4628a92229313082c104831715a1249e5ad80b30cea1aec6cd89271afa26225afc4b1095639b24c4c0b30cea1aec2408261191a26245fc823d24f60b34110820b04120d3c568c3a9245a0ff432d866503c6079c26280ab001619ba4c4c0b30cea1aec69e8d3b16be4304568824f0496384c1fe837f07960c22493cb5b016619d435d8d7d01662d6c5e38d9b0cea1aec1198df51a7a34ec5af90c10cde249c568824b1c26093c1fe87d306fe1e7c183831f1311384e18d8b4a95a3082413f8ad11ee137d60598c0916b5373e200866e9b372ec45adcb5b141136662d7815a9afb001433745c9a39a1722594c0190cf62ca26bdc4d3090d34ae2278df49a4b04847504d1d82423aa2660c50f0881323660480b2978f08f410f4b9788aa2452594c20d060e) (ReplayFast.packedGroup 6 0x1eac13f91bf090d2ede0fe80a30cc61964265867b15da07145db87ab180b19a43f587e50dda0aa437584d11ac231545edc28904592ede0fe80a30cc61964265867b15da07148ab87ab172f1a0c6a54ab58cf62bb433a86790146198c32c84cb0fca19a43f586eb09a21f9c6b78c4f1b521eac57e84870512225c6ad91cd23fa21fc8ba922883fb19ec57686750cf2028c331865909961f9c0fb8ab51b4a313c6d487ab03fa2bf48ab82891ab52ad60fd81f70cf62bb433a80a30cc61964265865f172e07f48ab823b08fe2ad2576c3f907ea0fbc1f384b10956310255acaed156a1a5457741fd83fa19d433d86690fd61f9437686eb0cc6197c1fc83f504ba2edc27980db01a211e40ad805a976f19d41fc83f504ba07f405186630cd21fac3f286ed0dd619ac32883e705a613dc039884c972f19e433d86690fd61f9437584d11ae212ac243889710fe2e5c612823b173b1a0c6a34b9b8fce36946b78d0d0f5612ac2e38bbc967b0a1458fc4ab24d92c4603480ac922f003c48b4b0583da121c8c2884095eb46540f74aef8fd21f9c5e286c915f52bb63f587e90fce2f045df870716792b2e1428d5c9237028c3318659082a131241bcc39045e30123fad209117d15ae223840e8acf009c11041c58fd61fa43f38bc115861a5c5e240a38cd2318405140c187f20fd4010914e814719a406081c507de0fe414f867b0cea07dc32f80a30cc619448dd8479121e161c3fc8645232d07160e28669237621d447c80a3121e0d263428d5e838b19a48dd81c485031c1c3f641c58146243c3fc81c50146243c1408d8b1b0d0a06328865f0146071448785870182196433986710cea358c2ab8d891a4214d41428b04838b19a43f587e50dda0a0406080a30fd6198c32f8659121e07141a4856b050a1b24697867b0cf219d423c8557233e20b495a8b9c86930714328865f0146243c2c3828101821fac331865905120a1436486cd176e1a146298d2f097a19e433a84791aea155c8cf8da7089a2e6a0e2c6510cbe028c334890f0b0e0aa414080c10fd61f9437584ed09a20d242b5856d0ace321413288531022030c3fa81c501ad1fd605186690fd21f9c3f286c7038a2c7c137848d0f3a1fd43d58dab0d1a19c441641c581820f048e9891f106e049c0e243498fca19a43f586eb0fce2c3458886c715ea12343ce8b0b0efe1a146d742818fce0a04051865f0ca2243c2c387f9161d0a0613080a30cd21fac3f487e70fca198c32f86590d02246c33d86790cea35bc23c855722ca2e7c376828117be2f6c224844f08a247b40af823b041e238c5658b570691246e33487eb0fca1bb4334826123da0a1466c86851a5d1cc61428d2e8183028c33487eb0fce198c32f91bb11f235fc6ac87311236030458c82851a4e19ec33a8d6b1b3a11e42268bac92370fe41f7891b053d030639880a30cd246ec6bf87e50fd61bac2768c7b11f2356437682a909a203041428d27123719d43408d9c818300c43f487e704ca2c74429881101860304342868d078218ac17385091236057a398c0a30cd246ec47c8d591afe1fa4331865f07f20fbc3988d051b3e1a2c33b8679053e11e46b58d2715da113414286c715de49b2398c0a30cd246ec3f28d7f0fce1eac6d1879d0e621a146d04aed91f235646bf87eb0cc6197c6828d9f0d1619dc33c84791ad6349c226828515d9454603b827b09460d8c2dc878a9a0b36743388d9e99432314369487381ae1b1c018485b9b5219c46d647318146216c66c873123710fee1c1818a83d700745ad40a3a48207ac24d8669014605ec439866b0cbe19441fa83ef07ce0fec05a8ca10716139407b91ed1a0a0c1c184858f043614b4006872504060c82650c66918c346ec47c43fb8cd2028c0bd8c6083d719a405192410cbe1944251807100ee14c427280f723e2163a0bdc0750bca128a051d241194213b4331865924821234297841f099e14c4248866b0cd21fac3f487e507f6197c32883e703aa07ac0c280a302f610f447c858f241e1d3c10d91ec9943490433487eb0cc6328447c915118c202d48f8920e9a0b1fac3f28cd923da1bb2630d2411a0a4904276812318c1454665086512482123432f91509a0b13b462e4a5794c6295c0a289b4994319a48dd4b9380ee09ea5c8c07704f92e3e03584bd09412ce614f80a895d70aa49104ab58fd61fa43f383f907de2e3c5c98b9117d61c1c34b8aeb156a2ce25fbc4ab17d71fac3f38b8f0d922e4a55ad23715692bbe34b8aee95634924558419f833e324c0cf86bb15631f9c3f286590ca22ac20cfc19f0d161a0c9128cd91a952f8e01384428b330a542cc46998d1609c434c4b8187f20fd41f783e71a620a146b04b17962e346c1448c38962f0a141468c3c951f04746504a3f8022487a4f0c5290b1509c61fc83f504e11a4e6cb84ab1aed09c622080212519067e223877d0d1e035c5fb87810efe1ebc3d882710d26067a498c6630cb2485c21380170995067e06b87eb0fd2198c32c865117d62e045df85f102fa05fc26584c502c228fc547807b002e485c1e0862b033e2e1c414925517c64a9c4f08143038909c65fb87ab0d1e035c3c084470fd61fa425386cd0d262e0458b827110aa10aa138c7e90fd624c41fc83ef0cde09c414f9251247914fe29f8d0497ef1a3c3f587e90fce1a4c5fb523d9b26))) (q (ReplayFast.packedGroup 6 0x6bc0ee80d122ae23e43f487e507ea0fbc1f3874d08860cec925867106420c120eec1af03ba034229fc6411031108e0d780d100d223e43f286690fd61bac33587e9002e108c3a6843d0019108e14081af002e0c9c1c8c57301a10c9e0d780d100d223e433487eb0fca1bb4375866b04d62c44170c84d064d0a0633487eb0fca03448ab88f90dd6028c3f486630cb20fe41fa83e7098a246c3398257050210f43a6833b06120b8442e838310250b868fe80d08503034433180a30cb2131421181af03bb01a466f40d1835e19a43f587e50dda0aa437584d10146198c32c80db0502488406884a7098a479c211891b045a121c33987f11702228413687f304d20d8c2fc881b0d1e2ea2068c2810cd21f943f586eb09a21bb4154922101b606bc3f487e707220344116848704de2e0445086f90fe62f045e2826905c20d941b489d50fe2003c95e868d064e275c4ce81dd06962cc2068c391050219a43f287eb0dd6134437682a92442028c1fc83f507de0f9c0688d3117021a4c132867710a236b48ca9243197103461f783f907220a7c14080db035e19a43f587e50dda0aa437584d101461fa43f3862101a219dc33884ab10e614fc6b78d1f0df22d44142924b16322c7434a8af08ebb0fe41fa800f2496097c32340d18722034433987e50cd21fac37584d10dda0aa414083ef07f20a7c3f383f5095621cc68f8d710df20a1464e8321061e2b8a068c7e50cd21fac37584d10dda0aa4140862107de0fe41c8829f035e1fa43f3867d01a233c46878d0d050a1eac58c868d163918862e3836d23650e4614086690fca1fac37584d10dda0aa491080db035e19ec33c8675002a1fc41c880a30cd21f943f586eb09a21bb4154828124421a4c0d780db0fe21fa43f384ab10e635bc37c86210def2fc43468bec8c4312ac0d780a30b8e170429f8c8d1ad50e4633487e50fd61bac26886ed055248843f487db045a121c137827f112e228446687f304d20e441dc89d5180236a46d686f700c618843e5892112661d745778bbe93ab0d8c2fc85708fe3028c33586590ca249342f84281835e0a0400a8b40850306bc3f88ab51a9e198c0518659098a0a0433487eb0fca1bb4375865f1682003c95e8327182e2d0c56186c913aa2664017802d17d62d245604ac38fca19a43f586eb0dda0c9c33180a30cb213143f3865f13ae2674017802d17d62b0c5a4c6a508fd2d0e60b83ef07f20a7c4ba89c1005e00b48ff4b41835e1fc403380db19bd2ad61fa83ef07f20f9c06d8c990fd61f9c33d8677002e034468d829f1aba0c84646841f061e356429c8b4116861b2456f40db8cd21fac3f286ed0dd6028c3318651248e036c27b47f18502028c33186590ca20fbc1f381fd19f235842f8838b0b8e206c2b884c5123619cc5d4868f1ab515c63f3826f177a1e042b84281835e028c3f587e70cb219441fc83ef07ce129c25588731a9e19ec33b8017053e35741408d610f5603442f8838b19f2171c5f686cb08b103461f783f90cf60a7c00b86770cd21fac3f286ed0dd6028c331865f0cb219441f39235064e034416984f7003e1184646855b08510a0633487e70fca1e743cf81fd00ce05f405841af8cd21f943f586eb09a21bb415481af24421f9c3cf838703fb2e0c3f8915722a906be14086590ca2028c0fe85f10cc6132c5a481af1736018a0d7c1af05022ad46024b9b835e19d433c867b0146198c32c84cb050209bc32881fd0be21fac3f487e717362e763bf8bc10d1a2f125a4c1af0cea19e433d86590ca2028c0fe85f10cc6132c33487eb0fca1bb41f781f7013a48b455a864117352ad68ab867515372e5c6d441af8502196432880a303fa17c41f781af0cc6132c33487eb0fca1bb41fc83f507ce0a9c0318a9b1a62345c62a8c05051a0b244ff81d302ce292254dc3ef07f20a9c13787e70b8e1dfc6788afd051a30d2031c7eb0fce018a140c1fd0fca19a43f586eb09a212d4576848b0cf619cc2588a9b189d07f60fe8281082e2bb433b8ab50962314255acaed0cee1eac25883e707de0fd41fc91ef054e1fac3f38321185e0c3c57186cb16912a6e33487eb0fca1bb415488a10fe61a0c61d9157162e099461e428187de0fe40fe82a70146198c32c84cb0fca19a43f586eb09a21fa43f383f507ce2a6c55a8d3118aa0a342438afd15f60a0444b4ab58f56028c331865909960fbc1fc82a70cd21f9c57e8ab5162d2a6e05186630cb2132c13783ef07f207f415386690fd61f9437682a90dd613443f38a9b10b62e746948c4f051a2bf4116877f1ab62bdc48891fc973b0fbc1fc82a70146198c32c84cb0fca19a43f586eb09a21fa433986711a5a35c4628828d090e2be457d8897232a21fc0f6840d088e4ab254dc3ef07f207f415380a30cc6196426587eb0fd20fd41f3868b176e2e746988c55180a0a348ab8af915f6095c54d4bb78d160fbc1fc82a70fce0fd40e28afd04ae455c58b4b9d8146198c32c84cb04de19a43f587e50dda0aa437584d10efe1be42428897232a0fbc1fc82a70146198c32c84cb0fd61fa45ce8d1b162e2be457d869703d92e763348ab580e60e0c13d41fd8146198c32c84cb0cd21fac3f286ed05521bac268867b0cf219d4576826f03fa2ad46d28dad038a1be46ae915717392ad633d8aed0cea1f9433487eb0dd613445db8da9156a) (q (ReplayFast.packedGroup 6 0x114170826b00621fac3f483fb0d5e111c344839c87f71a246a2439d84c20fbc1fc829f00621fac3f487e50cc6197c6a286b10d5e07cc23d86851a921d34594856310a6223421a42e18fd61f9491d41af818209841ce40c184c20fbc1fc8045053e09fc07c80310cc6197c013801f004649ec8f48d8708fa31f426980f7055208b425384ab1cfe35ba022c00100620b840228027035e030410441af8062011401391e905c206bc3f587e904da0a0635880c1842e03da022c2e1035e098401887eb0fd21f941fc83f507ce0b4c060856305020114358826d23d2493c19d873110ba066e21c86f0808b00c43f587e907f20fd412a804504ad030614082e1035e00c43f587e9018247a40cd928f04d9011602286ae818309841fc83e705a61fac3f280210182066c378843d24061912140c26105c20fe41f382d3000200c43f587e507ea0824140826105c20e761fc83e707230b4c07b419b80621fac3f483f907ea066c13643278512314a0d7c1af05c300940118cc90d1209ae5478cd4835f00c4000826b041209843f587e507f20fd40d78027248e0a06010825d04e72194378426b84c200c43f587e904d609cc0d78c65004e491c01080c11a32304c35882ad1a5208ac54b427380621fac3f483f907ea008c012801d23d209543588d2884d700c43f587e90cbe0fe41fa83ef07ce09ac0118025003a47a48ef82550d6230545c48c23137a0534658426b84c200c43f587e90cc6197c32883f907ea0f9c0d78027248e008406091df03aa04643588c15137a29144b58a97016e04f462e41af84c200c43f587e90fca0fe41f391e901ee0b4c10b821b0d621d3c6c3812b8d0a369a07cc0310fd61fa409581af23d23644358826b01f2085c01180f684d71fa43f58031035e47a46c886b1044a04ac5958c1f24f6348c357844711f2355414281ed1076200401c83ef07f20a7c18883f5083607fc65283211b260c3c0968ade81f306bc018812b23d236445958c1f24f6348c3f587e90d5e111c358822511f2355414281ed1076200401b831107fe03e41358c4701da31cc006806d22e109ae01881af025647a46c88b2b183e49ec69187eb0fd21abc22386b1044a23e46aa828503da20ec400803701d60fbc1fc829f0cb248d40d6927681f306bc018812b23d236445958c1f24f6348c3f587e90d5e111c358822511f2355414281ed1076200401b883d118a45743318659094e132c369807b0a120b9c0af88e1009603e405a8aa501ed06be095802700621fac3f487e70fca455c6aa81af043e1bb437882250d76365c1358d910d5e49ec19f8447086e348c6b3874d050a365493681ed10e620f48ae82670e6a1cfc3c08be684d709ac09541af8256455c6aa81af1b2209ae33f8cd91b2907f60188abc835f04ac01380310fd61fa4358927b042a348c1428aa6825700c43f587e90fca0fe41fa8d3f035e0aa409586870d0636546c891750d621abc19f846b1b1e089412a84471ace1d3c191821324a2211c6c98887121506be69f81af0d1235e20d7c1af0fd61f941ce41dd8cc6197c02a9279139a11ea0d7c1af1a7e0fe41f382d30fd61f9407b86f100621fac3f487e50d0e1a0c6ca8d91235e1d320d7c8f901b7100401891dc81a32df40b28a3a814701cc0c5403181a2028c0188d9501b645d491740db8146034433487eb0fca1bac3318651035e13da018c0a301a207748ab8d550fca1f9c33480db0f3e365c3f483f907de19fc6c886710cea364c691829f0f560a1401887351639077605180d10d0e34fa06dc0d1014648ac05180d10fd21f9c1fc83ef1b2e036c33d86730cee348c6c88d930f5607748ab8d55053e0a1466c87591639077605180d11b221a0c69f40db8146034433487eb0fca1bac06d8c7309e606be958812b9af21a2469f40db81a2028c6b386630cb2131433487eb0fca1bb405a81af0966311c06d826b0cd21fac3f286ed04e6198c37580a30ca213dc33588ad05c1036e05180d11ace06bc2598c4710e602d41b186690fd61f9437682a90cd61fa41fc83ef07ce036c6aa838b05a6019c66c8269194a00349448851257a00548ca829f1a461cd414281f1025627120d7c0b501a2028c3318659098a365c33487eb0fca1bb43f487e707f20f9c13781af05a633646ca867f0e6a36445e286710f56364a0d7c0a301a20e0c8b840d18cd21fac3f286ed035e034416481dd03fa0c9c1c888ad04d5077614081dd035e034403486690fd61f9437584d101461f9c1fc83f507de0f9c3cf827b1a6209fc1fd885b1b5219cc3498d77090e225c8ca887f119a07c4593841087f707740689157172d0e460ee80d122ae352c05186630cb213143398390864f077406891570146198c32c8327098a19cc0fe8a9a87231a0c6d441fd84c20e240fe4281835e034403480a30cd2198c32c828083bb06bc0688069014619a4331865903ba0a068f38015052a0c9c13d41dd8cd21fac3f280d111f21bac3f4828103ba000421e83270e9a0e42135c65907de09ac1c181ad015d07761fc80d122ae0fd40d781dd001e095421182810efa01a433487eb0fca1bb416488f90dd6028c3f487e70cbe196432883e703aa15cc21b86b70cfa17e43a79175122215641fd872b103e0bfc29f85708bf3455c051865f0cb219441fa83e70676162c18283090e4a0e0c2f8852e8ae7) (ReplayFast.packedGroup 6 0x2df440d86c90d8e478a01fc057041e23e43f587e50cc619441fc83e7007d013e06a805723d203e402780f700621fac3f486b10d12089443a8d211b1a0a148c9404f80ae083c1fc88f901aa00c48f4804501f21fac3f487e50cb219441fa84d10dd619b406985eb0256243c3d1806d001a066c35886af009e09520cdc6510cbe161c47c83ef07f20a7c6ad826d1b3a36a441685c11615034e02b91e901ee035402b820f11f2011401887eb0fd2196432883f907ea1ac43578255009e2d6c3d185f101a504ae06a805723d2196432885eb01a603de3448d8681a723e41f783f9053e015c10780f900621fac3f487e70fb6198c32c83f50d621abc0698255155a11d4262891715da2c5c4ba89c115ee09bc5738afb15fa2be40ef84ff05ce16841a5861f0bf60ee41ca887a81ab015c35d8ab081a700c43f587e907f20fd435886af00aa0952060c06d008a00c43f587e90cc6197c35886af04a211ec1ff921c80af23e407c87eb0fca198c32883f907ea0fbc1f380c109a213dc02b86bb25621bb45758d3480af015c09587e90fd600c407b86b1044a198c32880c109ee134402280f91a9649ec1888d33139a105c5824057825600c43f587e901ee1abc35886630ca2030427b84d111f2011407c87e70cbe0fe41fa83ef07ce1df402b8b2b24f60c4416781dd053e0ffc4e680d300da003406f841b03fe477c06a8c991aba333460b87ab029a271a06ac3ef11f20fe414f87eb0fce197c32880d506c605fc8f18cd90a5e163c3fc8b0f0d8e2c3206ac3ef07ea2072069c6630cb2132c3be80f90fce19441f783e7071617c441a8541096a116202bc0310fd61fa407b86af0d62198c32880c109ee23e402280f90cbe0fe41fa83ef07ce34d40cd825108f60ffc4e68019001a0a8c06980d500da015a095c0310fd61fa407b86af0d62198c32880c109ee23e402280f90cbe0fe41fa83ef07ce04ac69a8497033600540328251247104ae47c803124f60c444e68b1681ef47a46a291e91b0e336409540c1a3d203046a281c304e209ac8f488f91ab603e4331865f0cb20fe41f784c508f235bc2558af3045a2e3415182a908a2464407b426b84e2070c8f488f91ab6011407c87eb0fce198c32c83f907de09ac14f8b0316021b1c579822d09960aa44e680f684e347a46c380f90fd61f9426986f1059e31f2135c3ff038600c48f48d8711f2356c02280f907f20fbc00c8271243e436c15182a9139a2adc63e8d0d09a609aa138c019006247a46c388f91ab6011407c86630cbe196423e842b094e132c4e68c7d01ee134c154822c838700c48f48d8711f2356c02280f904fe09b41448c4f002a487c0e183ff139a2adc63e80f71a1a134c154826b8c420c4c35d8da88387198c32f847d23d203e432c84c51ade11445fb40c191f2011407c80310fd61fa4331865f07f20fd41f783e70d621abc0608d350336094423d826b092e27340e1426b81820f9c1fc88f90722030407c826b096230ec3f487eb00621ac41f383f507de0fe447c8d350336094433186af0cbe11ec02289cc84d703043f487eb00621ac407c83e707ea0fbc1fc88f91a6a066c12886630d5e197c23d80190fca070c16f80f9008a099442c918509120c4c35d8d4b0b82171c6a08b5b19e9070e1f383f911f20e420cdc0310fd61fa435784470d6208941fc83f51a3209541428475163e34e2060c0310fd61fa435888f90fca49ec37882a9059e08543a780c1069221d2060c0c10e620a143428d20818323e41f783f9053e03e406087eb0fce08b458086c71605030607c8045154e34842698c64808b00c43f587e907f20fd41f783e7008a03040cd88f923d234d46ad80230501066e060804507f20fd41f783e7004e34d40cd924f087a070a0cdc0c1004e0094634866307f2008408c865107ce075401887eb0fd20fd419d8d49033610f421d86af04e235140cf86990c8e1c7c39c869a8337030401383f507ce0cec02283ef07f234d401887eb0fd209ac358819b0872070a135c02707ea009401080310fd61f941fc825d10ca4b1a060c0310fd61fa43f280c10d621abc135802508724b1a135c045035f1a2443a40c1808a473433183f90042009408c80c1087210ec34181ae83871afc18941af87ea0f9c107924f067619440ea87e907f20fbc63e8b891b4e1d0419281c311be1cdc35c40c1841e0304927843d07f2009400480310fd61f941f3866f0de21afc16940c187f20fd4107802104ba198c0128119008a002401883e70676030421e8ce1033e1a64323871f0cde06bc35f8d5e835f19441f381d50fd20c9439c869b18b903061fc83f5041e008412e80250ca20f9c0ea8045001200c406091dd1ab503061fa83e7041e0cec018819f0c8a217438f8ceb184e05241158a46808b00c43f587e507f20fd41f38261018206bc9238021004a01143788865087a480c12e924f0676066c1568c7d10ba32120cdcd4510ba3522022c1af0042098492380c1008a09fc07c87eb0fca0fe41fa826510b2221c13582731a8a09740cd876084e700c43f587e90d5e0cfc22389151a7109ae135868319c109ae0d7802504c2491c01887eb0fca09ca0d7c0c1008a09fc01887eb0fd21f948f481af05520994429884504d634f46c386b1044a084c3438323255d09ae1fa83ef07f20f9c3448766835f06bc00e91e90182)))) (q (q (ReplayFast.packedGroup 6 0x7422b8c3af0359155e3a489808a83169c3bc453f8b46278225ac6bb1145125e1d4845987460c1a228c35f0d59108e31b8422887b039c0718639079a4532211c3cf0e961f6220dc3b10f81105e2da836123bd0ff617d811a87f7228c3e143f985122f4455d826487eb19d410343ef8bc614ba1f3c06904f20f1413d43bb8cae195432580070002008c0138589073a0e4430683b98c2614ba1cec6090c1e14ba1c8c0b101560bcc08c43498d7a01ac25f84a0867f09141988220806300c4493432780624332192c031175d0c4e0188be8862300c454a42e1806232220ccc031033101060188040811f00c404742df8062484a140c03110f909ce018923084e300c4333426f80620ff2136c6d10d9e09fc253915084d70344545403f82ce2892018c03f080600c40ffc6bd0cdd07f60f9830483bb221c47540d58e264984476404596e2103a01fc0d5008a00fc67741c58996070e00b84c4835f18ac1e087c881ab00fc06a419f8bce0612095cae713fe059452440f98512478a07bc5290bd900fe0fe803e81b729244ba80d7817202dc11640d5808a45b2031c6c3071209ea02bc6c71409011601f805700621fac3f486af0d6211ac1fc83f501ae09548ab80f901aa12ac02280d70cc6196401f8057067e13143be87e70ca20fe41f7829f00c62bf407b82850e6245d42f580db1a4d03de06a806301f212ac02286630cb200fc02b833f098a1df43f386511abe45d42f580db1ab1035602287e90fd600c402b86b107f21abc01f846b07ea035c12a833f01a901163f487eb0062015c35883f90d5e00fc23583f501ae0954112833f01f2011407b8d1f22ae353c14281ed107a29748ae87fa81ef1fa402b803f0cc6196419f84c501f21f9c255826f025600fc02b87e90fd600c435883f90d5e11ac1fa80d704aa455c031c05701ae1fa43f580310d620fe4357803f08d60fd412a80f909561eac07b86630cb20cfc262826f0efe111c3be80450fce0fbc14f80630e4e14cc5c3840b088a220c2688c2a81ef00c43f587e90d5e111c35882251a5a49b48ab8aca81af015c93d925101ae03dc0cf87ab0d0e351a0cfc6630cb200fc02b833f098a03e4255826f0fd21f9c095c735178903de02b803f067e1a1c69c40d7a4a2015c93d86630cb200fc19f84c500621fac3f486af08d61ac43be80f90fce197c32880d71aea35c48ba87ab0bd6155c6b585c1177a2fb45f88bd90d961c245898991168d035e07c80570d1600fc19f80310fd61fa435786b1044a111c3318659098a494425580d70cc6196401f8057067e131401887eb0fd21abc235877d01f21f9c3288c27184a45d43d585eb1842036e2e08bbc81af12ac48a88811106200444d8039006e402c3f587e90fce2f0406b8bc481a70d2c2d080d281af0d2c2d0850905ce034e3b2815f16ca23fa060c0190411015e02b803f018245d48fb80571ab6036c01f40c18182465c6ce40c181a600c40cf80c10cb21df432885eb00ae03e401f87e90fce1f9433180d71ab21704095864110362ea407b87ab0d8e1b246ae8571098a1184209872b242a116458a40d38062067c06086590efa19442f580f90cc60fe41fa8017001e0054069875d098a097c2e0877f0386071207bc7eb0fd21f9c37b40d7808a01a484a803e818319643be86510bd6030433186590996015c07c80d71ab6313c25880630ae202741dd40d78cc6196426580f90fd61fa434180d7187a455c61d40d7896203da060c6630cb2132c07c87eb0fd21f9c1fc83f507de0f9c2e08d9d189612c45ce826e80af03e467080570b821a0c33f80c119c219fc07c80570b8e098401f87e70cc619641fc83ef22ea34540d780d709960a8c193826f0efe2bf206bc0f900ae171c670867f007e45d468a804507f20fd4646800f002a097c06b41c3895635aa095c03f080201141f783e7249a0e2a06bc26119c2015c2dc8031033e1df401f8401008a1fac3f383ef07ce19041c58067001a492c3ae88af0efe22545d6405799c21df401f86590ca2015c2f885eb22ea04ac06b41af81f200fc200804509624a2455b8c528257011407c867f09624a245208c5281af00fc8ba851f0062067c07c80450912225c43f88cd0cfe10343218d750f5629044ec8c5280af33843f587e90cc6196402b84c501ae03de5dd868d1771035e02b8ce101f212ac341867f1a72035666c8d7481a71fac3f483f907ea492c0078015174e2e9412f86971049015e670803f01f2035402b917501a612c433f8c5281ab09843be804507f20fbc1f380d500c615c406b82a281ab198c32c84cb01a7035467082610efa01141f783e701a6035e520838a81ab33843f487e501ae1a345f9405790e600fc01884a71056338413080f90962015c2998931085e0064925884b10aa20dc58b8a9c80af015c341867f0183350466c8da080af03e401f80450182149c2b1844509a2122c44e88a110c21fcc069836300ad030645480c106c6034e40d868d23f50306484915d00af099c366878a809f003c646403fa3d2015c07b803f009e035402b88f901f2196432880c10f4617c406982a90d1204aa0cdc36d04d104ae3f388751b1a34041b685c716fa09a440d88590d8e4662069c7eb0fca48ec069805701aa1a246c640d381f2015c06a803f009e03040d786590ca217c447c87a30fce1a24680836d0b8e) (q (ReplayFast.packedGroup 6 0x1ebc54347f583ce075c0f181e5143e28ec51c8957136628dc1b3836b0f5f1f7c1a585a105ce24cc3bfc9030ecb1eac3b143298efa194c1f281630fb21ccc32d83ed0f8207840f1868b0efe0d9c1b587af065228e40b28a8886531e1439981e703ae078c3f0834b0b421d9447b88ff12064afc5b289330fea1e044dd81650c5218940db8957146228d419482d90dd21d2c50549bb83ce07844b38a8f05b22a1c36f8a528feb079c0f087f502ca259c54784ff150e1b7454047f583ce078c4ab8a8f09fe28dc36e8a308f5f196c1f6877d0f8207840f187f50f5e28ea3fac1650c0a2a2a3c2c1e103c607944dd816513651e063f0834b0b421fd43b2477f83ce07840eb81e303ca29944c78b7d143e273c5bd87df0c0a0d2c2d0876511fe24045b28a8f16f21b745b9862909fe231a135c66507ee1aa4911416383c2078c311865b07da1df43e0826b0efe078453281e302c6287a135c1e103c61e143c0826a8eff07840f1877f007f00fc53548f58e321dea449c337060a0cdc35d87cf15621d3c92991d906b62e5c5c9879d06fe18b447a88930e3619bc2018009080a17b4111865b057609ba47ac35b0b4e0884004866f0e3623d43bd4b978d761f3c19b8b9306fe2ac43a787171126087415d826f0cb612a2449c3370f9e1d3c8ec85a70ef61aec5c9837f1562204c3518893048219bc375826f244e100c200866509ed2e4e19b830895630ddc55883ad06012ce61fb83ed03c6079c59c4b8d823e049c7b34b878c1a06b25c1c60d0ae12e061ba830696e30dcc1834b5b850607b2488cf87023e414a0edcb2b122102160ed81df01092d4e2d791de96a30b0410f4b498d7e1bba5a3c4b50fb1109608b842502311fa636287e8814f029c41b4b4386b61c743bd4b4185e6046a2aac5530aaa09c2598c6bf059209f2595c4430a1a1112445c88b08692ca6251850b09492c9e18d8306838702bc054860903852c7e14484b115812c6e230919c96330e0c34c463f8c7e1f6258bc31f0e5d0b162f28530856b0b1415a826e962b005c58d4b13860e0d3c18448658d822b1a24dc499091a126c43246b98786083435c928a8c8b142c1ce85310c8a14ba588c54913152c3e2eb858304e2342c2964b0d8d7a1292216c3ff08592c2e0079166960b0cbc18c8300960700940704b0188be19cc3594afb847a1aca57cc1e703c60fb4332865b07ee13140578af1053d2bde14681ec95e3079c0f1801501552bbe3e786ea95db0c7c9454aeb85861bba453c535114e46a2573c7ab0a860c3c3894ad58d3a1baa565c3f307da0fdc1f28d510d1234d2561c7690e512b068c38488956f04746164ab58e9e1b5e36b86ae956730b408e8c3095630ddc3cf40f786ae0d3c11040e78c0e18b407b40e581ca001c0734aad86ea09ba553c183154b18340644a9d88d600842204a9b860a0a961d0830885430a841f582a4952f0fc41f4834f0546081254ac05f00b2169428d8270951f0b9c284815e8b230d2c2d08151259e03ea2c6c5910c9a1632523c35105d6085412e4a45844608841828309078a0bac1ab831d04dd28962d585a30885281601385f30be218bc4f2c57f088927863aa874f0afa1dea4eec4a309ae138c1c8829b8c1a17ba14cc299053609ba453c8a7081d052e1d6814a93af111437786f10d76108a4eac7011982488a4e2c027103611142d2847e9373008c559496b8d7a13b425049318476004400f8675178e082c51f892784420f2c1a78030923719ec1054917903611142d2858a922311fc221490f8c161f0247cc00103f2087a46fc51323f2133a2ccc29504f209ec1f385988f3718c43cd87d8915f1b141e583c3172122b631d88a9879e1f6244ac3c90fb121f637588798de621d6177922290e7010431a842d0b4609c2432c0190cf627942518e7f0b5618bc303850d04e1217636287e90ad2211e22084450e3f18b438f48258c7236022ccc015052a166441288470419216e3d5871290ab21e43da48478742211a426c6bf04f1212e362869904f20f14423c2eb04dd20de30b80c8906b184c064482d841a0d5c104424d802209341054825852a00542cc83570419207e298852f0b46163a40dc02708812066008823b0ff1204e01182cf04451fee30782708ff308241d4820a8fe308f4104800104411fae01384448fd301dc25044cd84760882264c4cd0cae13223f3c01116a51f963a787550fb7169c3bd47c9900622223d1c44f08191d9e28881188ec318bc31a85308def01bc16080230d7e1bdc048475d8bc614c23acc27d074609e23a0c2b305f20bd439fc21f000e09e239cc2c304f11cde12390968e631afc37947258f36108a38fc5a503311b1e01386c686f30de413d46c7843e1b1c13e46f98976117413846f7843e1b1e13c83c30d730d4434a46ad84fa1a5413c469b879a18e40ea41d38d7e0b0c34d81d30c8f0f1c0ea41d38d7e0b0c34d864704fa0f340e9469b8c7a18fc37941d380e6074a34cc6c517251a5e26880eb01c51a5617883a304dd1a4e2a1840e8d1b08f435a4667886e13da32fc1e703ca007c008865e8cc707840f183830305197e11d80588cb3079c0f082c101bd19460f381e103ca27744a180b91371191e161827d000e088a322c5a30c8718d413846418f9e1d322fdc6ed0de62b5410f45f98bc6128a2c3c4ab090d15ce1e3863302fe) (ReplayFast.packedGroup 6 0x48c62f46258cd201ac2fc86250c7d19661b9826f0c930cbc182463f8cd201ac2fc827d0d320c0416382970c4518ae0928ec68c530c1c312c30506f60dcc311c32f04dd17e614982b704f117d636291508be70f0c556409580020252189c067062516fe33c86b88b7b01dc425459f87fe21ca2cdc45b0df116563638d848b230d4454b457780462d4212dc679162d096612d83f104b1155e35f8aea8a7f1aec577447188e22c421a9c35302b513fe37b8812899b18b429f44518d8217e220dc01f09990ff633a87f087f701bc32c43dd8cea1a321edc2c30e61028e1c180a287af01cc8b143d58d0e31621e0c40511210ebe01087f6814f0ebc05343bf8b5a2d0a1dec3d50c7d0e5e32f893086f301cc331436b8b6211421b3c5a70aad0d2e28e83fc80c701cc031434387921e6a19ec61508350c563628b9085c719ec73f426b88aa103a11ac3b1037b18443e041bb8d860de20dcc2c31dfd06de07b8304836b17d432585f2835f0ba4169419785b6057a0cac2eb0796085416941938a22046408b800f001a02c401081b083230fb432d87c282e701ac251416d8f9e1e9a0a9c4470d5d053e0378b308293160c298414589da2c3207ec5510a5d0376332865b08060ffc262402d83c2078c0c3802d1976047464740d1826607c2025c6710ed21aba01fc82f033900f635d87a4805b00f40ba802c807b00b40f081e3007a05ac4f5403d82e200b60f081e3028a29940168b79007a0f041df86230dbe2c8a01ec1e3028a287c0f08a65125619941fb802d16f2488c01e80d1073e18140f289cf01fa2dec2d0834b02a6079c4c7803f03ae012c311862b0f96247c49088c7126613fc16c8b730dc22c8a025c1e7131e078453281d70dbe1b745918b7305b218a427f887a807b0fb432d87c1096a1f0a016c1e5028a273c07e8b7b0b420d2c0a9892b03c6287c0f3898f03c229940eb83ed0cb60fdc1738509007a03443e087c301ba012c1cb839b0322065459b8ae925a21c840168aaf03e647ac14f40dd925607944e781e7131e078453281e3078206e40da83bf077a188c2c88b23169e0524015802d148e2aba025c16d0a120b9c43d83dd0326065c02592b701ba06cc0a7416d85ce05b201ec2e70b420d2c1cf803d02db06f40dd81b707ba012c95b836a807b0e7c302850905ce16841a5887b0c9206e40da87fd01ba063c01e40fd82a6051449581e5139e078c50f81e7131e0784532803f0cc20fcc0eb83ed0cb605cc07e8347067a0d0c5578b4f166e09ac0b68b790c46142431582350f861ddc22880d10e662da4302859f035d08d60f289cf03c6287c0f08a6503ae1c0c38e871716ea0344300859b10a9054e0a2892b03c2299401f81e307da199432d83f70fc61f743ef8c0316f2188c068878f07f6488a07ec14507b605cc17181e5139e078c50f81e7131e0784532803f0cc20fcc0eb83ed0cb60fdc1ee921b10d6012c95b8153122621245b483d7155e00b418a8b7506ce1f0c3bd80d10d161a9c11a8b7903d2142436480fd15d201ec15343d7828a0f6c0b982e303ce263c01f826b07ae14245bc43db9256078453281e307820ef4311816d169d05ce0f18145143e078453283ed0cb60e5c1cf8b3702e603421ebc1e5139e078c50f81e7131e0784532866103ae0f7490d92b71226054c5b4845106ce2dd4300859b026e21ec0db814e82a74adc025859f02a50d9e381871501a218143da42e383ce263c17182e7155e09ac5bc4329968e1dda0b9c7170f8505b6330865307e60f943a38779168e26020b1c6c30f49054e017850702a6063c07e414582d205120a8c20f067505263c788a2828b07840f1816f13e903d6184874b0a6100fe32981e307da196c1f2877d0f82058c3ec81730e8e1d1401f80f506da1e140a2816501a2248c51a8a17029205420a2c1e10cb60fb43be87c1124a2a2c52d8a85028a054666587ab06021afc671871b0cdd03d60f081e50cb60fb43be87c103ce075c0f1866507ee29944c78b7d143e273c5bb8b4f0fbe18141cf81490b2a189419e83bd0f56338c3b4922316f20b9c284887a807f1df432983e50fb21ccc32d83ed0f8207840eb81e50b7a17142df816d07ae00fc3ef80f502ce0f6c52b8a630b2a22fc45b857681eb1f7c0f081e703ae078c4f5894d142a28740a0833d077a16542bb88b9116a1ec4413893510ee03d40a8416d83c2078c0b6417382c6196c1f6877d0f8207840f1832906ce05b60b9816d0f0627da1b3c77d0ca60f943ec873303ce078c3bf83670ec60f6c0b3894d0a1213fc51086dd14351d8e1eb85a10696196c1f6877d0f8200fc3ef85bf0b7a079c0eb81e30cca0fdc3c088c70d16240491187630f5a21ec3b28167129a0b9c510476583ce07844af82e714cd0d9e32d83ed0efa1f0401f83d70ca60f943ec87330eca0d9a3bfc1e103c629a40b38a22807f07840f1803e8ecb079c0f183db02ce0efc4a68a0d0a121b7c51043db83ce07844af850909fe299c36e8a6087af07840f181e51356059c4da436787ae0f6c2df85bd03ae168446389010ec90ca63be865307ca058c3ec87330cb60fb43e081e703c2075c33283f703ca0ca491187f506ce29944c78b7d139e2dec5bc87df073e0d2c2d082e70efe1ff44138933037206d41b5c0dd031e053a1b3c1e703c2075c1b3836b0f0a05945448a8b12ce))) (q (ReplayFast.packedGroup 6 0x2bc4a6800f048e04343b084250a6200ec2118ad500bd1096335866906861bac34e84251d26056a3b0c76109ed259e20384a7073a2e54262822512af197437d851314d925363348119038e193c28887d90dd519160c88645126b3c4c34289131e5919160c886450b751c5638a8f150cfe3c4238ac6850d023caa322c925080e19f449a806b0cd20c1c182832d12260ccc10d892b12620a4c38a826f0cd21bf437786ed06861914251429386e609e4149826e9267129c2088889110a46ac465871312661eac7574935860e0c141968913066624ac498894d126a1c561bb8715094e104444488852356232c499c93324852536489892b060a0ccc196830706e624d65fc826e92672b9c1428f0292633a8c3428eac9257320c3428c6c924b3b6434289131dc116ee0c885bb0dee1f7c79280271d4e249478c830f22c212ac4448b9523560894921821f05861cc2492cc77004e19a403588468b7706442dd8f0f0d0a244c79345bb8b760642491c7cf0e9d16ee2dd868512262122490c2c3043d247e123805e908f139425288470941244e19b830492073b2c0918eb492033b7c29a8edc918f14440564877889e103a411c5d102e51fde2dd8f0e8feb048474b47df97c23b72388c7570e211a36303860f09450646346819110aa1a1c32c448589561212363cec502463b4a346c1910fea21dc41188c70d1a1fdc3438eb51dd2319c33f8eed09564584441889b02463b2c3ef857f060e1fc448e837d0fb21b1a3fbcef11e3e4584441888922ba46ac3fb8f011d8a048c3f88ed28d1b23fc343868d1dd523fe4248f26918f3b9c3438f1490ef208c203866900d6216c43b8533116a13941a484a50cfa23dc43d843f0c5a231c45b487b8cd221ea47bcc7f0a86315a463c271117f15e429648b7916e22e63148f24916f14d42a18ea6916b3c4c2a18ea2915714cc334885b00d6319c7778ee70a6a13947758349094a14b42eb88aa912319a442d840719063cb478a88910a6a139479383490afe22ae2bc827090ef208c0c884070ade21dc2b18687112319a442d806b19063c542728349094a10fc33e887b88ce1a7413886310dd521de2b7887b0d0e19a442d806b19063cb478a84e5069212942eb85e304e221dc797487b80d619a4293c6871e2a3c9c27284a5094216e425389050a4d15be334885b00d6101c7788c671dce13941a484a5094219f42538411110a3ad4455887b0ac615bc21f8eeb08ce175c138487b8b723bbc63385271dd6175c2f182711de621de3dd85791a161eac5eb48238322208a439c6890cb121ae4439185186d216e03584d90972128242acf2d0a863ab232cc6591ddd208e344882290970e141834849824a3b12411c6851de11fd60c887e39daa1a1c77046c98a863a6a331c62d0b1d11462f184510c8a12921e0c5ad0a5906ee3038270832306ec1e081910fea1b2441185330fc6150c33147e39d461f8c75348238d92208c3e58827105f12ac8b088831112457444d91ab0fee3bdc77d858317fd209e75e87fd823a3a92364c6c90ffa208e7778f1d1dfe4584441888922ba46ac3fb47fd8f961ec48b08883111245748d587f7024a3ada3fbc28504ca08440f647f59db63b645f08edd0fab160c119c2330fa91f76010846b08851f5625591611106226c5ff419183760f0433480690bf2064429986c90fba198e78987e31e4918a60928ec2832319a403485f90faa064463f862883231fd433480690bf206443f886630cd212ac8b087ab11062214462890911961b54386827f0eae09ec1b1878b0f12171c3e28ed122e63b3a3facaa90fe30e0c18341918cd201a42fc81908abf111c2358045044e36fa2aec55f0caa15723f1c5830a591f7e29685310c0e16e42ed848509a210fc685846304e11eb6255917b0cd216e42e085c31dc63b243e783890f4d06ee3d683c10f5e1a240dd47dd8a86315c31447d58cd201a42fc8c710c5106ee0dd86590f973b941428ee90956458436388830f9e231477987ab0da906ee77481bb0cb3150c74e41bb8cd201a42fc84ab22c2220c46286591de606460dd81908cb301a463386690f561b5413f827b07ce19623dac88722c11ec60928ebc8d8f19a47728ee9050a4584441915d1136099436385868f5f1a2476a4623919620fa0c8c7cf0cd20e1431181910f3d188e8ea8385058e188c18047ad8d123bba3cdc4ab1d791e1629a8ee91de61e062e0917c8eff10445ca8889044e46ac8af8dbc8ecb3c4c63f86b91e491d8e334826d09ca128454e84a708222e5444282271196216c6e2426d8cd23c5c3d5826c8e630a1477d46f9850a469441142978f9e1be2136c71311d6239c4768887118a24248d5841104da1b2c0f841bb852e06ea363c4d105521bca312c4bf04e10f0631286c70dee1a241828307066a1cc41e0838b07d60fb438a82d3097e1d8c75d81231d9d1d8e035866909ca1ae425286f30faa17ba398c7cf123a1be4768871d82463afa1e0c3c10e2f3afc08e8ea68df301ac37c471587d60e8c1d2819380d619ac33481730942064c05746f98bc6114425f88648def04840928e968d9314d429b8eaa8d8f3ad43468eeb060a0f040918eca8d7301ac33484e50b0610fc2508349094a144c58743c180d619a42f283c1165214c4274869b0af60c4a346c1251d69198e64386288c4b18941bc863f98b6) (q (ReplayFast.packedGroup 6 0x2864398571080e19f418586690aba22dc448832107e60d5c1ad834f06120e141c187bd0f0a1a1c47f857d0b0a1d3c050843b0d6e1b7c13c827f03e221044438aa922c23c62050c1b50cd619a4006800f083a09c4050827908d2110422380451552089c6e040a18142029430d47859dde1e14775489186e60ea413d45278a4e22ac34388908a4f19a4293856e90e721cc3348321069e0c241c2838309ca215625284a10c5a18242f747ad89c61892314c0a9166602c22b8ced51dba240476d86870f5906461d4829e821b00ec086819087770d6c3bd41b994ba1222086c1b900d204320dcc931021b101c31481b90a6614b429788b5021a1a1442a410d8cfa18b42bd833706120e8419083f107e609141ad80f7053e08743a78001077604343e7857104e2144c28d92350be124c62038a1f0cf91ce6751811d1d7509b60f181e7015106e6185866904da1ce4136830b0cd224c476f8f1d22c222248d581f104fe0a1477f81b9233523763348edb1dc23acc2558411110a048c4658ec90e261eac77187cf11b924c6518800701ee24c41908337054928c6518889312631a14498811d1d8928c6185826d0d0a28c4203867d143e28dc3dac7ab01aa1c4c77c87b511d528de763811d1d5d27de1d583a913ee28da50fc669084a287a52bc32d043928c676d8ee10956224c2088ee3144322143d588cb0e2509b6314830b0cd201ac5188a211e2631b413640d5850a0352529c4e90fb1288634284070cfa18a45108f2d066e0c241d08321048a03dc10e8001058615c2510c685146201ac31484070cd228842b8800101ee0c841f583ed07560ea41d0845103260c242538337082224c47978a3b910a232c573457180d619ac334800d1672007c2288a3b0cae2ca42f28570947701ac51b832107c20fc41968759061212fc1c585e5147314bc51a8530946f0fac1d583a9023202a251ac5a30ac128c60358629061619a476f8c631db2114477187ab0e26239c484866900d6318c2288ee31dbe1a14770833706120d8c14b85b9094a128c297853109d2168c3124629916e18a245cc245043918a645c830b0cd218a439cced91e1a458444491ab03e209fc1428ef700d21ce2314c8b906161f7c33486291d7e3c648b088892356048c0f88ed104fe1cc403387388c5318a434281251d7a3b148b083371126220c1848ec712120d8c2e082968f5b1eb47704933866e087245cc8b912661fda511c2bb043924ce4998685112623fa06ac7ab01a924ce3ef8a2100d60c2c334868514460c841f880f70002007c42d89330eb1288e1d08309066e3c9c09089309443101c33e8873143f0c84122832d143b0b0c10e487386e60ea434c4191832221cc45a482f870a09ea3e5c1f10f5f1b542fac8c510790a5e3d5878a832300ec0c8851f06160a5c76c8ee71e2617d47868ed91e2619a48b086871112221478a91ab119620bc0f8871300d209fc3d5827b070a3c5a2facc6d061619a4035826d88a23c5c3d5826d0e263bdc47685bb850a498214bc03b052e1ebc18585bb0d1219a477491610d0a22244428ef12356232c3e581f10e2601a413f87ab04f60e147794297832200ec18587af0d123bbc3428ef1052e3bcc3d5871311d6239c4768887121246ac20881f1094e09fc14285f51dc90ade15b826e9437286c77386831e21286e34486811dd9285e1428ee48e2f0f2c01845bb9dde1a2478941918dee1c5a01dc1910b7600ea50aceab023a3b0a506c433090d27ae39882850a6a3bfa48fc5351e5916ee2dd88b713d6247a0d4c1a90c2e1d6614f8d6c8b7727ac45b840711ee14cc296852f0cfa0c1c182832d0b760d9c32a85a50eb1282e1e9874e93ef02c428b80a893eb0f0c13749eb91ee19a403589eb004e211a312c4b90c49279627189e48ae301ac25c84a10a2202ac2b880ac93d7244c42a868511691b263648ede939f0f0c1e28d8493770e940d649ab8af228942964643894a2ca432149898c9619342b049358cae19742b0479d8f9e1e720e7c633039d013e00f804e8eb31d6412086fd0d6d1d661e1826f0be60ddc3ac43bb803e0eea331c3d103a916ee4898663131100ee0c8803b0b7624d448f492b8c1e18242954469886e11a248fc4070cfa19140138305065a247c492839d0d4a13142858440923f101c4d989b5060a0c1c1e1832d123e2a74495491f880e26cc4da89ab00060c14196815b060e0f0c0138437123e24aa4dac52d0a62181c2b049ab8cd6009c006800f060a0c1c1e1832d125724ac32d8665135526ce2bc846717c524d60138407126a12e41ce89ab0a5a28942b049ab8afe15e4138898f98b6255e08e8c56926b01ac33483b69257009c20e8bf9023209bc13983a3015d1916013858317c61fac35086a50e9a1ba410f42f39d360474759421784fe4982086c2170dbe1ada01dc191126a19140c885bb080e19f4086803a8527071c35b410d803e00040038669060e0c14196891313120f0c10d821912560a4c492810d123a0ddc2e6826f035a0bca492c39d12ae1312086c3c3021a0fac1c5817d05e702c417980aa807700ec492494d8df6144c35b47618c161eea3acc5f10c9a18b48e4442585861d6201dc4070cfa0c1c1828913125624c4187803a821b17cc139826f074602bc08c86570c9e17c201dc333065a19a45fc85f304e609bc1bb83a312ce) (ReplayFast.packedGroup 6 0x1f7202ac92d09e60b3c40989b900aa1ae421e4055925a13cc1678813137210f402a84408f5b12943d684a290f30f2c1694873894a1284246881b0e3e1faa435c4670afa110a413c4b122d62cd4244477b86aa1dea411c3c703a11c0629f84bf0dfe1c023f1c80d10811f7e14482668f93423c33c90fc8f6b3ec433c8f668f373a3433c8e668f0b2f54044477f8c7a07423b3c4b3051a02223b2c28922d11d8e16785fa8eb30a0c5218b5a8acb12cc2b24731851a39aa36fc5e909491b263d487ca8d8f0a1452c46b985ee1892054c0ff01511a96334887c8cb311346ff46458cd20b3c45e89b88c4b087c111835104bd0a1e02d828700b1186e2fa86d28b7721040f845b7889e1a4a2d9c5a902b115c63448681211115be0c980588abf3284441452785da09ba01cc22f029a115413587c9007112fe33484b98f9e21e429f44a987a20742234c67f0d0642848418293866e204a10bc32d044506a616182228327055c0ad85b300b904362d1855880c702a40568617035900ee01d810d00c6009c07b82171356101c33e829307d60eac1d481930a6614b42548583076e1ddc0d482250d4a206c26885330a5e16e418586c903de21048c2848b104d06a649281a9015d064e0c98216881318bc7424193880e0a4c1d483ab07da0fac33e802701ee26ac1858645136a15fc1db819305e610744b38119015d064e31281928527009c07b8320842f0c2c3ef8217052601a420485bb13d612ac0f88841110e46142068487088e134440d440986161f7c10b829300ce01a425c43b7804e2a74123909704420d9c2344293880e19f410b87df004e03dc1858669076e22dc19083eb07560ea41d0889105262f8c59584470232070c0578189094e15c4204429387420c24334889107520eac1f588b7076e0c2c45a83670a4e0a4c25386a5015e1d9c40d4217804e03dc334806b06420fb44234063821a018c01d40a19a3a3c8a031c0a100c614cc2968583097e019c10b8658897f028403185330a5a160c25487e3076e0c2c32c86871b863c7c11381ef10d62102254c52d0af215fc29786690b96071c1f683f30641071e035862504e2135c2504063814212fc25484070cfa0c2c031800700ce01a40e387dd0b6d071e2c181c7042f1a1c36341c79dde3ba47728ef10f6a02cc7794063814212fc25484070cfa0c2c1db80630d0e186c2c1856f0abe071c21f8443094e0004439821707e20c822b7c56f0141186e78f8dc30956089c5ca456f8cd22244190835b069e0c241c1916f0d8d018e05083b7097e12a41858eef1dd212ac8b081c7111222148d588cb03e21c4c13f87ab1de6018c48144a986163b5476f86871dc2160c29685310c0e12a446e44bf81420c2c03584bf076e01ac28f84070cfa10c4334856f0d0e139425284a10bc6129c30d8763038d186e3b28f2c8adf10c463386b90add12fe76a8c630d0e1ae477043b78cd62b4a050c30b0142019c0358069116e1f7c1db84be8b6f157c22143b7880e19f4050806700d622dc3ef800700060c2c23585b7044a017402f810b06b20eda2afc447038e103c44491ab03e2285c255855e897f12fc0e345bb9e3a14d478c44b98a4e1e6c09284b88b6f2e5425fcaa9097312ac78c43b7814201a40358067000e000c203867d061622dc19083df07560eb41d483a105a60c241db82550972071c25380af023206a41b38b2a89733a6c08f8ec8876f101c33e86690fba11ac54e804d09a21f7c02f82250d3e07bc37688410e96108c8c288ff0f4a1a1c2dc848b1dd1085e14f88c70eb1071e208877f111216ec77241a9838e046423186b68143101c33e80a10616157445b8217076e0f841f883e907e60d641ad834f053e0c243a984b90352494c3c286871e5a3b843da8f2e8353101c33e87dd116e06a40008443088e1f7c30d840e89730a7c3ee84b9097e000422184451656119c27181d50626174c13844bf8cd619a4006862902fa129425192030b6e1eb225cc29f0fba19a41c581a90002110c2228b2b08ce138c3d6882304e10ede45b84070cfa1f74185832107d60fb41d583ad07520e844398443088a2cac2338119015e1eb436f87de842f101c33e80a10fba0c2c334889106420fc41f9835b069e0c243a983850706085c3c2868711fd085e45b86690fbe085c0008846842f19a41db84a7097212fc2088119035a222410b80a8876f277425040d585ea0bec05640a1880e02841db8af90cfa0c2c45b87df115622d419083f106ae0d6c1a7829f24a61e1406a86870e6223fc207857d0b0a1d3c22386b70df61b741388441153a06940008628916b0eac1d083090d36060a455c3b7014222ac1f083f107d20d6c1a7829f06120e2c45a8001004206a631489bb0cae06a245ac92311fe1a1c77480791dc922ae3ef88b70142101c33e830b0cd60c841f583ab07520e84184836710e6003400782550527149c30d84a7081e02bc223829290e7000401089f68dbf19ac334800d083a003c08c80af0386129c3d2877f0f09149e30d8410876f1f7c050830b0cd222dc36f832107c20d6c1a783090a4e494c06a87310822129c1db4731911246ac0f881210e6103567558e9f01aa3aba293c4310ac60e2c49185268dbf0c2c1f583ab07520e840c98309094e1a6c20881830c3722248d581f10ae32aa439840a58cd20dec18483cb04f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30f461d8abd182e0fb41fb82a3002a2bb40f2800703ce01646248c3d187609fc33086650cb619a433d8675040215840ed847f24460c1418384410dda0d8c268874b0e4a14bc6268c390956478a626cd4d00f235ca624cc3d1946047c6814c3b8ca60fb432d83e5187530f62008c171892335c6658c3d188131262008c491897047464b4c499882305c61e8c47823a328a620c3ed07ee0a8c0338af8987b09fc0f381e103c60fb41fb80190cf61f341518067015630140c184a70b720d8c5604b0383ce07842798b0298770e2c2f8802c9873355c0938cf6986b305c1f683f70cde0a8c33d8af89867194c32d85ed070e17aa617c65303c2078c32d818503060e242f54c2b830a309a421d2430a86210a613c0dd1916048c6474c258246047c6454c238cca350a609c1251891140e201850281bb047408f8cba8127305c049840715f2304c06e86610cb63084611852f238e1582602c02d0cc2194c0f083ed0cca0f946024c23880e2be41f683e50bca178c1c58307040219ba554c027155130866108c1f1915308660f812119b5307e092811d1951304e330865303c20fb433283e509261b046094c1787da0fdc14f4c1583ce078401182cf01bd304e0168c0586260e2a601d1a316d50a1e0f381e5050d2d3620091e484d709ac0ee8b4c951319d45444503803a140a600c3c907152ffe307855a97ef0c5c1824bf38cae11f25f8c6730d692fb631a858a87a32efc11183d104dd2fae18f86790e592d1e256917a878f0f1c5a3415b9752056a5f4c0190d1a1a5410642a5866e0a944894be78bca14ba5f0c5310a5e168c31a858e97b3087410f8337004e163a3dec7bd0f8617346194bd58b1e26d25e2c001043208123edc77912260efc18f87db0a591de63bc854107812f06111801f04bd2efe11082eb04452ef611f82b9212d2eee01382bb043e0be44eb4bb9874e2ede3de890f11761f025d7c6ed09de1f625d6c35906092ea62d485af0a592e9e3a78b67174b169c1dd4b9d85ee046a5cdc50d008210dc23c847d0cee004c4d14b978cea495a5cac5a30c2209c2533c06700d617c22e1c5c320c6299c88f45c38b8644bc2e390648b87170c2e0906c927f24f449d8263127d149e1e5852697270f0c19d4b918cf608225bec2ed0de1186630c87c2968714745a145bf863e16fa5bdc2f11c212de61d580c896430eac41a49f5869e27d2417c2b916411c5e1a7882f0e2e47525b8c66900d222445b84b77860a0c1c1a88272926324c41324b758ce611b435944778c0e18c413842c78576090410e41118222094c23b8060856f0b1c15b45c596ea2ddc2e185c522252dde88d85c722192dd6830905b0b82416251ac6bf0e821bb215fc6c500ee0dec15f827c923728d4297468d8032246a321c68d0c85126e246849b1d0a278a246c609091a17c2324c3170c912dce30485f096d30c7c33c82068e7f0acc39f4b67866e1d52472c30911ca0c1a436cb6510d92d6e4d185ee96a316342c585a508812d3e0c18b47879a0c2239fc2370e7d1dfe06f877f01c52a2e30981ac8e7f0a4439f8669151509d61c1807304e92d0e17d811696730dec1c287d88e7f0a44159873e966f000418f83050b7f16fc1834b358a5a000433b8b0e96670f2c177826e966308f433a820b00021b6c5e34b2f847a1b6c10e439189de2cba065c0ab0a22032c1c846438b46190a3cec6bb0f392ca630385a30c5a09c2587cb0f242d2c8e2568488962f2ca491f84a496230d3c1aa8728961f10bc38f852e95eb18c429847fba42e10ac2d187fa95df118c66086ae95d70c8c10941c780ce071a536c01514d911a63408468812301bc0484819803e20622ccc0690b3111463608450925319d44944ac38ce22b0a534c67114d1285e0118a16920310148f548fd804a2402212c6bf084920be361882e832f13f40cb45f980d217e242dc01311f91b7e03a86de89ff1af442d43fb89fe008c1fd47ad8806009428141c7838e177c3d6419988ce06623c7c6710f1d071e3d685d3038d2ba620192a495ab10048c14ad380d6211a558c027142e26e4557c2f913a92ab621185fa955313942204a9789ca1112545c20711f20822493c675124d0246361809095130944543c011041524a60028009124d15de2dc8b0c8703100c93842c189ce24a2048c3fb058202442bb82790702091434a46df8d821b7a542c23d04412a062d1875294db082c1068239053129ae430883e94d31da43934a678b8a449a532c5c30915298e17b811894c3146c23f461b8c3607b252dc88911422d9a52cc76914861ca42acc6110ab11dbe233876f0d5d1e3e3b4874d0f1e1ca2364c30b0d91206632f88188b2b0b0c35f859494871da43964a3f852a083251bc7690e9908d639682350e51206640c90db047628fc110820b05d20f2c07b826e946313cc54e4927978e08f410589270411287e07b80308b331afc2cc4a1789e60b3c4eb881293d71cbc393835b0a81211e35e884693bb427433a91289377410433a907a921b111c48649678d4a12fc6264931a3861b4a492c8b30d8d248e142826488a7114c2c34903844a2bd2459c4ab19c920ce41988b289e313c426f827092031614278844491ff44ac338912891bb17443db48c79dd21a0c78d48bd851a22d6259818f0f0a1042455c7210f3d1ae62af841087630ec43cf43b7876e) (q (ReplayFast.packedGroup 6 0x120461d8287005a0614003820118b60d8c6768ccb0126338c56091e304ce170426884d310b2336c66988870a5e11042998551088e102c667428781ba120461d8ccb02d2194c0f381e103c6196c0f285b90912225c45088050fe60fb40c189e90006001c5338c5b18620fcc141826515b2021c60780d701760a1c5248a4b199e216c0d843f381260fcc67143ed987605a4665836303020fb413347ef85060fce65f8679167d0fb60f381e30cca0a240e18c3081bb0de4613409387e6079c0f183ed0e061fbc06e8c3101262634190409381ba30c438187ef1316024c0338c2693170fcc1f68b548127079c0f1809304da262c66740dd81ba316c613820113d216e41b183791842332c4fe8b1f19ad1efe4f6807d149103766138c210e060fb406e807b03ce199432d8997035e335c67687bf099612c43d5899c8cbf265c61040dd81da303c3f787030cc20fcc0f383ed0cb60794190865f198a03742b0885b0d12334a4cbc1e103c6265a06ec0ed181e0fcc1f681e707ee0f940f280dd10b6068466986811711037664580dd199e150c03d81e30cca196c0f28cd7098e12b4515812913a11fbe3f78ccf1426272c2598c3093971fbc5098a27141e333c381866103c6196c0f2806b1916158450189ca944f333c2558cd69427283c3f787030cc2199432d8a27191615842628a12939732fc18789ca94e30de465d4a278e06198432d87ef0ac2037664580dd17ce3082509c1e303ca2cec515813513a1283e3f78ccf0a86322a501c1e703c600544c680928f971eac3e549e983c2078c4f449fd8bca08023f7c9fd184e30c4183836319160fb41fb837919961fbc65f867b00320a8c10647efa4160a0c3f749fd9916079c0f185fd002e03744f7c37902d248324e5ca130252272a4f4c06d0305265e2f280750309262e2fe8168930b04746054979824633ea4bbc385029d25c61c2830892ab30b40768c5692a31afc5c54949844e07ba392c001242d08060f081e30401194610682050cea09721b7c95512f2020c4cb40bd83ce07840f180bd06de194456e807d141d194605b80bb14e1024e0f381e304da024c055413993fa26a409c8a028aeb194c32d807315d217c2210c4210a5d12fe22f898a897301d40c1405780ae281a110cb1f0dcd07f625882ad17b507de28f8c20817b079c0f081f703fa0884041895b017a25c2110c1e703c2078c4a480bd128907f60f081e3010202e403f89e683ef07d403f898483eb079c0f18977010625420b4cc1702d207d44dc8c1503ee27a20fac1fd02d207d460b86610ca60fcc33284f7044212fc25c85750012194419b87db0cde244c3a9874f03e61b945ec44bf844207f4329866509ee07d41f6865b07ee19a43358c35054612fc3924575844207f4329866509ee07d425c8c3b0aea305c4f4800d00323102328cc3b0ca607840f1865b0bd627a40c245758ca607840f1865b001610142f581848973199435d84b8844305a40fa8c17047a15d419b82208aeb15d460b867503fa05a40fa827f03ce07840f183ed07ee001c000800904361f3461d8183030a19bc1b185b9165e1b941518afb16ce02ac2238563094e05ac5608c6b09122b0444c8d51111a134c21a4575982e05a411e893303e907f60b4802703ea305c19b81fd04410f660d78c2683eb07d41f683f707b205a460a81f4840301b40c241f5984219440b48575004e100460b83ed07ee07d415189ef002a0c1c100800c93df05a40138221043e0aa460b865f0cc2199432d836313de0bfc61d868d157a289c33a8561138a14bc26885b914ff04741f983ed07ee0f9465191b3193107d60b48575004e10040fa8c168ca305a42ba80270802305c64580dd0ca227bc0fac1f503ee27a400649ef82d2305c11082ff0d1a3102328c1e103c60c1c0c18201840227a22bac63f0ca229fc2ba89ee8ca3194453fc68519d1194660b866102d2194c2c7866509ee197c0f089570ca22b2c269813d14fd2b2e60e814d1945284611e821c93d3002c4f449ef823a32d24f4c9e90cdd06be1c385e7005905a60b481af13d3194c1f6865b07ee1aec151872594ce30120d7cc1702d2002c00387250ca60fb433283f707ca19bc1518675071a488c0d7896389ee1bba31fccd30bdb047464f416982d617b40b4863f0dcf312c665463f83c2078c0c183630c7d05a60b4800918761aec61a463f8b72305c13f83ed07ee2c0c56045ed83c2078c615416982d2079c0f081e301be03843738c2b0ca6196c4b1863f0bd9258e0f081e3030630cc31fc405186905a60b4816b988e335a0b4cc1707da0fdc5818c170e4a0f940d786530cca13dc565816904fe05ac2dc8ac106c618fc49ec1e103c6060a0b5c1e103c6061431f416984fe079c0f081e502d2134c69d82ad02d6257449e813d19a505ae5b58859230a0ab426981e103c602e44f4816b0912129c03f8af1188505ae2dc81e103c605ac0c28cfe82d309fc0f081e312c626144f791e3045a0d8c156816915d927be1f683f7160526160f081e3142202dc4f7496384fe079c0f081e307da0fdc4c2896312a20ab457c8b03894e2bc41514af983c2078c8f1836302ca2bb60c18cf295972b2c392c3ed07ee0a8c392806516051c9660b83ed07ee0a8c61e8c3b0e4a2d1457c4725987a30ec60b872503ee2af2109c853108a084a392c3e5035e) (ReplayFast.packedGroup 6 0x1004007820104a24a7423541698ce610ac260816888d711ac010805c89f3413c09390e68937126c29644f18a1a146429f44cd8ba204fa263c309060a273c1d0813c805b00b42df44a5805a2cda24dc02d161d11de0168a1e88a300b429342b7805a0ada205c02d0ff50fde0168b9487db00b459943e5805a190a1ecc02d162d0f460168b34873700b45cd4379805a1c5a1b7c02d09350d1e0168476864f00b45944325805a27d2189c02d17d10c4601683d0833300b40cc41c7805a071a170c02d12510b7e0168a6c85bb00b449342b5805a165214cc02d0b310a1e0168872850300b42784271805a1142137c02d10f509b60168ad284c700b44234221805a15520fbc02d053107d601685f283cf00b454a41e5805a0ad20f1c02d0e3d07860168a4483af00b435641c1805a16f20dfc02d0d2906ee016859e835f00b42cd419f805a2172018c02d006105ae016832682d300b41924147805a0c420a2c02d05c101060168040811f00b40474143805a0b7a0a0c02d050104fe0168270827b00b413740f99bea0c1a06ec02d0c0e09c423b862f0eaa1d3421f83550d4223d206dc02d088a18bc595852d135606ea06cc02d01ae12842528413165210fa05ec02d01ae2f2c8e580070179035e22d84b70942001c22040bd96521292049c071028900b60f181e701ae309c01680170bfa27ba03fc7e315b100b66108c27005a199432d8997099500b606e809303ea255c559802d03ea309c330865303ce07840f180bd132e162406c80db027e29d44f9807f12c9036e0f381e103c607941f640d983ce079406c80db1286078c0f289b100fe274a06cc13d012502f604986610ca6079c0eb81e30cca0fdc1f2816909ee05ac0a380bd038206fc05c82d301f205040a1858f0e66067c4ba894712e613e430187490e9625f406c87e10b422864313419f8e66050c0b5809301f205040f381d703c6067c4a78987073608543a4874b12da266c4cf834705ba1f84900419f83ce078c04183371295050e049816b01f2050c0f381e306dd00b60498ab703ca035c0f3885b01262614218802d0b7208840b4816b035e024c076813d01f3079c0f286e7033e03e20d7c1e501ae079c42d81f51852301c0fb81af18ed08861438c26835f309c04981e703ca265c0b48c57029a06ba0fac3f302d2024c0f381e5023a30b40b5813d035d051e0f1857503ea020403f8a00827f04fc04940db828e024a060c67b018100b606d802d07b230820c0c58301dd00b604984c70bda037461386610ca60784332840b19460604016831306c60884616418181ae102c0f281e710b6302c64b8169184e0fdc1f2826d12aa1334001818104c60b4c1848337196a0de433f8cae84c7024c0f381e103ca24fc09e895f12ba098c4ad44cd82d209b46168ca3184e24f41b1822084db035c329865b002e299c13644c7984e024c0f381e100da27a41b1863f004a038406f84d10552037453f437981ae2f7426684be850f01d414340d781b6035a100c011172d035e61180d6835f1b9c07c807f033f020c49d40f983ce078c0f286e71352020449b40d78126035c4bc80f901ae024c0d7820081af036c61380d701f2067c0b481af03ce078c0578c130125067e0f081e300e6067c61740d7984a03e404980d7023a0de20b5c4c702d51b9e0f181e50dce26b21bcc09303c2078c647806d033e307a06bcc25131e102c6478379194605a406b8c968dcf079c0f289c100fa2502263c1e703c2078c26389ed00fa2582263c1e703c2078c0418081128903e661380f906f21b9a1f9c07112d50fb64db893900fe269a07cc0f90fd908060928d6882d7079c0f081e31492279c03f895a81f30fb41f980db098e05ac1308c3b02d212b410080f90ae908060f381e109a2263c10080e50b720aa48d88b228aeb079c0f1899315e601f451440f989a203e2263c0db07e6024c1308169023a328c06bc1e103c612b406b43f3812609840f381e3023a036c0b480af18590fb604986530cb60d8c01683f314ce2adc1b1802d07da0c1c1f98003000e15d4613899713d216e437384c70fda05a40b584ad0f7e318c18f88f722f51efe0f081e301af1fbc3df87ef0126078c0f2813d01ae01f44d647ef8126079c0f081e512c204f44a047ed8126047464d44c786c600b42dc83ed07e6000c329865b14ce001c2ba8c27132e1b9c18384c7187e359414187ed096212223f6c30b0cbf1fb444b44c78ca6196c533830b1566265c2dc8093050607c442091851646311a25cc2c30629102e08e809287e70d8c0f081e30306309a1f6c02d0ca607840f1865b0bde12e42f5428783c2078c0c241678a6645ea049c0931916047c53840938126129c06d816919ae079c0f180af096230c20b2c2c31099024e0498cd701b7197c61340938126338c0f381e3090203740b4828701b602bc35d86650cb628b426240db850e0374665848102d2079c0f081e307da036c1f98a4913fe059407282a904ca21648c284890b72059c0168387197505961f6848101ba05a406d83f303c627fc0f08a49199613448f1836302ca27a465d43f38cca196c26540db87da0a1c24080dd02d2332c0498ce303ce0784332865b18b61aec51684c701b50fb661880dd0512332a143c48101ba05a4665809319c607840f18c3b050e3014618818500061fbc0f081e301ba))) (q (ReplayFast.packedGroup 6 0x2b6c33d8bcf105611840108011001a454c046882d1b32016a4abc95715da3f924abcadb15e61a047f582010cea09fc3e684ab1fe2255c46886d50f560c7c7f64af395122bc63408fea95db2b6c01088fb15d33ef408f8f3495bb04f40fb824904092b6e2028fe902423cd2569c8f3096203b444b880517a12b2e0128440921f193c35e890e958316dc8da921086bb0d740ab4ab7804e087a47bc5e500ea127c27184d70a5e14c44b585a30c2604fa3b7c45f0ce61abc3b7876b0b5a23da2ccc45f0b3112a607084a901c52ace00185558cee1552556c28d15b5277e113822f1eed14e629c85351e7126863268655231100be5cf89df005e268254acbc104ad2a0624e84a100ea17ba487c4e910f91a566ea86951b911e563ca890e94ff006416e4a758c9e19742c44169802e05a2538c4b7027d012e3b4866900961ad4536c2f904a9299e24e83270889292e1828a4981ee0c2206bc4d701ad088e57f8ea917d503de5df822301ee1fba522c07104e128a6298852f144f15fc50fc54d027d28664c98304942702ac5c180ac941f1af454b8007087e16d425046ad8f2a1ab2506c551002e19dc24d499f803212fa248c52d0afe14bc00389ab0922172c22d813e8b3319cc22184410b3219cc4cf4a0388862fb422044218cee15442138421242d072622784350916158c2dc81c9081d28062ed87fa89bb13bc26e49ef8ff20a8a4bcc6bb0a7e1bcc177887884270ab410991bc8dcb18b42f845ed866e1d4a2e2c06517f913e609e81f7049608221ecc33b046e04f212ec3e3066609721e9c7c513960aa41e9897906c60b0c37486e5057604f43f7837506ee0e8c3f385c5066e21ec10a842305c21f642988b69018208143f5864b0c9a000c1ec84f88b8b272c4bc82bb0fde0c1227cc4f90b8a17b24e8d0e3024a3fca2f6c5ed024e27ba2f6c5ed20a117161348859110e27442e2873c93a327443408fb893a3048408f907889f3170c27c873d13a127f67ce89f5823a40424f9cf4f023a3f024f7c1231ff127a609281211e6101e683b807920dd25e61e989cb05761a4e593813c8bdb04947df45c58b8a17b42f9c127023e048c79f45ed8bda25e420786930be5279e7e189d3823a3d424e8d1370cfe44d24e5c32d17ed270618b8030937f1974902405d848e0172248c007000610a42488440936f00044d8c58301b526b62228b2b0c5e181c512813e8743160c4da432587420c924d4c62f0a1604fa2d8c5b10eed267e31a840a933b19cc00987dd034220ac54e85a30c1e18d42cc813e8287117c3398583088610fc00084bf028614c24cdc7691486184439442e18cea0b84337499780d609c24c9c3c3041a082c1a881be927716b454045af8b5a190202ed097003e0ffc23a801300a6017428b8839018a023449d435382b616bc1a98bac931f12cc14486d4931b0e1434cc3070d320c221d2c52f0a5a172c2bd813e858b179425e84b7097601d42a4813f074a18e416243a5831606141d28836931712cc3d1498785d609541f082d2915f0a0c132419f89ca067a21ec4f3087a0d2c4eb4699869e0c5434c88af0061261617b811292fb1f3c35d853f10fa1bfc56843f981da12c41fc497992f21134695497996b2419a4bac07704e125ce02f80590a3611e24b6c685205925ae0c286470311259637789390dd5257e418871292bb1a0c89941678a5a16e40b34957910e4614506840c87130e240a7495589660a348e043e58bca0f94298494f820602aa06dc0db0a61252e81085832021251e1618aad03510f9633485e500ea0f92455c66905fe22aa4a2c62f000206c4214850d09ee14b42e58040928714c41f2c3e50a5d25061838b1300612296039925306f21fc227ec2f906a204f226ac7cf0d761bb20cbc4fd032e229426a493f86fe1e9c1e783088163001c00080b0927b0084230844092770bb408b493987a61f62494c3e30fb1249e24e849f0cd2000c21740d989ca1af406b854d0a92036409f800713c923de33984bf23422c04000835f17422eca17dc28903e2210441e918522ba231438b84888277169409f40fb878606fa028ca8f00a203ea016c02d15fd04de17d8b7c826b04d44df813715bd04d609d8135138516fe2df8e59051240d247ac6690e4d21ee19b83428b6b183c289813e86c316d41b0877690e71d145d043298e8a169c31b832881f7142407d485d90ba0a141468e7690bb3994144908a908f142c90c4329865215023fdc5810a611fbe1d083c5027910f6279843d12591fb601389d7044511de00c8027043e159c3468b91079611da3f0c07305691efe352842e8f07009c20e89b3027e15fc27784448eb3152409f471f8cd22e8a38bc28913b21e0c13343d18aa20f42373c6370dd51ab6294872e8d433d741158f688d2b08a46e546599bfa19646fd4665844e371a330c6350c6e1bca32dc6892031194e231813e8c8716ac63744dd89ba04fa31fc57f027d189e1448e3a8c070bd437745fd824e3d322f9c5351ea917b683890750b8241fa2dfc28d050a397207dc2e701f516f644491ab1106457400387588b431fac595862f027d050e31786070a920a0409f81431769167e14181f08b37429c44142438c6618e4298423f847e090c09e416d8d7605b22ccc50b0b2b11b421545758c6a10ac285840a881314b420485308aab154424d45278042) (q (ReplayFast.packedGroup 6 0x49c0908f588f6b43fc74791191f6641dc45a914a8ecb31b43b2867f22291d962068883101231bc3e487b50eca41d2637c67f1f5e43ec83988b58a860a2445a4c6d8cfe3a2a2eec4e508822a5c2d286bd094e177424e4c678cfa2e8a2eec5dd0ba2319c09f4c6b824217cc0928f30917b438c8479051117a3e12634d1b71b35319e278858a98cb04940938fc098c7048c82d4c61824640a262fc1271f992fa65f48ff8920b14d448291a898bb0a148e04af195e238c41468ed68827110420984410a263172533c4e50d7a02f420e8a6718bb183c2674c5b80060004131472588ce04fa373c4e50d7a1b9c3188a97000e2c3205ec4e508be19cc05e87251795316635e8b8a8c0748b430182a2817b1af427280bc98af08dc11c813c80ab0154534c45f15950d561b383550b62110a364ca430d9229a262ac4ab0da9314e18f8beb15fe0c1c521877117253146338802703c22fe41968333027a0c6418383a70e5d2ffe208926511060c2c8ae8d3691e307c493288410a6646144784a49800e2922515c4c1002e48d24cac4d31d99020e90b8bff085502060418953010228aa041c07d01062652627c66906fe0c2418383cf115637d25fdcbfb220d208e121882293d3049c4f44c4d8cd21bb45a4863b0fb1312e17a86ec9893312473a86851cdd312634486871d0d311e01089b0988331047294c078cd20dcc6034c43850a2a825ccc285173207c2620c1231cc52ebe72684ab1ca1017e00f8a4b065a2ebc86d823b0022017c620831b08a2064a620c7e7187f027418345a1804e168261ec1251c9930ee183830911ca0d3c1ef83209873175c2e587590a5930de00f8b32986b38f408e8e4898671f3c7424baf8cd6004441c405fa1b608ec02f4b4b800e26c20aec57f0a9e04fa062c3191611017e003800300be016406282ed02b9297e8b084ab14bd1b5e33486d6915b0f7c1f583770d762c1a3dec7bd075a2d2a27ec16d0f3a0ddc3de41d7866e075c8ee800903511116211844486af19a409e8bbb0576087c27e8bae83af0b0c3348337126606a4182830906ae001c1bd81d6888b22b42224c318a5e0c1c5908188985f0f945cf4c2d8242390a485c44f121530ae5cc8bc898530a0c4644c278cd201cc052827a984b06ac30688ba9847008c07b47798a5a0c1439583550e921de2610c889186d307e2009232983b0d5c3f7428f813e0a3a60bc06d01d130561a8835706092ed61a88bb49827145c08a4c0f8cd209143b6875310e21ad457bc5a50b1101fe259828d00fe2bda383c3e30e0d15de2688576847f08fc84b4c0b88064a5a59cc669066e2ce4603c27702820c1a5dfd18f01ca0004411817701552b1e3348ac6836f009c5df81b7098d3016258876496132d2c182832d02792c1e18487a5060e0eb41a7813c89d713ac09f4ae38a9615ec2954ae18d8228b256fc45d0af2110a385c7ab14a11c261b6834510ae1e22274c4e9027d1c1e17b877e8c3318643838b070e162c72383c7090e0e2c2230ccae315c21c1456f44c3898610a21d9c3b30c311d2e33486f30cc21d2c5a84967888211142d28c0516a213c44b34c058c9e259a47ec11d2005175647e8acb09e205b42ea813e97fb172c09f4bf78e521cbc2d68ea897db04747c24be9824641425f3c43f0e961baa5edc57d087d2f660138b32979f1bf43584bc1849604f2333c6350ccd2ed6175821504a90ba617482ed00c516863038a250b412eb611e8566943328641834ba58d6a146423d4ab5845e07ba38dc71b174929663348ab4941f19c452c443d89ca283a1ecc35107b104e6012843c826b04d409c4ba7866e2e9a3d0c0250f41032e00380ca84bb0f8412e4ba38d82373a2d0c0270b412d3e1be8b4e8fb7272c3ed436f8c5e0dba189c67b062501560118054934326844d4499b8ce2266a423c609108d2e7e20181fe87231aec1c8482f804620ba51ac2b314691236317848c964f0dcc59340918046024240cc0111031290e3388a4281f70d4407d4acb89e62b2a3cac3a70f2926a630489a88b6b16ac2da45f98d7e17e20e9c3fb03a509be231826e94eb1da43388727075a290a438c7530c6e1d3a1a3c5ab0b06118c51b83470a610c3609e81f70496030216bc285108221640f681f104ce09941a082d7061a0ed4438432794ea0c9a5cdc5a7027d2e5e3628b8e972b145c26584c50132485a578c28515e12e0e2708b8303cd045e08b805a9723143c3794b6f8b4a146c09f46e78c6a1b9a0f3c0e109ea2dba08bc13f0b52045c08a82f703cd2e2627686de8c4f0a143134b838a3a1baa5bec1450a612dbe270813e93bf3a5c08f8eb08ccb3cd43328f328d431e94318879e80630f1401846958d2a277c3504b598c1218b409f4b55a03240842698ec4968b3cfc59fc11f1f8d2cee2c1843e966f28a42ed813e966b22843f98897232a2dba599c91314930cdc5244b298f9e300258bc62d0b1e19542f848918d7e0d3c17f8891056e09f2587c97106f30de4425427b80e60e0c1eb894104f50ce619c833102790c6618c831d02792c0e0078ad48e47179c65e891d070e1aec3914af98d82178c24e4af1851238ba415c071004a098a046c82b1fc602347f28af115e7014c0d0847504022a24128809f15db01844abc3591b3120ae56d801112ae3f9c035800d00423f9435e86811fd619d456d866e811b) (ReplayFast.packedGroup 6 0x15c09a84950cf2133c43e864b077504d627281cf161a001c2208a970d7a1274289844700ea01ac03e80d900ae100c09a84a7080e133c43e8b610c96185462e81ab0616157c3a2872a826b01f406c84e5039e2c3403586bd093a001c2208513088e2a5c25380750ad2101c54e84cf05422d8430b8c5d0616310414185b30be604d47aa41cf83c61af420191c7039d11963558aae839f078c02b81cf00ea03640038a970c5a17bc32b84e500ee1af4201866f0cea1a941ddc423077510f62598c6887772a6c1dd41e380ae073c03a807d01b2001c54b84e50882111c03b806b0d7a14dc21e86f50dd6078c21187d706122a6c1c5443d887a119473c822b0ba111962df82830ba110f6733908f087a0a2423245d1896611922dfce911d1a398c3d5822b238a0d122afc67d0cdd0eee22085a516a219bc1dd84230abe1baa1ddc309060a2ca41dd874e8abf0cbc1f6874a8a6f124406c81cf00ae01d40038a970c5a17bc32b807709ca1af443e8423060a0c2418e8b290685124635e8403114510f62598e6684570a341428e78839f139435e84a10c1201f406c8403045610f429b8491039e09bc33741cf8d7a100c45181e30dfa13941438057105610fc3168855039e0f7c1f0837d1039124627286bd094218241318021050e0364203882b0922177c0e38199099e10fc28a86ef0dd6261c3a2894c8a6f08ac24ac6bd08060aba248c4e50d7a1284304828700ae20ac42a85ef087e18c437986eb0dfa1a9c43c8750838f139435e85df038e06645ed44658abe103221ec43d014f139435e84a10c12036402b882b0bde0f5c33180a6887b08ac27286bd09421824181c62d087e09bc5cf422b89ca1af414380d904560c0c20944158c62243a209c11d1f5d102e02b84e50d7a078c28a81aa86071af427280d9050e08ac34180d90d7a1394143826d823a3dd2115cfe90d0640920f1c05709ca1af437786eb0dce24e20e7c7d905a61bca08ac12b0a5d01f603e80d9822a139468580d9000e2c342eb85290879045602b84e50d7a045432781e308822cec00381cf0941078e327805709ca1af428c86ef0dd614b42c18938822b0454297412b8bae2ff208ac5d70b96045203ec4e50d7a078c24e80570942001c54b862d1502181c03a806b0fd201f481590071ff2394c7e380bd127a278c144836d204a37940958fd883c701f427286bd03c62a5c21f80070a26401c58680bd035e18c443e41e380fa015c62d84e50d7a20ac8158ebf200e035c05e8b8f0366409443e8e531552110431b840b1fd2001c010867b0cee2c346098de504b2409c3b080ed04561eac4b74115917e04fa06cc4e50d7a110454b857f0a5216d424e407d89ca1af403e811501ae03640038b0d0942175c2e581af027e15e421f40d981b21244131411580ae139435e811509421274003806b0bae172c2208a970b4a160c266851912c9045602b84e50d7a045454b843f000e144c58685d7033216d41d281ab835621f208ac05709ca1af42c1857f0af204542208007161a2d640e7c51512c904562bf81e30b6a14ba03ec4e500fa0454586800700ea110454b8c63036702f40d78637121d045603e805709ca1af430481150bbe246406b80bd035e04fc43e843f0afa06ae49c87d90dde0f8c56840a7892a2c641c180a70305045603e860900ae17bc318890f017a318a03ec4e50d7a128403a8c6309ca1af424e80570942001c54b862d1502182c303860d0cae2d4403a882b039e01ac3f48c5b017a24f45ad87bf13c6045433b8745054201f47138dc11be636dc7058e2303660a24385407d80fa3ca47688f231df62bc476e836d025708bc550407d854201f40d990791cc641d42df80ed0f5625fa03ec1ab0256258453989ed14f629e403e87051d1906ae5268a4f14a2256c38280ed1d1904ae36586cd150625a454880bb10ea295202bc12b09ca015c00382710dbe2d1402b812b09ca001c13886df023a067e2f98f548257139402b800704e21b7c63540d1823a2cfa02bc4e50dbe1af4201826d08822a5c0cf8447082a471c02b81ab01a204ac313841310b2221c20684b31c82049c71c412b8bfa3e12068c4030d7a471c22386df025614dc068908f1cf24144259828d0605034629b86bd0806471c3378703088e1b7c2328285082621448ca80d088cb1e6c81e84b305120c0e0c7878482571af420191c715c2111c36f840f11064574181812b08272b842d286bd04ce09941b182a90dde146446e84cc860704842ee41ab84da13941f7841315f104ae08f85be80af13942208403082a12d435e866f0e0209b40cf8ae1152e169436f805708ca13342e888bb0f6e12741b184a7025604843e48f98825739f482d8f9321c60a240c7830304cd015e27284410806105425a86bd0cde1c04136819f238e0a845708a970b4a1b7c415847f11be195c28c8af9093a06ac37786eb06861e444128c651cfa416c7c990e30512063c02b812a882b1af4272826d152e105405e8a6707de11042d2841d099a174424e86150c961e742c545dd917a39e2266c13f099e18b424e441589ca110454b85a50d7a2e8c2ee80d7082a21f424e87d1099917762728441152e16942ee83ef23c22be22eec4e508822e8c633870103d2067c13686df0bba110422387b5158a1d9245ac67f20b91f2633f8f948f0b1e1420647b58f6a)))) (q (q (ReplayFast.packedGroup 6 0x297c93287a906162b0a49cc28518551d5e7a784431e9910862a88421181a109c3168b72891b1d5c37a86ae8697117c33983d10aa20d2c5e5848d084d0b5658082d50ede32b2372c551181a03f429b86e4924f004c0108b1b08c215d422044158cfe41ca1ddc4151819022e1dd808a8d9b0a142448bc909621b3248cc3c307160fa419d490f895a3392482c8550d0e1ede3db8fbc91ef242447348f18a5e2c5c296487d895635ea242c67f2091058e43e86c3070a0c1c185834f0e4222ac18e8163079e0adc09e85b904ee0bd413f86ef03e2134442091850909237e459884091bb1a0c83948bf824a3f0a221c4ab088521f643e91ea917b19c4649487d80160de2221c285166a2ffc418848885030094140844290f324041c28c4f11c920ce2558971060a20cc82a48758d12413a42acfcd107304747ac483386160a144784825804a22ca3f4c40109691f26059904c8f6f04747a545859b0a0f4c4f0433f8ed20cdc2f6887115ee2962110c7690ce6009c5ee87c915de0cfc2c282410f6e088453a47c9804e2f2c55b86e116011efe8fa80c48f6f0ce409e8a0b1b091d4618c830680970ffc3b488a300962fc41a88a588a4f2e2c3a887690a4d1ed63398bf114da1aba293c76d064111ae0088251153a149c5e1846b018e2d0a12bc35104ad145e54481a112ae0944029847515e6010c331851700c11e6e11e831f005a12945b48307002a02745e347998a6214b43aa863118651e5e1828b93060d1e46008802c8ef71b6c3584765942200c41fe475986b60c823a8c74f0f321afc60044158b0615fc2bc86770aa214dc20a813e8e97384c09e4281850211023a2c9891d091ab633b855101fa3034397862d0d5a182c2f8425d863e19e457f8bf704ba0f641d383068e7b3f1408e8f528e4b19c46e7471b8a960e92385c5cd117511ce81f8673206e015c3ea903a877711cc1dd47058cde1e5c26b47018ac63032379c7cf0c8216b426b46e79e9204747dd46cd9cbe2c2c6f746cb827a090419d46a38a5204322fbc62d173516fe3188754827718b409d41cd8d123e92070c1cd01c106c60d88579134116866f381251c410a062bc82808ad33adc7fa84d31fed13ae258828903da2104550880d230a17da274c6a30e3505665d4815889b71eec3b08c1a89af1d343bd8754885716fc6a940d788b6135c06b856908550e961d285d70a5d13661e586f0893b1af424e84d909d106f61d381bc885719a4215445d89b613aa131c45d04c515a600084408abf01d42f28569093d156e325864d0ab5128e2e58c1a89431af425084a309b204aa271c54d144e2df459b8409087d11762a4845d085200044d542638abe035c2d0812b09c6098a2afc1150a5a157c22d83ad0a61157e334855f08851a6670e814d1f55198e30787588c1b14c429685db0eb1182609f85a70781026617b85170132011c08d45fd81ca0f1c0e843ad8a9204aa19ec33d0f820eb448345ef8f563c922efcfa70f563e8a2eec3a90545174e00988388b7f00045d945b3802628f21a4c5a3143d04562bc857f069204542d086690b6504562bc84d7144e04522d9c57f0af20d242d9845b0abe2f322d9c57f0af20d24513812b124d168606b812b093908ae144822b1ccd162e00b8c0a873b118c038812b027e0e7424f41c183821a622b4c4e711ed11be038802509522dbc22041c1982a0dcc1bd81bf0381016e009801d08de041c02d455f800210aa29bc67713d6182c07e4515a2821eac89e44c3827e1394261867308f9130e00b854d098513962a68b148977488c43a82f9156d105622d9217084e00042858bcc8817042407243bb88de04fa1a5c45f08410d2625d8a708607046c5ce834b07e22f92143ce1b01da3c62131cc1b027d078e419819c838f228461041678b06059c0a441b38a5a168429840bd96561c9422140a78292160c2d0852c80af139402b85690fd2182405e830309ca015c2b48077014d02f627280570ad201dc20a80a680af015c05e807d0333048479b40d9824a3fea02bc07d024a015a05ec12500f9015e02b80bd09ca1af403584a1161a0a1c03e80d9038e04840d58f3481b3015c05e84e50d7a01ac58685df0b7212845c7807d0816066421f856301b2073a09ac1211e89036625084a70806048448288a31e85015e27286bd017a01ac586834900fa147c02b88550bde10fc20a826f1b9d02f603e84e5026a02f4586807518ca13945868007152e110435e81b3093902f606c826100fa147c27286bd105601d42ef85d3050e128405e81e30332133c21f865d0a2a162c37786eb0fae1d1416982eb1299078e03e80bd026a04947f181af8d06402205ec4e50d7a035c05e81af027e10fc2be840a839f048479c413580fa139435e80d900ea0a1c58684a10b72177c2538121024a04d479a8f43120a158c21f819903571a0c7a0413580fa049409084e501b201d435e8287035604d479a41ab80ae3d1a09ac0d900fa04840928135055a139435e807509422c342e985df0b72098c010840709ca1af420188a3099e237c20585150dd62f9c3e2830906c61cf209ac82b1d2d03664f4807d89ca1af403e8407039e2c3424e800700d6110454b85130b4a036430784cc81b313940e78b0d00ea15a406c8be9080613940e78b0d0d7a19bc24e80070882144c54b807500d615a403e80d9080e) (q (ReplayFast.packedGroup 6 0xede2f4807d1279098e2f4863b0f7e0edc36082630f911276298852f0a9a183c2d1849c84c71a242f188bf13ce098c08a860f0a551f2682d8683171641ca1dbc5e90f7e18ec1db868912ea1f2403e8e608f930a0c2f1852f0a661f224bac07d20c90ede3df863b131a27844ba83b6931b263482849ad971217a245fc05720ad18ee31d8b8913d11b7e0928ff48c771a2445f85e98dbe01d42f486c1070e26b431d87a6935b494c1c38ae5031522fe4d68057117d27864c68fbe935b147c4ad495d86861bb24adc7bf1719251e4518ec2924b22ac75c4901844e2b0246cc2a901c521962f180fc8c6f048c804460f896e183c2f180fd0eba0d2431b8864916b12cc71947bf8d12049c3df48ab855a248a42ac68712b91efe3df80570fd3048c80947bf88061b043df88a31716015c4ba87e91067048c7fa47e9932e25d442e85e3041e1fa427e8c488fd30fbc29985e30d0e13f488587c989662ffa3dfc68300ae047c7d04781a30a122a3b1c283095a2ffa38cc11d1d31172638c85c903ae01e2366c68120f519063a08c4c8a4f1ddc4c0835b06090de64b88379000e02420b1c71900f2009c048c6c3070a25c41998091060d01e62e480790e32224c19b852702c5172642a85c90c8204743428f508c831a147e145c993d2190403c87190b921b34013867305aa2f2c390c6d91b9d1b3636686e786960eea320c64100f11a865198a27028d19065d885c9882a0474232cf590cfe3d5a20acfcd0cfe3f221e2c0230572236215ac0271596285c23289b880f327a403c4163866e2ccc1528309003e0f141c5407982c601e415a8719066e2ccc1528309003e0f140eb838a878b0f841f183c504be24ca15ac079056a075c38c42b582c601e438c833712260a941848c0107161d3c1f087690641058e0b1807882d7008c3b1416391261c6203fc7f3038d01e603c807f082a41da03fc07902c601fc83d816b0d0241aa0b5c73d20821c642e4816a80ff27cc03c807f00f2058c15a45c9804e190435f892103520b0c5f18465088a1bb215ac73d0e3217240d9867f004e0ad4320c6bf128d172633f903e85670ccc196802705862484603835682c71c64159904120be1cf4221883320aa058c45e42b380f21c642e489010cfa24043618b0f070a212c4b891f50c821efc003872105661a822e4c0790e7a1c643c086e713e61cf445586810b911e06373878111691e8e38587bf09ba2eea3c0c9050f010ad6482905281230b0c10f814104ed01fe342867f20cd01e603f809100fe01e482f868520ad01e603f80790dce1c6439e82b520d612ac221905507f63b4c6bd889710fe1e8c6fb801f048e248215ac2b50e7a1f2420288f10a661a1425591611106226c46286bf114641a424387ab09a21b3c37a85568f931a1483642b58fd21cf203fc6e70e321cf43e4905b120a414401382b5058624841fd80690e6e08947688e6300fe37ca482c02712491f264f9871900f21b9c3e48027036e111446ec02708020b0c49086bf0dda1a7c33747c98e7a110c3c043b7823a3d320aec027083a26cc0d9815d18a101e603c8091076e1df437387190e7a1f246888d1320be41f416b88bd20a91f2637383b700f21c6439e88dd117a1f2246ec7190e7a1fa445ec9010d861ef4587838512e247d44ad800705861a8635089048fd31a1445543b780f222f4048d0770d0a419203cc6e70e32009c3f488dd20b60edc03c8df320a2024476882b5124201a4112807f1cc5241659c892091bb26cc01391f514960cb420e8bf9028a0906456813c82d7009c82f892520a903164d9867123ea06cc0b5870b0afe206c09f850f0d6609040624281827e118c140485784ce1ede42b829683bb45840ee871289f713ec29647198f6e03764f488dd01ba2414341871920e625a61dd89688b670f4455985b29343195432685f115c526561dd8583029214b42a48e8509af18c426b46f38de614b24bfc38501f125a62c181490a5a152426b86310de63a124b0c01715a92536012859891bb27a406e867307fe241434488dd207a41944ce845f1be62b2c1138ed123ba41441428c0303d923760a189e68f5f267422f804a8f033d3408e8fbe8a4f0c141848a9b0a4d03764f480dc8eaf14d43c040dd93e60374366c6cd1f8d17e614687af03d911ce03485f916e2029409e40dd88e624143ab80dd0d12279a06ec583080a14c429684091d0a342c32780dd23b91d5e373873d08863efc08e87569157110c82748758b0614c429684091d0a26b459d8d0b0c9e008423f447393d211ca38cc6890d06419a29dc2850d9111ce239853b11b91b3608e8f548a7727cc39e890508e61b9c29d8c930cfa1f3c43a8641909622ac4b845c98886414a29dc90508e6324c2c1852d0cfa13ee38c864088e71df4482873d129a11cc82d903d1a0e342483a82d720a21b0c1c283070f9e37d216bc4ab05ae221c8c29161081a161c244853b0a7a13ec30f85c888e72534482847312d2324c33489610e7a19a443a904d20ae0a1439e84050f7a1f3c27e879f0b720d8c133885910a246148ca848b0d9a265243ac44310e925a64b4890492df0a141568c2a92d305242e689b1004a001c58785830f9e476432089790ed61372239c68b192611cc4ab49618f9e256e3de927492af1a2481c494d917a1fa449ec68920c91b2625586c90a66) (ReplayFast.packedGroup 6 0x3daa496c11d1ec1143e01381b30af2143c496893d9466184a496c90510d524a6817811d1f71247608e8fb690d740243c0c11d1f29184e59b85cf1451143e0138a4b065a06cc34d857f0af2143c2208463027e173c2978613030e2fe40fa450f804e292c199832d03661a6c2bf8579014e10dc0d3850f0f02260433886b30d960c745c041a7827e2fe42e781f5027a069c0c3478189a2143c35b82250d960dd45c0830b075607bc0c388410b721e023dfc1231f9d159e3bb8981048a159a295c5cf1835137e09f85cf0a56184c4b5435f89be19c41af86fb027e1e862e788ba86bf1abc359835f130e095449486f089bf137c37d813f0773173c1dc896a89bf1c7c4b2409780ce192c0d285cf12d5012620087a109e62b2c03782c9004a2d2407182790a32012404b8b4088fb3f64114c11d1ecd053626f8bcc806b053401a407d8c8611f2022c6830452011403e86a18e460e2609185c8808b08a41c48045082508a634487bf123a0114050872310d608a43418025159624b432186a108864022114c02512ee3fec565892d09e608a422386430afe1a847f9893d1c9601945818a61095124f6256828d24d92476050891d004a01142798967157924761c490128f7f0e2403e87bf0b921c8c80e47bf80fa1efa459c05b027d0e26092838890d701143419014904b01b449e47e98d061a1c81645d5816640621c4c121008a06aa0c6c6870d0644fa022c045031a0e24050418d831a1c8c02242818afe0a020c6cbb103190b5e0928de2831b1fa40c69117008a028403e868905ad16ee6e9811d1bc90b5e2dd886b0baa0b5c08e891d06162524420882520250b5e0b0877d194e32ac34382d7050a3ecc3648fb08bab439c01283870d0e175487f486ba23e00941c386870baa44ea2ddce0b1c36385c012891d06160a1445985ba8fd31fa45fa45d590d617523f4c6890fd1237e09081251b8d1fa60c680a1008a1fa409081251e76371c012891d0616237c4a4418d8d120632429c9791c81148e4ba8f84831b214c02280a1031a148c050896912f22c0c4c6c11d202525e608e8e5292d33e7c5818e408a47048405085231606049479d4523824a38da0c6c523031a445a2f0c11d200d06361c3806d095a25a44ba82830bc20edc2dc880d031a06224bac11d1ff125a65188f9e8a472fd448e830b024212b44b482830bc2148c9324969824a3cda4adc1252009255e00e856e90a701f43f48845a03a20c608e8fa88fd301f42f9c1210a7f049479e44afa23e04948084483823e3cda022cbb100890ede42c884118510116344804483fb17cc2e44045814207f4257848300fa17241db86c1004a14fc11386bb083a13cc5658c93028e111c34e85330dde103c02282a911020c2c4228aeb060914fe107812310a512be0fe80a1004a24b42798acb157a1a741c8853f16a107f603e85c9076e02840fe8977095d07f60fe807d0fd21722241c0a1146220c403e84830b9120c60508977014228c403e85c9076e07f405081230fd23fd42028b0b1c9e1d8e3b188310bc10ede050807d0b9207f41db8687024624b44a5901c927b0ffc8d644d58dfa1352492c2bd0279247e09190208bc32c8c44b88a1232a121e3f98c28876337745858e4a83fb01f40c5c1270b91059e3648f2482a313440fe40d9954e062a050c15100fa059c2e4872301b21a0c05040d980fa059c2e4891d06161c8c452868301b2256c87d40d980fa059c2e4891d0616256c03e81670b92229434180d8869f256c87941718d761f3c1d8817082db45e42434151924a1a2435d8b8b069e01f40b385c90e461df40a8816d1e1e31e463a8f070e4a0b5c792416d841e01f40b385c902da1aec5c5891d06161a1c7858f15050a12ac392891f24c905b635d838724a6247445287cf02da25e46fa85e1096a1c9451b89bf183d054635d807d02ce17241c3891d114a3bdc3928150869f1a241a74199824a06621a7c07d02ce1724929891d06161c8c1c388a512ae256c35d834f041e24f4873495782ce01f42e4891d0616256c35d807d02ce17241c3891d114a255c0a8cdf50fa61f3c48e9253069e05424abc7250dbd24f6392893c924b01f40b385c9124a1c8e2f38723070e1ef401e49258d122492436c86d06e124964ab892492b7469c455495780fa059c2e486710cd2083c48e9253070e0d3c49ecdf5079e1f3c19d492580fa249455e911e924b01f40928abd202121e608f81231d2d09be1378b3a90a718ec6ef84431bb920ce26e8b3a8c772c3c5a5887882cf059c31d482b957a25a42c184fb0b5d059e34485f300fa083c0ba87c31762048c08f8f39088612ac79b816710f116be2c183a10b5e14b23e4c9251fe51f0e091811f1e751efe08f8f3c8f3f1aec3e78b9109a91b0608f81231e7118ee08f8123035512be0b084af088620ca0bac11f02e9183e34390208bd3048c7fb43b7824640420bac1231e7905c63e786bb02da05be3cf860b0f85030e15681751022030c0b78171236505d6429889902ea46f215bc673084d09de3f98a5a82eb05d42454271856e09da131c67d157901f62f483b704e201d4131807d12ad12762f1849c8bd31a2403e826305c90ede1db82630c76256c5c4903c876f098c31d895b0bd240f2131c2631712098c52287bf0c76098c415893c84c7098c4cb87bf0c760eda03ec63b00f9))) (q (ReplayFast.packedGroup 6 0x3ae2137c1490b0614b4303826e817b19543268579017910ae16a84bf08561bec30a443f925610fa215c2d50df610aa24bc7ab18a910fe26285130a1610fa232c11d1f15105608f8f32818b1cfc593813c81470e0c03980a3164e2a9a03cc929036615e40138a4b018a01e43d180a7004e292c0d985791d520cb41998445082a0fac18e89d5060e0e9c5fb872b0cd2153c3d74415814e009c5db813d06ae1c9c5dd854f09b901e6494802714960cb419980c5080201e43e687b50cfa0ace592874a80f324a40138a4b014e0cb419980c5056601e4592813d0636125c483898110d501e64bb84811252029c03c85c9023e048c33f8f44856724a40538977018a0acc23284150cfe1fb608f8f4488cb047409184648567100449480271496029c1598977130e0ccc1968b25027a0c6c1838363018a27542228911095633f4134826705520a242fd87ed0cd2134416f895908a5261e2408929014e01e42e481230cfe3ffc4828fdc847f04f415d823e92ef24a40138a4b014e06cc2bc882b00f225dc49e89819302047433f900c930319fc7cc49779252009c0538a4b105601e420082b312ee047433f896592ca110c7ff4977814e19fc4b284431f1520ae1968333164a07d43494181830220aa494c9290e4622f2494c0c5090224a443a89770b063114606897492ef1f5449449758a6214b44b486070a9213724b4c5310a5a10fc30385db1a1604fc22d89b4927f048c7f74929925219fc21bc4371fdd2436296890d087d24a60628cb290eb265443a491b86162862460c8f30962366c05d8bd08f6b28cc06d8615028d1c7e00a8c8c8d231a3c3488036818b03143da80c50902159c38f8c4509c7117c00c899f06be0f4423884e30df60b5245ecae90f8f04740918f4a8e3f101c0628675080219bc2b3800d0956071c40782330e3e3ad46ed8f35023e3ef431f86bf1fda3f842a1838f22fa39242dc87bd812e246a38fc4010ace08cc2bf8579095619d4337800d023a048c74e8f4b1b9618fc35f8f6d071e38f400a8097191a10ec09f86fb0e3d159e33a8401047a26cc0138bad043e0b744db879b139619bc2b386b116620c6c1f6463f894a314c2a7854b01b6107431f47b58286119e20082af136e160c01683a10ed6119c36bc6d70e9911ae00a802c86bf00642cc400d88020084008846b00190316345807906be029c3da87c70f7a3f7406288bd10ab02cc7e847c79762403406288bd01663fca3dec7b50902241439185c9023e031445e8f368f6b1204350435f8d1601e45d887b502463f3c31d835f0d3d1ed624087230b911ebe26e86ea8b0b0cdc2c2425d847a09723b9c065177d0ee632583b8884319dc21046cb86a21b2a115c261045514de2a885368e8724fc58343318662303a383c2eb0e0d0ba61f582e885f712c417d43f78c960fda2b3c5670ee5088611087ae836306c44d444db8f7a136a30ac549144d0cf630a833c8e4b47d458440cb8002032a1cdc5a507351c8634488548d47181c35146ed880a0032193c529064d199e28686668dcf19d457d40d7896e035a352c2eb183901160f480448cc719745c1452b8f42036c140c5790501012635f804889df14ac7f8442b9766472c215800109de198c25f4653861e182e2a187ab03b9118e231846709bd0a2e7e8811d1ebd057675b811d1d3d01e60ae8481051601e485c85ab0e8617222d5c0730fe22244410427b904209ec1e583d680f312042028027014e292c159860b0b5601e2159c6bf056619ba305c1231ff516ae3f08ffb0a0b04747c3428b82ba1bb414589510c410a2e0ae86ed0902182c28286530516160c2988409087e16e4223918a8a0b120484085ab1f9d0a2e305815d0dda120432985c90d3e1afc3928123198e3fc46618fef1fda171c25587ab231612248bd8597112e227429e88cd10c231543678787051614140af87c711811a7e0918fe08ca7188431bc6bf184e373a310cfe1023a3db2305c15d0dda12048588fe30b571afc6e78c27071114ae08e8f7c886f04747bd4215804e292c4d980a7086e06ca0aec15d042a32ca23fc11d1fd508560ae8bd30902057410a85c908fe10248e5835e88ff15e42c184431b061b9c4ce845f0a4e1ed460a8bf086bf110c6c1421582ba0d7c26882150a6216e459a848a842b05741af857909ba14ac10a435f84c2069c1af845f04290d7e2c1857f0af22a74220800706bd08562218c44834f14b4298843f0b56176c2e7865282bb12040d385c908fe456c0d980271496182c0538445042a134431082a902ba1a7a10ac0271496029c22281b30af2057429382148c17048c7ef447f8902069c2e486ed0c6e11fc2688b350ffd11fe0d384810b921a9401386ed088211fc230860a8d4b1bb405384810dca182a31bc123205d182e482863688ff009c5258441034e12042e486ed014e11140d9857f0af211fc5e68a27145224a409f86a50b720db458a8123163e395223fc6ed036615e4240847f0cae281449a852e87ef182c1fb852e8ddb009c05386db949611140d98579086f05742938215086e1a7c3708aaa8d3f10dc55b86ab0d3e1c82355c71f0dd908560138441042a1a743558dcf0db6087a10ac02713ae1bac10a86690d61259e08e8eac8a1f3ae408e8ea0834f143c6f8802714960ccc19681b30d3615fc2bc841d034d25967ee8949823a) (q (ReplayFast.packedGroup 6 0x1e40c641158336045401c8079030240820cdc687014d045603c872301ad029e03c8637022a00e403c8027014e292c810882b01ad045603c8213007201e40138a4b1056157c06bc1230e7900e601c80d7022a01e40d741158072035c08a8045007201e404b819b031906be7eb81a7823a3d9208ac03901ae01e421881a7022a025c86a81b30b5e252a08ac03901ae069c03c87230b9204543e384e2822b035c0138b33123d035e06b8115187214c20d3c733007206bc0cd81a700f2084e33f90d2835f069c03c87230712138a0d3c7330072009c52581a7088a0854013803915be01e449e83890abd069e01387b4833706bc16a403980ae00e2050c5e500ea250a01cc07900723b6c7eb80a1033642141208213214a09bc8468123034e1722120c0a10336421434190a2842702840cd86872109066e0138b330366292c852857f1152085433f90a281431a847eb403980f200e478280a11e42066c77482130d0e3c7c2c1814904de14b43ee8ef9068e36fc1428f1d179220fc4658ae71d49084e03c88c7033701e40138b330366292c78f8423042a19fc78d40a180f200e40508027149647d4196824100f200e413180a0807301e428985790c7e00e41a78653033616ac31185b5034f160c4d88149188e14b40d385cf068e10e426e893b0b5a0c8c197874d0dba1adc112825504260fac1b1881c8c4743dc87c8f830b060524623852d1c120d1c11390f5242217a63118ae6833717240cd826f0e9640820cdc4310bd20ab4091894b20462434903819a8ca701e431b434fa222430c2c1826f0fba43844b78e0c8073144c32986ab0b5600e42478683227e26c40108e1d044e0d3c4678c4280733f9c86990d50b0626c429680210a66380c01c8f728d57172443a891e8ca7430c341910e8c7f15e403c86870c6d18ee08e8f828c6f3f9c303c11d1ee515e603c8027166615e42dad0210b5f04747d6457980f2144c0138a4b0366108c10a855f0cfe04747d5455f8cfe407a289c7230b92144c0138a4b23ea0cb413182418f062fe42e6824084c7098c01389ab0f46292a2a5c1231fad144e09184e2891f1a0c87943e587ca157c2f281b31b9e14bc2bf848f0b6a206a27dc5b10d61138e7eb80451fcd028677480a11db5136618488e50846136226fc027149611dc1998c56887f10fc184445b80be206221fc69b030d10ee48c8143860a2a6c19083e10715037629887450a59025e0a188750b0626c40a4852d000e173c2ed854909be116c4194079887e025c06e848100f226dc0c0802d0876144a03cc43f012e01e43438ec488c7048c38c443f8902037421f818108c5119e5db8b10887f025c24080dd087e160c4db802d087604741198ea0887f025c03c811d0d0e3ab204bc0dd012e10fc2714181936e160c20085310a5a00b40c08bb10cf61524382418188ce060221fc4010d760abc21f448389063efa271c09701ba118e03c8c930e4619d40f4868708c6048c3f444638d0626ea1dfc11d02463d6204bc07901ba120404b89b7005a0efc21d84670d0621aa21dc1430f010656233819510e90efe3ea8096832b119c4db802d0b0614b4200866f143225a41df86e30e99025e06e8079041e025c31f8aff063e19e45fb8bb9060d025e06e8079012e06521a5c6532019065624086870d060d2c08e8f9909c63eda04bc0790d0e1a0c04b891d0fd1025e06e80790d0e101c33a800d231a260404b90311bd63d143f682330956071c2a18fcd101e45f41c785b90f7a395a04bc0790d0e037433a918d13020ab40068123023a3d646eb82330956071c2bc857f101e1fcc1c78265237a391413f8363002a025c38f8209061204fc21d819511521bec355434b8d0e1fa41a5900c8857082c5bd820c8697006421541af86960eea06ec0dd00f201140d7873f087f324c2c184fb0de506be06e8079041e2ec431d81af08021aec45185ae835f120439185c9008a048c42a8fdc81bb10fc06e85830a5a052430385b900f2118c606854b09ba2cec2238637231606ba31bc6371676111c0a485b92315118e21f80dd090201e43c0878d08c606ba3c6c48101ba10fc3c080790faa18da3c0c8750b0625d231bc6830f0110fe06e81490b0614b41a3843f028618dc2318fd28c6f050c3ea892c868f181c1a3854b106510fe06e81431362008403c8481087e09bc2318ff30f92377c4288227050a205a231c7d501b909be2c1840123ba16ac204826e887f120406e8583028610fc0a4852d0c0e16e44d88021000e26dc03c820f1312158449a85f108c61dac49d8d0b0c6e1d3419784d10f8a1b7424586b7112e227408e822504aa298c178919510c207bc0f680ad0616189c1838f8d06c61e3206ec0dd00f225dc49583bb12221cfc34187ae930311947ff497781ba24ac20088a30d7e0d2c4bb8965201925de232894912b304742218f9892571a1c03c490d88122432494c1230fd9037606e80790d0e1cae39586831239244624085ab0b921fb4240874a8f5f440c221911c8e9716ac1c440dd80f20b5406e874b0d0e25223a5c6871fb90b5616a842b1716117c00086d90881037603c80dd0e961a1c806474b8d0e194e08e8f9881bb01e406e868720623d14329903281bb01e410784810886048c08e80dd0c6e1a1c7c5434b86960f4456f893c8e7f1a1c34190aa8e571a0c81645138faa) (ReplayFast.packedGroup 6 0x2b4a32cc6850d024472329c6850d023a5231fc4d311e503ee03980fa86730ce445c813c8c473dfc14d8dcc8c231da43938a75176d174e45190fa8b6f1e743088ac68b171a0477e42818ce60a0225eca3b0b6d12e62e383ad86da215a1c7c677173d0a6e269844f151906e626987fe82fb1f7c55d838e82f717040dc41739cee217425887ca81f71afc16189210352059407d827c81971b140358017097a2e5c2c580cb02e605ec4a283ad0a22284a065c6c500d6100c25e8b970ba6162c14d8173019605f425c429b8d8a01ac20184bd172e174c2c58173019618bc14d4615851a12cc04342f981da0a0c0138acf107620f4400915d0d2209941548ab70c4a261417c82f112f5184e1ff85d28c1f1a1434090aa8c0f1a1434091028bd31014451409583ea02522ead0e50d0a43da2dad1450d0a449a2d4c59b224a19fc890459b8d0a1a0489f40638202018a2cacbb10cfe43ea2c1d029016640722bfc3eb064115e609285d5202115c634090f28acf0a1436a455394ca1722295c3a307d91456092902089e71a044b642b5856a13cc20a84f30741144e3428c6089f7139c340902489e7008c59984ed89ba138c273c11d0d0a3eca271c6852051137609281210d0a3d1226cc11d2039127e09081251e8d123e07f800f0add11be07f800f00b104d6092813488bb048c8354441823e3e9221dc12720d510de21b8125081d10e614283bf8bd2490a0f0c3bf03c110de79d812120251056809840f823a3e7a1f2c11d1f650efe199832d04250eee27d86b287032e0409e409981320e021a7c677069d026603884ed059e02641f943a1824a0e760908f3a873323f47c7434f8aa6109a04cc02301c6026410f4349951614ba1a3c00d06073d8c08e8fd485ab0cd409e42cb889e1962162c5ad0e990b06500813e8503005c24d854902d214c42ed84c304df13042ca41698b0206cc0b441c9911e228444481c884830c6418241b388da0d220c6c023248905262f280fc8287050c184412b8ae2426c0958b7f213904ae35e80a10731045e35e806b09fe250c38d812a81b704747b140bd8bca14bc29885a300ea1534162845d093d025e006900680ab0474812403d80261184010800d1636110431a8a030cba16a432a8116807330648a4868321b1003601c8025136200e4024800d00aa00f433d8019093600e401280970c2a036a02aca69007100f601e800d0072009456f83bb012e30ec3098a29028a10ea01ec03900aa003601c8049007a052400685b5007a09bc6048039004a003406d81b308020e341408657017a19d46e7818d04820c0c1a5898105823d148198e57206212b42a18cfd168e104444188c50e2d0b0601c802501b60a0408e8e45077e12b403685cf19fa14bc618853306c60b2a137c03d029200342da800d069625940068949001a256423241b3807a28c401c41478d063eda08ac1231ffd00f600681150e5610da006c687007201240a38039004a100401e838d036602f40a48675001a036c33782810cae063412083030c6e0b0403685cf0a5e30c4299836304de39247f084ad05a909be01c826f095a04740128f6d05ab33f4165c16d04d2134446c42c1807200942008675017a19bc0c688bc8573150c5a3426f823a38f2120c54f18a506ce01e80390366090465b41b3822a22f20a3c6870072009401e8147017a19d46e78c45031b19d44e5823d178e20bc3cd87770d620b2c09e831b1661051e01e8039028e09bc62281b3031a4012137c02508020e3422d80110f5a430a0a3c03d028e31140db826393960ccc0624147807200f40a38c45048300944e58a4b105e07d41998692828f27cc01e814700720094200838d0246403c7f98e4d042b171c1b68b1e828f00e47388e13139647d4417813c807b00e402486870079029e0918414807b00e401284010482036c140803d042a09bc2798acb088e051c05385cf187614bc1b18533188a103c441915d04ce0a145e941478cae0fdc13188a31176153c0a388f50d4e13641a1838b05a21bc2137c215048200f401c8149217e42c484090b51596111c34f89150b92221405388cb21762b9c7b64215848200f401c80250db5051e338854f063a1cba01ec039004a036c140865707ee052420087230b9217340a3803d115a14cc1b1837f04de311434f84f315961f3435d84470d3a0854377426f804a292c19686cb027a0ae455b4263887630ea120c115196d0856154859b081d084e0fa8750836700e401289e509ce06cc1f289c50cae11ba0d7c72307123f4a0cdcb3511e5065608f85c88303110c7ae414d802a28fa0a4c039004a02f427382c1088215fc1ce4115956200e2053c039004a14aa04bc025029901e6590842a8073015c03c80391d7a01e43fe803980f2029c04b8039204205242af4097814e01e408a85af007300e40c08096822b029c3998115029300e400c855505a9045601c80a70cf6006450c831b09be01e43438212814f00e403c80a70cea04540a4819b032a183a0cdc149022a00e4053867500f2065434385ae831b04747c841498072029c2b380791fce01e401c80a70ace181a08ac039014e19d464940a780f204540538683203d045603c81150b56035a08ac115014e00e403c818d0b0626dc0a488750a5a00b4623876106a60e844b485ad0e9a123c37482ad0d06145434c89c8831b))))) (q (q (q (ReplayFast.packedGroup 6 0xccc196821906d32f3c09e436580ce27dc5c0423f801a3e820bec00d05f612c4479830b091213441838305170216e41b1837d065a14c40be823f027a108c70c82bb0dfa1bc21a0c00d1f4d070624081230b920cc40b1c00d02c501de01d800d038201da18ac33107110afe60a8a568383048c0068c2f13a505ee0e0817b14390aae39987230712091635d800d0bc60fbc4cb875d093a207c5f085a30c96193c26641a9801a400a0b2c11d1f49058e08e8f80812300347fa4077823a3e7201ec00d0246413a01dc07700763afc03b803b02c61a14793833703ae10ec77d403b80ee00ec01e809102ca0914814901d186e06a2122c165012201dc01d803d0556091419b8913186e0c2418583630df2075c14d8e0a848b00ec03b8165007a024415581230b920cc412290fe855744ec19b81d7087643c2122c4d3053629bc00f8e2483530a6c6f241658d0a024603b809102ca44b419b81d70876439a0b2c077012200ec01e81a9048a40a40eb8164848b009c59983e48353009c599913a812301dc0b19013007601dc0488163203a06a401e807702c906a6013873300ee06a4222867f11ba40920b1c077081e091401d81230b92058c03b87e117d9091603b803b1061074e469898e812301dc01d803d0122404c80e837902cb24147fc4091807601dc41880b30121058e482803c81230de45f640778dee091401e81630122049403b8c3703ae0a6c6ee4077824a059401d80768123024425d816500761452048c03b012204940eb8ff68123058c0b2803b21ee02448109145086215b42c681d3066217240da884e848b12ec0b2813480ef01dc7ff41bfa1ee2f64872418b831645140eb90f88317224c1bc90f682cb1a140b1c125073a058c01e8905007617ca0b1c199007601da048c03b02c501de198818a807700ec03b809102ca12ec814416580ee12ec01d83e501231a1402b803b202600ec02b840e80ef00f401d80910d7a100c155834100ee440487f8c371c161a042e990fd097a3e1203bc077057e0b0c0eb816502f60c5410e84fb048a06fa1a0c89306f243fa155c03b0d0a02420bdc2c300ee109415f86bd065a04f43208b9e8123015c0bd90e68077100c01e86bd083a0244092868505561c0c7628337186e0c145cf8dbb061600ec22789551c590aae4a386811d8107b675b81d71d89024620e8091007a13743428127024a154c03a812509ce14d4289812109c6371c227890b11062224442915d118a24248d588cb0aae14940f68563066e0c142f6830b0e2107b63408ce7050a0a5c49187ab03da07c41b2836905561b442b383410a0247422abc535114e15dc445455389763f32289c125097640ca273c12502421af420186811e86228c7a044e3986e3d1226ec41d012200f409284dd0a6a1a1427190011ffe0cdc61b83051bba0c2c510887689c7075c1988c5e89bb066435e83310806049c7e588a30d023f2220ec1250242015c79d43d78d7a015c201901711460cfe33f9014812326b44f4403d807a024488b433185861afc1eb41fd883a0c12048cbf5007b07f401e809106620cfa25dc33708750cc62188331066e0c14184830b06c61be41d9c68121f50dae3428f26867f00f40fe84e3007a07f427342f98d023c8a048c43103ae0b0c35f837901220f5c2e481d70a2507f601e843103fa0ecc17c8331866e19cc5c58331058e0cfc5998001060a0c2454d87ef027a24cc1e48b670e9e0dac35485750de10be619b82f90877244c20ec30906160d8c37c43b389ba00f21c8c6851ffd0be609282a78d023fea0fec1d7007a10c416186bf06f202441eb818a82c722940c5403d807a058c3fb409180ee02420b1c03d01f62f640b181fd04fb3c9c33f8f2283fb2f640b1812517b2073e760867f1d8903ee6928f06807b00f407d8414833718cc0ea417ba0260b0c35f83d70246419207dc03d0741032e876867f21d1024616186bf04fa0dec0b2842501960a9c3a08a3514a6155a01ec0271666024401e8163222d00f607d8091222e148c02b802702f6452481481230b92290401e8e8f05f238920bdc17b0cfe40920bdc67f082502460488bf502c7009c22f8a030b32117c20e80570caa28940e282b6812303ec0488163024a073c0cd805702f60494013902d024e17245208e57007a0be46f5417b804e049402b867f024e17245208e55050612c40bd419b824a3ffc092867f1ff5058e09280572042015c2af409181220494819867f205d03ee02b802701f607f2048c43b01220de444986930af2447c059912c81231aec4498401004e06dc0488bb1096a2fe4392830b05fe37d43a187d10b721a6426886e9156e08940f78841230a122c4ad910c8123058c04891171126049480280b320190246013809113a1058e35d81b7004e224c55c8a3309760e44572869909a216540cd85830aa6009c36391850246122c0b185b9070e1e941d981868aa744e433f913a8337009c09285fb01661b1c0cd8e57230a29042a945fb8abe40822cac893004e28cc25d83910d7647d455e81b70bf61a74092859521fd1a767fd867f1ffd1a6601389168bf70b0c4908b390bf51a4e36f90e68877015c3498bb108751a4e4d68693117d10ee02b8893135a10ec894867f225910ee566867f08751a4e0939106859710c416545b78f9e16dc29746919fae37647238fd109a6) (q (ReplayFast.packedGroup 6 0xf20fec02706ad07b632b866283af1afc06b41c98a6a45f20bdc17b1ecd013e56b804f08f906fe33b892683730e1c07c41a78f6e46f20c5cd9b2386263a0bec6bd114505ee08e81a681b7036c0d340ed880a1af433780ed074a197425b84a081db152420f84a081af101430e40778ff625aa027c04f068d017620287cd0d76178c1f785b7053a1e72027c68917a600f601d82f302f6003401e803b00ba035c027807701da422a027c1d7009d03b603b81be81af0034198908b01ae0cdc184837d02fa1a0484840d7801a06fc845405d807a147c01d826101da013c0c5803d04c203b4027800d00760174549404f866e244c152804f16650176076803d0076017406b86bd1716183a02ec05d01db098401e800d0a3e00ec61780ed034e06e461b869105021a047ed41b98a3e062e0f681a681db00ec0e4803b007a06e419b830906fa05f43409158807b00f401d80ed034e062c076803b0393003406d40ed807603b40e481ed8d0a3f720e4c03b01da06e20dfc685212506e608e86851ed5062e01d803d045103b6076803b05e503b601e803b01da062c0d3cfd9001a3f520c5c0ed00762ccc01380da81db0cdc01e803b03ae069c7ec8fd31fa22ccc61b83090316001c0008dd906c63f5c22784d30392200c3f9826904ce0aa413f8933044a00dc07580ed1c8e2eac05641a7807624b401d81d7007a069c847818b186e423414d8df8834f00f401d81a709020e2401d803d034e134c61b822903720b2c54641b9866e0c24163807f0371069e0eb8431034e07b40c581be83db035c0d3c1a7185e08a20dfc33715360c240eb889318020e2c3a78b6707c20f8c16685a71266162454a86350d521bc20dcc36306ea0df4134813d055222e20bdc03b08fa00f656b803b807600f40bd8337061206e41be81ed0976075c0068ef71dea06fc0eb8c371b7a224c7818337058e090477f84bd1d3d07b601d817b066e0c240dc837d03ae00f4006817d097606fe2c58ef6837300f40bd889303ae00ec0c5833706120d8c5998001122629241858c37054a1ccc006879918020e2c2e485810e9e0f841f182cd1266089412f86a9053e1bc40f784f70a16144441e80ad22ba2bc4133812303d905ee01e803b001a05ec75d86851d8905ee0bd803d0d0a259a0bdc03b007a003408e8ea280ef0de4198817b06f206fa02ec481071100f601e833703fa01da027c3091652013c3a7403d80ee00ec01e81b9185e017411f805d007606e403b803d0d0a09143428c2f0b5d0916221834a80bb00ec0dc8077007a0a9c6178245001a1a142798b552042017433981fd166a18fc2458e570b72290400b83650a620d9c1ce42a7807606e403b803d0d0a0a9c61785af09a619cc02e824503fa2cd4199832d0c7e122c08e8e450b72290400b853104320d941b38368854f1a04342891c848b00343d08a0d01fa30342ed858f0383197432184cb069d06e601e81b9038108fe3429021088640320e0c1c10d0a3f320e0c6850fd906e601e81230d0a20e20b1c6850d9901de01d803d00ee0cdc61b81d70612062c0b18ff71bba06e41be81c105363fca0e0c1d702fa0a9a0dcc1d703163fdc4499001066e0c24489830b054a3efc1c581b9059a225c481893282c700f401d807703ae062c19b830902c60df40e0823f186e0474311423f83ae30dc449833721f243847048571058e090487a84bd1f05070601d8077066e0c240b1837d03ae00f40be86810a0905f659983d1066e0a944898b8b0ce60b1c1908339182a1db43bd4163807601dc0eb818b071101de01e807706620e4403b8331007a1a142324077807600f403b816302fa0e440dfc00d05861afc0df8b170a5a1024742863107b506fe00685310cc2207a0bec16300ee05ec2414163871201dc0bd803d02461a1482a4077807600f41bc82450b92048c1c8404f86b60f44190403d8076003401e80771fea12ec01e803b001a01dc7fa804f2006058c0b9c4432021058e0069019185e09147e1901b07ae0db414288570f560d142dc870910a214bc39a88c30a661c32027c03b001a00f480c80771fea0a140b190110166406c0b985c902fa393c5208017141a013c1b281fd06660cb410c867f027a405437e867308e2149c358417d966a19fc0be4173801a171c1b68b1f10ae393c506901682c7003480c8b9f0ce60cfa03bc00d080a0de40eb82c30d7e0cc480d901902f60afc3378fc3202211cc2e38e4f00ee400c33f8b23202a225c39b8805155a378203bc951067d00f601d8077007a058c25d817283170cdc1848893054a244c6178b9f07162ca41668b670e9e13a44994173888605ca0b1c077007600340df81c10316075c0b1803a8317003418a90ec807b00ec0c58077097600f20c5c03b00ee00340b24173801a4494617845c807b00340c5823f0556075c86f800d166600042aa90eb186e381c19b830906c6244c185803d0f5605cc140830b174e43a43e28ab514d61e22155c00d090243b419884410b9108fe0df90ef03ae44da0dfc379112643b20c5c18b0efa070400681bf03ae44920e0cc2f007a075c0bd418b801a062c0e0889303ae43ba0e0c00d048a44da03bc03b00ee08fc22181c0847f00ec03b81c109020aac09185c90e66003459a811d068219fc0be823f03fa3e3c006805d0ce638fc5208017141a11c41b28527073b) (ReplayFast.packedGroup 6 0x45741448d9b1182065c35c425b80b2054c88b424f80b201543418fae80ab01643418054849b016488b41f9862e09320eec7ab123607720f2c05903ca1a247cf41e580b21a244c641bb80b217820b2c675062e093c105415382ca054c0cc41658222054e00c802d02a5051e343814682a7054c2f9816502a6127c00c867b00b217040c28125129a117c4cf8d5302423d0c74b80830ab60cf43d582ad1a161dbc04886e116590616341817f824204947a041658d120e840a9c019005a1a2400c867b07fe016420a815308be267c0418d0b0ede1b6433741538d0604de20990248223016429140ef80b2211205ec1251e85018600c867b08560eac0304091934617aa03fc3090312061c19a806d03a9018641a8837085d0166030841d08ca01fc02c838301462c4c1e38243027a0a4413a81e503a901fe1c38cbd0bce03bc6188835067d016620e8c2f0d12003402c80779f0204740484059826e107423280610d1202f400881eb00ee1094324813d001a01640ad852f0a5a176c2e7857b027e044420c40778d0e00340b2807e80b302f409b87910a6601dc0308011001a107402c85b922fa0ca41a240778d061a1c09b8791002202f4344841d00c2003488583292211016623284250c9204f41248353106a00440f5807702a6001c33a805882a707ac006853100ee168c0038972826f1a240068687026e3e9408e9018826f003434480bd083a11945db813704b6106433a852d0c9215ec1b383050616054a03fc00d041e1a1c1a78c4903523c54156807e826f10742328061106a2edc10783e7026e00b457f831f00062b0c5a7833a826f0f9c00686890a6602f420e8061041e24d40bf8687026e0fdc624910b0b722d1c8924137862e19d4232800d084a0ca409e81f9026d05fe33a8465001a0c1c1828a1906fa0cec3248381027a04de37e8bcf0d661dac23d40bd883a1194030867b0032126c41a81370bca02f403a8531087e06141218646826f00340bf81370a2e1c8209bc67b0032126c2a4802d02fe149c20e846500c220d410781370cf6006450c83170936153423283db0182092c09e837d064e1174306417f883a018434481bb06b104de33d8019093615242a68a1908ca0034222817f001a163c09b417f8c9e010c898413787c6239400684050a6218341a1817f215204dc0144327801a0c9c618833f80da10fa0ddc67b08ca006450c8317084a04f424d854d005a092c37e80c1179e2dd4916860d03760cfa237caff063e1d245b144699ffa04747c4413789c204da1e0c52717420f0219dc6cb06760fd41f882a288cb0c6c5c0438183f2092c1c043298cea286418b831b001a1014212813d04961bf41048bcf0d6648b43b589b506521bc4333850d03d611ea1bcc3790ff5117637d846d0d5d0f3e148824b16d10e1618b813c858f14cc12d42719c261b0c1c2897110960c7c18b82c7079e04f41488270838f071c4078c04883b1a2420e800d13cd1076344841c8877048c4e944198d0610621b3c67506ce0cd45e0843a826f0af409b80e4888b0a8c5c282088883120c08e81231e9900d67c08e07006a3fd221dcba50d6110a67c0811d1fe9109619a840e883f19d43e6441d801a1f0a1a4cb87069103761fb800d162e03721fbc52f13120a92058c0b1246a068c080813c858b1a8c162856087cb00345ea430d82f20392031c065002a07dc031813c81f30dfc18483cf0d7603e20c9c6fb16e9027e19a87d70fc901861fb83e5002a126c50c831706361a243418687001a107c2128193002a126c50c8317063600b41868251040211d4029841d013e0182212c6870d061a2400a83e514320c6c18b83f70936107c00681930d0e1a0c344801507ca286418d831707ee126c20f800d023e047480c800d05023f0a20fc00d1f4a3e84186841d82d20cd43eb875487ef0f94202866f0d7a0fda207c37d06110fde1f28c93002a00b41f283e714320c2c344815382a60a5e006839882a71a24343800d07ee3e9c7d18f9d1f4a177c11984ab0af60afc2c081231ea20774299852f0b72173c14b8489027e0d8c44b86fb061221fc3a4815312290fde344800d023a404480d860b202d0f9e34483598d0600341ac43e58d121a0c006867506b33e84006828f8d121a0c0c9c11d2029026e008825113de080202cc01104a2080454487f900b2026c1ac8192834309441008a8908ea014c0d0828f15d90f6e4c88bcf0bb90b46168892487af00040018d9b096223cc154869717a10e4600c855480b308243fc809b00b105360a6829500d22dc43348675040a0f9c13c830506a22b7452343798c9a18b426b429789560a5c44f848886d317045a3407f80fe366a0b7c7d302dd0d960fb820882df05bc3d341718f9e1aec6fa817104190d862bd814509c213c44be842886b70194260894e86af048c80d434f8d0e1a2489240618d6a0d84030434b8d061a1c71443458d061a2489043418d061a24874433f8eda21cc37843398d061a24024912886631a0c3449128862b1a1c3448f1485e71a0c344909e85971a1c34490ec858f1b0c4bf42c3803a123a140c00d05010afe0068f3a856b272c2c2425d84760972155c00d09850a9e0068a028197181c06542a5801a207a062c9cb018909a60068be084bf11a40274245803a11ba120c65707ed08fe1149086807707a401d4229856a))) (q (ReplayFast.packedGroup 6 0xab45cc811d061e405a084c62b1e51028e016804f008a028a083c29f03221162070c1251bd5036e08f90668087010c344843681a300b456b40cd93d20342054c01d027e041c0f340a58d7a035a033c549056d010e02180670d0e196a033c11d0221010e0218067185e1b04344905680cf01c40764043805a010c02281af080a1aec3e68bb10f9e28b42db83790de6179c294857b06c20514001800109c21e7c0f680cd0951010e0218053002e019c60685510cee03f4051c5b90c22023c1b187950e5e0c2c37c802d041e04ac58f802d1cca1a04734408f86120c1c3a4831d176e1c9a033c013002e136c0ac8067011e089c01682610542083c344885d15420d8c1848307065e0c841d583eb04aa2a7c4de89fb0252177a047c0130d12378408e8dd080cf147c344802d01b5010e0298043011e1014585802d00ce0a042e4868906ae0db4016820f1886048c08f8664811f010c016808f0b9200b434482e4811f1014585802d05020bca021c04300a71a2414b4049857a1bfc08482fc808700b42aa80670ce611c424d854d0092010c029813f0b0218342e48123023e1a2479d40538ce61bec23684e103261abc5da87470de1010e029804300dd01261828a9b0eb20122037c3530a9a1524459406780ce1a0c344901480cf04740a9405980ce03fc00e84f501c1015603280a880932e2c52c875310e206ca01cc3170b220c12016c04904e200b2018c01506c9001633a841f00aa0014051803100dd00b602c80490072023c052831f041e00b457f83071c2600541bf833a814b0c7c33a8ac31486266c05180a50f720a743c9878f160a043409e824b0d19023e0248039011e0152077c6750496082417a83ba80ab107c00281651c2602f402a813c817b19d41258bcf0dfa16c4359408f817a012401c8011151200c6100867503f219d40b8837f006207dc26a808e817b012401c806f8cea107c35d87cf0016001400480a31bea0594709837f05fe04f48ec874f04961bf42d386b324721baa01cc049007201a633c831f017900e602c820f00d201bc01c40698d0601a4334804900b203bc0a387cf024e06e47ab414780b201240348669024203be3e781b902d90346068819e80d3012402c8abd00d102f605187cc814b0dfc19a83008147001450c405586fe1aec0b740498092028c02a83cf063e19e457f830706f60dcc09e8b110ee206f45f540a38092015418f87f113d2028a039c31f060e2bfc33c80728147016402a8049063e1fc40b6407397ee06f43e0865504450126024805700aa1b14201805903d2028c077406f8242051a034c6890d06069c89440498d12015402c8069009201bc03980a5017a19d40a68dcf080e15740da85c30a4224bc337414d9b9e170c741912b223e0ae47cf40bd82da1a0c55f4073817a100402c80550d061a24024806f00e61afc8ed8c64817b016402a86830d12012403780730d7e31941ff80a3824206ea039c6bf00e6100415791150cf64772039c0a3225101be03480728093015402c8049014a19d402a806f164e0b240a7884d06f60a4409e8d7d02c9029635f805481472e2c8834049867201240d3407381461fc44108ae50c9618cc5bc807280d3005414a8069164e0a643348c27014a09e40a682e9070901ce1c180730311015602a8057017906ee157815281e719ec50c40bd817a03cc33a81a78242054e34186891f41044634381cc81e72e7c02a40ef8d061a244ee8b9e817b015402b81e480ab01540cc811100ab016402a80bd0a7e3ea202ac05502a602f407780f3034e2da457f8351063e0c1c1e1802d03761a0c0938fb907023d6a0ddc31f060e0d8c01685c1024a06ec2568b23112e227443f88610f161ea416384108377005471b41a7824a127c18f830706c609fc1338859230a00b400a85c1164638da079c0ef00b23ed4235831f00b23904256802d0006004457f83071ba60f0c3418faf01e62da41a88381042a3d52079c3631c82129413f83a304ce478c42c84d1101a021c56c80eb1d4e48b407140ef80b22fbc7c940bd82420154235805502a602f408e811f15fe0c7c18383c3094a01641078fc708ca1a0c8128c53144a283c19d40bd817a015402c802d023a047c7e3805915fe0c7c18383c301de09fc5b4835107020cc2077c05900220c7c183836304ce21644438de52026262c72940bd8242054c0dd405580aa17cc02a80ef024202f43ab849e81df03cc00a80ef00aa054c0908f971f36170434386831f323e5433a81651e722b5475081a702460d8c7a7846506120cd427c40f380aa03cc02a81dd024202f429a81251c6e2d1c2e0849e83bb01540a98bf481df01540a981dd01de1a247ce41dd97ea04843448fa30eae3e9a079c53f01df048402ac15303ca03bc126801500b201547d48fb51f621a0c7d7867502ca1a1c7d98ad50f562864753830b063603cc5b591bd04fe0d8c104830904960b52079c4ab10b2214444388cd11862454367870f088e123202ac15301de016426c824d00aa077402c80f283bb19d42a1801500b204740ee902a832f100401088fb02db1a0c8c040ef81de01647d880f3823a409a077c0ef00b20794200824f04b605b47208fb5042a0a243d58f55092e062c46888d3055a20348c287f31d4e0f5c079416d8d1610c402c854312f212b45a3816d0822220c404889b0c3e) (q (ReplayFast.packedGroup 6 0x1eac040802f1b6105b60ed8b5d054d025e5ec802713960c7c0b4816d012e2fac3948a250ab105b62a089a517c504260b3810882d30c7c11e8bc707ea11ac61f4167836e009c01e89cb06660aca0b2c3ed0775057601e82b51e1505460a6815102ba3374010800d10f21a2477b85ab1d9d057601e8139847a04e20a8c14d001a05440ae831519b905761cb803c82a305440ae8cdc8277154460680fd08da1c9c120813a82a30534006803d1396054411e82e10cea0eec1e083dd0c86146423d8b31165e29fc18d839c82bb003418a41598fe21ab4183414d801a056466e803d02a2057418283091536053438a415d82b2337419b800d0e29054601e815104c62bfa0acc00d041e286a0a8c053029e3374010815c829f00f43cd8679063e1f6c1838b63037a1cb2039caff063e2e043cd833700e505365d3814787a60f2462b893282870dfc1bb8c568273272c5998337122624cc252830907a61d945d340538e46014a09ac23b150d011602290b282570dd418d8300824f026401e4111902600f2086c293007903861fd803c81a301b407140978cf6025a061cf71023e411a04bc235120d020e0218f74809b16ac0664045805a422c02290ee808704747f4402b9ede04848624025a1961a0486b4021804a1a1c0688043004200ac0268083012e25bc424409780ae025c4b787b0812f25bc02281251d8e0a140a386c91d85020e010868312de3472026c04301a2009401580210d0e003402680c300ae0034041896f1e31020e006896f008a3ca4142814702cd01360108683001a25bc791402b804200ac343804d012e04d4041896f1a49025e0158021030a0136343800d012e0134061c96f1e4d0136006820f0106304449c40218056015c3438401005a013401080c3021a049c070410d80ae1004016812700ae0b5c02281251bda170414286c9039237a2061c0210056015c3418401005a049c00685a08043013401580570d0e0034200802d021a04447128f272276008454e88fb09a2030c2e44111801a015c200802d0222008454e88fb09a2172438e812302c904460228dc11c36389c14288ab0d92214471188cd092d0436341800d032e3882026c02b00ae1a1c022840104c200b4088812b009a043470a81278042049c47d85c8821b0484086404d8d061a1c1a5804d223904ae0069119009a3892088c02b022204ac5fa8083801a00b400b845f171619cc11084bf010616b42be86d682571a0c0158057001a1684022840104c2008402688fb2012048c0a1411180ae011400685bb001a1004130802d0042013447d8389200d00ae0068057005604e4088402b8256049401580570862053c141814c829f101c6d98e2d1ca22ebc0108cfd115504ae02b802b001a10c4016822b025605361db880d110e1a0c2598615081a1044283859708ae21bc4708a8f0c360844498412b805a00341158db71c663a24010827716d500ae015812b027304941138057008a0a145e48aa1107a0d8c8ae830716d60c2c7168ebd05f63b1a095c02b00ae0034088c227008a00b41158bc9154220f41b1915d060e2dac1858f191e520bec71940978d06003409b402b805604940908097035504364ce8dd6812f015c6e3899d153a401472681511d7100ae341814d021a015c0068137133a2a747838151221900960218057029e010c0688025044e2b2c223802b02422cf429f402b9596111c113800d167a2112012c0d1029e010c012802b012e049409089cd1e7100ae113802b0d062b2c088812b185a117c61e41118d060444095c28302562a84154836302720c220a7c04300ae0344021814f02b205a4518818482d305a401280451596111c0b7812502da378a0b7cdb51b7217048c541698d0600b446f8127024217244128a311f29053e02180d1029e2c0c086414f804a1a0c0b4816f029e28c4006816d2271053e006814e82df003470d8db702db243c1db416982d200345658a3108c244520b4c00d1c4229a4707414d801a05346db4165818640720acc4011616237a0a7ca311d15050e01685c8809b2674010840111f600b410781bf1636050c026885b075e042c12b409792c200347c9811d012d05360068e7d133a3a2a088c00d1cfa29a4745410d801a16ea068c0d1008600b4006843102f5010e34483a1021a044434480430d0605640a7870302ca045c0a64165880605f4390414f808a053c895912f050a0efc7cf41598d060564381814f02990566022814f225644bc74184b30f56062c10885f8829f1af405080da829b23fc5cf410d8d1227f434483a100861a24088810d0d0e110c198853b2259043608684af021a0534092814f0eae405a0a7c0452035053689582850956210c7cf4147850a2f242fa849682570a0c55141118d1200b4181410d821a04740b9410d88863e7206dc43b1e76047c7e140a383c61512029c46313bd010e02180530d122fec0d48c2f10c5014e02180530d121a0c62c8ac92251014e34486830d7a316405080db1f41010e021868900a62fea021c0430d1210dc01687390d06028c00b810d02223e84339826f1e76139424d812302d218342e4410d805a013c506810c81471ce4156802d009e01140518f9d1c7e22bc42888cd07f227646e885b30bbd028e39c89f5005a013c0868c0d01fa154433b85b9005a013c1078b35014612242588c48821b) (ReplayFast.packedGroup 6 0x1f02022c04b072216cc12c80450aa214bc5068053063a2a9429680410efa2acc33b800d176e0a8439389eb082e169c0478573071e02943d08b4f0bee0c64024814d009e19dc08e80b9084e2e544d480a8817304741cd851b015302a40618131134e26bc05c89368187276c4e182850ad102a6096812913e2254c05c8a2e814b012c2a8852f0a5a18b42d980410efa003437284210be226845f9408d8c6e008487240538aa214bc33b872f0f2a0c1a025c04b07221544297852d00821df41e8800d166600f41e281e1071e2c5a022c0450646014c04680a9014902ae3448f5c8153003434081531eed02960068f7100423e04410843b057d02361c8811080a70c8c18483050722023402540458aa214bc296862d072201043be83d1001a01140258b33007a17a41e2858f03c2190c35e842080971544297852d0c5a155433b800d07fe012c2c786550cba190c21381ff0389012e1c885b30cee012c3b4813a808b02941c885b3008a096434a85510a5e14b43168a0d008219dc00683ff00a6163c297852d0efa00348ee82a1011e1e543bc82ff1532189c1a08f6c80a7283432a81c0808b1544297852d0c5a01043be867707a2003459980a8808315440068041008a014c07e852d141a0e44316810d162e163c3d081c080a7035c0a484a3008a2acc33b855107a203f429683910926175c24c803d01f6109a022c04509de01060228551197a01040298447085a00f445e40538082219407f80410156010402980f1094e154465e800d0212030a078c04100a621942a88cbd001a260c60680fd13c6005c2b185b90b9200f431b80f109a610d48bf848a821335ec2698899111a1c0421a40ff8c6e02ae1c8803c808328342a88cbd15660f4407e852d0e161764055804101f72dbc25440f19cde3dc44139082815719dc5598a450aa2109c3858b9507a203f44238cbd0bb212a2022c677192600b41078ab3001a1a247d380ab004201140ac889110420652055c00d0d12035c362802121dd02a64f5858f0aa214b433b85a70e5a0c745db4097898202ac28d82e2811b308c01e40818bce13f202ccf79023a3fb202ac11f209100ae1428730801f0a2435c8411110620248ae8bd115b209943ef80f1151e0ed442f400980122c2a005c1890336060a004c40501020024016808d024a09b2004c009080a0332004c05508061014040800901f64342004c405010201541ff802b080a0204336800b00aa013c02c84010012432c13d90b309560a1400784d10dde1bd436986b911a246145b6400f91de114a004c4050102015407d8405010219b413d800b00aa3374269804f00120c2c85b8587050a197a004c405010201540048401001e0c141838b81078602a407f832f027a042c04b84050102100401240ff99224362054c405010203ea04bc2530add0156010866d04f6101420086890d25002e02c80090016003c07f80df00aa0fc404b81770b8a0bc4161409780aa0fc40048059001603fc06f81cb23221344336827b080a02041ff8401001e0c1c4ab814104a602b4253809701520424010852282134314865844d21ad025e336827b080a0ffc2008403012e02a605480fb824a2b6a054c0210331025e04b80210766439a04bd0c514fa434202ac00900b2002c07f80df0396003c04b8307162604f40d183a900a9025e0048059001603fc06f866d04f6003c1ba8177053e015202cc66d04f603ec1f883e9053e025c20280810cda09ec1f882d300b203fc589800b001e02b4906861702ee02a40aa82450d4a2dda07dc0970cda09ec2028081001e03ec169813d06ea068c4a0805481f7002400782eb021615ba04bc3cb081d02063358819045100be01e802f0fee020404b867505f1025e04b803d01f600041058219060903ee01e80971226272c07d823d02d20fd41dd8a85178e14ac18340fb810200bc17c87f6810304940404097810200bc3fb803d13960c7c18d80fb06660cdc1ec813d012e03be33a80ef07760bbc47c40fb807a020401787f7015e04941b540af86360c7c09c8ba7028e0c2204bc12505f1017e4e58011003e08ec02f831b0ade106c4e58451043d017e4e58135060a1f9c02f833303ed02063fa8ebe805f00f40db8333012e00bc4e5845b03ee1f9a017c081012e0c1c0db8333007a272c0b38bd90cf219d43ba8a150cf60424013816d02ae157432a865d0f762c940fe8057023209cc1d184c50c3202bc01780fa812f02040db8333007a19e450a86750cf62f6401389cb06160c6c10181fb027a2adc176856f02b9020601e816717b2272c40c8097142a0204185831b02de05940aec15d1d7e36ec75c8ec50a7209ac760415d82ba05c20b2c027047a2eb40b28bc682bb19fc0ae416f807a0c6c26f4081807a0204013835f17b2073c0b7867f02e30494793416f807a2f64013808106be073c0aec1251e450206040827f007a059c04b8a1517b2042401389cb036e0ccc1aa81f701f6057429a81251c5a0da402b8ebc82bb00f42f788b50daa09f446883dd110e22dc2b54081807a272c0b38bd9012e081c11e8775046e206410680150226241c2ae8a150212009c182830706ba0ccc1ec8273074e18640b6865d02ba00bc32a84ce805f009c0b6855d142a00bc3d5808082bb057433f8f08810322dc0408bd717be1cec71a402f8aba28542d2850f116e)))) (q (q (ReplayFast.packedGroup 6 0x2bc33e8bf90c8a1c94268830b00e60fdc2dc80a703de21048c2848b02e9014600f832d066602bc05f8307062601440a88099137201cc0a180dc80a302d40288069029d0146028801f06660cb405f8307015e0c4c1fb834301b61c9406e8b9f0cea02bc05d40db817e0c1c00f8333018a0fac15d8b25071603f435d8c4a817f007c199832d015e0c6c18f813d01de014405dc00d02c6036a028c00d022a036a00fc0af10260c241828a9b149600f40038001003e2bfc18b876501120f8c8fa8169059a0d2410e81fb03e62e7c31480dd00a2028e32b864f0be20a92044c813007a315c511813c80fb039407480651739014633d80190936153403e84cb05c500fe0628e7b004202bc739400f80a20084144800f0966045434080a30a6614f42a1852f0a5a00fc6cd87df06c60ed418480891012203444188d1081a263c36984490f561ecc16d886d02bd02261da82890e062f4404482d907260674414881523ae0ac41b880b5016e02ec3be87ab0d361d8454181b114f500fe14484b310b2214440688cd17a202244c786d3151e1ecc01f40a38d020144144800f0966045420886b9110620248ae88c517a202246cd87df131e2a3c1cf83b50f5621b2028c0510b72003c06280a30bca1a2405f917d0a86188434280c5015e3e2a05fc0c5001a1754057863681470454062868520aa02bc344904280a3003c381840707ee02bc06286890c41003e0078051018a11a2028c051092201ca028c167001e0454062868121e630bc829400f8966147c144800f00a21e14044844f08961124226880710162034408885911a2366c3ef898f0da6473c1ca83b50bfe0b6c0af88d711c2238c46d8b65102a4afc4588b572412151434280210ebe0ac4219813302920474096823106560d3443381d903be02fa028c00f0966045428f8051131e234446988870fe610343ef844b0726028a028c39f051212cc0978bd100a204a42e8412f873e12cc4048883081a04a622580a3826218040514051873e18043408a8f11c2151c098819c801f0a24259811508221ae444088831112221c446880922ba23148d58bd1010a02246cd87df131e0b9c284839f0c0a0ed434280210d022a3c00791d111ae238447188db00a24afc2a38b57241202ec0ce811d025e04a4195859f046221a43af85930b3a10d208ac685022a02bc494411582c21a240a980af0d0a031408a41618042058445e411b823610220bec485209505ee055811d1f9d05de8a3803c82e7097c84f4171848615cc152416986fa47ca057cb33066e244c05780d680fb003403e4167890201ca087c2ed021e258a086c721021903ee62b803081a3045c039408d8c6e291427740738082023407d8167004205c403980d102d205560aa8fce82d3008408e818080e711943918073063e19e45db816908de08ca0b8c08d0e46059c010804102e201cc622417182ce008402080d11889059e0b380c50c42031400681710d123fd20b8c0c5001a04740b7c6891f0105a63918b81060a119c3cb416781a20234062802d0cf2059c31040fb818a03ec7fb80c50c7503ee07d80210c6d03ee07d80d1807a0b3c06b82171372204c0468405031a01b402082930666084c5de82f105ee006c06880df09c209a40bc81c281f703ec33c808d02cf324c039408d811a059c01688bd13720a4c12e4167811a19e40b38c93029d059e0468165805a22f2046c5c9011a013c01e8165004218dc020812302ab00842218fe282a7031434f408d8b92010404686c0818f00846c1408d818e1724062808d02a605343df408d818a003431b86890119046e0068b1704d1039e12181d0818f10140aa84b50ce2010400680d710260a4c4dc83c5059e0ccc478824706321d442a781bd10461ca4354816700361bb406380e504d2039c20440c7818e046c378864f1129059e032877f01d2040c27a860882ab172402080c5001a05540328c2502ba0a8426486c102ce05a442e8f9d1d02063c25989fe82d3152c06281231ca2407c7fb85bd0ac9059e0a9816502463ccc0e38e4682cb0314220415d883a22f20aac00d02aa036a0acc00d19a105560ab85c902aa1a2431b415582aa029a0abc0d7102626e416786ed06661c1c3bf80470215055602086c102a703142218440829b008422040c5880a47740628689001a309c06d4149851a04cc09881f10fc61d9a0a3c325132504d63fd85810b7d0386327865d07c903160708135018a0ccc1bd830881c3038409a413b851a1f2a09ac6bf04f622f208cc8cd040209fc24b4111a0961a1402b9046821b0f54061c0c3219d03be11e80ee81630004058403b80762972002c0690009026e33a809a8217035c3124097802e025a05ec3f10179027e1f0809e81871a2406140b987c202e2084c01704dd03fe00b835a81fb2f1406b40fb805a18da017c151005d03c61f883e9054620b206cc63d0c721faa064c2291f9d002e003802301b2002c0ea864b019100ee011803a81af008c01e40c388620f5434090dc81730f7c1e68310811f023c054cf7b001a1a147b8408f801a3dc404780a58d023dda047c6490096014e21288bc80970064238867b0636126c09e854d0496082417a89c116ea04fc3fd86310bb2176c1b786f0809327e47ba40458a520d82020c1d700961544029831d0a5a01043be867707a2011459989eb0a6e) (q (ReplayFast.packedGroup 6 0x1eac474871311d6239c406918522ba04744608e4880270004027867b0d7a10143374011805a002e06280070c41002643e9177190100060008689018a0024006842880130084000c007006a0004004863700e203b40054009818a001c008800121020024735803500820164258801309de04ec1878f6c802703140038001001a42cc01a8bb10d0242e2000c0110002001c006801a8003001c01a804100b20024062802b000218dc046809300e217942dc80ed10ae0db40884001818a001c004802b006a010402c8011090200dc2e48001097213ba000c011090200dc2e48007001200d402086bb01f202cc5d880130072176401d801f00461f3c0e88003000207b40a2403b9cea381486e822f09d500e6003800d09fa030a009c0351762001c00880b3090200dc2e48013003e24fa01bc0350012001c02080590e4613bc3d58c350067276446991ab090d007600380c6801f001c0068e5b208a003c8234011806e004400e8009018a00cc33a809b04a203c4082856e8067001c01b80110a0601cc0198009018a003401c831b007604f404f810c8077004400e8105049215ba019c007006e0044281807300b218dc0f58009018a003454480f3099200ec01c80f91c261aec09e824900660814321860309c211e201dc00709de03143d58b5f060e0c141e1838b074e0e8c57e803b216239b410a90448077001c062800d0076003c14490b280770034003810d1cde1a0401f4037806a006433d8a19006e00d4003803b1762023c391811f02f900ee01a867b0032126c01b80c5001200d400c867b01e20104299854916a601e40a58777000e13bc1858059018a00343d58713021a312400588eb11ce1a2c05e8289101a457446285dd04ca281c04282670da21b544e38b1d076a0e4c28082db01a61d6c8e84037818a002401a80190cf603c4003804100b210143e6849b09de0184299854d0a922864185831b05a200dc09f84e1007a04f401d86ff0de21f14022836300fe16e43d5871311ee1e1a022c007008201643d5871311ee1e2201ec7d7013e1bec378403b827a074420540378cf6006450c8041026a0de419a804a806b002401a8007188900d60038031001e30d2018c00702b1006e0bd90828013006c006800719a2002401886851fdd00c6003801b0012003408e8cd10d0a3dea00dc021018a003400482ca802f001c0068c952191002e00380c5001a42f434290b28013002404985cb022e019407684ff074a0b143e2853307e6129c2f285b9090203140a68007018a0164046800b082242c400ac0c72089002e44189090f561e1a004c00900ca002c00a8073002e19ec2728a190046192418d801b0556025c0818109035a28ac04f81f68037002c00b80150cf6286418d8649140204d419a8062802f005c0058073080a0e3400a8009000e19240fb801b027a018c15e81010b8a02c40d284c50a160c3451c401b87d60c6c3284017801600b400380528017002c00480070036005c50088bc802f008c00480170555008e2bd85490a59005e00b8065018a138408180ff098202b408382bd05ea03942fe87730de205e407a401f808213f402286f280370084062800d0882006c140828e8017002c06880810012001c062801f00b213bc0ac802321023db470084bd2161008e0038637004604740aa4023800e18dc05584431edd007e01080d100f603140068405051611a400d811d1fea0ec44808ff280370314006816e80170574003c00d015e007c199832d00a230bc039801b1056119400380010046086409e83b9006a0bfc00581f70062030433480e1147213142ed923501aa043a01ac0af00a2006c00f882b0002086c196800700460ee41998465027a08646178073060e286407e868d0cd20bd44ae8a388037014461780730e46007c19680af018a0034202803d01ae26e4167806d031a089402d817104860ef418382a5061616e400d80e30de203ac023851d173a451c01b803521ca16d484d91231f3a10e48824035801a0d1c0f7883b100200d42218398806b03140068034806f1a1401b90af1ed64264856860b214900de342800d03de00dc2da91111f5a387c25e9142806f21048c2888710762004342848b086600dc6eb8e15190238aa00dc051015e007c196803d01ae26e41678405031a016c12182a502f20ccc0b88307028201b461780c509c2033c0e1801b0e6e184c01d86530cb2181c30787630b3500ee0288c2f007a0b3c00d8737015e007c19680d7137210140c6805b04860a941998171060e0504270806d02f2033c0e184d1018a003401d401b815e007c1968051007a035c4dc82cf080a063402d8171060e30bc039857f003500ee42e80af003e0cb4028803d01ae26e41678405031a016c12182a50b7230bc062800d019605cc2d4803b0915006e057801f065a014401e80d713720b3c202818d00b6090c15285cf09c204fc321833302e20c1c0a0806d02f230bc06781c3038a042c033801a80b701b460b80df09c2011c17b80951739014600f8333015e039c0288127007a035c4dc82cf00b6046c07282f7014601f439b92230de2108c57a87d880b71aec20287cd00a200f4167812700e6007c19680af02b601a4339817702ae05ac00187d1054a173443d830706420fac085805b00de022a034c4050f9a014401e89b9044a049c03985c901ae) (ReplayFast.packedGroup 5 0x33409580068063272c10e8a9b000d00ae0118021006200ac01a882f098d00d6002800a806300c4199831b18ae26e2019c00102fe04da018c001005620bc18381f5019900ae11c89b880532fd40009116804b02bc4e5823d0cea0ff41038333063603bc09e40238042008c010802d1411008e000802d1eea000401680428043007c000823f024a032200fc0210025007600088df0b75004e009801b8002013200bc477047208dc0138019139e051c07b8312802b009c06c80b903a9004e0cc80010a45004650480010105003e00080cc801b272c16f831b01f5002e000843680130004114823d156e206c37086e6800b00040028689009200040028689023a04847f44005800208a40028139000213b2002c0050d021a2446a86810d0a00240578fb680130484002c0010d1210c400280af09f5001e1668088800b0094000c0010d12003406280770042000600580050002001c00486370886005a000c007001e01640048637001600142218000801f00240394001800e002431b800119ba004c00690c109a6002c00281e90e06003c2e4808109de006c1878f6e801f002c009801c8013002c00980070d7a028400a800b000a001c00f805d09de004435e85e900b21eac14280a100260efc011800f0012234c091898f1c91008e0058005050a001c00f805d09de1af405080110bd2016403589431e9616e41d6401f802e001c002801f00160a1400886bd0bd20164006802309de0fbc2998bff09663122011c007000a002c142800d0f5600240e98c48803f001c00886bd0bd201644cb84ef0046007a00bc013002d008e0058005050a004c1df8016803f001c0544013800e0314310801118b2001c31b80130062001c0208059000a0c3c00886730002337464984ef09a6006e00287ab050a2cd4004848b11da257a009c0110ce6001c31b804100b2324c277800503d200347b886850f563dec79a80330046048c71e85c90212139416040118062001c3408cb2801300148d587f3119100160008007009e00b400980050c6e12540528001009e00b400380050c6e125461780130d020152002c0070002013c0168011188a001c000804f005a031400d800509de1204039805900263374004829b10fa372c08c88968013001c000804f005a004c66e848100e6002402c401b8026001c000804f005a3374008848100e6016434090c700123dda009c0070002013c01681588023000402780190cf600b40038a19011e00340088cd10d0211fa008c011000e00040b2804e8023001c000804f005a031400284ef19ba00340d080190cf6126c2998a19011e0c2c00986370082016400884050052))) (q (ReplayFast.packedGroup 3 0x1344017801d00f60a2425980311c42015c5928e1b0992044c4ea822d0d1e266405b8a7680631154019402f8002370422a8f22803b009c200805f000600942238009003a00046db84551d15009602f8003004e009400080270802003c4748852804b004c000843d004a0a2425982a90dea103444188091136021c02b89d709a2161c143402580260a242e84003805e009c2008003003b23a4007400380ae007400d8001004e2f1c16e8003047a19d44e580af0f360eec00a802505de0274708818301990076000802700be02bc0b6865d138a134400e8013024204942f98ad31c6d001e0108023000200c411c80351b0a) (q (ReplayFast.packedGroup 2 0x20c002c001000e08a433d80050016005c1844007800208a41ff800700320634007400780360004114867b006a11dc11b82390666003409e801500c2384c0078001045200645a6867b002e01d40c380910c5a18bc3f54003806a008401180290056001c00080130006009c02f8025088e00245f1881b0d36) (ReplayFast.packedGroup 0 0x1f0022000c0008228800707a40018021005a00145048001005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40959 : (runProg 6 (evenMask 217) (s40959,get4 s40959 0) p40959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h74 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40959 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z7342 u75 75),(R u65 Z19 65)⟩,⟨Z927,Z5094,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5950,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),Z6806,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z263,Z3633,Z7489,Z263⟩,⟨(R u54 Z1099 54),Z5287,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7001,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z382,Z3863,Z7672,Z382⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5484,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2044 48),Z6316,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),Z7116,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z664,Z4812,Z664,Z664⟩,⟨Z1507,Z5747,Z1507,Z1507⟩,⟨Z2227,Z6577,Z2227,Z2227⟩,⟨Z3109,(R Z7229 u74 74),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,(R Z7375 u75 75),(R u65 Z118 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5144,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u48 Z2404 48),Z6863,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z290,Z3670,Z7537,Z290⟩,⟨(R Z1144 u118 118),Z5330,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1920,(R Z6200 u74 74),Z1920,Z1920⟩,⟨Z2668,(R Z7043 u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3886,Z7770,(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1359 u74 74),Z5508,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u9 Z2087 9),Z6368,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2990,Z7151,Z2990,Z2990⟩⟩,⟨⟨Z697,Z4887,Z697,Z697⟩,⟨(R u96 Z1546 96),Z5775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6648,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3154 u121 121),(R Z7259 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z175,Z3495,Z7409,Z175⟩,⟨Z1022,Z5189,Z1022,Z1022⟩,⟨(R Z1814 u115 115),Z6064,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u48 Z2457 48),(R Z6910 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3759,Z7588,(R (R Z323 u3 3) u5 5)⟩,⟨Z1186,Z5386,Z1186,Z1186⟩,⟨Z1963,(R Z6240 u75 75),Z1963,Z1963⟩,⟨(R u113 Z2724 113),(R Z7062 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z518,Z4742,Z7807,Z518⟩,⟨(R u32 Z1424 32),Z5634,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2155,Z6424,Z2155,Z2155⟩,⟨Z3018,(R (R Z7182 u74 74) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z742,Z4957,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5812,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z6741,Z2312,Z2312⟩,⟨(R Z3208 u118 118),(R Z7297 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z192,Z3564,Z7452,Z192⟩,⟨Z1042,Z5260,Z1042,Z1042⟩,⟨Z1848,Z6112,Z1848,Z1848⟩,⟨(R u112 Z2483 112),Z6937,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z348,Z3831,Z7644,Z348⟩,⟨(R u32 Z1216 32),Z5440,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2013 119),(R Z6272 u75 75),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2823 119),Z7093,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z618,Z4775,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5702,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2188 u74 74),Z6492,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3074,(R Z7205 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5051,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5852,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2337,(R Z6770 u75 75),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7320 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7356 u75 75),(R u65 Z27 65)⟩,⟨(R Z932 u81 81),Z5101,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5960,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6821,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3641,Z7495,(R (R Z272 u2 2) u5 5)⟩,⟨(R u54 Z1105 54),Z5304,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6168,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7009,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z389,Z3869,Z7735,Z389⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5492,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z6323,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7131,Z2962,Z2962⟩⟩,⟨⟨(R Z669 u73 73),Z4843,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1512,Z5751,Z1512,Z1512⟩,⟨(R Z2237 u75 75),Z6592,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7235 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3451,(R Z7381 u75 75),(R Z139 u75 75)⟩,⟨Z993,Z5157,Z993,Z993⟩,⟨Z1760,Z6030,Z1760,Z1760⟩,⟨(R u48 Z2410 48),Z6872,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z294,Z3701,Z7549,Z294⟩,⟨Z1148,Z5359,Z1148,Z1148⟩,⟨(R u54 Z1927 54),(R Z6206 u74 74),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2672,(R Z7047 u74 74),Z2672,Z2672⟩⟩,⟨⟨(R u9 Z460 9),Z4512,Z7776,(R u9 Z460 9)⟩,⟨(R Z1383 u25 25),Z5557,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2110,Z6380,Z2110,Z2110⟩,⟨(R Z2994 u121 121),Z7157,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z717,Z4906,Z717,Z717⟩,⟨(R u96 Z1556 96),Z5781,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6672,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7265 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z180,Z3510,Z7417,Z180⟩,⟨Z1027,Z5213,Z1027,Z1027⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R Z6919 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z332,Z3763,Z7595,Z332⟩,⟨(R u119 Z1190 119),Z5394,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z1973 u118 118),(R Z6244 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2749 54),Z7068,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z531,Z4754,Z7821,Z531⟩,⟨(R u32 Z1431 32),Z5648,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6444,Z2164,Z2164⟩,⟨Z3035,(R Z7188 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z749,Z4977,Z749,Z749⟩,⟨(R u96 Z1602 96),Z5816,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2318,(R Z6750 u74 74),Z2318,Z2318⟩,⟨Z3234,(R Z7301 u75 75),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3586,Z7458,(R u65 Z226 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5265,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1853,Z6120,Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z6953,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z352,Z3847,Z7654,Z352⟩,⟨(R u96 Z1229 96),Z5459,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2017 119),(R Z6286 u75 75),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2833 119),Z7099,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u9 Z624 9),Z4782,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1481,Z5712,Z1481,Z1481⟩,⟨Z2202,Z6542,Z2202,Z2202⟩,⟨Z3080,(R Z7209 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z883,Z5059,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5862,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,(R Z6776 u75 75),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7325 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3384,(R Z7362 u75 75),(R u65 Z64 65)⟩,⟨(R u51 Z943 51),Z5107,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5968 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6842,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z282,Z3656,Z7506,Z282⟩,⟨Z1122,Z5308,Z1122,Z1122⟩,⟨Z1901,(R Z6176 u74 74),Z1901,Z1901⟩,⟨(R u51 Z2635 51),Z7021,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z398,Z3873,Z7746,Z398⟩,⟨(R Z1329 u25 25),Z5498,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2065 112),Z6341,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7139,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z677,Z4865,Z677,Z677⟩,⟨(R u32 Z1521 32),Z5758,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2241 u75 75),Z6608,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3134,(R Z7249 u74 74),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z160,Z3456,(R Z7395 u75 75),Z160⟩,⟨Z1012,Z5167,Z1012,Z1012⟩,⟨Z1765,(R Z6038 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z6889,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z298,Z3713,Z7568,Z298⟩,⟨(R Z1173 u55 55),Z5371,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u54 Z1934 54),(R Z6212 u74 74),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2676 u115 115),(R Z7053 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u9 Z466 9),Z4712,Z7784,(R u9 Z466 9)⟩,⟨Z1395,Z5583,Z1395,Z1395⟩,⟨(R (R Z2135 u73 73) u121 121),Z6398,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2998,(R (R Z7173 u74 74) u75 75),Z2998,Z2998⟩⟩,⟨⟨(R Z723 u74 74),Z4915,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5786,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6713,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u54 Z3167 54),(R Z7275 u74 74),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨Z184,Z3517,Z7427,Z184⟩,⟨Z1031,Z5220,Z1031,Z1031⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R u112 Z2475 112),(R Z6924 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,Z3816,Z7605,Z336⟩,⟨(R u119 Z1194 119),Z5409,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1977,(R Z6256 u75 75),Z1977,Z1977⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7075,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z590,Z4760,Z590,Z590⟩,⟨(R u96 Z1444 96),Z5668,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z6458,Z2170,Z2170⟩,⟨(R Z3048 u121 121),(R Z7193 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z773 u75 75),Z5022,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1606 96),Z5834,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,(R Z6755 u74 74),Z2329,Z2329⟩,⟨(R u119 Z3251 119),(R Z7308 u75 75),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3614,Z7465,(R u65 Z233 65)⟩,⟨Z1077,Z5277,Z1077,Z1077⟩,⟨Z1858,Z6138,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6964,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3853,Z7660,Z365⟩,⟨(R u96 Z1238 96),Z5471,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,Z6296,Z2021,Z2021⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7105,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u9 Z631 9),Z4799,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R Z1489 u25 25),Z5724,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2207,Z6560,Z2207,Z2207⟩,⟨Z3093,(R Z7218 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5066,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5866,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,Z6784,Z2345,Z2345⟩,⟨Z3326,(R Z7331 u75 75),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3395,(R Z7368 u75 75),(R u65 Z71 65)⟩,⟨Z970,Z5137,Z970,Z970⟩,⟨Z1752,Z5992,Z1752,Z1752⟩,⟨(R u112 Z2390 112),Z6850,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z286,Z3663,Z7529,Z286⟩,⟨Z1133,Z5315,Z1133,Z1133⟩,⟨Z1911,(R Z6188 u74 74),Z1911,Z1911⟩,⟨Z2647,(R Z7038 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z404,Z3878,Z7752,Z404⟩,⟨(R u89 Z1337 89),Z5504,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2073 112),Z6352,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2986,Z7145,Z2986,Z2986⟩⟩,⟨⟨Z689,Z4872,Z689,Z689⟩,⟨(R u32 Z1532 32),Z5765,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6629,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3146,(R Z7255 u74 74),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3488,Z7402,(R (R Z165 u2 2) u3 3)⟩,⟨Z1017,Z5184,Z1017,Z1017⟩,⟨Z1798,Z6048,Z1798,Z1798⟩,⟨(R u112 Z2434 112),(R Z6902 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z309,Z3724,Z7572,Z309⟩,⟨Z1180,Z5376,Z1180,Z1180⟩,⟨Z1954,(R Z6232 u74 74),Z1954,Z1954⟩,⟨Z2680,(R Z7058 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z475,Z4734,Z7797,Z475⟩,⟨Z1404,Z5608,Z1404,Z1404⟩,⟨Z2146,Z6412,Z2146,Z2146⟩,⟨Z3006,(R (R Z7178 u74 74) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z738,Z4931,Z738,Z738⟩,⟨(R u32 Z1576 32),Z5807,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z6730,Z2295,Z2295⟩,⟨Z3191,(R Z7282 u74 74),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z188,Z3524,Z7445,Z188⟩,⟨Z1038,Z5252,Z1038,Z1038⟩,⟨Z1844,(R Z6104 u74 74),Z1844,Z1844⟩,⟨(R u112 Z2479 112),Z6932,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z344,Z3827,Z7616,Z344⟩,⟨(R u32 Z1209 32),Z5416,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2006 119),(R Z6264 u75 75),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2816 119),Z7086,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4767,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5681,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2184 u74 74),Z6468,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3054,(R Z7200 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5028,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5845,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,(R Z6765 u75 75),Z2333,Z2333⟩,⟨Z3260,(R Z7313 u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z244,Z3618,Z7473,Z244⟩,⟨(R Z1091 u81 81),Z5282,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1865,Z6143,Z1865,Z1865⟩,⟨(R u113 Z2557 113),Z6975,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z377,Z3859,Z7666,Z377⟩,⟨(R u96 Z1245 96),Z5477,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z6304,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2865 u55 55),Z7110,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z648,Z4807,Z648,Z648⟩,⟨Z1501,Z5743,Z1501,Z1501⟩,⟨Z2217,Z6572,Z2217,Z2217⟩,⟨Z3103,(R Z7224 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z923,Z5072,Z923,Z923⟩,⟨(R u96 Z1656 96),Z5870,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),Z6794,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,(R Z7336 u75 75),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z7353 u75 75),(R u65 Z20 65)⟩,⟨Z929,Z5095,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5951,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2363 48),Z6810,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z267,Z3635,Z7492,Z267⟩,⟨Z1101,Z5290,Z1101,Z1101⟩,⟨Z1873,Z6162,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7002,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z383,Z3864,Z7676,Z383⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5486,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z6318,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7117,Z2946,Z2946⟩⟩,⟨⟨(R Z665 u73 73),Z4817,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1509 89),Z5748,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2229,Z6578,Z2229,Z2229⟩,⟨Z3115,(R Z7230 u74 74),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R Z7376 u75 75),(R u65 Z126 65)⟩,⟨(R (R Z988 u81 81) u115 115),Z5145,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1757,Z6008,Z1757,Z1757⟩,⟨(R u48 Z2405 48),Z6866,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z291,Z3672,Z7540,Z291⟩,⟨(R Z1145 u118 118),Z5336,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1922,(R Z6202 u74 74),Z1922,Z1922⟩,⟨Z2669,(R Z7044 u74 74),Z2669,Z2669⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4172,Z7773,(R u9 (R u1 Z417 1) 9)⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R u9 Z2090 9),Z6372,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2991,Z7152,Z2991,Z2991⟩⟩,⟨⟨Z705,Z4900,Z705,Z705⟩,⟨(R u96 Z1547 96),Z5776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6652,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3155,(R Z7262 u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z176,Z3496,Z7411,Z176⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨(R Z1815 u115 115),Z6066,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u48 Z2458 48),(R Z6911 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3760,Z7589,(R (R Z326 u3 3) u5 5)⟩,⟨(R u119 Z1187 119),Z5388,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1968,(R Z6241 u75 75),Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z7065 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z519,Z4745,Z7815,Z519⟩,⟨(R u32 Z1425 32),Z5636,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R Z3022 u57 57),(R (R Z7185 u74 74) u75 75),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z743,Z4959,Z743,Z743⟩,⟨(R u96 Z1599 96),Z5813,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,Z6746,Z2313,Z2313⟩,⟨(R Z3210 u118 118),(R Z7298 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z193,Z3566,Z7453,Z193⟩,⟨Z1044,Z5262,Z1044,Z1044⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨(R u112 Z2484 112),Z6939,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z349,Z3832,Z7645,Z349⟩,⟨(R u32 Z1218 32),Z5441,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,(R Z6282 u75 75),Z2014,Z2014⟩,⟨(R u119 Z2827 119),Z7094,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u9 Z619 9),Z4776,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1466,Z5704,Z1466,Z1466⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3075,(R Z7206 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5857,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,(R Z6771 u75 75),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7322 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7359 u75 75),(R u65 Z30 65)⟩,⟨(R Z933 u81 81),Z5103,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5962 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2377 112),Z6822,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z276,Z3642,Z7503,Z276⟩,⟨(R u54 Z1108 54),Z5305,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6170 u74 74) u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2628,Z7016,Z2628,Z2628⟩⟩,⟨⟨Z391,Z3870,Z7739,Z391⟩,⟨Z1307,Z5494,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z6324,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7135,Z2965,Z2965⟩⟩,⟨⟨(R Z670 u73 73),Z4846,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1516,Z5752,Z1516,Z1516⟩,⟨(R Z2238 u75 75),Z6596,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7236 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R Z7382 u75 75),Z141⟩,⟨Z999,Z5158,Z999,Z999⟩,⟨Z1761,Z6032,Z1761,Z1761⟩,⟨(R u48 Z2411 48),Z6881,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z295,Z3703,Z7555,Z295⟩,⟨Z1151,Z5360,Z1151,Z1151⟩,⟨(R u54 Z1930 54),(R Z6207 u74 74),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2673,(R Z7050 u74 74),Z2673,Z2673⟩⟩,⟨⟨(R u9 Z462 9),Z4536,Z7779,(R u9 Z462 9)⟩,⟨(R Z1386 u25 25),Z5558,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R Z2130 u121 121),Z6390,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2995 u121 121),Z7161,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4910,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1557 96),Z5782,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6704,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3163 54),(R Z7266 u74 74),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩⟩,⟨⟨⟨Z181,Z3512,Z7421,Z181⟩,⟨Z1028,Z5214,Z1028,Z1028⟩,⟨Z1820,Z6076,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z6920 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z333,Z3764,Z7598,Z333⟩,⟨Z1191,Z5401,Z1191,Z1191⟩,⟨(R Z1974 u118 118),(R Z6246 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2750 54),Z7069,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z565,Z4756,Z7830,Z565⟩,⟨(R u32 Z1432 32),Z5649,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6448,Z2165,Z2165⟩,⟨Z3044,(R Z7189 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z764,Z4984,Z764,Z764⟩,⟨(R u96 Z1603 96),Z5825,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,(R Z6751 u74 74),Z2326,Z2326⟩,⟨(R Z3235 u55 55),(R Z7304 u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3589,Z7459,(R u65 Z227 65)⟩,⟨Z1070,Z5266,Z1070,Z1070⟩,⟨Z1854,Z6122,Z1854,Z1854⟩,⟨(R u113 Z2509 113),Z6959,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3848,Z7657,Z353⟩,⟨(R u96 Z1232 96),Z5464,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z6288 u75 75),Z2018,Z2018⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7100,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R u9 Z625 9),Z4784,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1482,Z5720,Z1482,Z1482⟩,⟨Z2203,Z6544,Z2203,Z2203⟩,⟨Z3086,(R Z7213 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z894,Z5062,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5863,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,(R Z6777 u75 75),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7326 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3392,(R Z7363 u75 75),(R u65 Z65 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5120,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1749,Z5976,Z1749,Z1749⟩,⟨(R u112 Z2387 112),Z6845,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z283,Z3658,Z7510,Z283⟩,⟨Z1124,Z5309,Z1124,Z1124⟩,⟨Z1905,(R Z6182 u74 74),Z1905,Z1905⟩,⟨(R u51 Z2636 51),Z7024,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z400,Z3874,Z7747,Z400⟩,⟨(R Z1330 u25 25),Z5501,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2067 112),Z6343,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7142,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z678,Z4868,Z678,Z678⟩,⟨(R u32 Z1522 32),Z5759,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),Z6620,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3140,(R Z7250 u74 74),Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z161,Z3458,(R Z7397 u75 75),Z161⟩,⟨Z1014,Z5170,Z1014,Z1014⟩,⟨(R u51 Z1771 51),(R Z6040 u75 75),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2431 112),Z6894,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z299,Z3715,Z7569,Z299⟩,⟨Z1175,Z5372,Z1175,Z1175⟩,⟨(R u54 Z1943 54),(R Z6224 u74 74),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2677 u115 115),(R Z7054 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u9 Z469 9),Z4720,Z7785,(R u9 Z469 9)⟩,⟨(R u89 Z1397 89),Z5586,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2136,Z6400,Z2136,Z2136⟩,⟨Z2999,(R (R Z7174 u74 74) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z735,Z4916,Z735,Z735⟩,⟨(R u96 Z1561 96),Z5787,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R Z6715 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3176 54),(R Z7276 u74 74),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨Z185,Z3519,Z7428,Z185⟩,⟨Z1034,Z5230,Z1034,Z1034⟩,⟨Z1831,Z6096,Z1831,Z1831⟩,⟨(R u112 Z2476 112),(R Z6925 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z341,Z3817,Z7606,Z341⟩,⟨Z1195,Z5410,Z1195,Z1195⟩,⟨Z1990,(R Z6258 u75 75),Z1990,Z1990⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7080,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z591,Z4761,Z591,Z591⟩,⟨(R u96 Z1445 96),Z5669,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,Z6460,Z2176,Z2176⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7194 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z774,Z5023,Z774,Z774⟩,⟨(R u96 Z1607 96),Z5836,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2330,(R Z6757 u74 74),Z2330,Z2330⟩,⟨(R u119 Z3252 119),(R Z7310 u75 75),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3615,Z7468,(R u65 Z237 65)⟩,⟨Z1082,Z5278,Z1082,Z1082⟩,⟨Z1859,Z6140,Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6965,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3854,Z7661,Z366⟩,⟨(R u96 Z1241 96),Z5473,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2022 119),Z6298,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7106,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z634,Z4801,Z634,Z634⟩,⟨(R u89 Z1497 89),Z5727,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2208,Z6562,Z2208,Z2208⟩,⟨Z3099,(R Z7219 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z920,Z5067,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5867,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,Z6786,Z2346,Z2346⟩,⟨Z3328,(R Z7333 u75 75),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3397,(R Z7369 u75 75),(R Z87 u74 74)⟩,⟨Z979,Z5140,Z979,Z979⟩,⟨Z1753,Z5996,Z1753,Z1753⟩,⟨Z2399,Z6856,Z2399,Z2399⟩⟩,⟨⟨Z287,Z3665,Z7531,Z287⟩,⟨Z1138,Z5318,Z1138,Z1138⟩,⟨Z1912,(R Z6194 u74 74),Z1912,Z1912⟩,⟨Z2648,(R Z7039 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z405,Z3880,Z7753,Z405⟩,⟨(R u89 Z1338 89),Z5505,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2074 112),Z6356,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2987,Z7146,Z2987,Z2987⟩⟩,⟨⟨Z690,Z4873,Z690,Z690⟩,⟨(R u32 Z1533 32),Z5768,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6630,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,(R Z7256 u74 74),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z172,Z3489,Z7403,Z172⟩,⟨Z1018,Z5185,Z1018,Z1018⟩,⟨Z1800,Z6052,Z1800,Z1800⟩,⟨(R u112 Z2435 112),(R Z6903 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z310,Z3733,Z7575,Z310⟩,⟨(R u119 Z1181 119),Z5377,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1955,(R Z6234 u75 75),Z1955,Z1955⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7059 u75 75),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z478,Z4736,Z7801,Z478⟩,⟨(R Z1411 u75 75),Z5618,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2150,Z6414,Z2150,Z2150⟩,⟨(R u51 Z3007 51),(R (R Z7179 u74 74) u75 75),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z739,Z4932,Z739,Z739⟩,⟨(R u32 Z1577 32),Z5808,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2300,(R Z6732 u75 75),Z2300,Z2300⟩,⟨(R Z3205 u118 118),(R Z7293 u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z189,Z3525,Z7446,Z189⟩,⟨Z1039,Z5253,Z1039,Z1039⟩,⟨Z1845,(R Z6106 u75 75),Z1845,Z1845⟩,⟨(R u112 Z2480 112),Z6933,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z345,Z3828,Z7620,Z345⟩,⟨(R u32 Z1210 32),Z5417,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,(R Z6266 u75 75),Z2007,Z2007⟩,⟨(R u119 Z2817 119),Z7087,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4769,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1452 96),Z5684,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2185 u74 74),Z6472,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3056,(R Z7201 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5029,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1631 32),Z5848,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2334,(R Z6766 u75 75),Z2334,Z2334⟩,⟨Z3264,(R Z7314 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z247,Z3619,Z7477,Z247⟩,⟨(R Z1093 u81 81),Z5283,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1866,Z6144,Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6976,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z378,Z3860,Z7667,Z378⟩,⟨(R u96 Z1247 96),Z5478,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6310,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2872 119),Z7111,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z652,Z4809,Z652,Z652⟩,⟨(R u89 Z1503 89),Z5744,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2218,Z6573,Z2218,Z2218⟩,⟨Z3104,(R Z7225 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z924,Z5073,Z924,Z924⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z6796,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,(R Z7337 u75 75),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z7354 u75 75),(R u65 Z23 65)⟩,⟨(R Z930 u81 81),Z5098,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),Z6816,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3637,Z7493,(R (R Z268 u2 2) u5 5)⟩,⟨(R u54 Z1102 54),Z5298,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6164,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7003,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z385,Z3866,Z7733,Z385⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5488,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z6320,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7129,Z2958,Z2958⟩⟩,⟨⟨(R Z666 u73 73),Z4818,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1510 89),Z5749,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2232,Z6579,Z2232,Z2232⟩,⟨Z3121,(R Z7231 u74 74),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R Z7377 u75 75),(R u65 Z127 65)⟩,⟨Z989,Z5146,Z989,Z989⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨(R u48 Z2408 48),Z6867,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z292,Z3680,Z7544,Z292⟩,⟨(R Z1146 u118 118),Z5337,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1923,(R Z6204 u74 74),Z1923,Z1923⟩,⟨Z2670,(R Z7045 u74 74),Z2670,Z2670⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4236,Z7774,(R u9 (R u1 Z421 1) 9)⟩,⟨Z1380,Z5547,Z1380,Z1380⟩,⟨(R u9 Z2096 9),Z6374,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2992,Z7155,Z2992,Z2992⟩⟩,⟨⟨Z706,Z4903,Z706,Z706⟩,⟨(R u96 Z1548 96),Z5779,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6664,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u121 121),(R Z7263 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z177,Z3500,Z7413,Z177⟩,⟨Z1024,Z5193,Z1024,Z1024⟩,⟨(R Z1817 u115 115),Z6068,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u48 Z2462 48),(R Z6915 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z329,Z3761,Z7590,Z329⟩,⟨Z1188,Z5389,Z1188,Z1188⟩,⟨(R Z1971 u118 118),(R Z6242 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2726 113),(R Z7066 u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,Z4751,Z7817,Z522⟩,⟨(R u32 Z1426 32),Z5639,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,⟨Z3031,(R (R Z7186 u74 74) u75 75),Z3031,Z3031⟩⟩,⟨⟨Z747,Z4963,Z747,Z747⟩,⟨(R u96 Z1600 96),Z5814,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z6747,Z2314,Z2314⟩,⟨Z3211,(R Z7299 u75 75),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3572,Z7454,(R u65 Z221 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5263,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1851,Z6116,Z1851,Z1851⟩,⟨(R u112 Z2485 112),Z6950,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z350,Z3842,Z7652,Z350⟩,⟨(R u32 Z1219 32),Z5453,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2015 119),(R Z6284 u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2828 119),Z7095,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z621,Z4778,Z621,Z621⟩,⟨Z1475,Z5706,Z1475,Z1475⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨Z3077,(R Z7207 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5859,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,(R Z6772 u75 75),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7323 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3378,(R Z7360 u75 75),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z934 u81 81),Z5104,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5964 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6840,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z277,Z3644,Z7504,Z277⟩,⟨(R u54 Z1114 54),Z5306,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1899,(R (R Z6172 u74 74) u75 75),Z1899,Z1899⟩,⟨(R u51 Z2633 51),Z7019,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z392,Z3871,Z7741,Z392⟩,⟨Z1325,Z5495,Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z6328,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7137,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4848,Z671,Z671⟩,⟨Z1519,Z5753,Z1519,Z1519⟩,⟨(R Z2239 u75 75),Z6600,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7237 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z158,Z3454,(R Z7386 u75 75),Z158⟩,⟨Z1001,Z5164,Z1001,Z1001⟩,⟨Z1762,(R Z6034 u74 74),Z1762,Z1762⟩,⟨(R u112 Z2428 112),(R Z6885 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z296,Z3708,Z7564,Z296⟩,⟨Z1160,Z5362,Z1160,Z1160⟩,⟨Z1931,(R Z6208 u74 74),Z1931,Z1931⟩,⟨Z2674,(R Z7051 u74 74),Z2674,Z2674⟩⟩,⟨⟨(R u9 Z463 9),Z4620,Z7780,(R u9 Z463 9)⟩,⟨(R u89 Z1388 89),Z5579,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6392,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2996 u121 121),Z7170,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4912,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1558 96),Z5784,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6708,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3165,(R Z7270 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z182,Z3514,Z7424,Z182⟩,⟨Z1029,Z5215,Z1029,Z1029⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨(R u112 Z2473 112),(R Z6922 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z334,Z3810,Z7599,Z334⟩,⟨(R u119 Z1192 119),Z5404,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1975 u118 118),(R Z6248 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2754 54),Z7072,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨Z1437,Z5652,Z1437,Z1437⟩,⟨Z2167,Z6454,Z2167,Z2167⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7190 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z765,Z5001,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5827,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R Z6752 u74 74),Z2327,Z2327⟩,⟨(R Z3236 u55 55),(R Z7305 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3594,Z7460,(R u65 Z231 65)⟩,⟨Z1071,Z5267,Z1071,Z1071⟩,⟨Z1856,Z6134,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z6961,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,Z3849,Z7658,Z354⟩,⟨(R u96 Z1235 96),Z5469,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2019 119),(R Z6290 u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7101,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z628,Z4790,Z628,Z628⟩,⟨Z1486,Z5721,Z1486,Z1486⟩,⟨Z2204,Z6546,Z2204,Z2204⟩,⟨Z3087,(R Z7215 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5064,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5864,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,(R Z6778 u75 75),Z2343,Z2343⟩,⟨Z3318,(R Z7329 u75 75),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3393,(R Z7364 u75 75),(R u65 Z67 65)⟩,⟨Z967,Z5127,Z967,Z967⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R u112 Z2388 112),Z6846,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z284,Z3660,Z7524,Z284⟩,⟨Z1127,Z5312,Z1127,Z1127⟩,⟨Z1906,(R Z6184 u74 74),Z1906,Z1906⟩,⟨Z2645,Z7025,Z2645,Z2645⟩⟩,⟨⟨Z401,Z3875,Z7748,Z401⟩,⟨Z1333,Z5502,Z1333,Z1333⟩,⟨(R u112 Z2070 112),Z6344,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z7143,Z2984,Z2984⟩⟩,⟨⟨Z679,Z4869,Z679,Z679⟩,⟨(R u32 Z1523 32),Z5760,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z6624,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,(R Z7251 u74 74),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3460,Z7399,(R (R Z162 u2 2) u3 3)⟩,⟨Z1015,Z5178,Z1015,Z1015⟩,⟨(R (R Z1787 u3 3) u33 33),Z6044,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2432 112),Z6899,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z300,Z3716,Z7570,Z300⟩,⟨Z1177,Z5373,Z1177,Z1177⟩,⟨Z1946,(R Z6226 u74 74),Z1946,Z1946⟩,⟨(R Z2678 u115 115),(R Z7055 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z471,Z4732,Z7786,Z471⟩,⟨(R u89 Z1399 89),Z5597,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2144,Z6402,Z2144,Z2144⟩,⟨(R u51 Z3004 51),(R (R Z7175 u74 74) u75 75),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z736,Z4926,Z736,Z736⟩,⟨(R u32 Z1574 32),Z5788,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6723,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R Z7277 u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z186,Z3521,Z7432,Z186⟩,⟨Z1036,Z5233,Z1036,Z1036⟩,⟨Z1834,Z6100,Z1834,Z1834⟩,⟨(R u112 Z2477 112),(R Z6926 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z342,Z3823,Z7610,Z342⟩,⟨(R u32 Z1203 32),Z5411,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u55 55),(R Z6260 u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7082,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z611,Z4762,Z611,Z611⟩,⟨(R u96 Z1446 96),Z5671,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z6464,Z2179,Z2179⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7195 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z775 u75 75),Z5025,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1608 96),Z5837,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2331,(R Z6758 u74 74),Z2331,Z2331⟩,⟨(R u119 Z3254 119),(R Z7311 u75 75),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3616,Z7471,(R u65 Z238 65)⟩,⟨(R Z1089 u81 81),Z5279,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1860,Z6141,Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6969,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3855,Z7664,Z372⟩,⟨(R u96 Z1242 96),Z5475,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2023 119),Z6300,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2840,Z7108,Z2840,Z2840⟩⟩,⟨⟨(R u9 Z637 9),Z4804,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u89 Z1498 89),Z5733,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2209,Z6564,Z2209,Z2209⟩,⟨Z3100,(R Z7220 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z921,Z5068,Z921,Z921⟩,⟨(R u96 Z1654 96),Z5868,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2347,Z6787,Z2347,Z2347⟩,⟨Z3331,(R Z7334 u75 75),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3399,(R Z7370 u75 75),(R u65 Z115 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5142,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1754,Z5998,Z1754,Z1754⟩,⟨(R u48 Z2402 48),Z6857,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z288,Z3666,Z7532,Z288⟩,⟨Z1142,Z5322,Z1142,Z1142⟩,⟨Z1918,(R Z6196 u74 74),Z1918,Z1918⟩,⟨Z2666,(R Z7040 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3881,Z7757,(R u9 (R u1 Z408 1) 9)⟩,⟨(R u89 Z1340 89),Z5506,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2076 112),Z6362,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z7149,Z2988,Z2988⟩⟩,⟨⟨Z694,Z4874,Z694,Z694⟩,⟨(R u32 Z1534 32),Z5770,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6632,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u121 121),(R Z7257 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z173,Z3491,Z7404,Z173⟩,⟨Z1019,Z5186,Z1019,Z1019⟩,⟨Z1809,Z6056,Z1809,Z1809⟩,⟨(R u112 Z2436 112),(R Z6904 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z320,Z3756,Z7576,Z320⟩,⟨(R u119 Z1184 119),Z5380,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1957,(R Z6236 u75 75),Z1957,Z1957⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7060 u75 75),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u9 Z513 9),Z4737,Z7805,(R u9 Z513 9)⟩,⟨(R u32 Z1419 32),Z5621,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2153,Z6416,Z2153,Z2153⟩,⟨Z3009,(R (R Z7180 u74 74) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z740,Z4937,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5809,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z6736,Z2305,Z2305⟩,⟨(R Z3206 u118 118),(R Z7294 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z190,Z3528,Z7447,Z190⟩,⟨Z1040,Z5255,Z1040,Z1040⟩,⟨Z1846,(R Z6108 u75 75),Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z6934,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z346,Z3829,Z7621,Z346⟩,⟨(R u32 Z1212 32),Z5422,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2009 119),(R Z6268 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z7088,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z616 u75 75),Z4770,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1456 96),Z5692,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2186 u74 74),Z6484,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3067,(R Z7202 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5030,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5849,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6767 u75 75),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7318 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3620,Z7486,Z261⟩,⟨(R Z1094 u81 81),Z5284,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1869,Z6148,Z1869,Z1869⟩,⟨(R Z2574 u118 118),Z6994,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z379,Z3861,Z7670,Z379⟩,⟨Z1250,Z5479,Z1250,Z1250⟩,⟨(R u48 Z2038 48),Z6312,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2873 119),Z7112,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z654,Z4810,Z654,Z654⟩,⟨(R u89 Z1504 89),Z5745,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2223,Z6575,Z2223,Z2223⟩,⟨Z3105,(R Z7226 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z925,Z5089,Z925,Z925⟩,⟨(R u96 Z1658 96),Z5872,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z6797,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R Z7340 u75 75),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R Z7355 u75 75),(R u65 Z24 65)⟩,⟨(R Z931 u81 81),Z5100,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u112 Z2375 112),Z6820,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3639,Z7494,(R (R Z270 u2 2) u5 5)⟩,⟨(R u54 Z1104 54),Z5303,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6166,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7007,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z386,Z3868,Z7734,Z386⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5491,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z6321,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7130,Z2959,Z2959⟩⟩,⟨⟨(R Z667 u73 73),Z4840,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1511 89),Z5750,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7232 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R Z7380 u75 75),(R u65 Z130 65)⟩,⟨Z992,Z5147,Z992,Z992⟩,⟨Z1759,Z6024,Z1759,Z1759⟩,⟨(R u48 Z2409 48),Z6868,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z293,Z3697,Z7546,Z293⟩,⟨(R Z1147 u118 118),Z5353,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1924,(R Z6205 u74 74),Z1924,Z1924⟩,⟨Z2671,(R Z7046 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4388,Z7775,(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1381 u25 25),Z5548,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6376,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2993 u121 121),Z7156,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z707,Z4904,Z707,Z707⟩,⟨(R u96 Z1549 96),Z5780,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6668,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u121 121),(R Z7264 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z179,Z3505,Z7414,Z179⟩,⟨Z1025,Z5198,Z1025,Z1025⟩,⟨Z1818,Z6072,Z1818,Z1818⟩,⟨(R u48 Z2465 48),(R Z6918 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z330,Z3762,Z7591,Z330⟩,⟨(R u119 Z1189 119),Z5393,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1972,(R Z6243 u75 75),Z1972,Z1972⟩,⟨(R u54 Z2748 54),(R Z7067 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R u9 Z525 9),Z4753,Z7820,(R u9 Z525 9)⟩,⟨(R u32 Z1430 32),Z5645,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z6440,Z2162,Z2162⟩,⟨Z3032,(R (R Z7187 u74 74) u75 75),Z3032,Z3032⟩⟩,⟨⟨Z748,Z4964,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5815,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,(R (R Z6748 u74 74) u75 75),Z2315,Z2315⟩,⟨Z3223,(R Z7300 u75 75),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3585,Z7455,(R u65 Z225 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5264,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1852,Z6118,Z1852,Z1852⟩,⟨(R u112 Z2487 112),Z6952,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z351,Z3845,Z7653,Z351⟩,⟨(R u32 Z1221 32),Z5455,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,(R Z6285 u75 75),Z2016,Z2016⟩,⟨(R u119 Z2829 119),Z7098,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z622,Z4779,Z622,Z622⟩,⟨Z1476,Z5707,Z1476,Z1476⟩,⟨Z2200,Z6540,Z2200,Z2200⟩,⟨Z3078,(R Z7208 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5860,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2340,(R Z6773 u75 75),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7324 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3380,(R Z7361 u75 75),(R u65 Z62 65)⟩,⟨Z936,Z5106,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5966 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6841,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z281,Z3651,Z7505,Z281⟩,⟨Z1116,Z5307,Z1116,Z1116⟩,⟨Z1900,(R Z6174 u74 74),Z1900,Z1900⟩,⟨(R u51 Z2634 51),Z7020,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z395,Z3872,Z7742,Z395⟩,⟨Z1327,Z5497,Z1327,Z1327⟩,⟨(R u112 Z2064 112),Z6340,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7138,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z676,Z4854,Z676,Z676⟩,⟨(R u32 Z1520 32),Z5757,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u75 75),Z6604,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3133,(R Z7248 u74 74),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z159,Z3455,(R Z7387 u75 75),Z159⟩,⟨Z1005,Z5165,Z1005,Z1005⟩,⟨Z1763,(R Z6036 u74 74),Z1763,Z1763⟩,⟨(R u112 Z2429 112),Z6887,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z297,Z3710,Z7566,Z297⟩,⟨Z1162,Z5368,Z1162,Z1162⟩,⟨(R u54 Z1932 54),(R Z6210 u74 74),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R Z2675 u115 115),(R Z7052 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u9 Z465 9),Z4656,Z7781,(R u9 Z465 9)⟩,⟨(R u89 Z1390 89),Z5581,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6396,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2997 u121 121),Z7172,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z721,Z4913,Z721,Z721⟩,⟨(R u96 Z1559 96),Z5785,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6712,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u54 Z3166 54),(R Z7272 u74 74),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨Z183,Z3515,Z7425,Z183⟩,⟨Z1030,Z5219,Z1030,Z1030⟩,⟨Z1822,Z6080,Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R Z6923 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z335,Z3813,Z7603,Z335⟩,⟨(R u119 Z1193 119),Z5405,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1976 u118 118),(R Z6254 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7073,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z588,Z4759,Z588,Z588⟩,⟨(R u96 Z1440 96),Z5658,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,Z6456,Z2168,Z2168⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7192 u74 74),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z772 u75 75),Z5007,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1605 96),Z5832,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,(R Z6754 u74 74),Z2328,Z2328⟩,⟨(R u119 Z3248 119),(R Z7307 u75 75),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3613,Z7461,(R u65 Z232 65)⟩,⟨Z1072,Z5274,Z1072,Z1072⟩,⟨Z1857,Z6136,Z1857,Z1857⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z6962,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨Z357,Z3852,Z7659,Z357⟩,⟨(R u96 Z1236 96),Z5470,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2020 119),(R Z6292 u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7104,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u9 Z630 9),Z4797,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R Z1487 u25 25),Z5723,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2205,Z6548,Z2205,Z2205⟩,⟨Z3092,(R Z7217 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5065,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5865,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,Z6783,Z2344,Z2344⟩,⟨Z3322,(R Z7330 u75 75),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3394,(R Z7367 u75 75),(R u65 Z68 65)⟩,⟨Z968,Z5133,Z968,Z968⟩,⟨Z1751,Z5984,Z1751,Z1751⟩,⟨(R u112 Z2389 112),Z6849,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z285,Z3661,Z7525,Z285⟩,⟨Z1129,Z5313,Z1129,Z1129⟩,⟨Z1907,(R Z6186 u74 74),Z1907,Z1907⟩,⟨Z2646,(R (R Z7037 u74 74) u75 75),Z2646,Z2646⟩⟩,⟨⟨Z403,Z3876,Z7751,Z403⟩,⟨(R u89 Z1335 89),Z5503,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2071 112),Z6348,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z7144,Z2985,Z2985⟩⟩,⟨⟨Z680,Z4870,Z680,Z680⟩,⟨(R u32 Z1531 32),Z5764,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6628,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3145,(R Z7254 u74 74),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3465,Z7401,(R (R Z164 u2 2) u3 3)⟩,⟨Z1016,Z5183,Z1016,Z1016⟩,⟨Z1796,Z6046,Z1796,Z1796⟩,⟨(R u112 Z2433 112),(R (R Z6901 u74 74) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z308,Z3719,Z7571,Z308⟩,⟨(R u119 Z1178 119),Z5374,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1951,(R Z6228 u74 74),Z1951,Z1951⟩,⟨(R Z2679 u115 115),(R Z7056 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z472,Z4733,Z7796,Z472⟩,⟨(R u89 Z1401 89),Z5603,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2145,Z6404,Z2145,Z2145⟩,⟨Z3005,(R (R Z7176 u74 74) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z737,Z4928,Z737,Z737⟩,⟨(R u32 Z1575 32),Z5803,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,Z6724,Z2292,Z2292⟩,⟨Z3190,(R Z7281 u74 74),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z187,Z3522,Z7444,Z187⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨Z1843,(R Z6102 u74 74),Z1843,Z1843⟩,⟨(R u112 Z2478 112),(R Z6930 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z343,Z3826,Z7612,Z343⟩,⟨(R u32 Z1206 32),Z5414,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,(R Z6262 u75 75),Z2004,Z2004⟩,⟨(R u119 Z2815 119),Z7083,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4763,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1450 96),Z5679,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,Z6466,Z2183,Z2183⟩,⟨Z3052,(R Z7196 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z777,Z5027,Z777,Z777⟩,⟨(R u32 Z1628 32),Z5841,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,(R Z6762 u74 74),Z2332,Z2332⟩,⟨(R u119 Z3255 119),(R Z7312 u75 75),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3617,Z7472,(R u65 Z239 65)⟩,⟨(R Z1090 u81 81),Z5281,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1863,Z6142,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6973,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z374,Z3858,Z7665,Z374⟩,⟨(R u96 Z1244 96),Z5476,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z6302,Z2025,Z2025⟩,⟨(R u54 Z2853 54),Z7109,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z647,Z4805,Z647,Z647⟩,⟨(R u89 Z1499 89),Z5738,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2212,Z6568,Z2212,Z2212⟩,⟨Z3101,(R Z7221 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z922,Z5071,Z922,Z922⟩,⟨(R u96 Z1655 96),Z5869,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),Z6791,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R Z7335 u75 75),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3433,(R Z7371 u75 75),(R u65 Z117 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z5143,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1755,Z6000,Z1755,Z1755⟩,⟨(R u48 Z2403 48),Z6861,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z289,Z3668,Z7533,Z289⟩,⟨(R Z1143 u118 118),Z5325,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1919,(R Z6198 u74 74),Z1919,Z1919⟩,⟨Z2667,(R Z7041 u74 74),Z2667,Z2667⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3885,Z7769,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u89 Z1342 89),Z5507,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2083,Z6364,Z2083,Z2083⟩,⟨Z2989,Z7150,Z2989,Z2989⟩⟩,⟨⟨Z695,Z4875,Z695,Z695⟩,⟨(R u32 Z1535 32),Z5772,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6644,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u121 121),(R Z7258 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z174,Z3493,Z7405,Z174⟩,⟨Z1021,Z5187,Z1021,Z1021⟩,⟨(R Z1812 u115 115),Z6062,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),(R Z6908 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3758,Z7577,(R (R Z322 u3 3) u5 5)⟩,⟨Z1185,Z5381,Z1185,Z1185⟩,⟨Z1959,(R Z6238 u75 75),Z1959,Z1959⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7061 u75 75),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R u9 Z516 9),Z4740,Z7806,(R u9 Z516 9)⟩,⟨(R u32 Z1420 32),Z5624,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2154,Z6420,Z2154,Z2154⟩,⟨(R u51 Z3016 51),(R (R Z7181 u74 74) u75 75),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z741,Z4953,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5811,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2311,Z6740,Z2311,Z2311⟩,⟨Z3207,(R Z7295 u75 75),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z191,Z3536,Z7451,Z191⟩,⟨Z1041,Z5257,Z1041,Z1041⟩,⟨Z1847,Z6110,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z6936,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z347,Z3830,Z7643,Z347⟩,⟨(R u32 Z1215 32),Z5436,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,(R Z6270 u75 75),Z2010,Z2010⟩,⟨(R u119 Z2822 119),Z7092,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4773,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z5697,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2187 u74 74),Z6488,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3073,(R Z7203 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5040,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5850,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,(R Z6769 u75 75),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7319 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3632,Z7487,Z262⟩,⟨Z1095,Z5286,Z1095,Z1095⟩,⟨Z1870,Z6158,Z1870,Z1870⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6995,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z380,Z3862,Z7671,Z380⟩,⟨(R u89 Z1281 89),Z5480,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2039 48),Z6314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2876 119),Z7115,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z660,Z4811,Z660,Z660⟩,⟨(R u89 Z1505 89),Z5746,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2226,Z6576,Z2226,Z2226⟩,⟨Z3108,(R Z7228 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z926,Z5093,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5874,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),Z6800,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R Z7341 u75 75),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40959 ok40959)
