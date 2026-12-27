import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s27569 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043555121041219354652) (lf 155653) (lf 155653)) (node (lf 12416622745) (lf 10804838414) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1098955282677858316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 945863681135755332) (lf 3227907) (lf 3227907))) (node (node (lf 14295670941) (lf 9371783745845017919518) (lf 14295670941) (lf 14295670941)) (node (lf 1564861) (lf 130852689133606) (lf 1564861) (lf 1564861)) (node (lf 958573) (lf 1108019656671526926) (lf 958573) (lf 958573)) (lf 3391797)) (node (node (lf 1319071) (lf 7896134300734210031662) (lf 1319071) (lf 1319071)) (node (lf 121509793849541) (lf 1126030759531855982) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946257) (lf 9224480007033692536858) (lf 62129856946257) (lf 62129856946257)) (lf 3375481)) (node (node (lf 15973351599) (lf 9372026965513663807564) (lf 15973351599) (lf 15973351599)) (node (lf 134704470319301) (lf 137447141326856) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302812229816) (lf 945863679390810150) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7527055287578597376016))) (node (node (node (lf 9740061028098951421956) (lf 7822257242551085383708) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 138001528610971) (lf 141303619682318) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353237) (lf 882795691481792526) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 115455969345606) (lf 3293453) (lf 3293453))) (node (node (lf 117659959279768) (lf 9150666011339979096094) (lf 117659959279768) (lf 117659959279768)) (node (lf 1613893) (lf 1157559256599134258) (lf 1613893) (lf 1613893)) (node (lf 16711753897) (lf 909811792090546202) (lf 16711753897) (lf 16711753897)) (lf 3342663)) (node (node (lf 12080971941) (lf 9372062977818008420398) (lf 12080971941) (lf 12080971941)) (node (lf 100949364644900102929465358) (lf 97859890429960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 8781451909986754379812) (lf 2007157) (lf 2007157)) (lf 3506557)) (node (node (lf 16174686377) (lf 9371927891819419615318) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068499) (lf 76973061816332) (lf 135804653068499) (lf 135804653068499)) (node (lf 138004481663163) (lf 1071972167417741350) (lf 138004481663163) (lf 138004481663163)) (lf 7896134284241535614992))) (node (node (node (lf 112160656195725) (lf 6346436652957855711262) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107741) (lf 88521021685786) (lf 8389107741) (lf 8389107741)) (node (lf 17114587355) (lf 909824986230177806) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 9224317903835385970762) (lf 3391773) (lf 3391773))) (node (node (lf 50031738707987) (lf 9371729710346070769708) (lf 50031738707987) (lf 50031738707987)) (node (lf 179226167279687) (lf 141300800766022) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389501005) (lf 7453367395972985421850) (lf 8389501005) (lf 8389501005)) (lf 3277139)) (node (node (lf 163831125229612) (lf 9150666024534118629430) (lf 163831125229612) (lf 163831125229612)) (node (lf 7583965257) (lf 90164651393032) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863572) (lf 1098968476817080356) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6715317483540607893520)) (node (node (lf 64324987412517) (lf 97867339808776) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384921) (lf 738667311950757900) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975676) (lf 9224254840246463135794) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 8043492068447412797464))) (node (node (node (lf 26939175854089) (lf 9297942726354516951070) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228243487) (lf 909817295487451172) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 134148203790350) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 1126034055449444460) (lf 3424553) (lf 3424553))) (node (node (lf 8117414157133615939724) (lf 9372080991117006307372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314800843) (lf 1157562556744679498) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735783) (lf 9002920919765170602010) (lf 140203907735783) (lf 140203907735783)) (lf 3244399)) (node (node (lf 96768634421388) (lf 9298122885732774887482) (lf 96768634421388) (lf 96768634421388)) (node (lf 1522266157712302098) (lf 97861232902152) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204310421719) (lf 1107975676206350372) (lf 140204310421719) (lf 140204310421719)) (lf 7895918111459421437968)) (node (node (lf 16577388723) (lf 882794047046451212) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608357357961242) (lf 8781451896792614846476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 1125997771565662258) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 7379409283991684235292)))) (node (node (node (node (lf 4630585349) (lf 7527055294175667142684) (lf 4630585349) (lf 4630585349)) (node (lf 4094124083) (lf 107762944606222) (lf 4094124083) (lf 4094124083)) (node (lf 8389369947) (lf 9224470992137856385036) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 1071964470836559940) (lf 3293443) (lf 3293443))) (node (node (lf 14228553884) (lf 9371864810638310735902) (lf 14228553884) (lf 14228553884)) (node (lf 2105535) (lf 141303753916454) (lf 2105535) (lf 2105535)) (node (lf 958501) (lf 7231862351899992031258) (lf 958501) (lf 958501)) (lf 3375425)) (node (node (lf 1351717) (lf 9298086850338686091310) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1126035157578367094) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194289) (lf 909817289648685092) (lf 16175194289) (lf 16175194289)) (lf 3473785)) (node (node (lf 3288719377) (lf 9150548944137946316878) (lf 3288719377) (lf 3288719377)) (node (lf 14564368581) (lf 1071972167417741320) (lf 14564368581) (lf 14564368581)) (node (lf 68727731871803) (lf 1107993268392067110) (lf 68727731871803) (lf 68727731871803)) (lf 9371729694952907980816))) (node (node (node (lf 15944059559941) (lf 9150422815860589019164) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227824150620029082) (lf 141304022384654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 90167201529870) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 130849266565190) (lf 3408145) (lf 3408145))) (node (node (lf 10330573028833030774792) (lf 9372080983420424912926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4899512325) (lf 107762944622660) (lf 4899512325) (lf 4899512325)) (node (lf 136354878521512) (lf 1098962979258679322) (lf 136354878521512) (lf 136354878521512)) (lf 3162443)) (node (node (lf 1324087980348211239) (lf 9371864822732938641460) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1071978771065200842) (lf 130849265795080) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121131093) (lf 882795691616272420) (lf 8121131093) (lf 8121131093)) (lf 3441023)) (node (node (lf 32439284424723) (lf 9372026973210245202010) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568621101266) (lf 1125976880843964428) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372081034554964132026) (lf 134148204101670) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 8855419019271705673744))) (node (node (node (lf 25840603766799) (lf 6862963501421172195358) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091067) (lf 1098966830100152346) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 1098976173398310926) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 9003083075740035301450) (lf 3359007) (lf 3359007))) (node (node (lf 102265185861787) (lf 8855274919476792344620) (lf 102265185861787) (lf 102265185861787)) (node (lf 12101460473106039078920) (lf 134149076582470) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13429788193594314162220) (lf 9002893898167406329882) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3359067)) (node (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1071946878649925640) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982617780) (lf 909817291930681380) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7822122127965194256400)) (node (node (lf 16443154611) (lf 115459526115336) (lf 16443154611) (lf 16443154611)) (node (lf 16711885001) (lf 9224110704167666089996) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 1071954575231598642) (lf 2089087) (lf 2089087)) (lf 7600842268271616311320))) (node (node (node (lf 82209907429036952849072136) (lf 8043600158137004769310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 1157560355171254308) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 1098989367538040846) (lf 2105565) (lf 2105565)) (lf 3195179)) (node (node (lf 52231030431771) (lf 7896026214343152943150) (lf 52231030431771) (lf 52231030431771)) (node (lf 128657491853515) (lf 1098993768604794962) (lf 128657491853515) (lf 128657491853515)) (node (lf 140203773485263) (lf 9002956948562189631514) (lf 140203773485263) (lf 140203773485263)) (lf 3342703)) (node (node (lf 1433647) (lf 9298140900131284402234) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 1098976173398310920) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372063017957968363702) (lf 9224443983734231646244) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 9297870661063897497616)) (node (node (lf 3825655833) (lf 945844441829752844) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 7748515293456293724172) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 945863679390826564) (lf 2105473) (lf 2105473)) (lf 7895918118056491204636)))) (node (node (node (node (lf 13745036271621) (lf 8855220867485170778140) (lf 13745036271621) (lf 13745036271621)) (node (lf 8254873651) (lf 141300800765966) (lf 8254873651) (lf 8254873651)) (node (lf 6241820701) (lf 84667093172238) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 9003083072441500418116) (lf 3416479) (lf 3416479))) (node (node (lf 14429708441) (lf 9298086841542593069086) (lf 14429708441) (lf 14429708441)) (node (lf 2105533) (lf 1157532868319674418) (lf 2105533) (lf 2105533)) (node (lf 16577847527) (lf 738675008532152346) (lf 16577847527) (lf 16577847527)) (lf 3506497)) (node (node (lf 2751766533) (lf 9298122879135705120814) (lf 2751766533) (lf 2751766533)) (node (lf 990906280989720716) (lf 738667307118723080) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16443662547) (lf 1098968476816818212) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 7583703057) (lf 9371927887421373104206) (lf 7583703057) (lf 7583703057)) (node (lf 16443482325) (lf 137447141638152) (lf 16443482325) (lf 16443482325)) (node (lf 1702429936633724986) (lf 130849266253862) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8043618164838932889616))) (node (node (node (lf 42333143932933) (lf 9371864809538799108124) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094124085) (lf 801729254693158938) (lf 4094124085) (lf 4094124085)) (node (lf 6376054863) (lf 1125990074983677966) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 1099009158747635782) (lf 3522833) (lf 3522833))) (node (node (lf 32437673631771) (lf 8043618178033072422952) (lf 32437673631771) (lf 32437673631771)) (node (lf 5704818693) (lf 1157555959272161348) (lf 5704818693) (lf 5704818693)) (node (lf 16846250187) (lf 801725400765317146) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 1384489) (lf 9371846809433940754486) (lf 1384489) (lf 1384489)) (node (lf 130856783577295) (lf 738675003700232200) (lf 130856783577295) (lf 130856783577295)) (node (lf 68727329169461) (lf 8781532974780047196196) (lf 68727329169461) (lf 68727329169461)) (lf 5756068777307456864272)) (node (node (lf 102816619602099) (lf 10805583886) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973385289) (lf 693631313126834188) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 1108016358136594470) (lf 68727732084845) (lf 68727732084845)) (lf 9372080975723843518480))) (node (node (node (lf 1215997190170869775) (lf 6715398556030482104350) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12684992669) (lf 1125988427864424474) (lf 12684992669) (lf 12684992669)) (node (lf 778329) (lf 945863679390810126) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 1108000964973789266) (lf 3522847) (lf 3522847))) (node (node (lf 119859250970779) (lf 8043699245025388494892) (lf 119859250970779) (lf 119859250970779)) (node (lf 1663051) (lf 141303753916486) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 945840589646643226) (lf 62129856700463) (lf 62129856700463)) (lf 3408225)) (node (node (lf 7315234853) (lf 8855355991966666555450) (lf 7315234853) (lf 7315234853)) (node (lf 14027432081) (lf 97859890626568) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 9224281854147646013476) (lf 66528440148023) (lf 66528440148023)) (lf 9297861653864642740240)) (node (node (lf 134702859460773) (lf 135250735710216) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398278219) (lf 1071933684510408716) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711704186634616894) (lf 909824988512075826) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7896134288639582126104))) (node (node (node (lf 114361021759633) (lf 7527109338470707314718) (lf 114361021759633) (lf 114361021759633)) (node (lf 12819292319) (lf 107762944606246) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 1098993765584617486) (lf 1777825) (lf 1777825)) (lf 3326251)) (node (node (lf 12819095707) (lf 7896044228741662457902) (lf 12819095707) (lf 12819095707)) (node (lf 59928551710789) (lf 141303216980076) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407143362735) (lf 1098962979259252762) (lf 131407143362735) (lf 131407143362735)) (lf 3457393)) (node (node (lf 3154436111) (lf 9372026955618059157562) (lf 3154436111) (lf 3154436111)) (node (lf 133055538446547) (lf 107759387836424) (lf 133055538446547) (lf 133055538446547)) (node (lf 9372058511608756486326) (lf 882803388063301670) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7527046280379342618640)) (node (node (lf 8120639541) (lf 1157555955514064908) (lf 8120639541) (lf 8120639541)) (node (lf 122610245001371) (lf 945832893065248780) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 1107993268392083524) (lf 1056881) (lf 1056881)) (lf 9297870667660967264284)))) (node (node (node (node (lf 22541666230281) (lf 9371765730346996776988) (lf 22541666230281) (lf 22541666230281)) (node (lf 138001394393267) (lf 17247862798) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 1098962979258581006) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 9224480030123436720196) (lf 3547567) (lf 3547567))) (node (node (lf 1499295) (lf 8855419026968287068190) (lf 1499295) (lf 1499295)) (node (lf 1450145) (lf 945853789087875122) (lf 1450145) (lf 1450145)) (node (lf 15503794345) (lf 9224110711864247484442) (lf 15503794345) (lf 15503794345)) (lf 3211591)) (node (node (lf 10773132750418941878276) (lf 9150666020136072118318) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 43435743043599) (lf 945832893064773640) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 801730898323456036) (lf 16577880243) (lf 16577880243)) (lf 3342715)) (node (node (lf 11879686313) (lf 9372062995410194464846) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 801717702841450508) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067163835) (lf 1071967769371164710) (lf 139105067163835) (lf 139105067163835)) (lf 7600959357463881646096))) (node (node (node (lf 95118293082253) (lf 9150566931048665137180) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074909) (lf 141297579507738) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 7248068622) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 945866979670638666) (lf 3490073) (lf 3490073))) (node (node (lf 50031738724379) (lf 7600842279266732589100) (lf 50031738724379) (lf 50031738724379)) (node (lf 14228750533) (lf 1107993271278157892) (lf 14228750533) (lf 14228750533)) (node (lf 7584194605) (lf 8781451904489196240922) (lf 7584194605) (lf 7584194605)) (lf 3359055)) (node (node (lf 11879653541) (lf 9371900852629469298742) (lf 11879653541) (lf 11879653541)) (node (lf 7583965263) (lf 1125984577425457160) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 909817289648947236) (lf 139104933028053) (lf 139104933028053)) (lf 5829873768000938803216)) (node (node (lf 133053122248883) (lf 141296639508488) (lf 133053122248883) (lf 133053122248883)) (node (lf 5973286937) (lf 6567779557548658819084) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 7748515314347014651954) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 6420178589958019465240))) (node (node (node (lf 1187857) (lf 7895990176750040891422) (lf 1187857) (lf 1187857)) (node (lf 4228341791) (lf 141298250334244) (lf 4228341791) (lf 4228341791)) (node (lf 729121) (lf 1107993268392067086) (lf 729121) (lf 729121)) (node (lf 3227943) (lf 9076897078030818508882) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663781805736280076) (lf 9371873825534146887724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181425459019851) (lf 141300801044554) (lf 181425459019851) (lf 181425459019851)) (node (lf 13503584177088541343790) (lf 1107970178647900186) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3514795)) (node (node (lf 97318390243469) (lf 9298086856935755857978) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 134148203528200) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 9076743930354720194596) (lf 136905775538391) (lf 136905775538391)) (lf 6862900443329807499280)) (node (node (lf 31339772796967) (lf 725164211797442572) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 801717704183922700) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889919) (lf 945853785531105330) (lf 140204578889919) (lf 140204578889919)) (lf 6420178592157042720796))) (node (node (node (lf 5570453523) (lf 8043618172535514284062) (lf 5570453523) (lf 5570453523)) (node (lf 516145) (lf 141300800765990) (lf 516145) (lf 516145)) (node (lf 1925351) (lf 135247849947150) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 270367) (lf 9297996778346138517550) (lf 270367) (lf 270367)) (node (lf 100344237589254090412032012) (lf 137449758998636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372026984762365821102) (lf 9076870025646728658970) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3211639)) (node (node (lf 7449468943) (lf 9372026963314640552008) (lf 7449468943) (lf 7449468943)) (node (lf 119311307530437) (lf 111055641034760) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 1098976173398310950) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9297933711458680799248)) (node (node (lf 12416639157) (lf 1157562552583929868) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 9002920912068589207564) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 8781560013969997512772) (lf 2105585) (lf 2105585)) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 17314234372) (lf 9297933718055750565916) (lf 17314234372) (lf 17314234372)) (node (lf 16711622837) (lf 17247289358) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 1107962482066817036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 9002956971651933814852) (lf 3252619) (lf 3252619))) (node (node (lf 12080873624) (lf 7600959365160463040542) (lf 12080873624) (lf 12080873624)) (node (lf 1564857) (lf 141303216980006) (lf 1564857) (lf 1564857)) (node (lf 892997) (lf 1126034055449444366) (lf 892997) (lf 892997)) (lf 3424565)) (node (node (lf 1319069) (lf 8043708253324154880046) (lf 1319069) (lf 1319069)) (node (lf 112713566560397) (lf 1157562559160598638) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 801730896981180452) (lf 62129856946225) (lf 62129856946225)) (lf 3408249)) (node (node (lf 130854635831471) (lf 9372062994310682837068) (lf 130854635831471) (lf 130854635831471)) (node (lf 14295916741) (lf 111057922768904) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 107759387836454) (lf 2056315) (lf 2056315)) (lf 7600842263873569800208))) (node (node (node (lf 9740205143287027277828) (lf 7896044218846057807900) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 138001260109979) (lf 135250735710222) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353229) (lf 90164651393038) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 1098993765584617542) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 9298239963929923944478) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1157560356110778418) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355549855944) (lf 945840589646381082) (lf 136355549855944) (lf 136355549855944)) (lf 3375433)) (node (node (lf 12081004709) (lf 9372080992216517935150) (lf 12081004709) (lf 12081004709)) (node (lf 100949364644900102929432590) (lf 107756703039496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 9002812838871671652388) (lf 8389599349) (lf 8389599349)) (lf 3539325)) (node (node (lf 16174686353) (lf 9298239994716249522262) (lf 16174686353) (lf 16174686353)) (node (lf 14967038163) (lf 1071933684510212108) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034555501134042) (lf 1098993765584617510) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9150512881256066826256))) (node (node (node (lf 112161729937549) (lf 6862945487022662680606) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107381) (lf 141297579819034) (lf 12685107381) (lf 12685107381)) (node (lf 14967070879) (lf 945853783786012686) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 1098989367538319434) (lf 3440925) (lf 3440925))) (node (node (lf 10404369013426366930962) (lf 9371765739143089799212) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 179226167328839) (lf 17247862854) (lf 179226167328839) (lf 179226167328839)) (node (lf 8389500973) (lf 7748515301152875118618) (lf 8389500973) (lf 8389500973)) (lf 3293523)) (node (node (lf 19998818348) (lf 9298239977124063477814) (lf 19998818348) (lf 19998818348)) (node (lf 5436416017) (lf 909817289648668680) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863540) (lf 1107975676206039076) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6862891436130552741904)) (node (node (lf 11363716799950966136868) (lf 107762944606216) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368585) (lf 8781388846397831544844) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 909824986230341682) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8855148807692109463576))) (node (node (node (lf 44531361898505) (lf 9371729702649489375262) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341871) (lf 1157540563961659428) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 945866977925742606) (lf 2105567) (lf 2105567)) (node (lf 3457321) (lf 1126035154961088620) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 6862999539014284247086) (lf 1302559) (lf 1302559)) (node (lf 1053962173398221003) (lf 115459526328402) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203907735759) (lf 9076707896060143026202) (lf 140203907735759) (lf 140203907735759)) (lf 3260783)) (node (node (lf 103365905588364) (lf 9371909862027747311674) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522266157846519826) (lf 909824986230177800) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 140204310323415) (lf 1125990074984267812) (lf 140204310323415) (lf 140204310323415)) (lf 8043492064049366286352)) (node (node (lf 16577454263) (lf 1157532865769537548) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608357357895706) (lf 9002812825677532119052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 9003083062545895768114) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 7526983236581629083676)))) (node (node (node (node (lf 2483134469) (lf 7600842270470639566876) (lf 2483134469) (lf 2483134469)) (node (lf 4228341811) (lf 10805100558) (lf 4228341811) (lf 4228341811)) (node (lf 6241869853) (lf 738675003700232206) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 1098986069003436100) (lf 3318163) (lf 3318163))) (node (node (lf 116560313417880) (lf 8043708244528061857822) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548473) (lf 137449758998566) (lf 1548473) (lf 1548473)) (node (lf 565285) (lf 738675005982015514) (lf 565285) (lf 565285)) (lf 3408193)) (node (node (lf 29140078370853) (lf 9371873826633658515502) (lf 29140078370853) (lf 29140078370853)) (node (lf 990906280989769924) (lf 1157562559697469558) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153054011731607728) (lf 945846087204519972) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3506553)) (node (node (lf 3288702993) (lf 9298122896727891165262) (lf 3288702993) (lf 3288702993)) (node (lf 16443449557) (lf 1098993765584617480) (lf 16443449557) (lf 16443449557)) (node (lf 69827243499579) (lf 1126007667169984550) (lf 69827243499579) (lf 69827243499579)) (lf 9371765723749927010320))) (node (node (node (lf 24740957921293) (lf 9297996768450533867548) (lf 24740957921293) (lf 24740957921293)) (node (lf 1126004373065261210) (lf 738678859909857306) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087631) (lf 1071946878649925646) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 134148204101702) (lf 3440913) (lf 3440913))) (node (node (lf 1777817) (lf 6420241649148895789096) (lf 1777817) (lf 1777817)) (node (lf 5704884293) (lf 1157536168062566468) (lf 5704884293) (lf 5704884293)) (node (lf 136355549610152) (lf 1107970178647638042) (lf 136355549610152) (lf 136355549610152)) (lf 3195211)) (node (node (lf 161631296618535) (lf 9372026952319524274228) (lf 161631296618535) (lf 161631296618535)) (node (lf 122059751022794) (lf 134148203331592) (lf 122059751022794) (lf 122059751022794)) (node (lf 66528305913909) (lf 7453367401470543560740) (lf 66528305913909) (lf 66528305913909)) (lf 3473791)) (node (node (lf 1378131176279400466) (lf 9298276037806919712880) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5973401685) (lf 6051225687487578062860) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 135247849947174) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9298140877041540218896))) (node (node (node (lf 43432789811215) (lf 7527046288075924013086) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058221) (lf 1157559254988521498) (lf 12685058221) (lf 12685058221)) (node (lf 17114587343) (lf 1107983372787269646) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 9076897073632771997770) (lf 3408159) (lf 3408159))) (node (node (lf 119857371906203) (lf 9297996777246626889772) (lf 119857371906203) (lf 119857371906203)) (node (lf 14027399365) (lf 141303619682374) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 9076680874462378754074) (lf 1957999) (lf 1957999)) (lf 3539291)) (node (node (lf 7315267629) (lf 9372080996614564446262) (lf 7315267629) (lf 7315267629)) (node (lf 14027448465) (lf 1098968476816801800) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 8781559996377811468324) (lf 2023543) (lf 2023543)) (lf 7895909104260166680592)) (node (node (lf 12416622757) (lf 17247862792) (lf 12416622757) (lf 12416622757)) (node (lf 14564270233) (lf 801717702841647116) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 1098976173398474802) (lf 69827243729007) (lf 69827243729007)) (lf 9371765728147973521432))) (node (node (node (lf 82209907429036952849055752) (lf 9297978755151535980574) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 1125990077601628196) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 1107996566926999566) (lf 1810593) (lf 1810593)) (lf 3244331)) (node (node (lf 10551960966121102983182) (lf 8855256906177794457646) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 128657491869899) (lf 1157559258746617938) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203773485231) (lf 9076743924857162055706) (lf 140203773485231) (lf 140203773485231)) (lf 3375473)) (node (node (lf 3288719375) (lf 9371927876426256826426) (lf 3288719375) (lf 3288719375)) (node (lf 119861130461395) (lf 1107983372787269640) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372063017957968232630) (lf 9076897052742051069988) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 6420241635954756255760)) (node (node (lf 8120639543) (lf 1157540562351046668) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066955) (lf 9002893890470824935436) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 107759387852868) (lf 1056895) (lf 1056895)) (lf 8043492070646436053020)))) (node (node (node (node (lf 22541129293829) (lf 9371729701549977747484) (lf 22541129293829) (lf 22541129293829)) (node (lf 67623924949019) (lf 115459526115342) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 945840589646282766) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9224444001326417690692) (lf 3449251) (lf 3449251))) (node (node (lf 1499289) (lf 9371873817837565493278) (lf 1499289) (lf 1499289)) (node (lf 1515697) (lf 97867339972658) (lf 1515697) (lf 1515697)) (node (lf 16175128777) (lf 8781388854094412939290) (lf 16175128777) (lf 16175128777)) (lf 3522881)) (node (node (lf 3557138469) (lf 9371909855430677545006) (lf 3557138469) (lf 3557138469)) (node (lf 1695823) (lf 76968364179464) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1107975676205776932) (lf 16443662515) (lf 16443662515)) (lf 3244411)) (node (node (lf 11879702701) (lf 9150666037728258162766) (lf 11879702701) (lf 11879702701)) (node (lf 16443416773) (lf 1126034055449444360) (lf 16443416773) (lf 16443416773)) (node (lf 140204713140467) (lf 134148203790374) (lf 140204713140467) (lf 140204713140467)) (lf 9150422809263519252496))) (node (node (node (lf 42334217805837) (lf 8043708243428550230044) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124077) (lf 1157522971104264218) (lf 4094124077) (lf 4094124077)) (node (lf 8523604055) (lf 107756703236110) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 1108019656671526982) (lf 3408153) (lf 3408153))) (node (node (lf 50029859676187) (lf 9371864816135868874792) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747322053) (lf 1098986069003108385) (lf 117111747322053) (lf 117111747322053)) (node (lf 137454927306954) (lf 7453286331179692605466) (lf 137454927306954) (lf 137454927306954)) (lf 3342667)) (node (node (lf 31338833174565) (lf 9371864823832450269238) (lf 31338833174565) (lf 31338833174565)) (node (lf 130856783569098) (lf 801725399422943240) (lf 130856783569098) (lf 130856783569098)) (node (lf 7852433461) (lf 9002893903664964468772) (lf 7852433461) (lf 7852433461)) (lf 5829855753602429288464)) (node (node (lf 133603213631667) (lf 88521021857818) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 7748326142271943819276) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366109) (lf 1108019656671526950) (lf 68727329366109) (lf 68727329366109)) (lf 5829873772398985314328))) (node (node (node (lf 1216014782356914191) (lf 6862972508620426952734) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16980091053) (lf 1157562553523453978) (lf 16980091053) (lf 16980091053)) (node (lf 778321) (lf 107759387836430) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 1126015363751706706) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 9371864818334892130348) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 137449758998598) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438094895) (lf 84669643669530) (lf 69826438094895) (lf 69826438094895)) (lf 3440993)) (node (node (lf 4094009357) (lf 9298077849736501100602) (lf 4094009357) (lf 4094009357)) (node (lf 14027399313) (lf 107756703236104) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 945846088949710884) (lf 69826975031351) (lf 69826975031351)) (lf 9371648630159615164432)) (node (node (lf 16443154597) (lf 141303753916424) (lf 16443154597) (lf 16443154597)) (node (lf 67626206978075) (lf 1098955282677284876) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186097745982) (lf 8781560004074392862770) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9372026936926361485336))) (node (node (node (lf 936845490254913676) (lf 7600896314765679738910) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 17114325175) (lf 10805100582) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 1108000964973576206) (lf 2105553) (lf 2105553)) (lf 3391789)) (node (node (lf 14966579355) (lf 8043618181331607306286) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 134151224066156) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773255855) (lf 1107970178648211482) (lf 140203773255855) (lf 140203773255855)) (lf 3482023)) (node (node (lf 7449468967) (lf 9298276008120105762874) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1098986069003108360) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 945853783786012710) (lf 2039929) (lf 2039929)) (lf 7600833256674315042832)) (node (node (lf 3825541145) (lf 1157559254048997388) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356763) (lf 76973062275084) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 1126007667170000964) (lf 2105599) (lf 2105599)) (lf 9371657643955939688476)))) (node (node (node (node (lf 40133852274697) (lf 7379535384781250838556) (lf 40133852274697) (lf 40133852274697)) (node (lf 138001394393243) (lf 130852689133582) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853197) (lf 1107970178647539726) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 945866977925742662) (lf 3383707) (lf 3383707))) (node (node (lf 1761439) (lf 9150566932148176764958) (lf 1761439) (lf 1761439)) (node (lf 2105521) (lf 97867340283954) (lf 2105521) (lf 2105521)) (node (lf 16712081609) (lf 801725399423041562) (lf 16712081609) (lf 16712081609)) (lf 3227975)) (node (node (lf 99517413531813) (lf 9298239972726016966702) (lf 99517413531813) (lf 99517413531813)) (node (lf 52232104534031) (lf 1098955282677071880) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846315731) (lf 7453286336677250744356) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 11879686289) (lf 9372081009808703979598) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 882782497342078988) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067032763) (lf 1098989367538040870) (lf 139105067032763) (lf 139105067032763)) (lf 7600977371862391160848))) (node (node (node (lf 112711552868493) (lf 9298140883638609985564) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 909815645750247450) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 134148203528206) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 8781596046065551425610) (lf 3522841) (lf 3522841))) (node (node (lf 32437673615379) (lf 7895990184446622285868) (lf 32437673615379) (lf 32437673615379)) (node (lf 47834058006599) (lf 1157560357318737988) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 9002812833374113513498) (lf 68727060930637) (lf 68727060930637)) (lf 3539279)) (node (node (lf 12416524453) (lf 8855401025763917086774) (lf 12416524453) (lf 12416524453)) (node (lf 5436465169) (lf 90162503909384) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 945846087204782116) (lf 139104933028021) (lf 139104933028021)) (lf 6346382602065745772560)) (node (node (lf 133053390684339) (lf 10804641800) (lf 133053390684339) (lf 133053390684339)) (node (lf 8120901657) (lf 7231862344203410636812) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 882803390747803698) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 6862900447727854010392))) (node (node (node (lf 9346855575561) (lf 8043564129339985739806) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341883) (lf 1157522971775352868) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 1126007667169984526) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 9224471030620763357266) (lf 3260711) (lf 3260711))) (node (node (lf 10478164998020239958028) (lf 8855419034664868462636) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120410416455883) (lf 1157555959674814538) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740299874350) (lf 1125984577425817626) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539297)) (node (node (lf 103915460010125) (lf 9371873833230728282170) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033618214931) (lf 135247849373704) (lf 50033618214931) (lf 50033618214931)) (node (lf 140204444672215) (lf 9224317882944665042980) (lf 140204444672215) (lf 140204444672215)) (lf 7379409277394614468624)) (node (node (lf 34638307680295) (lf 88520081588236) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 7453286323483111211020) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824415) (lf 8781596032871411892274) (lf 140204578824415) (lf 140204578824415)) (lf 6641539521041959993372))) (node (node (node (lf 12147990681) (lf 8855274911780210950174) (lf 12147990681) (lf 12147990681)) (node (lf 499761) (lf 115459526115366) (lf 499761) (lf 499761)) (node (lf 1990887) (lf 137447141638158) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 270365) (lf 9371783754641110941742) (lf 270365) (lf 270365)) (node (lf 100344827939109294114897932) (lf 141304022384748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372026984762097385646) (lf 9224443978236673507354) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3252619)) (node (node (lf 61026049777679) (lf 9371900864724097204300) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564368595) (lf 7248330760) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710259286072) (lf 1107983372787269670) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 9371720687753653223440)) (node (node (lf 12416639145) (lf 88521021014030) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 945832894810177548) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 9002920942854914785348) (lf 3162371) (lf 3162371)) (lf 6420241642551826022428))))) (node (node (node (node (node (lf 872488965) (lf 9371720694350722990108) (lf 872488965) (lf 872488965)) (node (lf 12416524441) (lf 97867339808782) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 1125976880844734476) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 9076743947946906239044) (lf 3260675) (lf 3260675))) (node (node (lf 14228357272) (lf 8043681222930297585694) (lf 14228357272) (lf 14228357272)) (node (lf 1564849) (lf 141303619682342) (lf 1564849) (lf 1564849)) (node (lf 892965) (lf 738675003834531866) (lf 892965) (lf 892965)) (lf 3391803)) (node (node (lf 1319065) (lf 8855364992568851546158) (lf 1319065) (lf 1319065)) (node (lf 121509793849485) (lf 1157560360539963508) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323012656) (lf 882795691481808932) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3424633)) (node (node (lf 130854635831471) (lf 9372081008709192351820) (lf 130854635831471) (lf 130854635831471)) (node (lf 16443416787) (lf 1098989367538040840) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 1071964470836232230) (lf 69827377979483) (lf 69827377979483)) (lf 7895990169053459496976))) (node (node (node (lf 9740205152083120300036) (lf 8043618171436002656284) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 855787295844221082) (lf 141303753916430) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832738461) (lf 909817289648668686) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1108000964973576262) (lf 3244303) (lf 3244303))) (node (node (lf 1261056277933719577) (lf 9372026940224896368670) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 5167980613) (lf 1125997774183022642) (lf 5167980613) (lf 5167980613)) (node (lf 136355549855912) (lf 84669643407386) (lf 136355549855912) (lf 136355549855912)) (lf 3424585)) (node (node (lf 30239724216359) (lf 9371765743541136310324) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 115454223958024) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867093) (lf 9076599815166644076580) (lf 68727597867093) (lf 68727597867093)) (lf 3359103)) (node (node (lf 1466419) (lf 9372026971011221946454) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 1098955282677088268) (lf 16577650899) (lf 16577650899)) (node (lf 9372081034555501134010) (lf 1126015363751493670) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9371873810140984098832))) (node (node (node (lf 112161730035853) (lf 8043537107742221467678) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107373) (lf 1071945232335880218) (lf 12685107373) (lf 12685107373)) (node (lf 14967038159) (lf 97863783038990) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 1107996566927278154) (lf 3473693) (lf 3473693))) (node (node (lf 120409073885339) (lf 7527109346167288709164) (lf 120409073885339) (lf 120409073885339)) (node (lf 1646665) (lf 141303216980038) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 882790196608270362) (lf 7315497005) (lf 7315497005)) (lf 3342675)) (node (node (lf 19998916652) (lf 9372026953419035902006) (lf 19998916652) (lf 19998916652)) (node (lf 7583965201) (lf 945846087204503560) (lf 7583965201) (lf 7583965201)) (node (lf 1117027414004367540) (lf 1125990074983956516) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7379400270195359711248)) (node (node (lf 12148170917) (lf 10805100552) (lf 12148170917) (lf 12148170917)) (node (lf 16711885013) (lf 9002749775282748817420) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 945853783786176562) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9297870665461944008728))) (node (node (node (lf 44533509398537) (lf 6862999530218191224862) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341855) (lf 141298250907684) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 111057922768910) (lf 1826977) (lf 1826977)) (node (lf 3506473) (lf 9224480056511715786868) (lf 3506473) (lf 3506473))) (node (node (lf 34636696870927) (lf 7600869301964008489006) (lf 34636696870927) (lf 34636696870927)) (node (lf 119860593524939) (lf 141301337915474) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735727) (lf 945840591391571994) (lf 140203907735727) (lf 140203907735727)) (lf 3285391)) (node (node (lf 103365704188044) (lf 8855419042361449857082) (lf 103365704188044) (lf 103365704188044)) (node (lf 120410953392339) (lf 97863783038984) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 9003083054849314373668) (lf 140204310192311) (lf 140204310192311)) (lf 8855148803294062952464)) (node (node (lf 1107989974287311026) (lf 88520081850380) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510733439179) (lf 882782497476739084) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099197104318) (lf 9224471013028577312818) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 7600770212876601507868)))) (node (node (node (node (lf 4630618117) (lf 7895990175650529263644) (lf 4630618117) (lf 4630618117)) (node (lf 8254906427) (lf 17247551502) (lf 8254906427) (lf 8254906427)) (node (lf 6241820749) (lf 801725399422943246) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 1107993268392394820) (lf 3326211) (lf 3326211))) (node (node (lf 1302681) (lf 8855364983772758523934) (lf 1302681) (lf 1302681)) (node (lf 1548465) (lf 141304022384678) (lf 1548465) (lf 1548465)) (node (lf 1958119) (lf 7453223280784909303834) (lf 1958119) (lf 1958119)) (lf 3440961)) (node (node (lf 3020234789) (lf 8855401021365870575662) (lf 3020234789) (lf 3020234789)) (node (lf 8117504253868195217548) (lf 76966753566728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 90167201546276) (lf 16577896691) (lf 16577896691)) (lf 3539321)) (node (node (lf 7583703085) (lf 9371909873022863589454) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206597) (lf 134148204101640) (lf 134705007206597) (lf 134705007206597)) (node (lf 1702429936701104186) (lf 111055641034790) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 7379535378184181071888))) (node (node (node (lf 42333143965709) (lf 9371783744745506291740) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126003273486450842) (lf 88521021112346) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523604059) (lf 1098968476816801806) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 135247849947206) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 8043555127638289121320) (lf 1269787) (lf 1269787)) (node (lf 46734412128261) (lf 945863684692525124) (lf 46734412128261) (lf 46734412128261)) (node (lf 16846282987) (lf 1125984577425555482) (lf 16846282987) (lf 16846282987)) (lf 3244363)) (node (node (lf 161631833489447) (lf 8043618185729653817398) (lf 161631833489447) (lf 161631833489447)) (node (lf 130855844045002) (lf 135247849177096) (lf 130855844045002) (lf 130855844045002)) (node (lf 8389566549) (lf 7748515306650433257508) (lf 8389566549) (lf 8389566549)) (lf 3506559)) (node (node (lf 1378133375302656018) (lf 9372063014101892137072) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8120901719) (lf 6567734521552385032204) (lf 8120901719) (lf 8120901719)) (node (lf 9372076526007534436538) (lf 137447141638182) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9371927853336512643088))) (node (node (node (lf 43433863553039) (lf 8043555122140730982430) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058205) (lf 1107974029354909722) (lf 12685058205) (lf 12685058205)) (node (lf 14966972575) (lf 107756837699598) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 9224471026222716846154) (lf 3440927) (lf 3440927))) (node (node (lf 981886983952629915) (lf 7527172396562072010796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14564270277) (lf 135247849635873) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574799) (lf 9224254827052323602458) (lf 69826572574799) (lf 69826572574799)) (lf 3318163)) (node (node (lf 4094009381) (lf 8043681238323460374586) (lf 4094009381) (lf 4094009381)) (node (lf 14027432137) (lf 1107975676205760520) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 9002920925262728740900) (lf 69827109511255) (lf 69827109511255)) (lf 8043483056850111528976)) (node (node (lf 134702591025317) (lf 130852689133576) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 882782497342275596) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 1125997771565350962) (lf 69826975227999) (lf 69826975227999)) (lf 8043618169236979400728))) (node (node (node (lf 114359947894924) (lf 9371765731446508404766) (lf 114359947894924) (lf 114359947894924)) (node (lf 17114325179) (lf 1157562554194542628) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 115455969345550) (lf 1777873) (lf 1777873)) (lf 3260715)) (node (node (lf 10551960982613844549658) (lf 9150404811357684154414) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1679437) (lf 1157560358258262098) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 9224317877447106904090) (lf 140203773452495) (lf 140203773452495)) (lf 3408241)) (node (node (lf 7449485359) (lf 9150666026733141884986) (lf 7449485359) (lf 7449485359)) (node (lf 133055269994707) (lf 909834881834975240) (lf 133055269994707) (lf 133055269994707)) (node (lf 9150697582724241866934) (lf 9224471005331995918372) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 6862963493724590800912)) (node (node (lf 3825639465) (lf 141296640294924) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 9076680866765797359628) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 1071964470836248644) (lf 1056893) (lf 1056893)) (lf 8855148809891132719132)))) (node (node (node (node (lf 40133315338245) (lf 8043591149838238384156) (lf 40133315338245) (lf 40133315338245)) (node (lf 8254873627) (lf 141301337702414) (lf 8254873627) (lf 8254873627)) (node (lf 6241755165) (lf 84669643309070) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9076897070334237114436) (lf 3482023) (lf 3482023))) (node (node (lf 1761433) (lf 8043735266125826129950) (lf 1761433) (lf 1761433)) (node (lf 1515681) (lf 909824992068845618) (lf 1515681) (lf 1515681)) (node (lf 16711999689) (lf 9002749782979330211866) (lf 16711999689) (lf 16711999689)) (lf 3547567)) (node (node (lf 3020201989) (lf 9298140893534214635566) (lf 3020201989) (lf 3020201989)) (node (lf 44535523139599) (lf 882782497342062600) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846348531) (lf 1125990074983694372) (lf 16846348531) (lf 16846348531)) (lf 3277179)) (node (node (lf 11879702697) (lf 9298239990318203011150) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834406084) (lf 693631310173945868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204713140459) (lf 945866977925742630) (lf 140204713140459) (lf 140204713140459)) (lf 9297996761853464100880))) (node (node (node (lf 9887797121270329483268) (lf 8043735265026314502172) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094124061) (lf 882794047985975322) (lf 4094124061) (lf 4094124061)) (node (lf 6376054815) (lf 111055640772622) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 1126034055449444422) (lf 3424537) (lf 3424537))) (node (node (lf 32437539397651) (lf 9372026945722454507560) (lf 32437539397651) (lf 32437539397651)) (node (lf 13691846853) (lf 1157559257807093828) (lf 13691846853) (lf 13691846853)) (node (lf 8389533805) (lf 7748434236359582302234) (lf 8389533805) (lf 8389533805)) (lf 3391821)) (node (node (lf 22542605918217) (lf 7896134305132256542774) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 909811792090447880) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 9076680879959936892964) (lf 139104664576213) (lf 139104664576213)) (lf 6420151563962208682000)) (node (node (lf 102266796671155) (lf 137449759055994) (lf 102266796671155) (lf 102266796671155)) (node (lf 5973385241) (lf 9002704739286475030540) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 1126034055449444390) (lf 68727329366077) (lf 68727329366077)) (lf 6862891440528599253016))) (node (node (node (lf 1216014783430656015) (lf 7379481342685233922078) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4228341815) (lf 90162503909409) (lf 4228341815) (lf 4228341815)) (node (lf 761945) (lf 1071964470836232206) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 9003083080138081812562) (lf 3309861) (lf 3309861))) (node (node (lf 33537051025421) (lf 7896134299634698403884) (lf 33537051025421) (lf 33537051025421)) (node (lf 181424653697099) (lf 141304022384710) (lf 181424653697099) (lf 181424653697099)) (node (lf 1648379043718479918) (lf 1071941381092065306) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3473761)) (node (node (lf 7315234829) (lf 8043708259921224646714) (lf 7315234829) (lf 7315234829)) (node (lf 16174948497) (lf 7248068616) (lf 16174948497) (lf 16174948497)) (node (lf 1684412239320891446) (lf 8781596025174830497828) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6346391609265000529936)) (node (node (lf 9002857885867424759972) (lf 137449758998536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905995) (lf 1107962482066243596) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889967) (lf 9002920932959310135346) (lf 140204578889967) (lf 140204578889967)) (lf 6198817663272125448220))) (node (node (node (lf 3422773267) (lf 7822257243650597011486) (lf 3422773267) (lf 3422773267)) (node (lf 17114325167) (lf 17247551526) (lf 17114325167) (lf 17114325167)) (node (lf 1712289) (lf 130849266565134) (lf 1712289) (lf 1712289)) (lf 3522861)) (node (node (lf 999903581619609754) (lf 8855274920576303972398) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 51132458688525) (lf 141303619682412) (lf 51132458688525) (lf 51132458688525)) (node (lf 9372026984762366017742) (lf 1125984577426128922) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3506545)) (node (node (lf 4228243471) (lf 8855355999663247949896) (lf 4228243471) (lf 4228243471)) (node (lf 64327135158341) (lf 1107993268392067080) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393817) (lf 97863783039014) (lf 66528440393817) (lf 66528440393817)) (lf 7895981161854204739600)) (node (node (lf 8120639529) (lf 1107974028415385612) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 1125976880844423180) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 7748542345840383574084) (lf 2105597) (lf 2105597)) (lf 6346436651858344083484)))) (node (node (node (node (lf 40134926016521) (lf 7527109337371195686940) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015911276699) (lf 141303216979982) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353243) (lf 90162503909390) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 111057922768966) (lf 3178761) (lf 3178761))) (node (node (lf 14429905055) (lf 9298140884738121613342) (lf 14429905055) (lf 14429905055)) (node (lf 2105505) (lf 141299190431794) (lf 2105505) (lf 2105505)) (node (lf 16712081577) (lf 882790193923670042) (lf 16712081577) (lf 16712081577)) (lf 3260743)) (node (node (lf 98967590600869) (lf 9372026949020989390894) (lf 98967590600869) (lf 98967590600869)) (node (lf 61028197556239) (lf 1125976880843948040) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 7748434241857140441124) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 16174686381) (lf 9372026969911710318676) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 76970511679500) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578791643) (lf 1126010965704917030) (lf 140204578791643) (lf 140204578791643)) (lf 7896125277042280857616))) (node (node (node (lf 112711552966797) (lf 9371927859933582409756) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 945844442769276954) (lf 4094009373) (lf 4094009373)) (node (lf 14967070935) (lf 882803388063301646) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 9002956974950468698186) (lf 3293467) (lf 3293467))) (node (node (lf 50029859659795) (lf 8855220876281263800364) (lf 50029859659795) (lf 50029859659795)) (node (lf 1468220762757857351) (lf 1157562556342026308) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930605) (lf 9224173762259030786074) (lf 68727060930605) (lf 68727060930605)) (lf 3195219)) (node (node (lf 101166882300068) (lf 9298122883533751631926) (lf 101166882300068) (lf 101166882300068)) (node (lf 7583965261) (lf 801730896981164040) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 90167201808420) (lf 136905641074869) (lf 136905641074869)) (lf 6420169578360718196752)) (node (node (lf 133053390700723) (lf 88521021014024) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564384981) (lf 738667309400621068) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 9002893911361545863218) (lf 139105067245757) (lf 139105067245757)) (lf 7600770210677578252312))) (node (node (node (lf 26939175854093) (lf 8855220868584682405918) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228309023) (lf 90170758578212) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 115454224416782) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 1099009158747635820) (lf 3309863) (lf 3309863))) (node (node (lf 10537361549) (lf 9298140892434703007788) (lf 10537361549) (lf 10537361549)) (node (lf 129206509478091) (lf 1157559258209747018) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 7748542322750639390746) (lf 140203907735787) (lf 140203907735787)) (lf 3178861)) (node (node (lf 846773498580074636) (lf 8043735281518988918842) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522266157846528083) (lf 137447141064712) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672183) (lf 1071946878650515492) (lf 140204444672183) (lf 140204444672183)) (lf 7526983229984559317008)) (node (node (lf 65424633258023) (lf 141296639721484) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694811) (lf 7748434228663000907788) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578693311) (lf 9002956961756329164850) (lf 140204578693311) (lf 140204578693311)) (lf 6715326497336932417564))) (node (node (node (lf 14295474329) (lf 9150422816960100646942) (lf 14295474329) (lf 14295474329)) (node (lf 466993) (lf 141301337702438) (lf 466993) (lf 466993)) (node (lf 1990891) (lf 1099009158747635726) (lf 1990891) (lf 1990891)) (lf 3309875)) (node (node (lf 270361) (lf 7600959373956556062766) (lf 270361) (lf 270361)) (node (lf 114912724082885) (lf 1157559260625666158) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372022478413690945710) (lf 9076897047244492931098) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277175)) (node (node (lf 12752126127) (lf 8855419052257054507084) (lf 12752126127) (lf 12752126127)) (node (lf 121510330785989) (lf 130849266253832) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710125068344) (lf 107756837699622) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 6715398548333900709904)) (node (node (lf 16711622839) (lf 141297579147278) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 8781596011980690964492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 9076707919149887209540) (lf 3195139) (lf 3195139)) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 2483101701) (lf 6862972507520915324956) (lf 2483101701) (lf 2483101701)) (node (lf 1531963) (lf 141299189956622) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 9003083041655174840332) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 9224317900536851087428) (lf 3285391) (lf 3285391))) (node (node (lf 14228553880) (lf 7600977379558972555294) (lf 14228553880) (lf 14228553880)) (node (lf 1564833) (lf 135250735710246) (lf 1564833) (lf 1564833)) (node (lf 958533) (lf 6567779565245240213530) (lf 958533) (lf 958533)) (lf 3350935)) (node (node (lf 1319057) (lf 9150512897748741242926) (lf 1319057) (lf 1319057)) (node (lf 114912724033677) (lf 1157562559563251828) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188794928) (lf 90164651409444) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3449251)) (node (node (lf 15973466287) (lf 8855401038958056620110) (lf 15973466287) (lf 15973466287)) (node (lf 134704738771141) (lf 115455969345544) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979451) (lf 1098986069003108390) (lf 69827377979451) (lf 69827377979451)) (lf 9297942718657935556624))) (node (node (node (lf 1155085) (lf 8855274910680699322396) (lf 1155085) (lf 1155085)) (node (lf 1126004373065261234) (lf 137449758998542) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 945846087204503566) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1126015363751493702) (lf 3293455) (lf 3293455))) (node (node (lf 10330573028833030774792) (lf 9298275992726942973982) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5704851525) (lf 1157562555134066738) (lf 5704851525) (lf 5704851525)) (node (lf 131956832010408) (lf 1071941381091803162) (lf 131956832010408) (lf 131956832010408)) (lf 3457353)) (node (node (lf 1324087980348211239) (lf 8043618184630142189620) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 131406606491851) (lf 7247872008) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 9224173767756588924964) (lf 68727597867061) (lf 68727597867061)) (lf 3383707)) (node (node (lf 32439284441139) (lf 9298239996915272777818) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577716439) (lf 1107962482066046988) (lf 16577716439) (lf 16577716439)) (node (lf 9372081034555501002938) (lf 130849266565158) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 8043744265628499492880))) (node (node (node (lf 918828892453732493) (lf 6420241643651337650206) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685107357) (lf 1157555956453589018) (lf 12685107357) (lf 12685107357)) (node (lf 17114587351) (lf 1071954575231434766) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 1126010965705195594) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 8043618180232095678508) (lf 120409073901723) (lf 120409073901723)) (node (lf 40136939708425) (lf 134148203790369) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 8781532969282489057306) (lf 68726792233005) (lf 68726792233005)) (lf 3391829)) (node (node (lf 19998916654) (lf 9298276005921082507318) (lf 19998916654) (lf 19998916654)) (node (lf 14027448525) (lf 90167201529864) (lf 14027448525) (lf 14027448525)) (node (lf 1135041812513849524) (lf 7748542328248197529636) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7600761199080276983824)) (node (node (lf 134702322573477) (lf 111061479538696) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368537) (lf 9076536751577721241612) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204125884) (lf 97863783202866) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 7895981166252251250712))) (node (node (node (lf 82209907429036952849072140) (lf 8043591150937750011934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 1157555957124677668) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 1071967769371164686) (lf 1810641) (lf 1810641)) (lf 3162411)) (node (node (lf 52228882915343) (lf 7600878309163263246382) (lf 52228882915343) (lf 52228882915343)) (node (lf 128656686547147) (lf 1157555960211685458) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507191861423) (lf 8781596019677272358938) (lf 132507191861423) (lf 132507191861423)) (lf 3309935)) (node (node (lf 846773498580074636) (lf 9150566947541339553850) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133605361361107) (lf 1071954575231434760) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372063017957968363734) (lf 9076870031144286797860) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 9150296708473952649232)) (node (node (lf 3825655861) (lf 909815644810723340) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139091) (lf 7453367388276404027404) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 909834881834991684) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7822131141761518780444)))) (node (node (node (node (lf 4630814725) (lf 8043564128240474112028) (lf 4630814725) (lf 4630814725)) (node (lf 3959840795) (lf 111061479538702) (lf 3959840795) (lf 3959840795)) (node (lf 8389369941) (lf 882790193923571726) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1126007667170312260) (lf 3350935) (lf 3350935))) (node (node (lf 12282224793) (lf 9150512888952648220702) (lf 12282224793) (lf 12282224793)) (node (lf 1548449) (lf 882803394304573490) (lf 1548449) (lf 1548449)) (node (lf 2023655) (lf 7748371185964799000602) (lf 2023655) (lf 2023655)) (lf 3473729)) (node (node (lf 3557105701) (lf 9150548926545760272430) (lf 3557105701) (lf 3557105701)) (node (lf 990906280989769868) (lf 693631310173929480) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 1071946878649942052) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 3288670225) (lf 9298140911126400680014) (lf 3288670225) (lf 3288670225)) (node (lf 14832804037) (lf 135247849947144) (lf 14832804037) (lf 14832804037)) (node (lf 1702428837122097210) (lf 7248330790) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7896044212248988041232))) (node (node (node (lf 42334217707533) (lf 8043681221830785957916) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004372998078618) (lf 141297579245594) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087583) (lf 1107975676205760526) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 137447141638214) (lf 3490065) (lf 3490065))) (node (node (lf 17044376608787) (lf 9371765736944066543656) (lf 17044376608787) (lf 17044376608787)) (node (lf 5167947781) (lf 141300398391364) (lf 5167947781) (lf 5167947781)) (node (lf 16040943819) (lf 7231925402294775332890) (lf 16040943819) (lf 16040943819)) (lf 3260747)) (node (node (lf 161631833538599) (lf 9297996782744185028662) (lf 161631833538599) (lf 161631833538599)) (node (lf 1071978771065200842) (lf 137447140868104) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8389566517) (lf 882795694166409252) (lf 8389566517) (lf 8389566517)) (lf 3539327)) (node (node (lf 1378133375436873746) (lf 9372081028500401651824) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 5973401625) (lf 7231817308207136849932) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 1099009158747635750) (lf 2072701) (lf 2072701)) (lf 9372026932528314974224))) (node (node (node (lf 43433863667727) (lf 9297933719155262193694) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091061) (lf 1157560354500165658) (lf 16980091061) (lf 16980091061)) (node (lf 9371950412022486253726) (lf 909834881834975246) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490079) (lf 1098993765584830546) (lf 3490079) (lf 3490079))) (node (node (lf 119859250954395) (lf 7600977387255553949740) (lf 119859250954395) (lf 119859250954395)) (node (lf 118761216090308) (lf 135248588226630) (lf 118761216090308) (lf 118761216090308)) (node (lf 69826572574767) (lf 909811792090808346) (lf 69826572574767) (lf 69826572574767)) (lf 3375457)) (node (node (lf 3020201997) (lf 8043699252721969889338) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 1125990074983677960) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 9076707901557701165092) (lf 69827109511223) (lf 69827109511223)) (lf 8855139796094808195088)) (node (node (lf 12685058213) (lf 141303619682312) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 76973062012940) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747966) (lf 7748542335944778924082) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 9371864807339775852568))) (node (node (node (lf 936845490254913676) (lf 7379535385880762466334) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819292335) (lf 141299189956646) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 1071972167417741326) (lf 2105561) (lf 2105561)) (lf 3309867)) (node (node (lf 10551960982613844549646) (lf 7600896323561772761134) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 51132458688581) (lf 1157562557281550418) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203773452463) (lf 1071941381092376602) (lf 140203773452463) (lf 140203773452463)) (lf 3441009)) (node (node (lf 4228243495) (lf 9298239979323086733370) (lf 4228243495) (lf 4228243495)) (node (lf 133055538430163) (lf 945863679390810120) (lf 133055538430163) (lf 133055538430163)) (node (lf 9372063017957162926262) (lf 9224480012531250675748) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7379472327789397770256)) (node (node (lf 3825639449) (lf 1071945231396356108) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356811) (lf 9224254819355742208012) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 1098986069003124804) (lf 1056889) (lf 1056889)) (lf 9150296715071022415900)))) (node (node (node (node (lf 40134925950981) (lf 6863008536317934354460) (lf 40134925950981) (lf 40134925950981)) (node (lf 94905178124558541550665754) (lf 10805411854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 1071941381091704846) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 9224471022924181962820) (lf 3514795) (lf 3514795))) (node (node (lf 14429905049) (lf 8043744273325080887326) (lf 14429905049) (lf 14429905049)) (node (lf 2105529) (lf 1157536166854606898) (lf 2105529) (lf 2105529)) (node (lf 16711999657) (lf 9076536759274302636058) (lf 16711999657) (lf 16711999657)) (lf 3162439)) (node (node (lf 3557072901) (lf 9371927869829187059758) (lf 3557072901) (lf 3557072901)) (node (lf 61028197556295) (lf 909804095508938760) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 7231925407792333471780) (lf 16577880275) (lf 16577880275)) (lf 3309947)) (node (node (lf 16174686383) (lf 9372026966613175435342) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 738667307118739468) (lf 1761367) (lf 1761367)) (node (lf 139105067163867) (lf 111057922768934) (lf 139105067163867) (lf 139105067163867)) (lf 9371783738148436525072))) (node (node (node (lf 9887797121271134789636) (lf 8855419025868775440412) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8389107771) (lf 88521021374490) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 115454224154638) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 1126035154961088582) (lf 3473689) (lf 3473689))) (node (node (lf 50029725442067) (lf 7527055302971760164908) (lf 50029725442067) (lf 50029725442067)) (node (lf 14228717765) (lf 1107993268392067105) (lf 14228717765) (lf 14228717765)) (node (lf 7584194637) (lf 801725403315453978) (lf 7584194637) (lf 7584194637)) (lf 3490125)) (node (node (lf 10920724719606218129416) (lf 9150512902146787754038) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465225) (lf 84669643309064) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 9224254832549881741348) (lf 139104664576181) (lf 139104664576181)) (lf 7895891089861657165840)) (node (node (lf 1089973376620331187) (lf 88520081375240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8120901705) (lf 738667307253137420) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 7453367409167124955186) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043483061248158040088))) (node (node (node (lf 1216014783430770703) (lf 7600842271570151194654) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341807) (lf 90170758316068) (lf 4228341807) (lf 4228341807)) (node (lf 1056857) (lf 1098986069003108366) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 9076870056433054236754) (lf 3211559) (lf 3211559))) (node (node (lf 10478164998020239958042) (lf 8855364991469339918380) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 181425459003467) (lf 1157540566511796298) (lf 181425459003467) (lf 181425459003467)) (node (lf 13503584177088541343790) (lf 1098962979258941466) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3490145)) (node (node (lf 90673421238059478307602444) (lf 8855364999165921312826) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 130849265991688) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 9002956954059747770404) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6420178585559972954128)) (node (node (lf 1499191) (lf 88520081391628) (lf 1499191) (lf 1499191)) (node (lf 67626341195803) (lf 7231925394598193938444) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889951) (lf 9076707909254282559538) (lf 140204578889951) (lf 140204578889951)) (lf 6346391615862070296604))) (node (node (node (lf 5570256915) (lf 7896044219945569435678) (lf 5570256915) (lf 5570256915)) (node (lf 516153) (lf 111061479538726) (lf 516153) (lf 516153)) (node (lf 9445732885817342951584) (lf 134148204101646) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195187)) (node (node (lf 1318945) (lf 9150422825756193669166) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 141303753916524) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372026984762366017710) (lf 9003083049351756234778) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539313)) (node (node (lf 7449600047) (lf 9298077857433082495048) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262711230532) (lf 1126007667169984520) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393785) (lf 1071954575231434790) (lf 66528440393785) (lf 66528440393785)) (lf 8043555114444149587984)) (node (node (lf 8120639513) (lf 1125988426924900364) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 909804097791148044) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 909834884116725828) (lf 2105593) (lf 2105593)) (lf 6862945485923151052828)))) (node (node (node (node (lf 40134926082057) (lf 7600896313666168111132) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001528610995) (lf 134151224066062) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832804045) (lf 801730896981164046) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1098989367538040902) (lf 3178765) (lf 3178765))) (node (node (lf 1761463) (lf 9371927861033094037534) (lf 1761463) (lf 1761463)) (node (lf 9445588753034933305504) (lf 1157555958064201778) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174882985) (lf 84667093270554) (lf 16174882985) (lf 16174882985)) (lf 3293511)) (node (node (lf 11544101029) (lf 9298276001523035996206) (lf 11544101029) (lf 11544101029)) (node (lf 61028197523471) (lf 90162369511432) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 801730900873592868) (lf 16309182643) (lf 16309182643)) (lf 3473789)) (node (node (lf 11879653521) (lf 9298140915524447191126) (lf 11879653521) (lf 11879653521)) (node (lf 14564384979) (lf 945832893064790028) (lf 14564384979) (lf 14564384979)) (node (lf 140204578660539) (lf 115455969345574) (lf 140204578660539) (lf 140204578660539)) (lf 9371864802941729341456))) (node (node (node (lf 94568470151309) (lf 9372026939125384740892) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107757) (lf 1157540563290570778) (lf 8389107757) (lf 8389107757)) (node (lf 14967070927) (lf 97861232902158) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 9076743951245441122378) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 9297942734051098345516) (lf 50031738740763) (lf 50031738740763)) (node (lf 179225630408775) (lf 111061479538758) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129722466349) (lf 882790194058133530) (lf 62129722466349) (lf 62129722466349)) (lf 3227987)) (node (node (lf 3959808045) (lf 9371909859828724056118) (lf 3959808045) (lf 3959808045)) (node (lf 5436448785) (lf 882795691481792520) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 1071946878650204196) (lf 139104664330421) (lf 139104664330421)) (lf 6641530507245635469328)) (node (node (lf 1482805) (lf 10804838408) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 7748371178268217606156) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975708) (lf 9076680887656518287410) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 7895918115857467949080))) (node (node (node (lf 44531361898509) (lf 9150368773764572102686) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341879) (lf 141298250596388) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 7248330766) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 1108019656671527020) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 9372026947921477763116) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314784459) (lf 1157560357721391178) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 909811794372542490) (lf 132507192090799) (lf 132507192090799)) (lf 3211631)) (node (node (lf 103365905588388) (lf 8043744288718243676218) (lf 103365905588388) (lf 103365905588388)) (node (lf 1522263958689046546) (lf 882803388063301640) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 136905775308983) (lf 1098968476817391652) (lf 136905775308983) (lf 136905775308983)) (lf 7600770206279531741200)) (node (node (lf 12819292339) (lf 801729253753634828) (lf 12819292339) (lf 12819292339)) (node (lf 67626072629275) (lf 801717706734059532) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310388959) (lf 1098976173398786098) (lf 140204310388959) (lf 140204310388959)) (lf 6862900449926877265948))) (node (node (node (lf 14295670937) (lf 9297996769550045495326) (lf 14295670937) (lf 14295670937)) (node (lf 96718788214909369626001440) (lf 17247862822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16242262246) (lf 1108016358136594446) (lf 16242262246) (lf 16242262246)) (lf 3326259)) (node (node (lf 270353) (lf 9298077843139431333934) (lf 270353) (lf 270353)) (node (lf 114912724082829) (lf 1157560360137310318) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 9224470999834437779482) (lf 1974385) (lf 1974385)) (lf 3342711)) (node (node (lf 130854635831471) (lf 9298140910026889052236) (lf 130854635831471) (lf 130854635831471)) (node (lf 14832804051) (lf 135247849635848) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 909834881834975270) (lf 16712130805) (lf 16712130805)) (lf 7379481334988652527632)) (node (node (lf 12416622761) (lf 90170758299662) (lf 12416622761) (lf 12416622761)) (node (lf 8191345281055680184474) (lf 9002956940865608237068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 9224281871739832057924) (lf 3219847) (lf 3219847)) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p27569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cde6ad83db1aa13cd60e1827f0d021c743454a6d82360572535ca6b14da0a7a799c11b02bd3cc606d81c30c861c1c3414f2f8a2a11fa796c11b04960752795c281050a057a794c4230b8d3c9e6bc84811ae93c966e884811ba93c8e13382249e4335b478fc4811ac53c76372866c9e37353478cc4811a913c5e0e281ba9e2b07140414e8d85aa3a340a24f138a561afa788c0571e1f3c2434d4f0d9ce21aaa780c2411e013c2e02b86591e131bec3124f07892211fa2ffc6990bfe1aac16a4f05895a11fa781c48d0baa15c2780c5ed082e09fc06d868b1dff1c743204efd8be2141477dc27f0de21bcc3474ef987060dba77bc51706e13bd635f87138df61c4a779c1c503922f12375c51908fd1ae637587270d711b7638786dc9de33a3416b4eef82e23a7e74f81429ddb3a7c76a4eeb83a6048a4cac5f90bea17cc4cd84cf13293b9e14d8289095e05fa4a3c3dd123d0dd628b8946825304a425683750a3a3b9c23f4ee994860afa34fc6cd0d3d3b9e24681289dab05c40a3460f8c1e19c2765c66f0c17000c304c60b0c113ace16c8e9b9d1a051a74aceb3057d39ee307865e9cd3197c1618acb8c1e1a821bac129095a17d42f9829105120dd428a8ed48c471c44311493d9d9604ba1bac129095a17e42f9893d051204a425685f50be60a441ba82250b51296e2fc85f7094612941628131057e04ac521c69f0d9a19721bac31314b604a42fc85f7079e290c1fa82db1cd22b2c73d8aed06ea17fc34c82bf058a123425143758bee17d435e836106e60ae455d8375160a143c2a04e7b895a17e42fb85f50be6077474a85ff0cee06bc10385a508f613dc0b4812f0cba182c34f8e7b057d3a562fc85f70cae1a6409682bf02620b142554acb9cd204a42fc85f715a228e40ee820f0c0619dc2ff848d094a195c76f4a43851204a425685f50be611a4231829114860ffa52dc129095a17d42f982910512296c2878ed495231ab41614a438a363b524a0c48d08fd24f624684f4923f0e741618e6b0d5b1a6438886bc8a571bec35641298bea17cc094852b0b52168c28e893c8c0707740d7452b8c0614ac094847f0a1e147452d48bf8a3a11fa301c8bf08f625043018e9b1cfd19ae18182b88c0704a42fa85f308f616944a085f71d323a8c10383cf123e292c736866b0c061afc5658e6a923f081c1e7848105120a6c0bf85f70bea290c74a807702e619ac30186bf06c214a4296891e928314ac4a08a5b9542120454e49418bea11ec29585f70a82150c1c981d31522122c52d452b825217d42f9852b08f625042d24acb891e2c141ce8aca9dcb07741ce8ed29dc7149c2928ee1835a3b441b04edb8d9a1b0a76bc02f13d925060d2893d85220a24112493b8dca1b02295c8bf1dae143c28a852b1cfd181e2fc85f70be625244a084cd126d14ae76d852b15ea0694144829703ca2c142fc85f508de118c1d48acb073a24ec25a893c8a5739a476d81a505120a5c0f283cf0bf217dc29586070cb6129476fc13102593b760b981428a5717dc2fa867b0d8206ac29583609db707745828ed989022bda76bc1a5025217d42f9829105123b5611285a49cd301e47344ed386c606bc768c6c30d9a19f2767c17b025d22fe09485f50be6146c1fa88bf0b493b3657f831715a1251e2fb85f3074a159a295c52b0a62251a765c6570bfe19dc0d74ec98bf217dc239846f059e12aa763ce710ced194e38786529d8b07040d6461f8e1e187a761c38301113afe372867a9d7b0b5c74bc0030d5a2ac637d8600917f081c1e7829b05220a2411288bf15b63a5c5788ab11d7a057a558cebf028a19bc30586b105ae0bc45588ec187060ae275fc15114ce07140914e9795b60bb416b86b10c1619bc5788e971d7b3a9c7554ebb891e2bfa45fc2910512089410383cf117d3aa62a989209d0b15444cc4aab89022b2a45fc8bf1d4e3a147368aab0cde0c5c74e4ea78bee17d40e385429d3b286416c48bf955639b4337860b0d6205cc148829b02be0a240bf82d705b20c5c56185f90bea3aa445f4e8d8cde286636686b0825317d42f9847d09623a742d38ea7079e11f423c85f90bee3a345218af102e6286416c86ab0d6217fc30586570cde3a541078a9d025206f250cc31d14313ae618b8eb785b23ad61618eb39d161aaa746cea708d2118c1ff8289053605fc23e85f70bea3a342408afd0a820e04758c48315613aae2408afc9d1b0f3c23c81731d5617fc32b85f90bee3a32757c14902853a36746812a9d5b0acc185412983ae3a340944eab8cd21aac0a182d71d5317e42fa84bf098e246a753c46908c60ffc23e8aab95b217dc2fa848115ba15041c08483155522fe45f84bb11793a7610384790bee17e474e8ea31d1a3a82752c48116093a8e7418afc9d4305cc7368e9f8cd217fc32b812a9d0b3a145654e9d88fa0a4414482251d3717dc2fa8e998392150a74bce6d028a05445334e959cda2bc2749c5f90bee0a6c14b813d09493a4673981469d1f19bc0a34e8d82621292745c7110d313a2637d866a9d0f04bc30186589d0b120456148e58bee17d447289070a4e2422741c48115e13a0625f84c7134d39fe575848115c939f61608e7b858a128a73cc1731cef39b473ac12f1ce719a4738c7110cad39be18b82c29cdb05cc0a34e6b80ee0d8a734c075147d399e573817314f9) (q (ReplayFast.packedGroup 6 0x17e42fa85f30c621a044d746298bee17d43144341953a2bdc14b828906811a9e2fb85f500fa01ec2a4468388b615f479e86d28d0312fc47040e788261a0407346318bf217cc31840e78bf217dc2fa847308de0b3c07346818826074c14d8297027a3b22321c5f90bee12aa318c4bb098e237a209c393057106362fc85f3130217d44c284b51396063453285f305360a5c20946298a263a62209c13d14fe04d445943b78c3218c20e1c29b031a17cc2fa89850bf22604148816711a612f427d418d8be60edc0c685f30bee260c2fa89850386149c292892912f6046c04080448387063401381090bee17cc4c185f5130a070c3cf84131062011420b8241023624a40f880fb1e61104e0c685f30bea26142fc89810072234c25e8eeb15e9070e2f985f5130a17e44c081c30236234c25e81d315e9070e2fc85f313020d140c880ff031a009c08485f7130617d44c285e9125208ec0f884130f9e070c34086830c22184c314868b0c86019c13f86a71eda20c2353c5f70bea17cc14e80dd00fa3d642a4888901ca292a2ddc5e90e0615f2209c5f70be6260c1dd81f10bea261411d80ff0212070c34086110c6602920c6c5f70be6260c2fa89850bf2260420989290b761a9c08d818d11a620c425e8af5010214944bd46a78be60ede2fb89830bea261429185f90bee12942f985bb082624a41db81c5154116ee2f9841303a624a20c6c5f3082624a42fa89850bf22604239829d0536046c4698073031a1e7a209c5f70be6260c2fa8985052e0a240df852708262bd47538543153a143457b8341868229fa209c5f30bea26142fc84b513010ede0d282970512123c5428b050683079419ec1dd00790a8e30a86f0831b034c0a484bd0056011c4f640e78826150a01ec5f30bf2251419e8931068217dc4a485f51296039c46184bd0bd2063428386ef0c2618d401e87cb03ee03f41db80a481cf17cc2fb8949067a17d44a5829b0522039c293892502be17e42fb811b0955039e2f985f7129200f43e581f70b7617e44a2833d12620edc1a085f5129617a4239846915ea15f425d87091266185435380e705920a8c150831081cf17cc01e87cb067a24c400d8f730f1500f601e85f30bee252419e8931076e17d44a585e905360a44457886d00fe01f44928819047607c42be80e70e06059c30881091ea921b601e85f30bee25242fa886d129522be2dd803d0be617e44a285f7129217d44a588c3097a2bd4436c52700fe24922ddc03d0be617e44a285f7067a24c41a085f5129617a429084a308f6150c43688c3031a12f411f85070dda184438d85bb082e020440c486d8bee17d42fc833d094611ec2a184ab052e3d6a151c0270be617e44a285f712920cf449883b7068217a40fb857d0e0a184c07380fd0c56206401c878b032201aa073c0270be617e44a285f712920cf449883b70bea252c2f48f7701ce12ec3c5803b126500f619e82b70bea17cc4a585f7129224e429285f9128a0cf4498847308d20a5c15189330622009c49f8af5097a230c01d803d0f162064457886c927f17e42fb85f50a82104e23d84a2854712ec1518aae867b17cc2fc89450bea252c49f893309760cf449c82b905562aba19ec5f30bf2251449f8933067a17d44a584bb082617dc4a485e91efa0a847c0878b0322141c37686110d6a0bec016881901020e4c492852715e93e06239829d053601c27bec46f08e60b3a49fcf7d1f022bd47c185f30bee17d423784630a8214342888af715ca2b0c1d4839d127d3e0e2378f4e9f0317cc2fb89490bea252c23785251e9e24e27bec47308de3df416740e78bea17cc4a58241082e17e44a28345032203fc2fb89490bd20a74073486d8bea17cc4a58241082e17e44a28345032203fc2fb89490bd20a7429283b301cf15f438187050c22184c320862b0da60364033845b015a039c7ac886c9efb17cc2fa894b1efa17dc4a485e905420acc49c85250766103c7bfc57d0e06184436383769efb17cc2fc89450bea252c25e88c30bee252414b88af83ea07c44578f5b12493dee1d9857c9ef306441a285069eef090420b857d0b761c0c7bac71d0e353dce239829d053600ec0394499893211fa31dc6190c753dc608d84a49edf02e42c48a529edb105c06d4f6b960e084455044fb93da053c53244f989f611e427c4acb8a362b2a7b4c51d044606f27b3caf102e629fa7b2cad5062e2c0a753c5131d4d3d8e1088ed380f23b4a7b0c3630d83000c36086e50c0913d624884f48e1f088c064461d8e1e1872565c5f50be6168c1fc81288cbf197c56582c09ebf0a6c144817c9ebb0f641b04f5b8332046c09e4f4f869a3d3a79dcf3b01b515be23185f30add3d66144846301e93cfe22d8f3f0da53ce622d8f3906ed3d5e22d85d10e4a1b3a7aac68103853d4e026804b0f713d46287847e9e9f0acc1674eed8d320b024f1c1711dd927864f089e3053d3d3620c841b05713d2e28a856891fb1ef402487c891071a2c13f48559106013402588549107220c02488fc8d131a2413f4f498a1a15a22b7c32b066212bc27b456b8ad611ec2b74f478a3206ea7a2c5150acd3d0e10881ae9e83186436d4f3f8af63cf630987049e77116c320871d0da119ce38e867281c3040c212803d01c13ce6368871d0d8d1b5e30b86d708b51ade36c86b68d131a24392c7270e49) (ReplayFast.packedGroup 6 0x14542d246418cbe04b21bac48f06e9186628b861883eb07d409b4633860601022b7c5f908e618cc318848d1ebe15ba319c5f30bea3e043d8899b0c663d7c2fa85f3133617e449184f9009a2872317c6d90c5d18ce2fa85f300720a6c14484cb09a20614491463188e6118c198461b83220d1403346198bee17cc24785668c270e4c15b46118a1a16ee247847e89f7143437883730a8110d607e81f70776029440c857c881f1b6432343e38a1a11fa075c0eb107a20b405f87f281d703ac44080b312d50eb6159831085f30be410a820f154d0dde05f8a52867f186432842f994a6084451941c39df6141a075c0b90162227a06dc5f301b6204a073c2150289036e2fa85f31246245c7b788fa80e702e4529405d80ba1d4c019877a80bb00b40178804807303ac01c805d00e627ca02ec0db007211a42fa85f708e601742a48393062101762fc85f3007211a402e883f0102267420785f7135a1a9c3e981f70776036c07585e908e60c441508f7e80e717cc2fc847305360a7401c80730f5e03ac0e189ce81b717cc2fc847305360a7401c80730f5e03ac02e883f01ce273c06d88b5003220c43e940eb8be617e402e883f0bea26bc2fb89ad0a4a149c45740db8be617e4239829b053a00e403987af01d6039c2fa89af0bee26b406d892b0a4e273c4f981c380b62882075c18d007217e42f988df0c623b5a06dc29b052229b2048c0fb07c61b2430d863f01ad017602e86110c8203ac06d85f30bf200e4148829b0122059c0aa88de81b717cc2fc803905220a6c048816709f6237a048c05d0c2219042fa85f30bf226bc20b80fb007217dc4d68473053a0a6c03987af0386149c495879f0056237c08d86430be617e402e86110122036c4ce41c38bf217cc02e86110122267438d86410bea26bc12084170bd216dc2c185f30bf211cc14d829d007201cc3d785f5135e090420b80fb08d2118c3cf80d7005a02b40e1831107260e0c2008aeb07ba26a2048c5f30bf211cc14d829d007201cc3d786c70c8217d44d7841701f617dc4d684690a4a0ecc3cf8377005a0a8404840eb8be617e42fa89af0482023e20b808e81b717cc2fc847305360a7401c80730f5e017430886b50c8217d44d78241082e03ec234846301b60a84159818d005a0cfc06c89dd05f202b409482d113f2100c30940db8be617e4239829b053a00e403987af00ba184432085f5135e090420b8469011e00b4048c3110385023e07d80da80bb17cc2fc80fb0bee26b4319805d0fa60eec0fb80a480bb00e42f985f908e60a7414d86f30be617dc2fc89ad012226941d686d10c9617d44d7841701f600e42f4805d04ee07ac01e808f114a10d422d80ef00c6017c4dc405d8e0617cc2fc805d125617dc4d68091134a0eb42dd86d10d16192c2fa89af0482105c07d80390bd20a44144827f111215e42a8803d011e229421a825908b625c40d88225015a22cc0758063137116ee13e85f30bee17e44d685e9111215f2048c5f30bf2017449587030bee26b42f48097007a07ac444807f1ef6267202ec68b0c9618cc2fa85f30bf226bc12080fb007217dc4d685e908e60a7414d81f10d1a1f4c2dd8451075a26940488097114a00f412e827f00de1ebc46185f90be609e402e80ef01222292461c5f30bf217dc4d685bb075a269422886330d1a1f4c0f8868b0c9617d44d7824101f600e42f48091012e229401e825d04fe03bc03089b88b7717cc2fc85f7135a07c42fa89af0a4e16ea459c6d10c9617d42f985f9135e105c07d80390bee26b42f48473053a0a6c2a8803d011e229421a845b01d6017c379c06f0f5d1a360f880fb07760292331c0fd082e1e7a31ac5190ad1185e3798662881f17d42f985f9135e105c207883f01022672278c5f70be63d2213dc5f70bea0e042888540847f1c1c31a423b8d1a09fa032c5f90be611cc2b784f8807317cc2fb85f9135a01943e981f70776009c2fa89af052e0a44278827b048208ec11f883f1256237c06e80e1007206343d7833f0c7200647ad88b489e317cc2fb85f9135a01943e981f7077617d44d785e909e2105c207883f133a020449585270c2e15f231cc0fd015201ac315c6350e0e18aa30bc0fd0e16185c31c80a4915f2674040892a8c270f7c4d444f18be617dc2fc89ad00ca1f4c0fb83bb01fa009c2fa89af0bd211cc2378463053a0a6c05280710c6618d43d786110c26190435a868d0da61e7c41f80dd1eb22294457845b085e10e421a89a9132e2694195833105b6027c168818d007a0be412e82a104fe0b3c0c4891d09e2128a457c5f30bf211cc14d829d00e21ebc237846306760d0c19f899712f206341958303059d019601385f50be617e44d785f7135a17a4239829d0536023404980951062229401e856b134a01c441f80f903d609741d684350aa21ebc20b82411e023cec03289d2911317d42f985f9135e17dc4d685250a4e267403f892a90db05e454148318bea17cc2fc89af0bee26b403e86a7133a14942f985f70bf226b40498095007a15ac4d285511609206638587cf8db218e23e5ca7502e62b123cfc24101b51e2e32486ce8c5b18d438386d28c2b185431646cb8c321b2a324c7270c911be638886f88de301e42fb85f50be614342b385690a860e5c0eb81bf06be3b440d546ef8cb63afc0d5468195862b941ce8af68c63))) (q (q (ReplayFast.packedGroup 6 0x17d42f983f50b451b9637286fc8e2b1b9438a47d38bee17cc485854d120d1d861fd81288e0b1f4c4c641eb92ee2bfa0ecc04d009e1d82062c48f03d6181c2fb85f30bd211cc237846305360a5c14483a903ca1234198818510da15445688a8915462bb457f831f1202239c485890707320e6c0ec81db018a15ec2c187050ba21c1c394490d95aa25e4585490393022a2246ac5f90bea261c4c584bd11a907ae24781ea91a729d418f8a828d0325ec4ba8ac483d7181c23d84790bea17cc239846f08c60a6c14483a90d022b445448aed02fa12341988aff063e234c1cc80c50b4a088c09440c58bea181c0b889090bee241c2f9890b0bf224142f4829105122c2c2c3858511de3b54481822b018a19a440587110cae3b3c29181eb096a3dda340c46f08c60ea4303847305360a240be848d066221b42a881d7121a25dc4c08ecf0cae1c4433481430d02260c753890f063e2aaa487c5f90bea241425e8908921b15440eb846308e6181c198847b08f217e42fb85f50be6240448689131222243c2668a83158a2b9c09783190cba2b6c36682eb0d860f3c1ae83730a4a150457e486d82e221b24c1c68102860544531839d14bd260653a839d14f925fe161897d9d1619a24bdc31d063e2b024bcc39d15dd25de562839d15cd25d618c8ada867b0cf451449638bf217d401c89a70b0e25924b0cee9025d23362fa85f3119a1ac44b1858512c1255e4ab82c28df724d434d46e18df61b824b8ce9705b1247e1ed891e92d7172c4afc56f12b712d401c48cd8bea17cc466895e92b3120457546098006182432e49578d36172c49ac6fb0dc2136a46fc999120e133c4c948d38bf217cc46f89008c0f123c30348b5829e05123e9c9350a9e26223bdc54f1da5181e2f9847b08f217d43bd85a3079e1694103829b052e0a240be8a03144a04a456583fb0446285450888b50fa607945038a1d03ba3b4c0b988d30a9a181a4a7c69f058524ae2c88ef506c51dee247829b051212340bf892b0ef611e42f9847308de118c5148a1d140628941988a0d02e6172c17583f7142a0ea41ce8912867b0a2414b81e5143a280c5128a070b960cf24a5c0db0bf217cc4ab84cf12b519c633885910d0e1c624a4c5cb09b63a1c37049458e22195c49fc12f1273075c0de4933858624c600186990e2217f2495c291051208ac24685f3053628a450e818313fa123c10a8a03144a05cc2e588fa92531c44776492583ba24f23bdca11091e1dea491c8f50b0e246a48ec5f50be6242c48488ed8b0e161475948e98b96136a2a8c5f70be6154246fc98d099e261a3bdc48d11bd15463bd85510a9e153447445518be617dc3bd803d0aa2244a36fc7110dbd2386734812e91bf0a6c1448a29116a287451281830b961e6c469c5f3107e242a467cb0515da09ec55d48cd933e161c4d048bd872e0b0a358c58b0b1215ba039c0730d6122be46189910b0e263a358c46908c6100c1488289045612343588ae115b60a6c144848f02fe22f456f46b18d621234234846308060a44144822b0be611cc14d8329119a230c247817f1d9a23cc47d85cb115d2336148828904560a6c4448215091e05fc52788bd8b9622f2358cafb091a0a44144822b119a051c33786cd0d6217e42fa847308c60ca47b2895912ae12ec16a48cd891a294c2348463080617dc2f9847308c60a6c14483291eca123c0bf8b0b120e242c481854d0a9e02fc48088e7013a215a039c48d00e62b6c0b98a7880e71234234846308060a44144822b08e601cc46688d3119e036c19488c2919f17e42fa8af1115e231c4b284bd12d1230e2fa85f312aa256c2c2895880e712340b4846908c6100c14882890456052446688d3028a19bc36686b1119e01cc07088c2919f237c16c88af07be233a46fc5f90bea17cc169896b12ca25a426984bb15e1234e4448215119f05cc51748cd891a2c0c0b98a8c918717d40c689530b0a253a45ec5f30ade245c2c488fa917317dc2f9856f0a462482459c8bd099a22e2418c9dd02aa29fa1bbc5f311b211cc1688469061e17e446788d71172133c459429d85360a240c182d108d2118c148822b08060ddc14e88ef12aa05e4457429d85a211a42318403053a3d6418e88af10f2013c479437785a211a42318403053a3d642fa85f3111205e418e883112162424481858706ed22d623984630fa60cba459c9f105ee2bc2408c8c70b0e2372268cef1028901ce168846908c6100c16b82d5115e01cc06dc4d309a200e2039c5f901b6133447a88110b1601ca457ca4707be2c0a444ca47042a2c0a41fc31714191e6e0b98a028ebb1e043cd804f0eb920f6025804d10b520c62fc85f3112622342678856905b0714044481980ee0d82409c97f12fa12f446847d388e6118c19587d2900b25dc46684bd12e91e6642a87988c4b015c0018ab10c491f4e2fc85f305360a240be84f8815303ec0f980a88a6b14d423f406f833601ba3d7c4d505aa2864373478b8882179a3bdc8ed1d52243a38dc1dd042204bc1aace730281068e1aa81a300e11bce1a6841b08ed14162f885048d9714fc21085c2840717d4101853b0b011b1e12085b88d6b1174230830e8d4f0efc222834908ed1a3622d878b01dd1a2e07d82350172035a328c0ed07c21b2c328465f875e0292323c511070a0dba316c1f70776116c31680a48c87) (ReplayFast.packedGroup 6 0x169e2d4847d0b4d292e2428d3f090235941ea839d139630aa4d4c1ed090a343c4d48d07062e39bc34d852b05aa12041ea8d10948f05e40a143d585da104a15ec31705790ece003860a83db12b424681ed090a120c240847f0a1e34ca0f6c48d095a132c2c188bf1ea2291c2428a4b07aa12042628d231a820ecc0f643d5895a12347a88485149612041ea4a4b873a12046a04a47891a12b47a88485145d26a61ce8d068f3f0374064464f8c9e09fa37cc483184107b603c81dd122604bc105865d03da3b6c16289a88767272c256848d117e05a409f8c1f00f207740d783b30ced0f56256848d117e0f543348e8b1ce21be43cf82c306260c645258169148e04ba525c4fd0b92155c523c1dd183d1e7e3368ebf0cde3b6c33486f91a32350403c81dd0f3d0f560a1816902e205bc1ea8c2293370f6c36686bd0d7e3a2c29582c10e0e0b5a1eac4ad091a22fc60f848d095a132c2c1807903ba07b416282b706e60d7c35e83b39d161be44cd82c283db077403c82c10c821a7475f893b0dca06ac34c83630aae15540f683d50ba60ecc2be8f3d0e5126a64d482b6947305c40974a339cea050a517c4811a2128a615b82b5077a107c23b4a25890a28862418d04942b003c0038b52940f0b141b982b693fb3a240a149f9840e3b5249cc207127127ce10381b693e305c40a149ed85a60ae44eec37306b9274e127898692233b6c50c83db00ee24424e7c131023d272e18c8eb505a926e615a82b9058a0dcc16086ad0d3126be305867d035526a61b986988437086c4d449ad86a201c24d4c221053d0f361e680868e071c0c7ba85b6934b0c2415c49a180b600d24cfc1c90e4d267603c8d1693370c4c2ab85c909f926660eb8f68932f1884337499584a6171a4c9c20f1301263e1078929835a05140df8149024523f6122816291871b5c396479f8a1e06bc103862c8e4f147411181ba8e3b0b54383c2c505da0ad236dc9290bf91b6606e80ce8dab0bdc16a46d38cfe1aca366c3db1cd5194618c82c28c5b155c1b185c9079e16b207cc0f90ca103f607e862c8d8f132c46146959ea623f2054c3b50151197e07e865e8d0f17b436340fb81f61e7a2bec5ef0af915ee2f7857a81b303ec06c40d781f6035a2e8c5eb0ba1174e2f585d28b9f17ac2e745798bde15e2035c0ff00d5019e07f80668a0f17c428340a581fa0292053c0fd014d16de2f685b68b7317b42dc46758d2a19d2327c6d90c9d1836343860c8cff1a1c33f463d8d9a18f2310c6cd0c411a9638386a48d0b1c7434246c98e4e1b2222dc6db08b51b4636a845a8d9f1b4c22d46918da2116a347c6cf08b509fe348827e8bf71a3c13f40038bf6000a306c60d000517f62fe800281db03e4076406981fe01a2077c0f901dd239625888e48f1717cc3c546cb8bea1b2a037c10700dd186e07f861a8d17102c345498d8be23de2032c07300c9262e1e18f4e931307fc7ad49878bea3ca24c2c1ff1e59260e06d899480db041c0364071820e01c2285c5f90a15171e2fa85c68bcf17cc2f345818bee160207ac10101e917962f985e48bc717cc2f145e18be617822e2c5f50b89170e2fa85c28b8317d42e045bf8bea16fa0d1c107034513c603984f081c3094407046618e0e19824c0c1af0cf60512349c27f08b63d043494979890a38e249bc27f0d2a1a4a489c1af028e19ee78e867a92230b5c1b0890785da0dcc15c471186e60f3c1b04333873a0f6475b432d80f23b920c3c33308c20cb20c0c181050a061a04bc46308e60cc457f8a1d0d02025a382c09701b61542361c90715051a6603c835e8caf01cc2fc85f715062a7c5738adb00f20f6432b839706c61af438886991cf9195e03c80730bf217dc2f985670ad614340eb84a515fa04c4096865d0cae1b3438886c30cee0d8429981aa812f025c2fb85f30e09230e34083171421181630280028c8717d42f98642915f230c35885f50be622ba483ca9f03ba2bfa480c05b00a923962fa85f307f614542d1489389022a12444c07314b51f4e1ee83608f4b01cc2fb85f30ad2159c3d1c1d7072e2382313cf0b025d181e36686268bd30f747354435912601243d240c5911e01243d140978bee17cc04b8e850079025e2a68553126d01ce0398097018a11ec23c85f50be60a4414485a50b460fe411240978c0e1234436846308e60cc414d828902fa031423c85f50be60a5c1488227012e25dc340890b121223bc2c3848f161607944ba409785220a241138607091a21b4231847306620a6c0be85f90bee17cc17c88ef11ea23dc47d8889099a153c4bc4073818a11ec23c85f50be611cc231848d066201cc4bb809707f2168a04bc46308e6181c198829b051205f44368681091e025c56f891d1615025e2318473066217dc48385e912ea244c3e98981120206c404b88e5086a1f22039c607091a21b4231847306620a6c144817d08f617d42f9829100e62444115848f037a075c444890b121223bc4c0858716152226303886d11a604bc32b87110cd2222456a831f160522264c18889042a0c7c51c498390da051a4c0c5f50be6242c48488ef0fa6161c54688e115a901ce303848d10da031423d84790bea17cc34080730b4a168c5658207079e3acc53c46018c02000a4bcc48d1d7525de1fb82ea92eb239c489c5f70be6242c2a789069223031423d84790dfb)) (q (ReplayFast.packedGroup 6 0x280c46988d4825311cc14d8071051205f4032837700e6147c23f836d06e212cc4c583f9008604a4418429d88e611bc2fc80730bee0a6c25182cf051205f40918463012a18d41d481c505360a240be806508e6118c195803d08d20e0c15c8085061e037414e812914fe280c54188d31f3d0a7614e833c8c6b026c04f806508e6118c195803d00e617dc2f9846905220a242b483a50c6a14541fe822701a20a7417c88ef143923d60398e9291d717e42f9855115122b44444831309f23b32321c12b15050dde14d828906ee05f4032437788e6118c195803d05360a247d98183143a1a047c083771f42010a01eca7915b217e42fa829b05220a24508817d02e200f45708643044e2a5c10888f5096a23e2321c03d15c229e4508817105360a240be8ad900e617e42f9847308c6190c27b8adb065e24842d88add0f4b144c23f4643807a0a6c144817d00ca12ca01eca1114f205c456c829b051205f42fa85f308e6118c094803d044614747b485a503ae12b456d832f1d9e248432c8e890986050a01eca79007a2b2c3218ad6807b2a5c53c8a1102e20a6c144817d08e6118c14b847d095a2b6c197803d03ca2b044bd87a48c872a5c03c8a1114f205c414d828902fa01cc2fc85f308e6118c14b84f715b60cbc01e81d703ca244c1038642807b01cc2fb85f3007a3d2c56f403d8bf207744ba803d099a23aa7dcc969016220ea7dbc3df042a3aca409c5f90bea204a7dac1550b513ece239846305360a24197818311653ec606e8044924315bc2fc85f5124224227d7c0dd01113eb601c84bb0add3eae1fb82e89f5312e402b4fa78b0a2202477c94b11dd3e9618182e6897f12fc25e89529f3f11cc14d82890306118c1978f9f02f2243a7d1c2c51f353e7e1768f9e9f430bb450e8f9f90da16a2533c48514cd3e762da86929f370c6474ace9505a92c0e231846f075207ac4668b029f33131c0a1463580e617dc2f986349f2f21b450e4f959e46169a7c9c5cb15f93e460ee88e09d373a6c16a4f8f800a3b2a770c0791dc13c4e0988f128b5316a416a48e585220a2432188e504491bf628d86fc8ce319c40a34f8d8e2a19b27c5c17b02552c2e50c82d6924717e42fa892295db3dd434848df9d3a19ba46bc8d70bf217dc2f988de9243133448d4919951a2c2c0ee8aa691df23bc2fc85f3123223ea48ecaed0b962bba48cc4cd11e9195e28a85190a2e195c581483f863a20fa3e5c7cb0f3624744448a8c8f3705e43cd47cb8f96247456a48b38bf217cc45948d98362048a395c2a30e55235e06d85f90bee17cc48c84cd124122ce46b88b31181235e06d85f90be6235c26788d89f1308444c04f8789e6179a13ec0ff0da21b3c30a823f00d209f40534f858832100a7c1c25102c53dfe28d83f906dd24c649882be9efb0b14253492580ea249273bc1bb0372081c0eb8e769ef715cc2aa4f79862e0b527bbc1731ee70c5c5274f6f823e04840a481bf1dc9249610789249edb112c1944f65863a3d6e0bc8a4e835701e40d54f598b6e3dd44414f018dc214ac744831d02f23c040a14f559d960512786cf0d05a93d3e0e98f4e9ea70fe43234f4f824212842a24f49872e3d061fc8a74939f05244e74f3b83a6048251fc24b03260a7a4f5c5ad0b4a107477649e993d627a414f4a3d947e28f414f46b98d721412798cecb028506ae0ee81aa9e5b12045244f2988d611d4081810706160102178c2f705e22f3278ec19d0a153c4e0df81209e1712047114f05873a0b0276bc4831c07120470146898d12174a764c52b05ad292e1b98360827704ec0e58120839b04ec0e6812080df0d44037498f80f22444337867d131d00d60aa80348b3306ec2cc8546933301d44c741ed83da3b242428f051496120c52d8999149d296e0b98d04949712045258a5b149d292e28d81731a22292c1c08ed69e0b3c1452783171a753c160b98d0a8b5316a43594a4b9a0e344418b838114960b52780c2d5097e135277dc0091675293e52784b7098a13540a1860f0dd1181675f86049de316b42d182490b8d3bb612785c683fb07f42c04ee9890634b238ec3190e393b960a2867b8cf606b2764c48509061204764851b1d3234c469f8d6507020dbc1e78a4b05ae3b5e17682b894971aac745836d072e292a764c1ed090a12046ab850f1aaa3aee2468f048e3b1c7415f4eb5895a12347a84ea980ea083c3014e99895a146c4a04e87840e16b2742c381056d39f621780f895770f3c558c39714e92abe2d585c70502179a555cd8102e2314253ec381057129d628d837094db0c5c2ff8e6e94cb088c36c4a6385b2297e789836094a712046164a4b85820b1415b4a258b92155a4f6c4ad1ea11ebe065810301be11da25cc6070cdd0b4e360835e83db07b425c87af090a26a40b982d30906293c4ccc31d18410b4e3d781ed097212144d4817305e227b426284b7028619a43378e710dbe3b6c26a86cd05a632241b18079025e266468b49ed85e20e7469449a9890634c23d7ca25097307b44d484851496294c4f684b90cde286452d82d4897305cc0a184b90f5e296e18b8a5a93db05cc17684c5096e050c334866f0dbe3b6c4f684d494a70e745298a5f0cde286452d82d494bf05cc1ce8a53028612e43d78a5b863a308a529c39d05da0ae424083931a81293e16a87af0d6612e42d4c60f0285) (ReplayFast.packedGroup 6 0x17d414d8291051206cc28c8227067a0a7454e821108d20a740f580650366146454e8211067201e42868af5067a0a4414482270bf217dc14d85851dc625b4267817f11ed0a7603281b30a320a4414482270a1a07ac25b84b30b0e00f42fc829b05220a7426184c1119225441818162896f12d4259c06503661464259850d09023daa259c33d05220a2403281b30a32131a19ec0650366143475141b383d601942598af1096e12cc57f81b30a9e153425f833906ae07ac1488289044e0cf476983cf160506ce25f81b309662bc403285f70bea0a44144862915fa144c11384b512e518a62598e82897f07ac2598af100ca084454f84b78a26120425f41b389662bfc19c835703d617e42fb85f508de118c0d98587135615341d489a2836712cc57f8af1067201940f585f90bee0a4414481b30b0a16c457e8513044e0cf44b6854d0ef506ce03285f90bee17d4148828912de26ac11381b30a9e250a259c1eb00ca00f42fc82910512172c57b84b7160a144c113833d042218a42c284b512c612cc4a582db09822542259c29b051207ac2e58af700ca12dc58285130c5212d4148822702fe12ca314c1eb00ca172c25b8b050a260cf410882910512131e11385f90bea0a6c23444b783d6172c76c446992de133c0bf88f8867301940f584b70672144428b84bf08d22bc42e58af6897f3e4c5824469896e019419c851703d6147c19e82110b6211a219ec33d153d11a6148828900ca0ce428f82270a2e12dc2fc85f505360a5c4b7817f03ca23e449784cf0d850ce625b806515ca11a419c44b780ca07ac2b784b70a1a145c57585b115c912de2b78039096e12d457244b780ca147c1a0c95f068111a62868958867b172c5514339923a2b9a17ccfb9113909ee059882a80cb00f40398065031b12bc23f4065831a18c40328af105360a240bf88d708d2148c3148af48283273c0a0418d8c62019457881eb05360a441448a9d044e08440bf88ee81b723e447d858511e50196032803d00e611fc2578a6700ca00f403980db08fe12bc7538eaa81b701cc23f81eb00ca0a44144822701b600f403985f90bee17d414d84af153e08440c685b115fa150c13d88c905bb3dc40af427b896a0636032803d095e07ac54f821105220a2411380db0bea0a6c46581630bea07ac10885f912de063401e84af06063ac20a5c72b0a09036e01e85f90bea036c2578a9f0422052c13d896f097e0b7416f88af12d210ac2fa85f912de0ce401e84af05a23b9c47c886d0d720c8213dc03d0bf212f4263803912a2161416f896281b701cc23f406580e611fc0f580db00ca16144ad4065899600f42fc85f505360a24032817f08d2246c16e84b711fd063625b895280cb07ac2b785cb01b61ac42fc85f505220a240b984cf12de089c03985f70bea17cc54485690362019206dc4cb007a01cc2fc85f70bea17cc14d828905f211fc06d818d0ad2075c0bf827b1d4e0cf423482e1122a133c4d344699306248219ec1eb0b62161c5428173025e196474484c3028109ee265829b051206340bf85f700e617cc2b481d703d611fc06d829102be09ec459815114b205cc09789210b0e3a420c6c1eb05f201cc23f80db0b9606342428a68831b07ac06d85cb1d4e3a9206dc4cb007a17cc14d8289031a0b7416f899101b605fc48b42f9890207ac03985f70bea17cc17c8567067a15042a18373037e11a455182111dc2120c46744f185be11fa234c0730be617dc2b384cb007a0a6c14b82890b9606340f2817f0e0a0dd616e847e85f30be4241895f03d611bc23185cb119e0d5c1d4433d83d625ac58242f9872e07ac03985f70be615a40eb82f915423d8c1ba8aea85f317dc03985f30ad20a441448227099617d42348463053615042a1837302fe0dd404e833d09e2100417c88f289e3020406444b3924600e219ec375099601cc0b98e670de229ba13dc03d05ba0b8419e41eb95f612cc56a8afb00e617e42fb829b052e0a4414484a3058a120c2428abd14d609ec75384f115de2a9c32e81eb0d3e243416044f18bee17e403984a502623a9c546812d03ae13c448c464582aa050a321c43b04ca3d5a31ac4cd099e16a214ec4830539186e1fc80ca8c3323143ff80b1109515ae3eb884d0172212227dc04b009216a2259c481160d11ce20780d686ef036430d86150c8906367d6818c867b17e42fa833d11a2237425d88da867b05242fc85f51d02204a14ec481156907ae03985f70bea13ea094c7130b1d025e10a814680cb150c449403d812e052401e80730bf217dc239846305360a240be832b00ca0a740a186691d1639c425284a302620b143218921107e04a415f8ac2825316a425d8904812f0a6c144817d06ee11cc231832b00ca0a7404b8ac3141a1a04487409785360a240be806508e6118c1958097072e00f403985f70be604a42b385150cae1b1c3e541298bf201cc2fb84a305360a240be8065053a025c1cb803d052e23ac0f28129120607ac3638888812f23d408f8131012d0a763cd8f96812f0a6c144817d00ca11cc231832b00e617e42fb85f308d20a4425182c5053a0cf404b856b0ace078430c81d70a2a190411383fd119a2b5204bc5f900e617dc25182c505360a240be8065007a025c0eb812d0c8219645618a0d1e022b1204bc29b051205f4032803d012e05cc475433d94fe)))) (q (q (q (ReplayFast.packedGroup 6 0x40c083874d02021fac238846501ee11ac143893704fe1c3435d86f70f9e15ec2be854b0a4214942f38835099612b43848efd0b5620dc28d84e3072a20cc21c804b0646284c32f899b064116ce081810101b611941438af90b9e178c075810102061fac21d85ed020e1d3407b87b5106e06441a289370d261c342d9857c8f6b040408187eb087617b4083874d01ee11d414c850b0996174c394872d0e5e3cf449b857d031216cc40786d709ce0cec41945cf8bda040c083874d01b6040407b84750a9615ec380870d0e4a24dc0c581890322200440788371e3a139426585cf01d509f62d7852304fa169c06d8103020e1d344ea801b003220bc25087f887a700644ea427d8b5e11c42328295050e0f4c2f385e30b0212b428785aa81b71194143858301b6178c13e83d38aba156c0808105014109f606d846b051e160c2e28101020609f41e980bf017216243f843d38b06119414385e30a96179408381030f760f4c3da80b30e860d1419d882709c6207a1e9c3d307ad1f0608381010eb2064443d47bb8202040c43e80b3105109ee080810304f51ed608381010eb20d1419d887b09c621ca1ebc101020604143da80b30f750f4e1eb83d30f6f03dc17c427d8b06119414380db0bc6152c2f2846b051e171410a827c8e13132c08381030e9a1d1419d883709c620ca327c0b1082e2272291c101020604143e080b10f6d0be62f781f707763cfa13ec4cb020e040407b8103020a21e43c88969104a1f344b385ed082e07dc1dd857b0e121c2c151874512ca138c4aa843906761b5a06dc46b051e160c2e281070202040c23a810501d617ac17c88e510f21e444b488250f9a10ec20b864f0a46062c0c8818f031220444b288b101b63c7424e849f09ce259c4a689550776006c1a1804b04f9148e081882508d60a3c2c185c512d2105c120810110f210ec13281050f9a041c3c885eb01ee23ac49b870d11de25942918967093625341a183b90d25148e235828f0b0617144b481050f9a0eec291857c91df03dc49b86f7020e1d143c848eb820221e421d81050f9a041c3c885eb01ee07cc0fb88b112ce12744b28345094214144a686f507721b5a327c46b051e160c2e28101020603ac17c88e508ea0a64265850b12ca133c06d85fb85320a1c0bf406980d218542fd40ef83d2193c07742f98202040c2c5858705f1239608081030b0a09ee13d887e91bb28ec4ec82f7148117fe28c81bc857b05cc4924275862e0adc15c82c505da17fc15e418584ea13bc0c248db82f213521c6c5e31d6a179a1c3c387071a01ca46bcfa9028d2356174834705d5234e20d830e91a30c744b848cf8cf21afc0d68361037e0dcc04448cd92ee0fdc465c47d06e113062588ef083f7099c09181fb02410a5e1a3851b052e146c53a84c106dd23261bc82b6918b0dec1cf836a917312bc17548b386c23bd42c748af890628d2449c1070206010227ac5d509e922261d480a090db121c2418af28a9f040c080828f050e153a426c48b13fd212e574848115c520fe51a8483148120c614a828f05320a1c4f483f713b1204e51b82c713791ffe2bf85428ffb124428b847e8fa718cc556848315c51f4606b87cb81da192431f47bf847e08ea3d7c2410b6d1e6e2bf84a88ef7144c0dc476f803226da0b2c1c5024105860b0828d02c91d8618c89328e8b06441a285048c5707dc1dd80a70c5601a22bcc04904c203ba07ac1f70af1027628f809d037a09ac07a83a30e89027628f8271013a03d43a2c44306e11cde03b87d28e0b0c0c15a46fd82b2056c03246cb849e1b2a379c0551e121a6c15f46e38dc61bcc18e831f1b851bce6e983191b911bc620e85c48dc7311c61f831718811b1e22e83108d87169c2d6850f0b8d1ae615c82e9056a0f0c21f8419069201ca2fbc43d0bed1ac61ec8a628d4f2bb42db4681823e092c090465787b20d8a318c44b0bc918a62258f868bf30fd453a45f7877e08b22fac31d05b117ce37286e283f707ec2b7c199048a01922a8c103020a3c522a7c227019114de08181050109137e0838101020a1f4439b804b0f7d131e28f836c89830ef425fc44500e512de24885d50acd12ce1fa82e8892714740dd41b7838e06da23bc6090259116622a845708b2161c12d8f5888df0e9428b836c83e307c4293857888d3094c2e2446388c600b4019876e88c71ff401787448683137c285433d8a16171424984ad06733d442e3429f82aa00d44cb8142853b14dc127847f095a171214dc5151e0d0a5e20d841f06dd0a460228041033601c201cc039147d0a2601c8a28845f00e43d7421b8072086a116c0390de506ce01c86a680e700e423b406580720a7a01ec22d050208ba01cc29b00720a44287806503662a8403c803d09622394582807315fa17d42f98a850ec205cc0ee85a7040e24f20d9c48100e600e401e84b100ca239437e846f08c60a5c1448af71ece3d7c0f283a90aa101ce01e8039096217e42f9807303650a6e01c82910a1e00f425886fd1cfd0a46032803d007212c42fa85f305220a242d185a507f60892032c03d007212c403988be807301942fc807308fa17cc01c81b39ebe13da01cc0650072144c28681b3068107ae1e7831305d500e60d9856f007207ac25a8af483d70a6c14481eb02fe06cc45c41eb836615bc0f585b11ecd06ce0f580650bf2) (ReplayFast.packedGroup 6 0x102457c8f3d01521eec24e83d30fed02a608381030e8603dc0fb83bb0afa1b5c2da833b126e207c0c484e7100d02960088107020601a40598743085e036c238829501ee11d414c80a5104e142c1a084e109c613740748807103e049c13d818900920cec50b8a270bda175475a8a230b02287c3dd85750aee3e72052c0690202041405480a5031e1eea052c4cb020e040c0598743068a06442f8842f07ae03dc1dd80a502061024074882a815301a405981030152201c0838743085e0f5c232828f08d60a1c2f381f50a961eec1dd823b081220ac2e3852101ea1c0432485788153004403480b308ca040c14c82870152179c2f2854b03ea1eec11d8409105616540c28126847701a41eb8107020602cc3a18345085e1eda0fac101020a063e2ae8203014102a6083810301661d0c1a285f1085e0f5c07b84cb09d613bc279881f0096049c05487bb0406208c1d7868c81530eec054412782060a3c2358409080a20ac41080e58a6a171a054c10702061d0c1a281910be203dc052c6d70dea1412008c107020601a40598743017a0f5c06d810104f20994072826104ba03ac40388170682157441387bb068a18ac00c80110c16197427281270bf62a2c27585d50cbd01a6080810300d221e405289650152099413080eb068223ca054c10300d22094080887908ea0a6405289650a1603a47dc8241082e132c08287cd0152259c1dd81f7031e041c3c880db01ee07d4075843b0ba61cb439786d7126e0cec0c4895509ce23ca0fac4750532142c0838791020221e407b834109c623cc4aa818908720cec34940fd8e0615f2074c28f08d6171406aceb50b8d029608280690f9a02a44b383bb03ee063c0818825020e1e44080887901ee0a3c235829903220d140748fb90b8a171c07e80a5047208f406a8927118e18e400c8f33116103f608088790206099419080ea814b064405240e983220eec0fb824101fa03a4052c27f0f9e029207ec417068a03f2054c18f00d204143e68103104a041c3c8810110f2036c238829501ee0a3c235827d015207cc0f481ef116224b4493849d0aba25940758345087607d42e3858109423ee42a5894d082e0ee432141f5820a1f340818825020221e407b85210a7a14ec4ae8fb908220ed4353418f80d2040443c80db02060a3c23a846b053217c42f585ed136a25940758fb90b2a142c2708338815301a4151827d031e04143e68103104a041c3c8810110f2036c07b828f08d60a6413f8883047618bc3e7823f1eea19844a6827711620064054895d03ea171c7dc849b082e1a1c09b896502120d1425e806b118e009c0b3427780d20a8c13e818f04ed0a8e08088790206099412e80eb0aba24b213ec10300d220940808879051e11ac11c8241124e0a8c7dc4277820a1f34083879101ee09fc11f84a1129908fe3e783b90b6507d629085391f72105c2db418f820e1e440c78191116212744b2406981b6041c08080f70206148c13e80b1046a1d8c034845108ae11541da83af07720eec44a8897110a226c0fa820301d608fc13b8937031e0644422849f113109de08081f30942211211fc471052a040439787230ba2152c2c085210a7217ba101c47108ca0a54143855b071a16020fac1010206095412d88690aba03aa034c10104fa02c40838763046a148c07b81030406211400c818f03e608fc0758069113217c41a2827704aa21a42ae889b0c7207cc0c780190202040c1478299004e00ac2b580a702ce18dc084861703e909de0f9832280d3041c080876301ee11d414c850b09c60d04445885b067620f412b89b100d108fe29181f3020e04040588763046a03dc2f5825b0645080e080827d0162041c3b1852301b603dc081828f08d60b7411f827703d207dc0f788691136219c24e8899068a157407582030a96157c44b84330ba21cb436b864f054714ec2e342038202040c058855d01d6041c3b18345046a11c407b820303fa193c44e85a70a422c242db871f0e420a8c36b85cd0e8915762388465050e15741c681fc847f09f4058810101b6040c11f825704aa096c42d886901d60d0444c84e5113a17ec27585cf0cbf119414a82870bc6079428e85aa8b9f175425ac4b515f11396147846b0b8a10de19085c6868311d414c84e50a1508fe13e80b105ba041c080876301b603dc081828f08ea11ac14c823f0312064442d88990682142c24f84cb09ce1394442888b01d61b0c1a184370b8a174c32788c2847f09f405882dd020e04043b182350a4603dc11d823f0b6622142e784a1113517be2db889c8b9f09f405881010a46041c3b180f705ba08d411d823f0b66221424f8899126e1c8c386828f08d6173c2e385210af9173e13e82350162036c0808103051e0a64327889d0d0e16dc29384bd10ce3ccc2b545b38036029a16ec1010be217bc44c849d113509f6081828f08d6041413e883b0b8e0b742bdc53b0a72022a191c019031e1efc05342dd820609f441d8523107207dc1dd8103107217bc235828f0b8a171c287852102021fac12c81070e9a03dc23a82991d6a15f4285870d106e064449b82330462200440a83210b5a11e416e432188ca0a1c2ca8611071909f608081030fd60964083874d0a4611d42d7823704fa20e40fb83bb0b66169c190818b03120644400880f106e139478e43218b5e169c1dd81f70bda)) (q (ReplayFast.packedGroup 6 0x7a40fb85d10fba1fbc2a581fc80d7040c0348011017e040405c80fb0fb611ac14785c70fe208dc20480a5020e1ce403387ed068a06442f881050f66036c23280f708ea0a6414385e70bca04dc28a85ab0d221b442588f750c2a16e425d84bd0fc615ac187815f004e046c03580190fa903ee008810100d202fc05c810308d60a3c2e387f1046e102405281070e72019c3f68345032217c408287b308ca03dc14381ef01f6179c2a581370d9e1a4c79e825503e21f742ae87ee826f040c08081050f660ebc1dd87e904061fba07dc069002202fc0808103017211ac14785c70fe2019c3f680db0b4e12d2053c0a5020601a400880bf020e040405c873900ce1fb41a281910be204143d980db01ee148405387f1081208dc2db87210dae0ed41d783bb0fce1fa43f7853d04061f6c07581ef08b1029e29080a5020601a400880bf020e040405c873900ce1fb41a285f1020a1ecc07b80a70a7614fc3f787e703ee0eec2028682814f02940818069002202fc083810101721ce403387ed032217c408287b301b603dc14c82870fb608c40f780a701d6096c49b872f0ba6133c0c187d8814f11ac14785c50a1e165423f40a580d2004405f8103020202e42328287085210b421587e901d61f9409b810300d2004405c80bf020210ac3f2842d01d60a3c23584ed014a08dc11887f10fb60a742e340a5802201a405f80b90202040c21680eb08561f9427987d904ae132c08287b308521fa410187ef03ee041c39c80670fda023e1a2819101ee3bf2033c069002202e405f8101020611d414c850b00ce10b421580eb09c61f92033c069002202fc05c808f00ce040408184750532142c07487f1046e10242f681070e7204143d980db08e20a5407b86d708b61c8431d85b70a4202943f0801b014e1fbc2c089d50baa169a053c101020a040c3d981f7014d029604781010206041c39c81050f66126c24f87ef0faa07dc00c80a6811f040408281030f660ee41dd87e109361fba033c011020201a405f80b9020611d414c850b01d21fc411b85ed0996041c39c81050f66036c07b845306760d0c3f287e10152139c24d80eb0fb21fbc12d818903ee1a22008c06901b6041c08080f702060a3c23a846b05320f5c00887df0eb2052c05287bb03ee019c229834506760d0c43d887310de142c05484e7067a132c075885304f6098c0c482410d11019e03483d7014a1eec1dd81f70296040408180110fbe102c083875901ee019c075842d08b618ec04785b302ce21bc00c849f1085023e03483d7014a1eec1dd80f70202040c00887df0816052c03380eb085a1b5c37a870b03ee041c3ac887b0afa12044c6406780d20f5c05287bb0202040c00887df0816119407b8287011e019c2f3854b05f1019e0a5806907ae02943dd83bb0202040c00887df081603dc047845b0c760edc36b870b03ee041c3ac818510e605fc1a080e910a615f413d8189009a14942d9806710ea03ec437417f82020044265814b00d20f5c05287bb0776040c3ef840b01ee023c36b86f502fd0616265814b00d20f5c05287bb0776040408180110fbe102c07b808f0dae1bd4054817f90f61f0428241678c76029a072c5d508e21194147846b0752146c2d580e506dd04de2f385e50ac6158409b84b108fd04de23284750651023e008810100d210ac43980a9085221dc232828f08ea11ac143808f0bce17942b08f6d096203f630885c70b55023e008810110f601a41eb80a50f760eec0fb81030fbe102c083875901b6132c24680e90e8a09ec37a86ed0482103c7ba80fd0d0e149429384bb097a21d44328871011e15aa054c4750532138c28540a5829604040088069020602a409b80a5085210b443b820301d5052e080801101b6040c147846b0bd617b44da80eb086e21fa09bc1010022040c03483d7076a0ebc1dc887510ee21bc10180eb01f6126c3e0810110f602a4083875905320a1c2508843003201ac31786f50a0a132c267817f10a503ee08081070eb2040c3ef847508d6009c01683ad10e102a608081070eb20d141a1887b093621ba052c0690202040c00887df0816041c3ac83d701ee1b5c348845b0e42199477f863b014a21ec24e849b108621bc0f985b2814b01a4080810300221f7c20581070eb20f5c06d8471052a0a3c23a846b09fe064405285210b8e160413d848f0d0e12ec25e88710ad602a443a808f10ca07bc33185b3004e0eb4437408f8202040c3ef824101f6009c04740fb851e11d4235829902ce0c4408d82b3094d02a608081070eb2040c3ef828f053214c407d8865004e059c084811b108600640f98136814b040408187df051e11ac08287af10fe15ec2e3401180d2040c147846b020a00442e380a50af61eea052c10300d202cc054842f0202029407585eb08d60a3c00885c70a42171436184b107ae07dc1dd84790ae6041c0818743104e0d1407b847508d6128c2be870b0dae101c202881d1d5a2082008c107020601a405987430152209c1a281910202029407585eb002210bc1eb80db01ee09ec2d3840915f2052c3dd81f707761a4c36b85b50e1615f20a5c10702061d0c4ea801b0032206c25087f6824f052c2e940f5851e11ac25686c28153040408180a501d617ac008810700d202cc3a1842f07ae036c23a82990a16132c07485d304f6169c394872d0e5e) (ReplayFast.packedGroup 6 0xa3c14c808f02c618cc457408f8202040c0668011148212042428a491dd628aa045c57f094901ae1ce8f9080cf022c047806b00cd029e176889280d711ac147843680d305240aa803f13b1019e0348067046a023c045806b0202040c06680111482119414380a7148a179c28a85ab096228ec05480b9097627ec06ac31d02f216a205cc465020e04041478475053222743b4884f0816058c0138377063a0cbc44840a982020a6414384bd027e060c43040a78116040408180cd0022290425685ab0a1e3cb2033c08f011601ac27f8101020603340088a4108e20a5405385d5095a02a443f85ab097a11ec28e850f10921604524887d0a4e019c43240a981d2029e034810110f2102c0838759011e022c0358103019a0044520846508ea11ac1438a450bce02942588595147621fc12084bb097a21c4746830f063a009c1bb40a58a2a0a3c23580fc811f040408180cd002201ac04580f5148a0a3c23586c309620a64143808f03060404431817913f5023e51d8a41148a133c2668a4e811700440808103019a11941438a510116023c2f280a50b12161c44f40a59f4e21e2047c101020603340088a511482022c2d88a4908ca0a1c04780a710f2214c2c280a51101029e2328101050e16242c3885b113e02962f184ef09d60f8a047c101020603340088a511482022c2d88a4908ca041c14380a70b12161c3b1889f014a178c047888a814f040408180cd00222944520808b0b6229242328107050e21e43ac8585014a220443985e3011f13b427483e28117040408180cd00222944235828f0b8a01ac0348465050e227443f858b046a22a42f284cb011608340808107011e1da2045c10502021f140f481f710d61574453406b8022040408180cd020e0a3c23a846b053201ac2e28a510116142c053889d10fe1da42c588a90682036c0528860814f0a6423a810108d60a3c03585c50022040c0668a510116142c5208465050e16c452480a910f2161405388808153119408082870b12161c44f80a78bc61374308408b90f622642c488a280d7040408180cd00222904143808b017217240358169068222342798629148a029c28a85af09ae16ac37386e9096228643078a3b1f320b52035c0b901160404035885701522172035c0b9011601a4008810102060a3c235810501aa12b406b80db111a228c276806b0b8d036e08084e301d2224206bc4ad0baa040408180cd136611c414a810701ee04142d78417048216ac287858101b6138c43987bd0ebe035c44740db8482105c083810101ee04143e1887b0eca228406bc257031207dc239827e81ab02e4045810108ca11d414c82870a16179c4468515014e16bc2d584b11ed9029e08084750532142c05340b981160404232828f08ea11ac14c80f50d86142c25883291119022e00881010206033423a8299050e022c05c80f50a16291445284d30306217205cc107020211d414c80b90a160d044fd80d50ed2013443040d5851e11ac06a40b98202029e147846b086e228a045c0110202040c0668465050e16bc2d3808b148a179c28a85ab0962036c51d408b8b5e169c00881010206033423882950baa12b42d5850f0b0227ec0808103019a004403489b3020e029c045875910f601341a08852814f041c080876311320d0441e408b8482105c08080f7020a10ac04580a70676035c1a087b90172217a06bc241082e040407b81050f86228405cc3bb0d223bfc06b40a7820e04043ab83410ec9022e1208107020203dc0828257009a1d9c39981f70d16103c0b5827e80d300440808103019a041c23a82990fbe1fac39c80690fda142c07487f10b1229442d3834109c6029a034c10102061fac3ef80cd002211941438069148a022c3f8858914a2169c2f385150b5612c451d80b901b70c744fd40b98202040c23a8f6d0fc9022e0808103019a00445208069148a0a3c23585c50b8e0c843f986c3099e13342588a4f147501a6081810702021ce400880cd051e11ac03487f10b8a03d404584ef09da029e3ec87e5014b01344fd408b88d60a3c2e284ad0b8e040c082806b853a14d4045406989fe040408187eb0fbe03340088a4108e20a542d78589097a29443eb85a70baa12b42d5847b0a3a143c2c08a490fde149c3ed8067930a1292008c1070202040c06d8069002202fc05c873900ce1fb40c88345014a01ac26580a701d6096c09340a780d6132c052810300d2004405f8107020202e439c80670fda0d142f880f7051e11ac09b848d0e8a1bd436b8409080a1fc43f385c50b8e165429a406b88ca0a1c053847900d603ec30885e681f701ac29080a708f202940818069002202fc083810101721ce403387ed068a06442f881050f66036c07b828f08d603ac361825b0b8a1fc420482370b6e1c8439186d7126e2a2c56983af077207cc0f4864080d7029c052810300d2004405f8107020202e439c80670fda0d140c885f1020a1ecc06d8471052a0a3c23585c700d61fc40758409046e096c07d83bb091e16043f740a7814a040c0348011017e041c08080b90e72019c3f68345032217c408287b301b611c414a828f08ea11ac05385c70fe2102411b806b01d6169c12d8af9160212ec26687e30fca03ec1da83af07720eec3f387e90fc21fbc15985810ab20dd418540fb8202041408187b308e203dc34786930e4a))) (q (q (ReplayFast.packedGroup 6 0x5e404b44d589fe1352273c6091d9d13960ee8ece89c712c47a844cd899a19ba270c4831b2d13661798bce89af0ffc00844d3890e30b2267c4871ad907d61ed8a5f03e9133676d8736899305e40a344bf85e6053c26844bd87b2084475944bb890e393a25bc48718ed12d637484da845308441dc4189850e11ac1478229031112ce1ec88d088e70f6c6ce446982e627f222dc151132511660eb80a088af16bc2c744559b3612bc6d744539e2606aa20bc00d0c151006337841685cb119c230834d08020b92228cd130a1a344221cc50d08710cfe19f872e887f12c479744398afe151221bc1d3086e3baa06fc0df05210f8e35f83e30d8910de090814902623a7a216c1730286273c09544298afe159a20bc67d133110461ef82d681cb15fc091854501ca150a207c4b1117d102613685e68807108c18843e39d1219fc4cc43d78b5e0f5a1f0cf7b0a890f5e0df854687a717647ca856887773b2c73643b99d963b521dbc15102850ed61fd82e8875f172426c42a38c160a8a1d6c2530b490dde0bc8f3086eb083c736426f84de05f21a2c31912e10d0618c8eb6867b08440a3433b82aa051219cc31311790cbe2ea85ac86530c0426043238dde04b2029c62300a50c8678882be85f30fec17542dd8cde0512151c66f13e10a767848056853733341078dc084ff2a441af427d841e05120f5c6a10d8a07aa13dc1dd0c8109e616382be84ef0f6c0c24263873a0b0a130c0dd0109011601f89ad008909360818107007d030e06980c2847b0934125823d051a09341258071007d095e2d8858e84ab07847b442419da20d7a11fc30b052108f60228351007d08ee1338064831f0bfc0c74237858e0b02118c0750359083617588d5097d082608281030105080e064840283fb0cac21f8445029507de1ed881883eb0f6c16b41eb9cd607ac16141f3842a39b20f8c32505fe0b9a0f7c2c303d60d8a07ec3f501fa0a5c17541e9879e052a0e1c3db1d7906de1cb80fa8327083c3028ec4832317242b8418f860a01ca0c4c401002106163608360830705cc73b40ff80f2233a052c0ff014905fe35c82e681b70d1c06d416b800a26820b3c4ad0535022e247808a8297147c1b84137895a13d2093c2cd119103f625884b281f7145478140f98a2a12da07bc51f1e2d029e13680a681eb108c23440ef8a3e06f2075c51f037503a61e7839706e1039612984210b89036e1a482b481b30c7c0bd88e081af14640f081b88173144c2a240a9832605f2053c59f08821792052c191068a070a048c39d1371023e2c9847e80d312441f140678b96155a02ec513039206ea008c10300d2041c0088149007d004603480a700d2224c14782990122057c02e80110202040c066810708d6019c2e28a51011e029405485890b0a1e5a054c7950b161ec2052c08f0022040408180cd14a211ac14785c500ba290423282870bca178c05281070a3214345188a49042216c43ca40a5892201740088101020603345208107014a29242d88795042202e2052c295051e11d42358299050e11fc2578a3b06160f6451e83810a82080c1b4408f8022040408180cd14a211ac14785c500ba290408387910f5608442c385b114621eb45248513038e06dc2ae854280cf019c04780a908ca0a1c25882eb01ae02942f340d78962017408380110202040c0668295051e11ac14c82870baa13b45268a3701ca3d443d385c7073a16ac28d8a3c8153019c0808103019a004451d82d70d66183c4fd89f11459023e02e80110202040c0668107051e11d4235829901ea1b0c3d6850b148a12c406c87a880cf160c0488069051e0a640af802700ba040408180cd00222904033810708d6023c3a181450152035c333824101ea1b0c3cb86dd0992291425880d98c6a28ea06bc10702061d0c2c1828f08d602a412084370f2902a608381030e86102c21780d90c7e1b241f080a90173154451840a980f2260412e87d0811f019c2178069004e01740088103020e041412c80a9011e1cc2054c0690022040408180cd020e02a451d8633107d02a614782990122057c02e80110202040c0668295020e11d4235828705a20c2c05480d70172102420283d10ea21d2451e83810b8d035e0838103051e11ac1048237046228c43a8873f038e171a05cc0a900ce09642178583002203e403382590b06017400881010206033452089b308ca041c07b847505320a1c1ab80b90c9619243428217034a035c2858a450e9e035431a85010a0603bc3a9868f0e82179c1d785650e95035e080847108ca0a54143810501ea17540f288888173004407680668153019c12c842f00d2009c008808e812301a4013805d0022040c03381070eda1ddc39d8259085e023e20582350f960362034c05d0022040408180cd1482041c147847508d60a644ec816302aa01a418788dd0ee101a60808103019a004402e8299051e058c52089d902aa041c3b6877700d2160c39d82350816019c21782d1012101a6083828f08d6171452885890ef10176008810102060334034808f14760bb4147846b050e0ba417284b1095e17145288631112629040838103051e0a644ec8163005a055402e88010b0a200a047c2ed020e040c168804111b901a60808103019a0044520810700d200440808103019a019c0478a3b09f627ea047c101020603340088a41020e) (ReplayFast.packedGroup 6 0x1b4423882cf0e0206942328295020e0404081828f08d60a64143810507ea0fe4042838504120d940ea80a1003a075c2e3830b007e07940be832b0a16116622c870300ea204c51a4703864621b453846bd8d7a0282380c1a500630a3c143801100620892368c1890d73040c08283830109168615a82df0b7506262d0884b0da2040408181890192032c10383cf0d71181676280070c09142e23a829902ce142a35cc53706e61ae477046dd862e3a5234ac4b10b7516860d2847108ca040408286950dba040408180c901961c042d086108e0306942a746ed826a04aa36bc6d713751b763688189834a062236bc31f13991b460d2847108ca040408286958d2a22220c4c48f031210fc26b46cf83ca028234ac295050e07922a7c54f031311940c4468d85ee05c47da468b8206041435e4175820e0404017805b0eb900be083810102ea00bc34580330eaa013c3b5468b820e0404081873d009e1ce2017c101020600bc025802d0fad05d62d4802d02e916a608381030ee600cc3a34463852a0a3c14c8287136e279416389e088b31a3c083810313ae285c2318804882b0c740bc88e8846b0bb4268422f84460fe400840b793e202a67398a388053147475d401f820204147458e71058604bc1cb8458803b00a45078a7702e205240a18029141e29dc0b88abf050e02a40838101020a19a47458e71147204ac0eb89c701420e5c160801f003a1cd2014c28f053202dc34682870152119423a832b0052052411783cf09a2081c11a89fb041e154450242358202040c064422f80620044346828f01670a1c34540318202040c06540298292041c080810300620c6453989f102e219bc50c80290eae1cf411782d7079e02cc11a422f851e0a6405bc2ed1126058a014c9f10cde28640b883190202040c02587d900520b5c176802d11262792014c3cf016e0a8c01489e50aa208ba05bc3cf0202040c05b8235819628da018c149006208d42d482d502e21aac5398e8b0202041434a82bf003626fa11ac175020a040434a814905da224c01689db13e205c43348e710ede04aa0bac1010206202c02487e480630524083810102061e0c3af874702e205d453986cf05da105444989db05e600c453882b5058a0afc34d86a11d1214ac306814505b202bc11a842f0fa11b3e08081031d1a081c05880c914591b26473877d0096214226bc465051e11ac14384d6840711940808103051e11ac143822704060042360c8df02851af61b2808489af089426b46bb863e0b0a35cc1bf04111a9e232847509220cc2349c46508ea1234198468f820e0404347469182e204aa345c55104490e5676580e686cf1a341508f290d160e5408181050aa20214117836506ce11fc14a8101050e0414050848f03c90e561508471020611ac0828209010a074c1ca468b88e21194080828f08ea0a1c16f84b10d151a3e42a868f0efe013c3ad468f820e04043cc468d851e0a640af422f88e21194080828f08ea0a1c008822f04491a2e008822f04551a260b983170b511a1e055838b01091a0e1c4838f00e50f3628c81b8878b0f141e640b9872602e22b7c1210ade048a2e0c3cf0c8d1086220814a87cf17042e383e7084218d2124c2490455179e2f3878b088e052a08dc11b0a8d124e10a8211190d086610c849287bf1a0c71383df19a11a0e1ed83d919b519ee0cc8f828ccb0e947a0423b836218d404080ce83f307e411d4663841e19ec13e466180ee182a32fc1730255193e107866f0cfa09f4324c1130359190e3028ea88c7f01e400282a28647048c08f81bf02620c8a13dc39d04f518ee28981ba8c73120c72346378c6e326464783d9191918de79b83df07ba351a239c4731b4a328c1ef8d9488e711cc1ee83d9194111ce2398cac8c6b147c1b7463183c215c2317c46f074a078406b862b80fe0282314c6ab0c2f1b7c4744615992e172c64945fb8a3e06e22fbc513038e06e40fd81ba8be314441b745ef80820d2c14845ed8a220e041b645cf8b9e0ada2f2c2f305ad174e113826b019506ce2fb830103660baa2e7c2b90bee0dba2e6c17102f236822dccf09120116de46a84250621011606e804483df1a8436281ee832701d40c941f580ee07d2172c34905c9116e03a845a814b17c405240fd896203f20f8c4af03e116d610081d48b67015c1e785af840e038c068459f89062d1a2c9c48318bd16362418d3c8b1705c448945898332094c0b14585890638aa2bec57f01f115ee158893289ab1354279457983ba28e22bbc0a3014115d635082a71e0915ce189827e8acb1a743508ebf1cf606ac2b2860289e73a2c73882bf09e604aa1dac4b107690be625882f88ad7123c7974241873a09041af86bd0d8a39c433f85650355159e0b981408acb06fc0d38edf024109061ce82410c0505061aa81bf035a19dc33c8e711d12050409543558242048c098814906aa04aa2b1c34f034115862f585ed0b19157e25481a18342142a2aec4831b59156e25780688ab3120c0ab453f8a1a1ffa29ec4831b5114ee1b983d68a73172433845358a1a15fc2a043d79d7e1c540d683d70b1d14c6257850a8a4f121c64a45238906148a292c4870916348a291c4871bbd1416098879a8a070f6c16c419f833e01c2280c4470bc113d60b4809689e704c47be44ef89063582276c4831a1913ae2438d6a89d3)) (q (ReplayFast.packedGroup 6 0x283c530817d14ee05c401789c68063006c080810301960a3c00d80b30021007e18c81711daa007c334402b803600440808103051e0a1c01580cb0456147425882eb0d2611fa015c0310037011c0c28101051e0a1c00d862f0a3e0fdc1fa822b037a00ac04f8032805700ac00d804707ea0fdc143828f04560a640be8a01145a2a2c10a868b020e0404478887700921e3a015c185008e006c080862f07ea0fdc143828f045603ac1cb803300562a1a019c3f7050e0a3c1fa822b01d6131c36584650bc60a640be851f07ee0a1c14783f5045606f40eb811d07ee0fd4083810302e228e432e86591d1200cc76a804b012e2754528805b000a1cf405a860a812f041c10a89bd00b61e1c2c3878880970fd41ab8831012e27da015c287051e08ac23285e3020e040c50089bf145a2a2c10a802b13b618cc0f28a70805711c414a810700b61e5c2a681c90b021e4a00dc1850202041400d8397014207840158a7b150e0e74539402b820a04040c2801b072e02840f081d7008e00ac02580af14460e7450540af820a04041cb80a1020602bc06481b10411012e08381030c66079402540af820a04041cb80a103c2075c05889d113ea29340578a3881630e7451c89e5138a28dc057c65d000a1982025cab9073a2aa2019ceaf049900ae14c828702fa041c0818a13139205c451c86591d1200cc0a387d3005500ce080810313f20322017c05b029e1daa015c295020e0404081828f05320a1c50989e9147a05c402d873d01621d5a00dc185008e0f3c23884650202041400d81d71112035c0178a7b00561a7449d89dd0a6d00ae53981bf006600ac05786bb150100be0c28047020a11c423281010036075c44480d7037e00cc0158519037a081c01789c5018a0b0c05786d6805f0614023810508e21194080801b03ae222406b81bf05320a1c0be803300561464083828f009627940b8805b091e13c42dd878105c2058c017404b830a011c082847108ca040400d81d71112035c0df8299050e05f4019802b0a32057402582c082bb06140eb810508e2119408088890a3206f410380c480970b142d0804a818b1a6c7448ed48057146450089d71376282c002802b05821a5c329855113fe053c09a8118805726ec16282c70b42282200dc185008e006c0f08519037a081c0158a01015e39e450d40af895e1244375402b85320a1c0be80330a320a3c24785bb09e212bc1708163015e00ac0bc89ee815f041c08086c8809700cc28c804b0d4e0b8423f404b851e0a643478463091e13c40b1802a8067040c23a829105be123c375401b85320a1c0be804708e211940838101020611d40828889006618cc02081e505b6027c5388a0913860b3c26f81710d1e006c3c240338532061414780330aa20572019c10508e21194080888905320a1c0be8047020e040c0258a0113b602bc16d809f137e016c3a5877500661e72057c1070202027c4df80af00b607643d0404b820a11c4232810100962222015c1070202040c017875d018a22dc0158808818b0124026888680970a64143818502fa027c083804b1416275c4dd80af018a1dd409f814f0f1e23644ff40c5820a03143e3801b00321902062c103027e053c01589ff11b2208a057c107020620343c2802b1175012e0838101020605c440688590f0a22ec025802b11c22792023c18508ca0404081846b008e0ffc38783fc808f061400e804708ea07f414c828702fa283c23a824d138e279c4698174808f04040c2801d079e041c081847505320a1c0fe817d018a06240238a73145a0c6412689bf13b6016c00287470ebe02bc1a24047879e041c0818171045e0d9c16b82ed005e011c4f243678d561acc738860f14723b54186c1d7040e03ba117c3cf06320b6400f86aa8313061408ec6b91412154442640c58202040c0628207019103160c2801d05320a1c0be80c503123a2c11781d7030a00740808e8b045e040c06481b1023908be5058101020a02841cb836513760b0411b82c5056e28220c4c3cf0cd21aac0a282d7098a285a08eca011ce204b40988a01023a27fc09a89ba818b119414381010c5e08bc2f1847503fa0f3c2388295020e040c23581050192081c0c480a1007e075c1b3839506320b6475986ab02e210d47458a87137e276c2a682bf02ea0314162830d1d0a16021caca73015302a476a4367820e0d0453989e5138a05c402d87848313040c23a8397068229cc76a866f14320b5c176802f052227920c2c189030a0d9c54a801d020e040c01f89df08b22a6c0aa839488b30bdc54d4395879e0b5c354861f140a05ac4e0436787ee0fec2a741858312041c081839509ae06143198366830b0e541e7818913be061400289c0830b06245188a9900ee040c082808506e606121cac28f050e08940c48a3108b2277c1ca801d0d722a544ef8101020611d42358a8f061a0bcc30c815515350e560c48a93146211c40838101020611d41fa8aa5042a1ae4547800d13820b3c163878d10de206c01580af0729116635c818906cf2a3c0f2c24d06ce224a0c4c70103120404081810503ca1af2101c1711249079628581890da21c040d28295050e075c0f2846f091e145c23a8471059e069414a810702060a3c2358299050e0e1410485c303aa11fc10183f705be14c4170817d0082058c22c4203834a080a285c18908ea) (ReplayFast.packedGroup 6 0x32ba3abc4830902121469947558eaa002c0028b3e8eab2eec0038b148ea7003c0048b448ea330f40b88d708e9f05cc73a8edc83a3074403245bd978a054460045438a1e16f42a145b9823e04840a481bf0b711d360a480e68e970e7432843e783ba083c2c5421987ce093c10c45518392154211dced5127228e2077c0ef047603aa3a4c31f12fe13223a3c31906651d160ee8211015118262038e7c8bdb0e740f74435870606220ffc5ed0be20e5c304406f83fe10d201dc03b00dd01b61a8806c8e8705c400d4235807e01040a482348e830c740bc8eb28e7f06cc69644ef89de34d239ec2150c2d1c7e1938072897312e402a45639d121322254c4a90ac6128a2afc55f0945190e321871f1865190e0b881791b090f961f2807286531454194441d883a171a318c0750c8518ae31585fa80a7001402941c380ee070a13bc07704ed0ea623083a88adf1464318421f8a3a087a2a8c3930aa1135e1fb856e84cb10ec13242b38a1a0aca219c51b09ad0bae00782ea84bf097c21940b9839202e2120c07904811cee2bf850d0a82093c21c47398ada111c2b4435386a6067a2d4c065020216a2315c4c7013a18aa39acc53090a3082399c35300d91cc62428c528e5f0bdc1ec8ebc8b2b16540a7815117411cb62428c388e5305cc63a472380ea083c00f446d89122caa1d4c46d03c60ea238fc17318a90f061e0871e8e43122470f429382e630720afc29302bd1c7e1de80848e1b26a46ae470b826a053c35e43c5878a1602384c3cf1d71198e03c86610c9d161e134858704490cfe19f80ec8813111c20444418b5611042d2403984d200e20b5c0750cc5029e0aa816a805b078402783a5014e147c016470387d20dfc1b542e389620fd41714595972e0554614408f8b2a023a30bc4c902f2185c334434985720ad41a481748e030b1c18b89308dfb074c04446d786a60ad2368c0050c151b2606e803e8d7b197c7398edc8d77077409645d188461712132c2650ba1027e04f83ef0d691ae625882e28d530bf4039410389623e94382866b0692040a2f8c3810be11a9e06e80828b370df403942db8a22166c16d46978bce168a34ac47b0a891a4e764869a8d1f147c11c468b8a3608e2342c383056d199e20f80728a0b123c282435f873a0d7a137c1c90ef5065e256813709fa065c13741bb8372199c0dd4683839218ec0dc8667840e075c05446538906121c5c64629838a035a30cc1c5037603140dc4609879e0d022ffc20f1d6517de5a384811695173e2438b4a8b9b00242cf427184ce09c406445c386323d6a2dcc0010b5b084477245a98272047a2d0c4871cb910a634f8a190e39014e02d80530bf9085e342821682bb090c0ae42b3891e10a2081c4b102060acc1f782e88b0f0a04146817c898b1244262457386320afa2b7c3831df211f4174856f056d1126224844d119915be159836f06d611f408e45518a26021c04981b88a9f291c2a6c31f0a6f25f415f4531863a0bcc16a450b80b60bdc14f44fb829202da278c28d05260752194c3fb076a175419444df87063dfa26bc3f506dd118e063809d0c5d10ce2198462898b175425684f6843f087c2d68273037911d61be82b888e712146694471890a33c21dfc3bf00e511ae288838506d9119616682b6851708446f9413d851604f2231c5530ba1094e1298d3d02aa2ef2129c151029e2fca09ec28d049e094c091813c88b3173461b4435848609a4032440b80f201dc65943cb80f201dc65d4395895e0e1e18180b286cb0c5c0b98eb2865f0de41e582b6865701dc7b042eb8012003458842e1869201ca16fc473026a18da147c28f1a450b6e1b285468417082c21d820f042203b419f85d0853312246404297826a001c00d4295829e002c798428f890e345a144c48b1b750a1e2458d86849b01e40d642479442343211cc38302fd08be1fc8f6904761c9a063c62f074a013c063814a845b032c12382268457110c224814a84370c7431482d8841b085433842098cd63e941b9857283fb1454256832e83f70b2c15a41f98916121466241e58a220e040bf40b1856a0c1c05841d9890a32220d9c4831aa506c60b888d6831f120c678417f82fe0db20c4c2b9056e0bb47d141859cd204aa008c0110bed05fe00885ce82eb0044341416f802208320aec01103f1047600881b2820f00442b740fd802203f2082c011031d040e00883868203004437e40c5802207ea05ac011052d02ce008817e8073004401c40b180220a22057c0110435027e008822c80e7004403940658022019204bcf690a3a088c0eb8a250b59013e0f085fe80970c6449840499b5a12046da404786320b52019c3d905ad00c628a8694805f0eec0b985fd040e2512016c48f0ae100ae74b82d4803f182c747401d8b721802009c0130255006e304812a802300b4015801d00360044103824d13ca276c4f3801f13ad00b60158031003a006c0088207052a04040818299050e00b44dd89ff000a053c0be813d1402051409a866f0cce22b442087f51156182c329842f017a102c0b7811904721f42016c29900620a1c0be80330056007400d8011040e00b452b801f14b900b608381010206053c0a2866f0c4200bc4df81710ed6211c3fd802d09f500be0a78465020e040423a805b005e05ac3aa804f065616a2019c031005600740838299050e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c0b982d90d821f4c35541bd891a0f7c0de8cfb19ce1a4c23441bd88f60c5c0b9836d073a33b43db88e903ae07743748cb50c1e1eb40de43df891a336c1ef8cd50b961f1466d848d19aa05cc338878708f6092231ac1ab0252123c31a8cab03da329231ac1ab0252123c2468635065a1cec67c8cd9062e06ac244863719f91cee0d58129091e123430a86350e761dec0d5848506da0e74672436d82e60c5c1b6473b835607b466946358f32325a30ac32d0f3a04a2234c48919ed0cb60d58129091a123c196861508d218ae64c8c97191e322c3e38c928c2b11ec247848d0c2a122c64e8ccb198e32fc3b18ccc8c2b32246428c99192e18546458c930c6a1edc0b9866703ae0e5c315432d835604a4246848f065a1dbc234c48b193a332c6638cbf19860c5c0b9839d06db39bc0c2869b021a11a2196c1ab02520cb41b6470983ba085a1b6c48d091e11ec3848c89193a332c6638cbf195e077418b817311c20e5c244836d070a3322384c48d091e122c31acc85192e322c6498c8702e60c5c0ee8961025e0a94786432d835604a431a848b091a32746638cbf065a303a31ac48d190a322c6498c0b065b1dd419686a1079e2ac473744c7898e174431a4679863218de1c9861305720b141768e948ba30e5c3844599862e09d613f837304e9151e1ec89708a6b0e5c77b453392662aec4b8452d828a0ce67c68256825304a43dd42679ce23a2c2ea84ad025a04ac0eb816901f60ce427e4249872602e40e4805d04ce09242a34367872607242cc432d86320d9c16c41d98f561942094c1290f7a1f0c0d5832d03b211c43e583d588260e4c39d85d10a6904a63de87c303560cb40ec87cb06ae18dc64380790f96326424983d5192a14cc0d68ee10cf214b409443d5990e14341ea87ce8f97059c3e6848519a632dc67787c10f951f366498c911eca302a3e1c7cd08e21efa3dec1d9065a1f0c3bb87bc8fa739c4086865e8fa3081c49f42b18562012a3e7c07909260b5c357893b14960f5a3e5c66900f23b7408a85fc8f8305cc18b84d484570e9411544d58dbe1352196c32d0f771ec4642432d865a1f0464b432d8f76076419687cb0f9e11c40d587d10d270f643098393058a0ae4176848519a61a4c78247d199b62ce465e813504f60b1430947cf865a11c43e6c55103b11f2e19681d908e207943de47c58912335a196c7bb03b21f1464c81ab0f7e154464383d909260cb464547bf8f7e32523e3c31706651f160ec87c399221f0c2408c948f87079464747bf890232423ddc7bb0f7e1f062428cf28f7f07643dd81ab0f7e11c44f68485166e33bc6698135062e05cc1ce818488e3122423847bf8d161ef62428ce48f77325c3cc81aa8f73043c4d7476382e61edc18b81d711d21d8c374860f028d1ede0b9831712911ed624383970f6711ac64a47b1890a32923d7cce5090233a23d6c207028d1eae1e787aa8edf1dbc64441d983b2122c3b747ab872e052a3d3ce710d751e660f68c908ef707b467746058422181237dc207009d0706002860c83571e640d581c10ef617ee0e9839308710706646879903561bec047c48f0c260e4c16682cb057214d439d84230ba201cc04783a7056506ae67181ab038115962b287aa83571dec3d38cb30f3232842fd81ab02621aec32e869f0f5906ae3cc8ca10bf604840df81ab0cee3a2c3d6cccf0f5709043d4ca071e091e9e2a8879885a70b4c50386da83832cd46468ca1026a17ec67187990f4e32cc35d865b1d7e06ac0e08ce10c260b1413d8cce8f4f1e6464685510df518be0ee89af0c1606fc32e812102621aea075c1c501d508ae0a584c7005a078431780fb04551e7623d82388bf717ec3bdcce10902337a2fdccdd0a2217ec3bd47998bf633023bdc23919811bee2448ce08bf7120c66f40eb8bf6031407546679cde0c5c37d44038bb201921e6c2ed058a1b721e2c2e911aa100a141c3470ccd099e141879904ce0f343bd83c48f330a0c7a3805d078910f62458dbc877f10f41df422d845a0342146c285051a089a3cbc243044d1e5603c8f548f27053c3a7479182a2053c5ef478f891636da3c6c179003d1e2e3c58211041e33d23c5cde1042a32da299c0790a5e14cc4594789829e3bba3c2c1351a6d08ae1158f848e3f232c7d54325864a1c7a34ac21303591166265817308b1180e3018ec70d7517161f282e88a8312bc17382e9064a0f92127c47b0d2a1e142a040f581ea171412781228f0f1e1c10782151b991e1e658821119b51e1612785c48f030e0c1b54369870214441b4459b877a166a3bfc19911f91df6039837d13491de60a88eee88133bc42048aae8187030c04442e18d520df417182e105691d9653e811d1d091aa618086a8885f085403b8764842f05c45198a390152189c119865d04b2286430582d905aa10bc20380ed1cfa192c03c82168eef145c11c477588f61dce73d860f04751dc6241848b1ac51dbe2418c908edb120c68f41d983b233123b5c4831cc51da603b801e8ecf33242408cc48ecb0f744954763840e06f414d44f587ba13d235fc4831cc113d603b82150bd224ac35f85c91d1213d427e475f890a2fea3aecd9f1bb233943188e508977120c25d475b890631b22f1c4831bb105f62f1817d09f9063e243818e8eb3120c6ef43eb82aa09f21f2c3eb07c90a6e14d82150422) (ReplayFast.packedGroup 6 0x15ac3e1817100d61c2a194c06906511f863ef81af172a05c414b8b0e8fbf094c3ef87e105f20c4c005860b126619bc1ce814f0ec63b742428c7518f23ad419447e18fbe0be41298313001624cc1ce800b0ec612c42b5848b18b11f7e0d7800b029e1d8c305866f1dba305c75a87db8912306231ac48b1879094e3ed80790c6a1f7c12982a317391f7e3b186148fb71f6c3ec862a8fb706bc3ed47dd975a15442448bb48fb72ec46088cb1029e02dc24481d704de335a312c1710c491f661fd8f690446026406847d78c1608ea0d7c357035d16362c68d2885d315ac5e341af835e1f4c17443e794a630a2174c2e902060f9c5cb8661800a2c7a1f3c18300ea0f9c174810300620d0e5e3800516990ba60d784b1070e1f620f5c56b185d06be1a18183020612c40d782e90ad634d40048b4c835f01d408184b1041e0ba4306866103d619bc33e839706ea06bc0eb8ed50fad1f660c1820f0cc219bc76a859504f91f5e61580fb185d1f56258856b1a6a359c75a84ea8fa712c41c347bb977a00145a047b786260152392c00916810d0e081818300ea308c1f38342877701d410783ba868712c41a146a38902348a1a1c56b1a85060e0c1810309620e1c1a18c1f184e308428e802918561b043308009163d0d0e2588183070e1a8c08185830e4a34b468b851d068600a469847258d46040c3b68725020614743db80291aa91ede18f86c10d3e1eea392c1030f9600243928b491d6a194a392c7cb001212c4081851d063e1b0434f82630ad62d32351c1031846040c68c818309620e1c0818d29020614743418417890e35020c1c7b70206060c68e8c27177e05c401484171aaa181c18f841f80aa016c5a2418383061edc08184b100ee1a8c5dc8d170ad6349420f860d000a2cf2351c077020612c428e86a3184216ec4a08c2f18561a5c36046a38a3a160c1a180290962040c28e8d31117e16ec6b38775083d0d0e0b88077063e1b0434f86070c16098c16182bf00aa015c1cc801506860b24351872504ca136c3b986e88307040c0c181b28f7709e45a2441782061eea0c1c0770306307c5dc8171082e19bc3228d1e8307060c3e8c4831851060e28e87cb001a060c0148bc28307060c2438ef28f971474330823a8f6f040c3e587b71a3234a42a887cf9a82120469e47cb820601dc69d47b782061eda3ddc66f0c8a354a3dbcd1918462ef428e841704771974337823a8327122c2428e008207040c0c984b1070e122c07e8c5116de05c409a812b0cb23a241db8e008f53121c6ee479d80b201523ccc48b06b312146dd42e98f6e19fc7544103832612c4174810300ee12c4331800f000e2c8c1f38798818701dc1b9835901851e662b58b748207064c25882e9020612c43ce800f000e2d7c3cc860f1cf6147411d8b228f3b122c25880770c1a1e663db856b18b21f2c5ba477b81c602822f8c48b0be11b06337865d02e61f4473646978d3e3b6c10c45f1890a383222dc3f50a363be220fc6c50d4201dc10cc7a906bd064e2588219083e15ac0c98b99174e077422d8ba0832712c42458219083e17c42b5800b03261a2c34b41938962086420f800b0ad61b0475a875d0c62064c640475d890a31122f8cb9b187a002c318819318b2184462b441f843217c420f875d0ef601d43458bdc8ef712c42b5877a8ebb002c258856b015a1214345875c883f12c42b58219083e01dc3bdc69307ce1c2e2428c028d2712145ef45f18432122c258869317ae01d42f84693891608643c4869300ea2d7a2f8c3e70ad62fb220fc17100ee0a521efc51b05fa107c3dd4219891612c428e879907be1cc44a085bb04321c2c5cf42198a3a12c41fa85f104311c2e592870b18dd0f7e3cc851d02e21dec3ce83df026a1a4432c8e89076e08e45fd43df896222fc58c83f50be210cc1be83de8f3b14743c48239091215445c5477b89161e745f483f50c8e1dea3cec78916de0fd4323879c8f1304d43c4410d863e25fc76e401b821a006a3e6c3a305c11eee1fa85f10bf2166c223c44709811e6628e848b09621eec00381350cc2195432e866f025a075c3e587990f9a053c08c81bf13e605123e6c94117451f2e03b80070f8b04d43a147bb8f8a19843dd866f161a053c4a08edd16511f1600587550aa2122458d410d821a0a8a3e1c48517411ef608881151ddd1eee03b86708d2f310c3188c728433086410f86968d83198433787bb0c621b0462347bb98960dd463f47b7873a07aa195c39d06551eb62428b708f3b12245b947998cc2197432f477b89122faa3bcc48b0ecb122462b434982e20eda174c3031f4a0ba41f783488e77371c0a882a3187d040e08184b11ea211a624484851c55040e08184690c6b002c39d446988d2123431a4763829e0a8a39dc48517e511a623486c18cc21974337865f021a3b72349c171052919c6151810d0e85040e244848b090a38ac0818dea8c6b121471445d189161742315c4851b8d18562428c5e8ba312146f545a3890a31b2234c0fd0813121471043c5891637b21b4c76506d10e3625888d508f6123c1e283110b56168c22e826d07190f7e2fc83a3091a123c1fa847b096210221b6c1350ef10cb60bd88e8837b191c2e8846a825304a4246848f03560cb430a86350c5606f46558ca7193e328c3e38cac837b123424781bd1a0233e466c8ceb07b2)) (q (ReplayFast.packedGroup 6 0xe743038e890dc20d2446d80550c4e136c4c6872b04c90db602f80f90252370c02f822300ba1c8216dc3170a0507ae30686b30a05040e18e82d481f30b6c08180f90a3607ac11c848b06d907ae08180f900be07aa1b6c7650a3608e475a81bd18a907ae28d823903d50d1e18b853285d731a42408c6485b703e4081851b091608e462641618c8e11ac02e81c905b5040e08180f9001e001c28d82390f59040e08182eb00be03e40b08075068e146c11c878e868f017c07c816102060d1c28d8239015a027474c8135030e06041b6848b1bf10db60b8831f1d4202ec42b4367948609e21a3c2eb0a3608e41b3410382c203e402f851b04720d1c09a810306da3a641e2436d82f60c741b68f8a8207146c11c8102868f0d1c74c8b7c86db19743038a1900ae02f42fa434796f20c7405f416182c20d1a1b3c48b16d90d1e07c87c50a3608e41a38b5f09062d921a3c51b0fad0cfe2fe8e7103ba1ee435d416180ea0582175c319017f05c406080be81f303e4175832b822a045c0b542eb85d603e4003800f16422c8c2a8846c865331242408c448173147405c83670c2612547a8410b862e042c36043058afe0acc3d1856885d71ef407c42c99d3a08ea133c5d50a2a12b40fe841d0b49060e2408e308217286428140f9821603e42d141378bc636e207cc1370216060c02f80f9063203060b880c10c46015c05d80bd1d65030633486ab01823b5209bc18300be042c07c831902e202fe4b88625017e007a07cc1371b9e01d42fe86311c7e145424784891c7a0b2471d80f90a0a099a13bc48f0f3504de244848b1c7a15446fa410b8306042c02f807701b6183435986c5026e140c18b8489090a1b3463b8c75072e15f209bc0db07b60cac2428c788217017c0c182770f96042a07cc2c512621b6c1898397026e126c07c42e9890a3742171c4891c910b26247860b0dce17f418f817b09ce24cc27981d7072e13fc1d78570821701dc305867d0cde0d243a18dd104fa083c08581ac84ef01dc1ed834484bf0c7c0bd84d48307060c204425d890a122472740c181820b620c1c1830c29094e242848918ed07be245873083d7122c62741c3890a122472141af84ee0dcc15c82ed0385060e3e580770e76058610783b88207122c6f340db890a319205ac4891c15017e07e80b500be036c02f80b5177e309c0818b45000a016c0b080311ab105860b880b500be18c42bc8c8f0cba0be430387b6829b355c099c4811aa5040e05a805f1a3a060c3ec8c8e81b7354c25883871dd102d607e805f020602d406d83b50606064a06dc48b09620e1c66140b580be036c17c83b507f602d42d1805f01b60fec17c83b5016a1d7c02f80db07f60be41da80b50f1212145c340db8916040c06d813308b6303a099c0db0206122c099845b175d04ce28d83f5029e0dc41cb823902663a640868cc681b7017c081848b01b612c45d98c13029e15ac67581dd016d036e258814d07ea036c60783690fb5036e28d83f5096205845d7837106de0f7c1de80da82c3146c1fa84b1029e11cc1b8836f072e0ef4086816107be036e17180db0b8905866578029198d04ce28d83f506e20dbc0998cbe829b2ecc6098cb5029e05c428e85bb117e25046688ceb19ce1e4c086831f0aa61dd425a4133873e1f3202fc1af029a017c09983b505fe0c1418182f906260fec25887d902c2308468b817100d634d428a81670c220cc422584c0835f017c099814d076a0c0c6948161829a04cc17c831307f6058403c848318522d1c00485ae82c304cc3ec876d029b017c09987d9076a0c0c245814d00f21eb409a80070e861cc20a6cc3d16be0db46dd413380be12c41c3870b00be12c41c387c2814b05cc15186250c1a1d0c2fe84e7029a097437481330c46236c052805480bf18d412981af0962017c5cb8bab02e20be43ec8313177201ac174405f8c6a094c258838d05f21f64189805f183e01e43308933073a07aa02fc2eb071a0ed417682f906261f641fd82a10c6a094c0d784b102e214940008005167a01ac0b0825f02aa191405b86690c1e076c745862303de0afc02a805707360e6402f80ed05921a94326425f896235841948d5c82c305c41da816105f20d1c2c184cb03020cc4213844b089a1a4c0aa80b7021a230442381db067e097a349c4b10ad63582292c52500f216ba292c1711a3e0a7c02d8b3c871b094c0d78525071a00145984525835e094c1758079190e15443df438d835e094c60581710d250bae129852517760bac1c64525871a00343aa438d8f760ed43ec83fb04a61b1c03c8d17071a1492363c6c7099618d43dd82f9062624cc1ce82530fa91b1e3dd83b505f20d1c36383308f77094c385c1af0edd1a4e305866f0c8a324231ac2530c6a1f6434980791a311a4e1298c2304a618d43dd82f906260fec2d744d389a630822d7c171003e16bc312463584a606bc645438d89620e347a842538e1601e412986350fb21a4a31ac63504a61c2c03c81af0fb91d7618f894f0475094e385807904a612c43ef82f90fb20c4c2b5875d02e21e245b582630d363a241db8b648fbf1c2c03c81af0fbe30343c48b328fbf06bc31a855108e118d6385807904a61f0c3ec863500621f6417c831302e2122c6df8b5f073a04d40c247c3890a06bc2458cc48e17094c3ef87e105f21f6418986930962) (ReplayFast.packedGroup 6 0x14646888d6d192a05cc36083dd00ee3b6c10683630b920e5c2b7442f8fb2107c31583d5085e1852097c173025d10be1f3848f085e189e2478d0d04be19a437d84c8885f12040bc8d11178a097c3348644883f107c2a8868f0caa18542a8868f085e017c184442f8c9e3c841ce86270b9618d42178c0a8cab35546858c8f1ab2017c6ad8633184d193e3278d60883f18ac2a887d90c2a154434786551e42107c1f346559ac21544327c4811ad519366aa8d5b1ab218ac20f8c268c4f321468586271a25107e18f817912ae23a41ce86e7177e181c20f4635863e05ec4ab4633863e1cf2196c51f0ee61ba418f832c8c630c7c131462b8606037431986d70521189e1ce85cb085d0d7e356835e8c4b35bc10a8c9688c7118c6b5461b863e24c230acd5d09023592304c3031d810c265178d0c805b147c1d2802d06e1037e18480de8beb0c7448045f3890a367a2f8c7a70cd116ce2fa831d02f216cc26445e3842212522f0c079064517166a782bd1a9516ee23b8f13135d16be2428d968207040c50c840888a719fc73d84530d751696243848b1a99168e03a869489b30bc426c45a1890a35d22bec4831bc11596243848b1789154e2418d708a7b02041db45258a4a14ce24384831c8514966fb84811bf513862708d7e8a47392c2408e448397072c032400d8012003458b4501890635fa210c50108421782282c3970a220dc2277c07509dd140e1fb864689ff1db468b44ef841e1e32273c2110f19134e69584831a91132e61a801b184912de5ae80071a2912d62408d828937171c2d3449582e20502239c46b0b9d108e2118b53000a2f32007c473001e002459e447588ea080c69a800716e911d6007800904062d32239cd17000e2d7a20eca15083911b62368b1f001e2c8a236c00700123082191c1dd09f60c8a21ec4811c2d109e2138b77001a2c72213c00500122fba211c009001a2c4a088c00103ba044408b86ef0d75107677d8d0488131974337842c87bf0f7c629848118ad0f7e24184b6875f148c1d743c5876e02221dece15090238321dcc4830b410ede090867b02450ebe6de84811b750e7e0b88436860b17c427742f78906397a174c1e503dd0a3e174828e816b1de4269404d8eae013405a8d2e809b121c2458d5e806b1b5417b8645009a00d2171c3051a6d086e33e866f073d07a61718179072e07a410d43ad84221d021cfc21112510e6e10883998c1619bc33e8928871b120c61942e186f20b82158c5130d05065e2ea819681cb14340724249854e0ac205cc0b904910db603c856484570bf415c40f5884603d2063c0c704550d9e1fb871e832b0c0423a406f832a01ba00dc1090035065e248819686930024380433f8a7a361a182c4891c2d0bd624584851b050b8e18e82e3061a185a171c0670be6105214ccd370906358a14ac6f9185108fe69886171a69088e18e8616842f118411f41eb80ee07aa0edc31700d506c624784d48233001c09a8079023104fe03c82d282330a5c30586550cba19bc33e812d0232044c0d381448233046409f824c82a3182c4d78655052a049408c40db862e1b0434f8a191cde029607482d881330c5c1b3865e808f182c327401b8036011c0038485164d011e3de801b8036011c04c80a500f2036c3458c73011e03e6638848118d9036e02f804700360264052807901b607b43458c6c81b71a2c63140a581f2006c04c805f01b617f424280a5091e059c3e08c74814b182c32e833f014903e600d8614814b2cb409a865f18fe3ad414c401b808e026402f80f90b0602940d8801b0d1625e2052c047013203e402f80a502a2076c28a8485047238820edc68b1c4905462c181dd090a054410b831d0912076c75a8e2883b71a2c71141518d16386a052c0790c1619743378579069238743e280a516fe059c71440a58c1619bc1a4831d0149011e0f7809900be03e40948583008e088c0a881b182e20c6400d821703b60b8c0d48e9b1d6618240d842e392e21894304802a82a3011c02f80f9025202642458151021a37a20a8c079054605446f542238916088c03c810d1be9088e0b8860b0cde0edc6fb410d81ba3d0404d861a81b33ebc38886d8808f026402f80f90252160c02380d9021a0c6410b81dd09162fb400d866517d1006e0b8807900350436023848b17c9011e0b8809900be03e409485830ec6053c03c810d028619a433786231ce228642bc848b04460c64023812f05b2015c17a81db1cf9088e6f48f41074a37c2086c09900f2053c02f80f90252122c6fa8f411d320e5c6fc810d1bcd03662458be68133036404c800706d9026606c805f01f204a41828f6903ae088c014809900162e8c0b982e2860b017c07c812901b23da40eb817105c70454519409981321e7a133c4ad0a2a17541d682668513121418240d981b20b8c2428eb50609036617180d900be0e343718485051218dc182438d85c618aa1b6c48516c90c162448dde85d3122421e42e381b20b8c129805f01f2267c09442e38a3a03e475d805f02523da40eb82230b060174171848509123972171c31d042d036602f80f90252036411782e881b3017c06d805f01b20ba2132c48f060903661b6805f01f204a47b481d701b228e432c8e89069238e206cc05f01f204a47b482230052160c0eb80d900ba0b8a06cc31f02f63b3c06c865d0cb2))) (q (q (ReplayFast.packedGroup 6 0xf3c16386dd05e6121c1ec80d71a2a35b41588c3081af1c9c5328ef280cf005c017859f062e0d242cd85cd184e01e460f404f92620a94015402f8026005c61081791ee634ba00bc0170026019c027802f168a309c3a98c8f058e0c7c0bc82bf0642186c34d80bb0ac500be02780d7036600bc03b8c0b190a0ac4293402f858e002449886db063e0e7460e8c2f0a3200ba06bc23b01ae2cf458f8b31041e0c7c27784c9055214da11dc07700f2321a06bc00901ad013e59f8c21191208e468b804f00be341211cc179063e13bc10784c90cd23a2c311801481af180474480d7190e340c02f81f31a4d035e3008e8909da017c0b983751932124c00f40178026005c033cd2b1a8e2d0c00482c7184a0c7c15f89310d3601e47448d1b099218942d240178026005c3ec8067009e08e406b8b450b9a309a06bc23b01ae07242438b4b0b9a30b211dc52d0b9a2d3c59d823b169917360bc82c70b9a09e2296cc31183a30bc0b985fe84770e7431a404f9a6e308418f81790a5a013c6828207091e132412f866880cf1f6411d8239036609e434d8e8900ce035c02781c9040e132405a406784f2121c03381d704de344405a81730b9d1896103805c8bff0e744ab45cf84f21a6c784805500b6159211dcbbb167e34dc610805b063e05e402a852d0c0e146411d8d0480cf1a7435086e51cf604bc6858d1500ce344a0d9cb3b163e0ac42e74017802606cc00b45cd8a9e1a6c0a48f090f3a1b222cdc5cd00f22cf45dc859b183d17365a28bbf184e166e163805b063e05e437941b38b3606cc03c876c8b3726746964017802617fc00b805f048d005e00b85cd0626166a2ffc2f9002e08e42e6859b8bfe0b1c4984239863e1f4200bc0131a0a345c59f8d371842190c2cd8d2f04220c7c4f1852d0eae005c11c45ff969e2c7c2738b3c8b37345c69b84e7184114b629689571a6914b6696839d1a6913962cf8b3e83230c642ff406d8596166a01ec3cf06c9004e0c88013007a352c21a8c2a802706446aa8013032200f46a5806d19260f6c2728d670a32343c6158319059113961ed839d068230aa036c191007a352c687806d18560c640b8861500aa015c02c80e318560ac406e86c90f3e359438780cb0292081c6b483cf0a5a3572036c191007a352c6878b491786061c6158181063205c403640138322004c69041af800a06ba009c1911aaa06445a48079007a352c68784e5185605c42ff86150852015432e801289cb064401e8d4b063230aa25bc1e51e350d961d28ef6861b0c5c16c86ab1ce20d94186812e837706ec47686cb1211064627283cd03210d6e35086b30e390b6e18b891f07b6344c08583650a3a18920c8c19109ca0c5c31b814c832313940c8803d062e19541ad812905b60f6c48f81eb0d563a2c73882bf096e1464027810b040e1d0460e44b79a262d3400b865e86b70c5c33086650a32013c12a8207096e17fc326836507b20d6c33dc75d1861193660e864d1a2912de25b836507b230c42e28b4e896f307432684b68ccb344c0b98f731ac119861ce8e6f0d4239ec33081ed1ed2075c0978d0c8cc30e74737869b0a563a2478487c70b6630c232acd0302e63dcc68f464d87b21d022e1cf0f00a9139601e819109ca170c6a645c5863e05cc3b9823b0d42181c00ac015057d170e01e8f1880db016c3c1806d0e660ad22dfc31f02f2255a272c5511a3506460c884e5079b0e0c15c83cd056d139601e81911a12139461284df0eee14be6a887451a9d13960d587770b890076002801c83230644685803d1a8e2d14613852f02e60c5c21485ff0cba19bc373869109ca132426d801704160c822ccc20f07b60d920c8c64d0caa170c68685c3062e05e425e8d6300f216fc2cc83970852358432e86e7025e136c0eb848f0a2a064232acc1d1eee30a2326c03d1a1235240b98c25063e01ac6a78481011e3532313c17900b6015430acf090c461a6c355871c8bff00ac38389308b7f01e413a456f8bfe04a213ac31704e9005600a805484eb0e7413a452f80f2351c6a985c3184d107e7c7833a85bb0e7416940b9842201e436882dc80cf0e74033403d817200f420f8d0f1a42017c20981e507aa0c0c6aa8d6717862d2403c842f873a0014169441f807a02e420f8d030826184c0f28303058a342c5db8b3b00f2001436d839d011e344a20fc03d0172017c20f8d271ac6017c20983d5060635bc5e481dd02aa1d3a20fc17300be00f405c841f0422104c1ea81e5060610bc32a8079127a07745e38c97169a0014391442f82e6017c3268079127a07745e38b4d000a007a20fc17300be347c20983d50c2607941818d25058a34745dc8f0512fa191201ec6150612017c05c840f083e3c7c05c840f083e017c217803d042205cc02f853b029a01e4313856f06061c1433582cb071e060414885bf11f2020429788e28c4f05cc00f84810b9300145a3456f89022f0229dc685024e0b2c0ca807307ca0e8c3c0442f8172103c20f84d70c56053403c821107ce3b54240866f17821b445a3441f80be35b41088b4b083e325415e83751ad619a4247825f1859107e26b862b1aae2f146168079000a1e32207cd230902347a11cc50d063e05ec15f82650d36172449a420d8a761cda05cc41f0a3210bc05c8615083e10bc28c80b9091e103c11c814d041a12043138c28841b) (ReplayFast.packedGroup 6 0x3c00984af02c2017c1fa8d0d06d228ba0b0c00f002612bc033818d0ffa05820c6c51107020da423f822b032a0f9412783c91d0905860b083090c9e1d147904161801e004c25789410a3e1444207401380ce004c3bb8161031a146c0ffcebb001d063621a852e8027019c0b084b70026347c0f286a282c334240ff830880cf06340078d071a52003c14c8d4500be34e40b08d1900ce105a0b0c2991a8a058420b42998532350c2438d41074a11aa14cc7451a320ac420b418d8b1a06340b3818d05320b86026855b09a50a660c6851706320b84123817109fe124414c804d08fe0cf4132866909ba13ca0c6c58d1d32063412384ff05df0c143a28298831b147c24682e1031a134a170c24700270c6428f8012814f0bb405342df86be3c1216dc39d0b7d0b3e22183fc857b251c1ce831309e9013e18c804e81330c6404c403d863200f2152c395001d00f61ce803d04fd0a761be83f50bf2111c17042938d421b1410c40c186320302147cbfb00b62e1a13ec3190a8d08e6244823884b70c7c0bc84b9148d09660f28ccc84930c7c13c423f80f217f4311860d0dd21a8418f81790f1a18c426d820b00ad08ee23c8386847312145c64237863e0072117c33b132e029a10fc2610b6a3eba0d6ce1f03ca379a089c66f0cfa06b4089814483b3076423441fb9eba241c16b41f38c163d5433e864883d71cdc0f4c0c30bd1019e69f80670c8d079e69c8f651a7907660f285d083773ebc1e386a6836312c41fd83b50b6e033a085c00b0215049e093877c82ff01dc03c8cb082ef0e7431641538906394a0a5c0751d9609f209fc211116904be24484851cc1042e76588b481df084420f40ed801e34fa074c48b001d036e10a841e81af30bc0f68c28818f0a947bc406d8a2e05fc1bc806d1dee0fb43be80b1860e07ea036c3a100da02c2060c76101d225c205fc3f712ee3eac46a833108ba112426b80bd8196037418840bb84921ac205ac6eb081d027624784a681331ac401ec373031100b61ce813e80271dcc16486a103b1003e009800f0e19005e15789ca801f00b41688187062e005c009803d0a36003c1178129013a036c0c08c1d02f2215c04c841d01d9026605e80bb0e81003e01e802d062e0b4400b80130182003c60f8c1d013205cc1d283651e820f3c2b7400f862e0b4405a8129018e340c00780be8133307c6178c1d057a035c04c40c780ce083c0858a74816b05e42c1831706ae02b47a083970e923ae45368e6f0cce096c17780b48183160c18b83571a2e30840bc806714ea0e5c3a48eb914da39bc333825b041e101c05ac69b1cfa0a72033c2d1079e0fe43a08061841e04a201ec02d05a2061c18b80170026060401e851f018e131c210806700c205e40f4890b0376344a033c51f1a2a019c3d5830c80c330bc0308c1c807b0c5c01e8317016a0d941e782d90d563a2c13c8b1f169e0eb459e40b5816a003c20e846d00122d3c3a28b4c816b0c5c168823b018206f407780b502f23edc09485cd169a2cec3a28b3c818330c46938d6f1a2a0304384403d9a2e34dc6108211047e00f43a040ef8aca02d417985311f361aac16386df169e10545a640ed862e24cc3d5897081af3d24094409982e63e42030c31702e60c343d58956805b026403080091686002400b801301ae00b4076846d16622d3407e8633169d03b61178b4d169e11b4196841c81af002406b8009001e11b4598841d08ea0e9423940d787ee03f41b28b4f169a003c23682110365018604c80d716860b1c612831f02f224c42a7832104f21a6c7848e890dc201540a384db00b6018405d823304b210ec076864b0ce6156206bc099002e035c01680ef0a3e017c25883f50bf2087c60e83970bce3a1c3a440ef802e004c077814b09da054c0b981470cd239c409781d704de05dc19680b482ef121c231414b9a2a30c415884ce81df0fdc0a580ef072e081c3a487d082a7081c10a805d0a4d035e04c80170026054c0b681770926035c59e8c87183e340c163854d03e5035e0d88075190a302c0b98745063e132406b8c968363139c149801e82db0fdc06e88c50196112404d810506cd054e0b6817702a62cf45dc8c87183e340c02d81f3063e05e425c415382a605de0bb8d2700be340a0bbc28f00be2cec6428239183905b61fb80fd06ca05b46928d27183e340c31a8505046d05b60b682110c8e07ac275416d8c8e133a0a9c49302a601d40d88c97090e0e943d941538c1a182c00f87190cde19f40b9817702da121c2b081451e8606b452a8bb702a6079c79a428f9a2a0eec64c423783d6084414741eb816a06ce18f86168363172c59887b5046e1a6c2438713192a17042c8409980260264695410b872e1d2204cc01700262cfc04c80fd1a6e296c6108d050216345c28f85c482170c7c1088147047e035e0d886688133004c00b8099005a34d4682805f1a6e0cb461040999a2e34140b9872319120fdc323804c80cf19ec68a40178026005c386402f859e157a00bc017005e019c168812901ae02645a28b3b05b61464085409985a204a418b834904f201dc34d869f1a1614ac360809905b2147416f40d781ae2d1459e85991675035e0048317069207ac03a8d1c80cf00bc00b806701ae06ca11dc317009d035e18b82790d363c24744852b01ae16cc61340d7862e09e434d852b05b2)) (q (ReplayFast.packedGroup 6 0x4b62408c60811303d406b812d090231a45958c4907b201e410d80531db6182c5d283610b720dcc044898f1831022606e811d13120222096c0d7038a05940988629027604b40da8133090230646308c81024a31a2096c1c50246075c0ef812d020219741db8edb105a0dcc2408c61190231a41ce83d906b904ce0e2821d004904961ce899a81eb120463840d78902320a05dc07900ee32f204bc4811c3d0146028801280b7392470f8b8517f205ec11b4053800a1cba028c09700a205c405d80c900a6016c3a282110282120403c8e5881930e4c3098f3b0826074c25080f50a91014e04b80bb00a6120471a8e6506da396a04bc6290bf601440b8848f012e016c10881470cd2032412f8141090201e472a8e3d072a12bc5c58bff01660bb411740c9842205c40a0848100f2388a02dc05b0902377202dc171013202d42408dd500b6028c5f18155054600145b440a386061c1433582cb01020a4202dc001079618ac5f18b6902aa016c14f825b05da378c25780b2813312046e540978c5217ec028817100a612047268e5b00f205041078cff0c5630240aa863f1725014e2408de480a302ec08380d7013201446e283231c49014608380d701760264051817107b2014419182290422086c5678acd00a6286476d809680a3041c06b80bb0132028c1ec8171086e0142051ce370646373204cc1070bf63c2c05d85fb020e035c0b8809907b2014411482110436014c50c8edb15922b1c04b405182e2372c5b08053040e01443c3409982e237344c78cdb02762e040518bf501ba04740a48101028603c474480cb01920f3c04c411d823e04e4022410782e2037e1ad8e7b0c1e04ac4e789f081af035c05d810701be37143a28e2481bf05c421b80de820f17ec78585fb01bf01e406b83d9017605c40bf8dcb00a6081c5b0805185a2028c5ec805d00a1035e05d8e2700f2373205dc1c5016b048c090814902623bba051c0050a15023e15084d880d308e42fb405f84a60f9a02ec46701bd009609d81068027004c614802500ba309c0f286f880bb004c14a80131846003c60e805d00be132c256802500d2035a02ec025002630c4611800f183a104c02e8c25095e156c1818067185e165460f81dd00f23e2202ec0250c260b1420982ed002630c461183d905ae1aac7458f0507aa30ba012c01307cd008e22e82168027004c0118d3b004a008c683402580ba008c012808f1a7e017c0f3408f8046017475a80259a8a0ac468c87451a86023c0124099840e03fa04bc07907b212f416b8f5d0cae0c6c18a840d07560ab479c408b85563d7202ec0230f9d014e19c8ed480a31b64167879e804b01e46a28d290e4a08a2011c013001e008c0128eb51a1601441588d1c80973e6c157804a80a31cfc6ad80510cf2351a028c00f0ab61d146ac40258046003c028805d095a014c0128d030116344c1ce874b06821a741e783db0dca025c642408b83c209ba012c05100460174029824700f2003c25680690049017602880231a2a014c18c874707b2344c16c86af0e2a022c681805d0392081c22b853e8117014c18c83d905b21abc02887470046148422880790d620dcc10883d680a70144011800f1a1212bc0298d0300cf12343d2405380a2008c0298d131a12091c03c839d001e12bc1048bb705ba001459d4053801e156c684405180460144029806701160ac4099408b80ce022c18c83d905b21aac7458e710ae60b1413b81310d21022e1588d2680cf0c6403c808b00ce05c40354067863235bc358806706e6062469a408b80f20c6404580990906019c6b14099813234da045c50d0632003c03484290cba05c4348826502621374045409982e212f2033c31901750146011805100be019c028805f0046143c00784ad00f202646a781dd0af2162c32e865b040e3b6c37281768133014401181710a1e003c24885d50afe09942b48313032d014e28781fe80a3008c028805305de134c007848d095e1e9427f4053801e0b84028c02307aa014c02880678562346a028c00f091a008c25787a51a4e349415e8c8704560142029c02307aa14bc03c800f072a014c34b865d0af1014e6b7834304510146007839517720e7401184130c26065459e8733023a0c9c02d87a080470134009814d00460c22012c03d1a25008e011805f004a014418c800f095a059c327839d0e96247c1a0869d02520f3c3728097081d014600780291a35009603c802300be003c0b38f1b007a193a011c04d0026053403380231e4201e404c8f1a80470c240338079054a008c6b68bc5045200145a5402380ce01e4240816104523c82010c39703ae000c30e86011e12016c01082bb004a008c09280a30ef60142010c1d7000a000c30e805b003a014c09280e30aee0082033c00f00ce12440c6824f095e02d2127c40f0a32098c79084811a92093c68642639a2235b46a6824f86320f64164418d80260532033c0670099029e13c805b0b85019e184800f0026019c2578387029a193c053800f091a12bc7908481178205c415e8c91031a08ae18988b907e20b9c0cac2fd060205d42328072831b098c34d8f0900aa016c2fb40a79abe2f140b886450cd219bc74586211e0a0b142fb80a7056905862e48bc08267349c3a38d2480cf004c78d864f00ce04cc3a38f2080cf355c3a38d6c8027019c0f287cf00ce) (ReplayFast.packedGroup 6 0x14400d801302ce123c21f81870302152c09d8079013a05c405a8495063218540e78057041616a42ec890a81af145422e83ef0bae1302044cc81090231e2042c089010a014400d8013029a035c088810718862e6459081af181904460d58dcf16c62f6c6eb8077085d035e044808500a2006c00980b701ea01d420083e301ae1a7c631821918d503d660d836d1825035e03a8401131e050c59240b782e2027c06f81aa813f01d41078494813b04bc0d5408980a2021400d801302ce0224162814d013a1b8c15f869f0812035c6ed409d80a2006c0098089013a073c0df8515010a059c24785fb059a0b2c09d814d013e0ae40ba85d7074e3d142b884a103ae047c0a4816b016e046204fc1bf091e1454162801b00260bb404f89d301ea052408f84a102720f4c03240f582d606ac3448f9b182d027624782cb024604841e2877f0b1212841c781750bae3d141df85a68113014400d8013056e0e3c1c482b50c26021409d86b5061e0ffc1a781110112160425584a308f211ec2d5813d0b8d022608880510036004c15a82b7071e0214187834f0d6a0ffc309813b013a04e404481cf0806126a044c0510036004c0b380850c26053404480b501ea083c08c4089856a0bb415b8373016a022462081f5181903d60918149016a0d540a281730cde319c07a8911182d0446028801b00260ad415b838f010a0c3c1a783890d6a0a0c1768373029a081c2c380a31e460894142826b04da058c27c811f024604c40df807f01420e5c08886e30586061434d81710a560b546204111822219dc33e8e711db604ac34c845901e9044612682311d42339a051c281039e0092042c0510036004c05180ff07de117425880850222048c09083c5132a1dfc4c585a708961ae2088c0510036004c05182c50962021409d856b01fe117c2c083ef08ba05340df81cf1dda044414285dd02c61b0c260811f040e161c135847b0262127c27b81270d361a743508e891d7e39ec095816102e22e6419d8c4482c3093435d84591cad049e16082bf072e0c4c22740a38962021409d856b01fe117c2c083ef029a0ad40518126829b147430c4127930e0fbc22e84b10222177436184c10b0e11ec254832709f9044611280650b5604e408f819d08f61292051c281039e1a0409e80250882169c23d85db09510216287861309323cea028c05101463b040428383056e0d3417680eb0eee079409383a30f020f3c1f6814d02ee044416b86b30c1e1e1c2408ed518c104460288ec1010a0c0c088414d80a2028c1c182b71d820d34042812707461e041f683cf06060b1417680eb03ca05347cd82d70d5e1acc75f860f02322664194414d83563c94097c075041e125417540e19d82048c0708ec282230a84097408580a20e0c76082b7069a14ec1878425022202540424097812e387204cc0991b8d04d666b848119a504ce20886d30b4504be70e84810359046660c8481182904463428ec1069a3b044698780814701440f283830a76004c0e1801300be06242344069851e015430a8e2080a301a40848051014501a60998169029a004c034839307aa19ac0888dd91ca62e1c7288bfb026a1aec739813e822304645b2811116f5046609a81190f223bbc6224069826605a40a6801300d204bc244825d0512001c03c82110cc6042c0b04169829a004c2a88069025e05a402f416182c230020b4c13509123bbc3c489e30b7a08540b0c62b08e105360a6801302d20e4c1ea816082232e3c088802c82c312140bb816118da062471c4161890a05ec0c4816082f72c9c08c8c4482ef371c62f8e2f0e8a38b20b4c14d00260a24034811904b905865c181191ba105362a88013090a11a40348489026a390c02f835b1cf61a42099c4850025040e1ec821b14323b6c0fd40f597fa2e246738005080201d430540d796ce2f846e981af197102ee3688408804301e401040a381ea040c0518e5318da37647108171042204cc0a0807519c9028e07a80ff020602ec0b081330f16028c03c836d0282125406b8c7902d212bc24683270bbe13f2051cc4516ca32dc0b880b50ed2028c0028bde826703fc31583f101e608b406580d1050a0edc0408f8300f6081c0ae82b7023e02841628131072e0e9c4f1864118f2077462240ff832a0ad415c82cb02e902ee07a81031bc231ec7178b9100f202ec3158c05004300142dd802105a503d607a8e3918da041c71040f5820604cc07f80f502c205dc6e8814d18c905de0838c45164e2e840b2c0790da2086a0b0cc5f1b8e05361088079092903fe09d811d01fe0402099c1030f1604cc0a68dd118ca102c24a414d820e31144c78c148267317c0bf84951b8d03fe14280dd023a017407881490f3e032c10383cf07fa05142308e8900e203fc11a8dd08207040c30c847d038a048409183870299040e0e280b501ea04ec0e281210262048c0cc861908fa11ec3148c6d18be319463c87c7073a0ccc63a899b0626305409981b503ae077c320810102fa0b1435a82b481eb391c63d81071c5d035e0a084950e5102ee3c58e531bc231ec05d84948113310c6ed81031b9d01460288013019203d4064808902c2035c2408b2b189201e41088567083e31f41ca8ba482c3032404481c502ca048c098814909021af463e81c5024605941ca814d876e1dfc041c083012606d20a1c6d1173d)))) (q (q (q (ReplayFast.packedGroup 6 0xbc00c80030afa3702001c02f00a200642138f3b0262003477581491dde02e402580c7165e2ea417980791dd605240e08f5500061acc103861f0bca00dc1e780d3019d031e2418cf4817300bc00c8c5a801b01447758149005e00346e78e41042205143348e711e7604c40e9802f0d76039471f400d80a23cec0988eeb029200bc00c80b9018e3bbc620800d029208443ca40bd842206ac20083e30c7a02f2063c019005e3bac0a4863901732f9c6db8dff01722db205ec1eb0355014602880bd090e071405a80c6817b02f425d8050817b014405e84870eb201e41088495018f120c63b404b809610041ed82ab161502f6028802f090e1afa05dc0dd0ba61b6204fc1cf02b6048a028c01900a2380400c8ed680a3014404bc1c5016a00641ef405180a200641d78079042212541ef4051805e0064707802f003210f2017c02f01fa0142042c3850df901460178e9900a2021401780190176016a042c019005e02ec04f8dee80a300bc05d802f010a3d0404e802f0032025c321839707be14940288319074a12047c88e0c810b021404ec3b9013a14ca042c019012e02141ef40bb8a360e143238eeb1e76074c08d85450b2e125c23f40a3886e1ea2017c14d014600bc057c01909060ebc1cf8c44814700bc04bc14d00ff00643a88437075d01ee24184bb1ca231b477581dd09f501be7008aab086e3b5a035c101023d012e1f181f6806b0774120839d08a60dcc37f83e0805f00d479d81311dd605240e9850f003200bc02584b11d6a3d4403f84970a8a0dcc035807b00dd01ae79d81311dd605240358eef00d209043ad406b8032190c21b404b803200d40178f3b02623bac0a4804b00d601ee777859280d701ac626402f9e7604e40e9850f0276123c2bf802f0a86175403281e30ad1012e01a8eb5009501a62418c78809700d479d813902623bac0a481d302760064017804b1dde01a2025ceef009601ec63f809d18d5012e0258c4e80f70904153827a805f143c24784390afe0e2c2a180650bb20acc2b483a9005d00d600c803500f5016e02d858480df31346f88203197d00d601a84bb012d00d601a8079012e069403780bd018d01be24684ad0276175405d806f0146009426284fd0a120c4c0578f2301f60e5c2bd40c7890e0bda05ec24108a615d204bc0350032025c00c8079017a0ef40ee8241073a114c35086c50dfe3c1416183630aae15541d88337085610142f5852915663ce205ec48d0276069428a85d500de081c0518025098a14240578f230ad212747b740bb80de175424684ad0276028c01284c509fa142418980af04fe3c8c0db406f8baa145425689eb04ce048a012c13b04d200940378039023d027e00c805a813b0c5c204869f1432031c15f409980f2114c2f640979c06380201ac035003201fc00c83df010a022604f818e810b027c3b3407f89620fec1da82f911aa0cc4226845d017901ae6f485e11be1012e3218c5518a2076c62c4035803200d4292807b07be012c18c81710902121c700806b1c1900d600c8525006a01ee02d85851bdd016e24384811bd500d601a804b87be01442418e4f00f2013c154804a80a338447b28e0a806b123c1ef848709020c6404f81711c12331426a84090cd21aac30385b2804304ec080811c8033014434580510036004c0108051016e053400c80988043008402880b7003200d43e9805b00fe02141018134806b008402880b7003201ec04b807f03ba021451c83230cba196400080790c4228647448bf1006a3882042c12d18bd01fe71984811c5900860288031004201ee02880b70032025c00c8051016e015c09a809f131e3172010c021003201440b38051016e01ec0c18e2880f705cc204860700f6317c5bd85f517e501ee7b2812c8043006402880b7012d0066028801b002600640108057827604740ac8101015e03c43cf402180a2006c00980b70042015c028801b0026053405b832880af014400d8013016e008400c805700b6014400d8013016e008408380510036004c05b814d1e49015e028801b002602dc0b3805700a2006c009814d016e01fa02bc3b505fa035c19882f88043014400d80130032008402d80570036004c07c836d0111016e09d814d07f603fc17c8445089a03440658221076e01ec36740578042014400d801300ae0db4083852280af041c02b402180a2006c0098167091e10fc010805b00d3318c6368f7718dd016e03c805b09022e8459380bb18e9016e5d28b2b017631f2010c0510036004c0b3848f087e061c0c0856b0a9600640b8802100ae0c6403484811eca1a3460340579c7a120471c402182e202d40288079092a081c01083190c2a062402b808101c6082c066859d1215008603c805b09022e0c0108bf680330274028801b002602140a687d3003203d41cf80de81eb310c6068c4b024a310206fc051010a1f4c04e801b0026053403fc17101be3c9200cc051010a1f4c04e801b002605340b385fb0302061c3718019188630346238c411222102200cc051029a05c405a8f2503120d6c03f86151cf6183c3e480550d2210b400c8b66813b014400d8013013a02de28783931e9e184a04ec051010a1f4c00d8013022202dc07a809d131e03e2088c0510036004c0b3848f087e044407c809d131e305c7bb8c148223014400d8013010a044404f87ae8223) (ReplayFast.packedGroup 6 0xf3c0a4826104020374046809501561e7c2358073040e089c01c826d043e000c07f8093815208d40a281a3069619bc27c8a1901a60b62044c093019a144c0444093814606e404986a6814703340e48089806a0404044409b81ba01040cd8fb081071b643cf844307fa1064034c08d04c1016e2408034807b121c01ac33f006a364c06d809b020d00d66d180351952028c688803d00f235e4029c101038a016c1db8082807b2d646c9803d1b6a007c6d7848d1b4636a40348bd300a60014077845505ba35e43758db280d300f46da8da3006a32a40518d11003e36bc1ca8107016a04046bc403d9b462d646c9801f1b5e028c68881671b66029c06b8395020e00f40544035803e36bc01a8107072a036c6c98bd30232368c0348db501ae2d62034c07701ce19bc3688b58806b36a40518d11003e36bc0348da307b62444200866f0e2e35e40148db5042a00d2034c0ad00d236d2056c01f1d3236ba034c0ad01b6041c0518d1101d63b0407080691af1035e5e98005003e36bc06b8e991b45035e00f8daf014634440b38db3014e0b7200fc01f0221010e00f8d11050e32a400f80431af2035c12a81071b6607b46d440438152007c6888b59000e137c6d1823f1b25007e19f8b59003e010c6d180a701ee041c3e98bd3023200141bb80a881ef36a47b280a8814f01e40a68d7880871a2c00fc0a91b6a007c0218da300f235e43148db305b6364a021cdb50086041c07b8d930e82088c3a483cf0a6a36ca021cd931b6a036c6c380f7099219a4745824916b1007e0bc8db50086368c053810701b6361c07b801f00122d6207bc207042203dc6bc40a79b26029c1e68d86814f364c1a48b5880870cfc6da8b5902360ddc0538149023e010c08c411b800a2f4c6d48f65020e18ac3358ca906e613342744111822236a206dc4d701b632a208ccbd302aa36a206dc11908b618246da8da917a6036c5ac411980ea1a3c6bc4111890a3442083c107022103fe6cb85011b2e02dc07f41119b3612046cb4107820e16bc6844107816e1382080c0dd038a04843538123040a040410e82710369040e2bf848f0ada09cc15940ff8902366a07dc4831b1d034e0698d8d063a3642069c31f06323662064c00f1a0d02a606980a90e5a004c05bc0b7019103e61ef8019187503d604f80ba81cb0bd400940a9815230e2071c0030036004a06fc01917dd03660078d4481af32a43ec8d7881a70e3461c40cf8916004a066c1a5012d031e00c8b76817f32a405ec481194902e66c784811b2502d603c8102815f02bc03a8079194502be64d80771ae501b604e82f5090a369c5aa8007008e329461c823f00da367a054c4811875029e6cd84b31b69029624480a3890a36a204ec4851b1d026e0f28435187502661838072812f025c24580030025025e04b801900060d6400940978032025c00182b10099025e00187348113122400940878f7a19c2042c0190f31010e181870506a6010a03fc21307ba01e449d820c80f71764159406b839a0404035812302720742037c3190d421acc052865080d306fc176813280b7048c3bf8120806f3d341fe403581ce130c2c740218a360a742194003800603ac010402f874603cc0504021804201fc00c802f000600941ef8019004200bc0018025006a00dc3a283bc806b0064010802f00060094247851702e200dc10880a903ae0e941b28571079e14e2010c021015d00961c28eeb1e76191c04285110236094437840218006014401084870906022463b4021800600bc0288035023a008404f80bb01ba05241e783f701e21e7c103802504da016c29984d1046a0bb40d185ef09f1016e00c809d00b500d60018051006a006402d80690032194c243848307be0c640b880a7180101a600c852480a30e140e9846b012a021a01ac3f7118a00d445c8541064a012e38184250136032a01ac3f7017e003623e837106de026c29e80ca8007000c00880968007000c006801900dd0036001800d188605c4051400d800600bc006804b00f5003625d80038006003401a81d30032014405a8c3c80a3074c0178019016a01e462d82110282190c257855b189a026462c4035815e00340e98003005e012c05a8593016a01a404c847d0069012e0e980e4801b006400683ae806f385c2408e0e801b0064017800d00f200dc24083df0bc6383a01bce170bc6315a006c019075e01e40178019090e120c1ef85e31cc1000e02880110006006409b8003005e01447758f3b026205240e9801901ca00340a98211028a19a473884830d763942006ce071c0a08442f88144800701447758f3b026205247778003001a120c622400d9e7604c477581491dde006461e4003805e0144775800303a603940a4800d006e012c3b580790c5e120c0048b90809701e4775814903a600bc00c8e1903ba2604229820705361b1406c400d80f2000c028802f03a6039404f8f3b026200640068639017a03747d780bb0722008c1fe400d9bfe37f4108860280070144001800d1dd605242418f3b02623bbc636400d9dd6052479d813100323bbc6284003801a01440e98eeb0292000c01b80af00a2074c00c8eeb0292003400180371e7604c47778c3c806f0f642908019042201e42688145130219bc33681dd14323b6c38a82d90cae3d742b0833508620dcc20682ab075610e455b8f388007)) (q (ReplayFast.packedGroup 6 0x15c64d83db01520d140038b5080af010c0504051801a01e405080ae808700bc245804300f235c405483190c6e0292025c48516a9010e2d0800b021612141088489009200d42878ebb1b4e00f611f80a8805f00f400c802f0ba2163201ec02f013a341a01cc01100b500be00180fb1afa00fc6c7402980122d52012c1750d520ae2010c0b50155007e0148048803b0064020800d801a007424482e901f1007600e800d0042025a00ec0c7001b004c0018025001a14ec083400d8026000c012800d017600d4054843500ad005e0448034801b007c0068017001e0074042801d003e005c007800d0b4100760668017003e007417a800e803b033400f801700b2003a00bc0eb0006007c0068d750aa6007c0068003002e35d40f2801c803f007c6c8800303b203b200fc01f005e000c0ec8d3d09060182017c1e50135007e00f800303b21f3a00fcd8f003b120400f401b814e329a00bc0971aed003600d802f00360a84021801b020e003400e83970152005c3b0401d80360a84235803a80370074007800d003600e401e8b230c860a5a01ec1e500bd00e600e800f00360086006808680370074007800d0072006c0f2802101b60124242860516a9006e054800d1b0a2854273801a807302a400e800f001a041c02c8a15018200f42888034803b00743458003001a012410d869f0c0e02a430580390da200545e88609070606240834015863e05e400a403984222d5c0d9877716b5007600e8003007100760018b531b0a003428d80a90c860c7c00e8bcd01fa041c037860f004601c464e40438036160c01c403d8912003c2408003001a0e6c02483471b4d00be00180e8803703f4024400d801a006c012c051000600ea006c01b0006009400680990119009600d8051000602e2006c0250036069407e83f7118a00347d588d5007a05bc039836b08920344065828d015a01f4017403d87ee012a006c02307ee0032012c0430a76006c03a802500063272012c01b0086000c07e80250079010e03a81ab0036024c03a8043004a000c01a809900060252021c0930036000c03a868b00d23a6465381bd090e010a049c01b000601d464f401b80ea006c0498c8500321dba049c01b00ea1ec400c8075003607e2030cd07003234a200dc0cf003605c400c81ef0025006e03080d90046006427280190036122424580c5162a2dcc0a78385012611bc5ba406181b2004c0518489006a07943238f5316a60f3c1fb8061097e041a06cc0cf00261bb400d86591d1201840a340cf8026031e244803503ca0bd2062c0c500c2051c3348e71009204ac06781e50ee21e1406340c580060122030c211009208440d480750006033c0f280dd00c2036424580c5051606f470940dd8ee2140c12c40cf8006033a030c00304220184067c0cf090e122c6b640cf8006006417140618006018410881e5019e34dc0118a33029e2fba067c0bb019d034e04b8d708193025c68140c59a56006c6ff40bb9d6a0092056c15d018902ae0b38048811f008c04740a780462f42051c023162502860118bca813703ec6be4099886a02a201cc2f500720324012803480d3327403a8068812b121c64e40498aba01246c540938e36025a046c00301fd012604680b7009102366d684851a2902262408daa810712145e7407f807e35d2038c20f028d011e195804680d305346b8405d80b6100476d85e9072e0e746c4850d00fe19b41f58bcd020601aa000c0010b6208541ee825711661c5c31e8edb03d101660f280a480af12046c7404d80f20e6a022c3170c4d01066cf803f890202dc01a40378902367a011c08900461b2404a803f006e015c3cf828d00e100de01b803f004602547d886c90112010420d807308861e7c3cb828500e100de0118037011206ec0268261071613c4022404d809a02343cf404d807e008c0dd80890f2e0a140224041807e022436c8243017500fe01180951f62010420d83f300e600fc0ba804c8083037406580e3007e01a401b80130726029201fc0e3006e0392011c0371e5600fc011823d00ad008e01b815f006e016401f80f3011203740ea80650d0e026c011805d0131008e0798105006e004c044802300e6106c02080ba804700dc00984670046010607182f48047008c044804080b300fc02bc08d0d4d01061fe80ba807f1e7c122803702be02243cf8245044e038c06e80cb07f6041c1e7820700ca066c11a403b806a00e624384b4806f008c04480dd00ae00e401f804102b602ec01b841b08c20bfc1fe403781ba00e4020808900ae00fc0ad80bb0836056401b830b07e204141e080ab01461a9c3cf815d014100e602c803b06a200e202cc05900ae00dc001802301123ec404d814902b602ec038846708c20ff40f880a90106120c6be825b1b09020e6c7825b1b4d00e60cf811e806f037401b805d00720fcc07980ca8073037401c817500e60136055826080730c1c36b8040806f18ac044809f0046020c113828501ba02ec01b846100e2081c1e78003046a041a011c16d021a00e41bd837f0706022406e802300e602540a4804d000603fc0ac815b01ea0f3c051879f040e089c134826d0125028e04680f103961a9a026c039070a0e0c02640958d920d447d8403984c2037401c86c91f6202341a880cb07da0fa4039832f061500e67bf80891f5e092c05d83e907da) (ReplayFast.packedGroup 5 0x1440298d748003002400a800f002600340668011006a00dc0668011006a0004149860f090203345aa8005179e008c0e2814d194a048c3a6804880030334008803516b600145ea8023038a05346d58cab00020122007c015019a00240078011006a005c16e8088802f003401b400f801a0054066800f1a16344c1ce8017020e3d841ec801e802f033400784af1a1a019c02d40158012006400a80170036344c0068d0b005a002200ac00d002a005c00d80090006010400182dd16b600a41ca8107032202a2014c0030736012475a808901ad006e0068009012e00a200bc009002e00ac0644017802a002400980030036000c002801d0066000c1ca8107016a263c0248eb5006a008c00180bc802b0034004800f0006005401580410006005c00dc03f16a9005e0018005003602dc00b401b80060a4c048860f0cfe266400d8275011a0c0c019c03f179d00ae001807e802b00340018015005335cc16e8d7a802b000c05b8035002a0b7401e8db0802b003400180368013002400980031b0600ac0468481006a00540148bcc802b000c6c18481006a005400880d2805300340018d81004e05540088d7100f200a40a58f55193a081c10881b11b1500a6013800308450056001803b001a000c6c0807916a6360c0118c9d041e10041cc869f0c0e02a4017805d002a00a46c5402b8012004c01580d3000600e46c1402b8012004c0018d830056108c00680031b02008c64e820f0006120420083e3006a18f40fb86cd03a6030a015c0130006002401d800d0006360403c8d83005e00ac03580a904fa1d846c58397073a01ec6c4402b801a000c6c08079001a2f341788d810e5e00ac6c5831700533ad46c240098026000c2438035090600a40838009006615740a68d75001a000c6cf80790152013c017403380063bac0a48033040e084402c8d74806700346cf83d9028a13440198077011e3292004c4830012000c5aa40298026000c24180430052000c24380350022003400184831b3e01346ba40438026000c24380350906157400684e30962143c0018d9f008600bc0a68f3b03a635d424b807916aa1514163837305bd01660e3863a806719bc50c8edb011600ca02bc00d03250146001803e800f001c2448035091612142a88d8280970354383854e808718446d540078b4200bc0218051020e015c054804b00f2001c1d9823f090a19bc6d38489179e04fc246803509c6012202bc079008e008c3d840438086014600685f28087010c04180570086014401780a9063201644b8860b090a09f43b083cf022601241ce82071b5607f4036405985a2042419580230251015e0218051005e))) (q (q (ReplayFast.packedGroup 3 0x369c02581790292015408f818b00c6068448285070dea1bdc35b867502ae08cc74d874107a20bea007c01300120014046802f000602a4000800d001e00d424080150042004200ac0130006003c00086291e4d00460098009000a02340018b55179e01146d3400d8012007400940058026000c0078035000218a40028011009212040068013000635d45aa8bcf02ca367a008c0310001003e00980b700110016006801300120c0c059847d0e0a19ac1e187d304760004011809f05ca0a440128081024204e4250813b00ca078c39c4001805e00240098001001a000c05b8035006e01dc0028003016e02fa002c0790006) (ReplayFast.packedGroup 2 0x403c811703e5002600480050002000c005807903e6069c08784768013001400180010016053c03c8150800f038c0014005812e000e003800180260024001803f0012004c001800d000a0234000800f004218a46ba400f8012004c007800316aa02c40138005011a00bc0548615063200341508181030e)) (q (ReplayFast.packedGroup 1 0xe00c8002800f0014000800b00f2001c10885ad022a07ca003c0030002001c245800901bd002e0008005000e000c004848b0016084406f400b800a) (ReplayFast.packedGroup 0 0x1000a000c02b4005800e00040028079008e0004001802303f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27569 : (runProg 6 (evenMask 217) (s27569,get4 s27569 0) p27569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h21 h50 h66 h67 h74 h75 h85 h116 h118
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s27569 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5097,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1451 96),(R (R Z6118 u71 71) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2344,(R Z7028 u118 118),Z2344,Z2344⟩,⟨Z3321,(R Z7749 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z504 74),Z5267,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1643 96),(R Z6434 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7170 u71 71),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5560,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1955,Z6698,Z1955,Z1955⟩,⟨Z2843,Z7488,Z2843,Z2843⟩,Z3858⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5813,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z2170,(R (R Z6855 u68 68) u99 99),Z2170,Z2170⟩,⟨Z3101,(R Z7590 u83 83),Z3101,Z3101⟩,Z4817⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5141,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1508,(R Z6160 u71 71),Z1508,Z1508⟩,⟨(R u112 Z2386 112),(R Z7085 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R (R Z7777 u99 99) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5307,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1712,Z6524,Z1712,Z1712⟩,⟨(R u116 Z2674 116),(R Z7415 u83 83),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3651⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5585,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2001,(R (R Z6737 u68 68) u71 71),Z2001,Z2001⟩,⟨Z2946,Z7518,Z2946,Z2946⟩,Z3878⟩,⟨⟨(R u96 Z1245 96),Z5856,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2227,(R (R Z6896 u71 71) u118 118),Z2227,Z2227⟩,⟨Z3151,(R Z7614 u83 83),Z3151,Z3151⟩,Z4877⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5193,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R Z6330 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2430 112),(R Z7120 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z7802,Z3452,Z3452⟩⟩,⟨⟨Z637,Z5430,Z637,Z637⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6572 u99 99),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2751 50),Z7445,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3703⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5702,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2047 48),(R (R Z6797 u68 68) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2993 u114 114),(R Z7536 u99 99),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4756⟩,⟨⟨Z1316,(R Z5986 u68 68),Z1316,Z1316⟩,⟨(R u112 Z2275 112),(R Z6954 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3206 u118 118),Z7696,(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z4932⟩⟩,⟨⟨⟨Z359,Z5233,Z359,Z359⟩,⟨(R u32 Z1580 32),Z6370,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),(R (R Z7142 u71 71) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R Z7847 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z721,Z5508,Z721,Z721⟩,⟨Z1911,Z6628,Z1911,Z1911⟩,⟨Z2818,Z7465,Z2818,Z2818⟩,Z3821⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5741,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6830 u68 68) u99 99),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3037,(R Z7559 u118 118),Z3037,Z3037⟩,Z4778⟩,⟨⟨(R u75 Z1402 75),Z6062,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2318,Z6988,Z2318,Z2318⟩,⟨Z3258,(R Z7726 u118 118),Z3258,Z3258⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5106,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1471 21),(R Z6130 u71 71),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2351 48),Z7035,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z7759 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5284,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1647 96),(R Z6444 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7401,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3614⟩,⟨⟨Z883,Z5564,Z883,Z883⟩,⟨Z1968,Z6710,Z1968,Z1968⟩,⟨(R u116 Z2873 116),(R Z7493 u83 83),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3862⟩,⟨⟨(R u32 Z1209 32),Z5825,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2177 74),(R Z6865 u68 68),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3115,(R Z7595 u83 83),Z3115,Z3115⟩,Z4825⟩⟩,⟨⟨⟨Z258,Z5145,Z258,Z258⟩,⟨Z1515,(R Z6168 u71 71),Z1515,Z1515⟩,⟨(R u48 Z2402 48),(R (R Z7090 u71 71) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,(R (R Z7787 u99 99) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z591 u10 10),Z5312,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u50 Z1728 50),(R Z6534 u99 99),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7420 u83 83),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3661⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5624,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z2024 u99 99),(R (R Z6744 u68 68) u71 71),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u50 Z2960 50),(R Z7522 u99 99),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z3883⟩,⟨⟨Z1266,Z5865,Z1266,Z1266⟩,⟨(R Z2236 u99 99),(R Z6900 u71 71),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3155,(R (R Z7624 u83 83) u118 118),Z3155,Z3155⟩,Z4894⟩⟩,⟨⟨⟨Z308,Z5211,Z308,Z308⟩,⟨(R u96 Z1549 96),Z6338,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2434 112),(R Z7125 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z7812,Z3460,Z3460⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5460,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1844 u52 52),(R Z6591 u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2758 u53 53),Z7450,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3733⟩,⟨⟨Z1095,Z5706,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z6802 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2998 u114 114),(R Z7541 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4761⟩,⟨⟨(R u74 Z1343 74),(R Z6002 u68 68),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2285 112),Z6958,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R Z7701 u99 99),Z3211,Z3211⟩,Z4971⟩⟩,⟨⟨⟨Z378,Z5253,Z378,Z378⟩,⟨(R u96 Z1600 96),Z6396,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R Z7149 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3519⟩,⟨⟨Z740,Z5526,Z740,Z740⟩,⟨(R (R Z1922 u69 69) u97 97),Z6642,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2827,Z7471,Z2827,Z2827⟩,Z3825⟩,⟨⟨Z1148,Z5745,Z1148,Z1148⟩,⟨(R Z2130 u97 97),(R Z6836 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3047,Z7563,Z3047,Z3047⟩,Z4782⟩,⟨⟨(R u32 Z1419 32),Z6074,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,Z6994,Z2328,Z2328⟩,⟨Z3264,(R Z7734 u99 99),Z3264,Z3264⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨Z152,Z5111,Z152,Z152⟩,⟨(R u21 Z1484 21),(R Z6140 u71 71),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2361 48),(R (R Z7073 u71 71) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7763,Z3331,Z3331⟩⟩,⟨⟨(R u75 Z545 75),Z5290,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1651 96),Z6496,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2612 113),(R Z7406 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩,⟨⟨(R u50 Z899 50),Z5575,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1976 u118 118),(R Z6717 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2927 113),(R Z7498 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3868⟩,⟨⟨(R u32 Z1221 32),Z5831,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2181 74),(R (R Z6877 u68 68) u118 118),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7601 u83 83) u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4854⟩⟩,⟨⟨⟨Z265,Z5164,Z265,Z265⟩,⟨(R u32 Z1520 32),Z6306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2406 48),(R Z7094 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R Z7791 u99 99),Z3399,Z3399⟩⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨(R u50 Z1732 50),Z6556,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u113 Z2724 113),(R Z7435 u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3668⟩,⟨⟨Z989,Z5671,Z989,Z989⟩,⟨(R (R Z2028 u71 71) u99 99),(R Z6779 u68 68),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2965,Z7527,Z2965,Z2965⟩,Z4733⟩,⟨⟨Z1281,(R Z5883 u71 71),Z1281,Z1281⟩,⟨(R u48 Z2253 48),(R Z6937 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,(R Z7628 u83 83),Z3163,Z3163⟩,Z4903⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5223,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1559 96),Z6346,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2457 48),(R Z7130 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,(R Z7825 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5476,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1871,(R Z6596 u99 99),Z1871,Z1871⟩,⟨Z2797,(R Z7454 u99 99),Z2797,Z2797⟩,Z3759⟩,⟨⟨(R u21 Z1102 21),Z5721,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2071 112),(R (R Z6807 u68 68) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,Z7545,Z3009,Z3009⟩,Z4766⟩,⟨⟨Z1351,(R Z6022 u68 68),Z1351,Z1351⟩,⟨Z2300,(R Z6967 u83 83),Z2300,Z2300⟩,⟨Z3234,(R Z7707 u118 118),Z3234,Z3234⟩,Z5030⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5259,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1604 96),(R Z6410 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R Z7155 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3525⟩,⟨⟨(R u75 Z762 75),Z5536,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1930,(R Z6676 u118 118),Z1930,Z1930⟩,⟨Z2832,(R Z7480 u118 118),Z2832,Z2832⟩,Z3829⟩,⟨⟨(R u21 Z1160 21),Z5749,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6843 u68 68) u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3051,(R Z7578 u83 83),Z3051,Z3051⟩,Z4804⟩,⟨⟨(R u32 Z1426 32),Z6088,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2336,(R Z7002 u99 99),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7739 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨Z158,Z5137,Z158,Z158⟩,⟨Z1499,(R (R Z6152 u71 71) u118 118),Z1499,Z1499⟩,⟨(R u112 Z2375 112),(R Z7079 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z7768,Z3339,Z3339⟩⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z5303,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R u96 Z1655 96),Z6506,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2664 116),Z7410,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3644⟩,⟨⟨(R Z904 u17 17),Z5581,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1990,(R Z6724 u68 68),Z1990,Z1990⟩,⟨(R u113 Z2934 113),(R Z7513 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3872⟩,⟨⟨(R u96 Z1238 96),Z5836,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,(R Z6890 u71 71),Z2191,Z2191⟩,⟨Z3140,(R Z7608 u83 83),Z3140,Z3140⟩,Z4860⟩⟩,⟨⟨⟨Z287,Z5184,Z287,Z287⟩,⟨(R u32 Z1531 32),(R Z6316 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7102 u71 71) u83 83) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,(R Z7798 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z628,Z5423,Z628,Z628⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6562,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u50 Z2747 50),Z7440,(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3680⟩,⟨⟨(R u116 Z1028 116),Z5692,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2038 48),(R Z6792 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,(R Z7531 u99 99),Z2984,Z2984⟩,Z4751⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z5956 u68 68),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2260 48),Z6948,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,Z7690,Z3182,Z3182⟩,Z4923⟩⟩,⟨⟨⟨Z353,Z5229,Z353,Z353⟩,⟨(R u32 Z1575 32),(R Z6352 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2467 48),(R Z7135 u71 71),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3501,Z7830,Z3501,Z3501⟩⟩,⟨⟨Z695,Z5487,Z695,Z695⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6612 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2812 u51 51),(R Z7459 u99 99),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3763⟩,⟨⟨Z1133,Z5730,Z1133,Z1133⟩,⟨Z2084,(R (R Z6815 u68 68) u83 83),Z2084,Z2084⟩,⟨Z3028,Z7550,Z3028,Z3028⟩,Z4773⟩,⟨⟨Z1362,Z6042,Z1362,Z1362⟩,⟨Z2312,(R Z6983 u99 99),Z2312,Z2312⟩,⟨Z3250,(R Z7713 u118 118),Z3250,Z3250⟩,Z5059⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5263,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1629 32),(R Z6420 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2511 113),(R (R Z7165 u71 71) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3557⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5540,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1946,(R Z6686 u118 118),Z1946,Z1946⟩,⟨Z2837,Z7484,Z2837,Z2837⟩,Z3852⟩,⟨⟨(R u21 Z1164 21),Z5785,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2164,(R (R Z6848 u68 68) u99 99),Z2164,Z2164⟩,⟨Z3075,(R Z7585 u83 83),Z3075,Z3075⟩,Z4811⟩,⟨⟨(R u96 Z1440 96),Z6100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,Z7013,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7744,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z5100,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u96 Z1452 96),(R (R Z6120 u71 71) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2345,(R Z7029 u118 118),Z2345,Z2345⟩,⟨Z3322,Z7751,Z3322,Z3322⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5269,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1644 96),(R Z6436 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7171 u71 71),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3566⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5561,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1957,Z6700,Z1957,Z1957⟩,⟨Z2844,(R Z7490 u83 83),Z2844,Z2844⟩,Z3859⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5815,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u74 Z2171 74),(R (R Z6858 u68 68) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3105,(R (R Z7592 u83 83) u118 118),Z3105,Z3105⟩,Z4818⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5142,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1511,(R Z6162 u71 71),Z1511,Z1511⟩,⟨(R u112 Z2388 112),(R (R Z7086 u71 71) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R Z7779 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z565,Z5308,Z565,Z565⟩,⟨Z1723,Z6528,Z1723,Z1723⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7416 u83 83),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3652⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5586,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2002,(R (R Z6738 u68 68) u71 71),Z2002,Z2002⟩,⟨(R u50 Z2957 50),Z7519,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3879⟩,⟨⟨(R u96 Z1247 96),Z5858,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2228 75),(R Z6897 u71 71),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3152,(R Z7615 u83 83),Z3152,Z3152⟩,Z4880⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5197,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R Z6332 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2431 112),(R Z7121 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R Z7809 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z643 u5 5),Z5453,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6584 u99 99) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2752 50),Z7446,(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3704⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5703,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2048 48),(R Z6798 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2994 u114 114),(R Z7537 u99 99),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4757⟩,⟨⟨(R Z1333 u10 10),(R Z5990 u68 68),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2279 112),Z6955,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,(R Z7697 u99 99),Z3207,Z3207⟩,Z4933⟩⟩,⟨⟨⟨Z360,Z5234,Z360,Z360⟩,⟨(R u32 Z1581 32),Z6376,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),(R Z7145 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3512,(R Z7848 u118 118),Z3512,Z3512⟩⟩,⟨⟨Z724,Z5510,Z724,Z724⟩,⟨(R Z1918 u97 97),(R Z6634 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2821,Z7466,Z2821,Z2821⟩,Z3822⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5742,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6831 u68 68),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3042,(R Z7560 u118 118),Z3042,Z3042⟩,Z4779⟩,⟨⟨(R u75 Z1405 75),Z6064,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2319,Z6989,Z2319,Z2319⟩,⟨Z3260,Z7727,Z3260,Z3260⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5107,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1477 21),(R (R Z6134 u71 71) u99 99),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2352 48),(R Z7068 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R Z7760 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5287,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1648 96),(R Z6446 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7402 u99 99),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3615⟩,⟨⟨Z894,Z5565,Z894,Z894⟩,⟨(R Z1971 u118 118),Z6712,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2890 u118 118),(R Z7494 u83 83),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3863⟩,⟨⟨(R u32 Z1215 32),Z5826,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u74 Z2178 74),(R Z6866 u68 68),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3121,(R Z7596 u83 83),Z3121,Z3121⟩,Z4848⟩⟩,⟨⟨⟨Z261,Z5146,Z261,Z261⟩,⟨(R Z1516 u85 85),Z6294,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2403 48),(R Z7091 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,(R (R Z7788 u99 99) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5313,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u50 Z1729 50),Z6540,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7421 u83 83),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3663⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5649,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z6745 u68 68) u71 71),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2962,Z7523,Z2962,Z2962⟩,Z3884⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z5869,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2243 48),Z6932,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,(R (R Z7625 u83 83) u118 118),Z3156,Z3156⟩,Z4896⟩⟩,⟨⟨⟨Z309,Z5213,Z309,Z309⟩,⟨(R u96 Z1556 96),Z6340,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2435 112),(R Z7126 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7815,Z3462,Z3462⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5462,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u116 Z1856 116),(R Z6592 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2787,Z7451,Z2787,Z2787⟩,Z3741⟩,⟨⟨(R u21 Z1099 21),Z5707,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 Z2065 112),(R Z6803 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7542,Z2999,Z2999⟩,Z4762⟩,⟨⟨(R u74 Z1347 74),(R (R Z6012 u68 68) u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2286 112),(R Z6960 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R Z7702 u99 99),Z3222,Z3222⟩,Z5001⟩⟩,⟨⟨⟨Z379,Z5256,Z379,Z379⟩,⟨(R u96 Z1601 96),Z6398,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R Z7150 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3521⟩,⟨⟨(R Z746 u11 11),Z5528,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6644,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2828,Z7472,Z2828,Z2828⟩,Z3826⟩,⟨⟨(R u21 Z1151 21),Z5746,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6837 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3048,Z7564,Z3048,Z3048⟩,Z4799⟩,⟨⟨(R u32 Z1420 32),Z6076,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2332,Z6998,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7736 u99 99) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨Z153,Z5114,Z153,Z153⟩,⟨Z1485,(R Z6142 u71 71),Z1485,Z1485⟩,⟨(R u48 Z2362 48),(R Z7075 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7765,Z3333,Z3333⟩⟩,⟨⟨(R u75 (R u67 Z546 67) 75),Z5291,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u96 Z1652 96),(R Z6498 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2660 116),Z7407,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3619⟩,⟨⟨(R u50 Z901 50),Z5576,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1977,(R (R Z6718 u68 68) u83 83),Z1977,Z1977⟩,⟨(R u113 Z2928 113),(R Z7499 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3869⟩,⟨⟨(R u96 Z1229 96),Z5832,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2182 74),(R Z6882 u68 68),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3132,(R (R Z7602 u83 83) u99 99),Z3132,Z3132⟩,Z4856⟩⟩,⟨⟨⟨Z267,Z5167,Z267,Z267⟩,⟨(R u32 Z1521 32),Z6308,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2407 48),(R (R Z7097 u71 71) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R Z7794 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z622,Z5389,Z622,Z622⟩,⟨Z1749,Z6557,Z1749,Z1749⟩,⟨(R (R Z2731 u85 85) u118 118),Z7436,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3670⟩,⟨⟨Z991,Z5679,Z991,Z991⟩,⟨(R (R Z2029 u71 71) u99 99),(R Z6782 u68 68),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R u50 Z2966 50),Z7528,(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4734⟩,⟨⟨Z1293,Z5895,Z1293,Z1293⟩,⟨(R u48 Z2254 48),Z6939,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3175,(R Z7630 u83 83),Z3175,Z3175⟩,Z4904⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5224,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1560 96),Z6348,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2458 48),(R (R Z7132 u71 71) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,(R Z7826 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z671,Z5480,Z671,Z671⟩,⟨Z1873,(R Z6598 u99 99),Z1873,Z1873⟩,⟨Z2807,(R (R Z7456 u99 99) u118 118),Z2807,Z2807⟩,Z3760⟩,⟨⟨(R u21 Z1103 21),Z5723,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u112 Z2074 112),(R (R Z6808 u68 68) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z7547 u118 118),Z3018,Z3018⟩,Z4767⟩,⟨⟨(R u74 Z1353 74),(R Z6024 u68 68),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2305,(R Z6968 u83 83),Z2305,Z2305⟩,⟨Z3235,Z7708,Z3235,Z3235⟩,Z5053⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5260,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1605 96),(R (R Z6414 u83 83) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R Z7156 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3528⟩,⟨⟨(R u75 Z763 75),Z5537,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1931,(R Z6678 u118 118),Z1931,Z1931⟩,⟨Z2833,(R Z7481 u118 118),Z2833,Z2833⟩,Z3830⟩,⟨⟨(R u21 Z1161 21),Z5750,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2136,(R Z6845 u68 68),Z2136,Z2136⟩,⟨Z3052,(R Z7581 u83 83),Z3052,Z3052⟩,Z4805⟩,⟨⟨(R u32 Z1430 32),Z6092,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2337,(R (R Z7004 u99 99) u118 118),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7740 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨Z159,Z5138,Z159,Z159⟩,⟨Z1502,(R Z6154 u71 71),Z1502,Z1502⟩,⟨(R u112 Z2376 112),(R Z7080 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,(R Z7769 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z5304,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u96 Z1656 96),(R Z6514 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2671 116),(R Z7412 u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3645⟩,⟨⟨Z920,Z5582,Z920,Z920⟩,⟨Z1992,(R Z6728 u68 68),Z1992,Z1992⟩,⟨(R u113 Z2936 113),Z7514,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3874⟩,⟨⟨(R u96 Z1241 96),Z5837,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2200,(R Z6891 u71 71),Z2200,Z2200⟩,⟨Z3141,(R Z7609 u83 83),Z3141,Z3141⟩,Z4868⟩⟩,⟨⟨⟨Z289,Z5185,Z289,Z289⟩,⟨(R u32 Z1532 32),Z6318,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2411 48),(R (R Z7104 u71 71) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,Z7799,Z3439,Z3439⟩⟩,⟨⟨Z630,Z5425,Z630,Z630⟩,⟨Z1770,Z6564,Z1770,Z1770⟩,⟨Z2748,Z7441,Z2748,Z2748⟩,Z3688⟩,⟨⟨(R u116 Z1030 116),Z5694,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2039 48),(R (R Z6793 u68 68) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,(R Z7532 u99 99),Z2985,Z2985⟩,Z4753⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z5958 u68 68) u71 71),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2261 48),Z6949,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R Z7692 u118 118),Z3184,Z3184⟩,Z4926⟩⟩,⟨⟨⟨Z354,Z5230,Z354,Z354⟩,⟨(R u32 Z1576 32),Z6360,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),(R Z7136 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,Z7831,Z3503,Z3503⟩⟩,⟨⟨(R Z697 u10 10),Z5499,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1899,Z6616,Z1899,Z1899⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7460 u99 99),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3764⟩,⟨⟨Z1138,Z5731,Z1138,Z1138⟩,⟨Z2096,(R (R Z6816 u68 68) u83 83),Z2096,Z2096⟩,⟨Z3031,Z7551,Z3031,Z3031⟩,Z4774⟩,⟨⟨Z1371,(R Z6050 u83 83),Z1371,Z1371⟩,⟨Z2313,Z6984,Z2313,Z2313⟩,⟨Z3251,Z7714,Z3251,Z3251⟩,Z5060⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5264,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1633 32),(R Z6422 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2512 113),(R (R Z7166 u71 71) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3559⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5541,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1950,(R Z6688 u118 118),Z1950,Z1950⟩,⟨Z2838,Z7485,Z2838,Z2838⟩,Z3854⟩,⟨⟨Z1167,Z5801,Z1167,Z1167⟩,⟨(R u74 Z2166 74),(R (R (R Z6851 u68 68) u99 99) u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3077 u52 52),(R Z7586 u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4812⟩,⟨⟨(R u96 Z1444 96),(R Z6110 u71 71),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,(R Z7017 u118 118),Z2341,Z2341⟩,⟨Z3317,Z7745,Z3317,Z3317⟩,Z5088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5101,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1456 96),(R Z6126 u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),(R Z7030 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,Z7752,Z3323,Z3323⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5272,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1645 96),(R Z6440 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7398 u83 83),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3591⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5562,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1959,Z6704,Z1959,Z1959⟩,⟨(R Z2865 u52 52),(R Z7491 u83 83),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3860⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5816,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u74 Z2172 74),(R Z6860 u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3108,(R Z7593 u83 83),Z3108,Z3108⟩,Z4820⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5143,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1513 u85 85),(R Z6164 u71 71),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2389 112),(R Z7087 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R Z7780 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5309,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u50 Z1724 50),Z6530,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7418 u83 83) u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3654⟩,⟨⟨Z941,Z5597,Z941,Z941⟩,⟨Z2006,(R (R Z6741 u68 68) u71 71),Z2006,Z2006⟩,⟨Z2958,Z7520,Z2958,Z2958⟩,Z3880⟩,⟨⟨Z1254,Z5859,Z1254,Z1254⟩,⟨(R u75 Z2231 75),(R Z6898 u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3153,(R Z7617 u83 83),Z3153,Z3153⟩,Z4882⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5203,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),Z6334,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2432 112),(R (R Z7123 u71 71) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R Z7810 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z654,Z5455,Z654,Z654⟩,⟨Z1818,(R Z6588 u99 99),Z1818,Z1818⟩,⟨(R u50 Z2753 50),(R Z7448 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3706⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5704,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2050 48),(R Z6799 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2996 u114 114),(R Z7538 u99 99),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4758⟩,⟨⟨(R u74 Z1341 74),(R (R Z5994 u68 68) u99 99),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2280 112),Z6956,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u118 118),(R Z7698 u99 99),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4935⟩⟩,⟨⟨⟨Z372,Z5236,Z372,Z372⟩,⟨(R u32 Z1582 32),(R Z6384 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),(R (R Z7147 u71 71) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3514,Z7852,Z3514,Z3514⟩⟩,⟨⟨Z738,Z5513,Z738,Z738⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6636 u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2822,(R Z7469 u118 118),Z2822,Z2822⟩,Z3823⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5743,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2110,(R (R Z6834 u68 68) u118 118),Z2110,Z2110⟩,⟨Z3044,Z7561,Z3044,Z3044⟩,Z4780⟩,⟨⟨(R Z1408 u83 83),(R Z6066 u99 99),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2326,(R Z6992 u99 99),Z2326,Z2326⟩,⟨Z3261,Z7731,Z3261,Z3261⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5109,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1481 21),(R (R Z6136 u71 71) u99 99),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2359 48),(R Z7071 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R Z7761 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u75 (R u67 Z543 67) 75),Z5288,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u96 Z1649 96),(R Z6448 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7403,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3616⟩,⟨⟨(R u50 Z896 50),Z5573,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1972,(R (R Z6713 u68 68) u71 71),Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7496 u83 83) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3864⟩,⟨⟨(R u32 Z1216 32),Z5827,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2179,(R (R Z6875 u68 68) u118 118),Z2179,Z2179⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7597 u83 83) u99 99),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4849⟩⟩,⟨⟨⟨Z262,Z5147,Z262,Z262⟩,⟨(R Z1517 u85 85),(R Z6298 u83 83),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2404 48),(R Z7092 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,(R (R Z7789 u99 99) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z618,Z5322,Z618,Z618⟩,⟨Z1730,Z6542,Z1730,Z1730⟩,⟨(R u113 Z2718 113),(R Z7422 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3665⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5658,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2026 u71 71) u99 99),(R (R Z6746 u68 68) u71 71),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨(R u50 Z2963 50),Z7524,(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z3885⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z5870,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2248 48),Z6935,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3157,(R (R Z7626 u83 83) u118 118),Z3157,Z3157⟩,Z4897⟩⟩,⟨⟨⟨Z310,Z5217,Z310,Z310⟩,⟨(R u96 Z1557 96),Z6342,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2436 112),(R (R Z7128 u71 71) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,Z7816,Z3463,Z3463⟩⟩,⟨⟨(R Z668 u69 69),Z5464,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u116 Z1858 116),(R Z6593 u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2795,Z7452,Z2795,Z2795⟩,Z3756⟩,⟨⟨(R u21 Z1100 21),Z5712,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u112 Z2067 112),(R Z6804 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,Z7543,Z3005,Z3005⟩,Z4763⟩,⟨⟨Z1348,(R Z6014 u68 68),Z1348,Z1348⟩,⟨(R u112 Z2287 112),(R Z6961 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,(R Z7704 u99 99),Z3228,Z3228⟩,Z5007⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5257,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1602 96),Z6400,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R (R Z7153 u71 71) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3522⟩,⟨⟨(R Z747 u11 11),Z5529,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1924,Z6648,Z1924,Z1924⟩,⟨Z2830,Z7473,Z2830,Z2830⟩,Z3827⟩,⟨⟨(R u21 Z1152 21),Z5747,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6840 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3049,Z7565,Z3049,Z3049⟩,Z4802⟩,⟨⟨(R u32 Z1424 32),(R Z6084 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2334,Z6999,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7737 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨Z154,Z5122,Z154,Z154⟩,⟨(R u21 Z1486 21),(R Z6144 u71 71),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2363 48),(R (R Z7077 u71 71) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,Z7766,Z3335,Z3335⟩⟩,⟨⟨(R u75 (R u67 Z547 67) 75),Z5293,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u96 Z1653 96),Z6502,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2662 116),Z7408,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3620⟩,⟨⟨(R u50 Z902 50),Z5579,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1981,(R Z6721 u68 68),Z1981,Z1981⟩,⟨(R u113 Z2930 113),(R Z7500 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3870⟩,⟨⟨(R u96 Z1232 96),Z5833,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2183,(R Z6886 u71 71),Z2183,Z2183⟩,⟨Z3133,(R Z7605 u83 83),Z3133,Z3133⟩,Z4857⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5173,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1522 32),Z6310,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2408 48),(R (R Z7099 u71 71) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R Z7795 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z624,Z5414,Z624,Z624⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6560,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u50 Z2745 50),Z7437,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3672⟩,⟨⟨Z992,Z5681,Z992,Z992⟩,⟨(R u48 Z2032 48),(R Z6785 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,Z7529,Z2978,Z2978⟩,Z4737⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5951,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2255 48),Z6943,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3176,(R Z7631 u83 83),Z3176,Z3176⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5225,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),(R Z6349 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2461 48),(R Z7133 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,Z7827,Z3495,Z3495⟩⟩,⟨⟨Z679,Z5482,Z679,Z679⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6600 u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7457 u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3761⟩,⟨⟨(R u21 Z1105 21),Z5727,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2076 112),(R (R (R Z6813 u68 68) u83 83) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7548,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4769⟩,⟨⟨Z1355,(R Z6026 u68 68),Z1355,Z1355⟩,⟨Z2306,(R Z6969 u83 83),Z2306,Z2306⟩,⟨Z3248,Z7709,Z3248,Z3248⟩,Z5057⟩⟩,⟨⟨⟨(R u1 Z423 1),Z5261,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1607 96),(R (R Z6416 u83 83) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2485 112),(R (R Z7163 u71 71) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3534⟩,⟨⟨(R Z774 u71 71),Z5538,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1933,(R Z6680 u118 118),Z1933,Z1933⟩,⟨Z2834,(R Z7482 u118 118),Z2834,Z2834⟩,Z3831⟩,⟨⟨(R u21 Z1162 21),Z5757,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2144,(R Z6846 u68 68),Z2144,Z2144⟩,⟨Z3055,(R (R Z7583 u83 83) u118 118),Z3055,Z3055⟩,Z4807⟩,⟨⟨(R u32 Z1431 32),Z6094,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2338,(R Z7008 u99 99),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7741,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5073⟩⟩⟩,⟨⟨⟨⟨Z160,Z5139,Z160,Z160⟩,⟨Z1504,(R Z6156 u71 71),Z1504,Z1504⟩,⟨(R u112 Z2377 112),(R (R Z7082 u71 71) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,(R (R Z7771 u99 99) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u75 Z557 75),Z5305,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1657 96),(R Z6516 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2672 116),(R Z7413 u83 83),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3647⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5583,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1993,(R Z6730 u68 68),Z1993,Z1993⟩,⟨(R u113 Z2937 113),Z7515,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3875⟩,⟨⟨(R u96 Z1242 96),Z5849,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R (R Z6892 u71 71) u99 99),Z2203,Z2203⟩,⟨Z3145,(R Z7611 u83 83),Z3145,Z3145⟩,Z4870⟩⟩,⟨⟨⟨Z293,Z5186,Z293,Z293⟩,⟨(R u32 Z1533 32),Z6322,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2428 112),(R Z7118 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,Z7800,Z3447,Z3447⟩⟩,⟨⟨Z631,Z5427,Z631,Z631⟩,⟨(R (R Z1786 u33 33) u51 51),Z6568,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2749,Z7443,Z2749,Z2749⟩,Z3699⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5696,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u48 Z2044 48),(R Z6795 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,(R (R Z7534 u99 99) u118 118),Z2988,Z2988⟩,Z4754⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z5970 u68 68),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2269 112),(R Z6950 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,Z7694,Z3191,Z3191⟩,Z4929⟩⟩,⟨⟨⟨Z356,Z5231,Z356,Z356⟩,⟨(R u32 Z1578 32),(R Z6366 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R (R Z7138 u71 71) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,(R Z7843 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u74 Z702 74),Z5501,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1900,Z6620,Z1900,Z1900⟩,⟨Z2815,Z7461,Z2815,Z2815⟩,Z3810⟩,⟨⟨(R Z1142 u85 85),Z5733,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6817 u68 68) u83 83),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3032,(R Z7557 u118 118),Z3032,Z3032⟩,Z4775⟩,⟨⟨Z1375,(R Z6052 u83 83),Z1375,Z1375⟩,⟨Z2314,Z6985,Z2314,Z2314⟩,⟨Z3253,Z7715,Z3253,Z3253⟩,Z5061⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5265,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1636 32),(R Z6424 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2515 113),(R Z7167 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5543,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1951,Z6692,Z1951,Z1951⟩,⟨Z2839,Z7486,Z2839,Z2839⟩,Z3855⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5807,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2167,(R (R Z6852 u68 68) u99 99),Z2167,Z2167⟩,⟨(R Z3078 u52 52),(R (R Z7588 u83 83) u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4814⟩,⟨⟨(R u96 Z1446 96),(R Z6112 u71 71),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2342,Z7018,Z2342,Z2342⟩,⟨Z3319,Z7746,Z3319,Z3319⟩,Z5092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1466,(R Z6128 u71 71),Z1466,Z1466⟩,⟨(R u48 Z2350 48),Z7031,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,Z7753,Z3324,Z3324⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5277,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1646 96),(R Z6442 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7400,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5563,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1963,Z6708,Z1963,Z1963⟩,⟨(R Z2866 u52 52),(R (R Z7492 u83 83) u99 99),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3861⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5824,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z2176,(R (R Z6864 u68 68) u118 118),Z2176,Z2176⟩,⟨Z3109,(R Z7594 u83 83),Z3109,Z3109⟩,Z4824⟩⟩,⟨⟨⟨Z247,Z5144,Z247,Z247⟩,⟨(R Z1514 u85 85),(R Z6166 u71 71),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2401,(R Z7088 u71 71),Z2401,Z2401⟩,⟨Z3388,(R Z7781 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z590 u11 11),Z5310,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u50 Z1726 50),Z6532,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7419 u83 83),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3656⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5603,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2017,(R (R (R Z6743 u68 68) u71 71) u118 118),Z2017,Z2017⟩,⟨Z2959,Z7521,Z2959,Z2959⟩,Z3881⟩,⟨⟨Z1255,Z5864,Z1255,Z1255⟩,⟨(R u75 Z2234 75),(R Z6899 u71 71),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3154,(R (R Z7623 u83 83) u118 118),Z3154,Z3154⟩,Z4889⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5208,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1548 96),Z6336,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2433 112),(R Z7124 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R Z7811 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z660,Z5459,Z660,Z660⟩,⟨Z1822,(R Z6589 u99 99),Z1822,Z1822⟩,⟨Z2754,Z7449,Z2754,Z2754⟩,Z3708⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5705,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2058 112),(R (R Z6801 u68 68) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2997 u114 114),Z7539,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4760⟩,⟨⟨Z1342,(R Z5998 u68 68),Z1342,Z1342⟩,⟨(R u112 Z2281 112),Z6957,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u118 118),(R (R Z7700 u99 99) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4960⟩⟩,⟨⟨⟨Z377,Z5242,Z377,Z377⟩,⟨(R u96 Z1599 96),Z6388,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z7148 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3517⟩,⟨⟨Z739,Z5524,Z739,Z739⟩,⟨(R (R Z1920 u69 69) u97 97),Z6640,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2823,Z7470,Z2823,Z2823⟩,Z3824⟩,⟨⟨(R Z1147 u118 118),Z5744,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2115,(R Z6835 u68 68),Z2115,Z2115⟩,⟨Z3046,Z7562,Z3046,Z3046⟩,Z4781⟩,⟨⟨(R u32 Z1414 32),Z6070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2327,Z6993,Z2327,Z2327⟩,⟨Z3262,(R Z7733 u99 99),Z3262,Z3262⟩,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5110,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1483 21),(R Z6138 u71 71),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2360 48),(R Z7072 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z7762 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u75 Z544 75),Z5289,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1650 96),Z6494,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7404,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3617⟩,⟨⟨(R u50 Z898 50),Z5574,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1974 u118 118),(R Z6716 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2924 113),(R Z7497 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3866⟩,⟨⟨(R u32 Z1218 32),Z5830,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2180 74),(R (R Z6876 u68 68) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7600 u83 83) u99 99) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4853⟩⟩,⟨⟨⟨Z263,Z5152,Z263,Z263⟩,⟨(R Z1518 u85 85),(R Z6300 u83 83),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2405 48),(R Z7093 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,(R (R Z7790 u99 99) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z619,Z5362,Z619,Z619⟩,⟨(R u50 Z1731 50),(R Z6552 u118 118),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u113 Z2719 113),Z7434,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3666⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5661,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z2027 u71 71),(R (R Z6747 u68 68) u71 71),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u50 Z2964 50),(R Z7526 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3886⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z5871,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2249 48),Z6936,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7627 u83 83),Z3158,Z3158⟩,Z4900⟩⟩,⟨⟨⟨Z320,Z5220,Z320,Z320⟩,⟨(R u96 Z1558 96),Z6344,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2453,(R Z7129 u71 71),Z2453,Z2453⟩,⟨Z3465,(R Z7824 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5473,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z6595 u99 99),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2796,(R Z7453 u99 99),Z2796,Z2796⟩,Z3758⟩,⟨⟨(R u21 Z1101 21),Z5720,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2070 112),(R Z6805 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,Z7544,Z3006,Z3006⟩,Z4764⟩,⟨⟨(R u74 Z1350 74),(R Z6020 u68 68),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2295,(R (R Z6966 u83 83) u118 118),Z2295,Z2295⟩,⟨Z3233,Z7705,Z3233,Z3233⟩,Z5028⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5258,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1603 96),(R Z6408 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z7154 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3524⟩,⟨⟨(R Z749 u11 11),Z5534,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1929,Z6652,Z1929,Z1929⟩,⟨Z2831,(R Z7479 u118 118),Z2831,Z2831⟩,Z3828⟩,⟨⟨(R u21 Z1159 21),Z5748,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6841 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3050,Z7566,Z3050,Z3050⟩,Z4803⟩,⟨⟨(R u32 Z1425 32),Z6086,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2335,Z7000,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7738 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨Z157,Z5127,Z157,Z157⟩,⟨Z1489,(R (R Z6150 u71 71) u118 118),Z1489,Z1489⟩,⟨(R u48 Z2364 48),(R Z7078 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,Z7767,Z3337,Z3337⟩⟩,⟨⟨(R u75 Z548 75),Z5298,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1654 96),Z6504,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2663 116),Z7409,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3642⟩,⟨⟨(R u50 Z903 50),Z5580,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1989,(R Z6723 u68 68),Z1989,Z1989⟩,⟨(R u113 Z2933 113),Z7512,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3871⟩,⟨⟨(R u96 Z1236 96),Z5834,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R Z6887 u71 71),Z2189,Z2189⟩,⟨Z3139,(R (R Z7607 u83 83) u118 118),Z3139,Z3139⟩,Z4858⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5183,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1523 32),(R Z6314 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2409 48),(R (R Z7100 u71 71) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,(R Z7796 u99 99),Z3436,Z3436⟩⟩,⟨⟨Z625,Z5422,Z625,Z625⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6561,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u50 Z2746 50),(R Z7439 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3677⟩,⟨⟨(R Z1015 u52 52),Z5684,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u48 Z2035 48),(R (R Z6788 u68 68) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2979,Z7530,Z2979,Z2979⟩,Z4745⟩,⟨⟨(R Z1302 u81 81),(R Z5954 u68 68),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2259 48),(R Z6946 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,Z7689,Z3181,Z3181⟩,Z4916⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5227,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1574 32),(R Z6350 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2466 48),(R Z7134 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,Z7828,Z3500,Z3500⟩⟩,⟨⟨(R Z694 u10 10),Z5484,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6604,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2811 u53 53),(R Z7458 u99 99),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3762⟩,⟨⟨Z1121,Z5728,Z1121,Z1121⟩,⟨Z2083,(R (R Z6814 u68 68) u83 83),Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),Z7549,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4770⟩,⟨⟨Z1360,(R Z6030 u71 71),Z1360,Z1360⟩,⟨Z2311,Z6982,Z2311,Z2311⟩,⟨Z3249,Z7710,Z3249,Z3249⟩,Z5058⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5262,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1628 32),(R Z6418 u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2487 112),(R (R Z7164 u71 71) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3555⟩,⟨⟨Z777,Z5539,Z777,Z777⟩,⟨Z1934,(R Z6684 u118 118),Z1934,Z1934⟩,⟨Z2835,Z7483,Z2835,Z2835⟩,Z3832⟩,⟨⟨(R u21 Z1163 21),Z5759,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2162 u10 10),(R Z6847 u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3056,(R Z7584 u83 83),Z3056,Z3056⟩,Z4808⟩,⟨⟨(R u32 Z1432 32),Z6098,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,(R Z7011 u118 118),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7743 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨Z161,Z5140,Z161,Z161⟩,⟨Z1505,(R Z6158 u71 71),Z1505,Z1505⟩,⟨(R u112 Z2385 112),(R Z7084 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z7773 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z5306,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u96 Z1658 96),Z6520,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2673 116),(R (R Z7414 u83 83) u99 99),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3649⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5584,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1996,(R (R Z6734 u68 68) u71 71),Z1996,Z1996⟩,⟨(R u113 Z2939 113),(R Z7517 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3877⟩,⟨⟨(R u96 Z1244 96),Z5855,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2219 75),(R Z6894 u71 71),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3147,(R (R Z7613 u83 83) u118 118),Z3147,Z3147⟩,Z4875⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5189,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),Z6324,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2429 112),(R (R Z7119 u71 71) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7801,Z3451,Z3451⟩⟩,⟨⟨Z634,Z5429,Z634,Z634⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6570 u99 99),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2750,(R Z7444 u99 99),Z2750,Z2750⟩,Z3701⟩,⟨⟨(R u21 Z1044 21),Z5697,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2045 48),(R Z6796 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,(R Z7535 u99 99),Z2991,Z2991⟩,Z4755⟩,⟨⟨Z1307,(R (R Z5978 u68 68) u83 83),Z1307,Z1307⟩,⟨(R u112 Z2273 112),Z6952,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3205 u118 118),Z7695,(R Z3205 u118 118),(R Z3205 u118 118)⟩,Z4931⟩⟩,⟨⟨⟨Z357,Z5232,Z357,Z357⟩,⟨(R u32 Z1579 32),(R Z6368 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,(R Z7846 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z706,Z5505,Z706,Z706⟩,⟨Z1905,Z6624,Z1905,Z1905⟩,⟨Z2817,(R Z7463 u118 118),Z2817,Z2817⟩,Z3820⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5738,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6829 u68 68),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3035,(R Z7558 u118 118),Z3035,Z3035⟩,Z4776⟩,⟨⟨(R u75 Z1398 75),Z6058,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2315,(R Z6987 u118 118),Z2315,Z2315⟩,⟨Z3254,(R Z7724 u118 118),Z3254,Z3254⟩,Z5062⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5266,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1642 32),(R (R Z6432 u83 83) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7168 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3561⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5557,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1954,Z6696,Z1954,Z1954⟩,⟨Z2840,Z7487,Z2840,Z2840⟩,Z3857⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5809,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u74 Z2169 74),(R (R Z6854 u68 68) u99 99),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u116 Z3080 116),(R Z7589 u83 83),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4816⟩,⟨⟨(R u96 Z1450 96),(R Z6114 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2343,Z7019,Z2343,Z2343⟩,⟨Z3320,Z7747,Z3320,Z3320⟩,Z5093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27569 ok27569)
